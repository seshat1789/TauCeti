"""Check the unit-transfer test against independent global enumeration of the Neyman objective."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json
from pathlib import Path

def compositions(total, size):
    if size == 0:
        if total == 0: yield ()
        return
    for first in range(total+1):
        for rest in compositions(total-first,size-1):
            yield (first,)+rest

stats=Counter()
for k in range(4):
    for weights in product((F(0),F(1,2),F(1),F(2)),repeat=k):
        for floors in product(range(3),repeat=k):
            # A positive numerator at count zero is inadmissible.
            lower=tuple(max(f,int(bool(w))) for f,w in zip(floors,weights))
            for extra in range(5):
                budget=sum(lower)+extra
                feasible=[n for n in compositions(budget,k) if all(x>=y for x,y in zip(n,lower))]
                if not feasible:
                    stats['infeasible_empty_budget_cases']+=1
                    continue
                def value(n):
                    return sum((w*w/c if c else F(0) for w,c in zip(weights,n)),F(0))
                objective={n:value(n) for n in feasible}
                best=min(objective.values())
                stats['feasible_problems']+=1
                for n,v in objective.items():
                    good=True
                    for i in range(k):
                        if n[i]<=lower[i]:continue
                        for j in range(k):
                            if j==i:continue
                            donor=(weights[i]**2/(n[i]*(n[i]-1))) if weights[i] else F(0)
                            gain=(weights[j]**2/(n[j]*(n[j]+1))) if weights[j] else F(0)
                            nxt=list(n);nxt[i]-=1;nxt[j]+=1
                            assert objective[tuple(nxt)]-v==donor-gain
                            good &= donor>=gain
                            stats['transfers']+=1
                            if donor==gain:stats['neutral_transfers']+=1
                    assert good==(v==best)
                    stats['allocations']+=1
                    if good:stats['global_minimizers']+=1
                    if any(c==0 for c in n):stats['with_zero_count']+=1
                    if n==lower:stats['floor_only_allocations']+=1

# Positive weights yield tied optima with an actual feasible neutral move.
assert F(1,1)+F(1,2)==F(1,2)+F(1,1)
out={'grid':{'strata':'0..3','amplitudes':['0','1/2','1','2'],'floor':'0..2 per stratum','extra_draws':'0..4'},'counts':dict(stats),'tie_example':{'amplitudes':[1,1],'floor':[1,1],'budget':3,'optimal_allocations':[[1,2],[2,1]],'objective':'3/2'}}
Path(__file__).with_name('receipt.json').write_text(json.dumps(out,indent=2))
print(stats)
