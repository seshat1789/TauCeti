from itertools import product
from fractions import Fraction as Q
from collections import Counter
import json
from pathlib import Path
from allocate import allocate

def compositions(N,k):
    if not k:
        if not N:yield ()
        return
    for a in range(N+1):
        for r in compositions(N-a,k-1):yield (a,)+r

def objective(w,n):
    return sum(a*a/c if c else Q(0) for a,c in zip(w,n))

def steps(w,n):
    gains=[a*a/(c*(c+1)) if a else Q(0) for a,c in zip(w,n)]
    for i,g in enumerate(gains):
        if g==max(gains):
            yield tuple(c+int(j==i) for j,c in enumerate(n))

stats=Counter()
for k in range(4):
    for w in product((Q(0),Q(1,2),Q(1),Q(2)),repeat=k):
        for floor in product(range(3),repeat=k):
            start=tuple(max(f,int(bool(a))) for f,a in zip(floor,w))
            paths=Counter({start:1})
            for draws in range(5):
                feasible=[n for n in compositions(sum(start)+draws,k) if all(x>=y for x,y in zip(n,start))]
                if not feasible:
                    assert not paths
                    stats['infeasible_budgets']+=1
                    continue
                costs={n:objective(w,n) for n in feasible}
                best=min(costs.values())
                assert set(paths)=={n for n,c in costs.items() if c==best}
                assert allocate(w, floor, sum(start) + draws) in paths
                stats['budgets_checked']+=1
                stats['allocations_compared']+=len(costs)
                stats['greedy_paths_checked']+=sum(paths.values())
                stats['greedy_endpoints_checked']+=len(paths)
                if draws==0:stats['zero_draw_cases']+=1
                if draws==4:continue
                nxt=Counter()
                for n,count in paths.items():
                    children=list(steps(w,n))
                    if len(children)>1:stats['tie_branch_points']+=1
                    for m in children:nxt[m]+=count
                paths=nxt
# Unconstrained optimum need not be recovered in one step from an arbitrary feasible start.
w=(Q(1),Q(1));n=(4,1)
assert list(steps(w,n))==[(4,2)]
assert objective(w,(4,2))==Q(3,4)>objective(w,(3,3))==Q(2,3)
out={'grid':{'strata':'0..3','amplitudes':['0','1/2','1','2'],'floors':'0..2 per stratum','extra_draws':'0..4'},'counts':dict(stats),'arbitrary_start':{'start':[4,1],'greedy':[4,2],'cost':'3/4','better':[3,3],'better_cost':'2/3'}}
Path(__file__).with_name('receipt.json').write_text(json.dumps(out,indent=2))
print(stats)
