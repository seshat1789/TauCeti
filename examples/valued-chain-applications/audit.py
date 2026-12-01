"""Compare multiplicities with independent basis-change orbits and direct sums."""
import json
from itertools import product
from pathlib import Path
import sys

from multiplicities import multiplicities


def canonical(m, ordinary, cuts):
    shapes = []
    for (a,b),count in ordinary.items():
        shapes += [([int(a<=i<=b) for i in range(m)],0)]*count
    for (a,b),count in cuts.items():
        shapes += [([int(i>=a)+int(i>=b) for i in range(m)],1)]*count
    dims = [sum(ds[i] for ds,_ in shapes) for i in range(m)]
    dims.append(sum(t for _,t in shapes))
    arrows = [[] for _ in range(m)]
    offset = [0]*(m+1)
    for ds,t in shapes:
        widths = [*ds,2*t]
        for i in range(m):
            for k in range(widths[i]):
                arrows[i].append(1<<(offset[i+1]+k) if k<widths[i+1] else 0)
        offset = [a+b for a,b in zip(offset,widths)]
    return tuple(dims),arrows


def encode_column(matrix, i, rows, cols, degree):
    return sum(matrix[j*cols+i]<<(degree*j) for j in range(rows))


def orbit_test(dims):
    # Reuse the independent orbit enumerator's elementary GL generators.
    # This walk uses coefficient matrices and never uses image dimensions.
    from orbit_check import code,generators,matrices,multiply
    a,b,t=dims
    left=matrices(2,a*b)
    right=matrices(4,b*t)
    stages=[]
    for node,(dim,field) in enumerate(zip(dims,(2,2,4))):
        for mat,inv in generators(field,dim):
            x,y=range(len(left)),range(len(right))
            if node==0:
                x=[code(multiply(M,inv,b,a,a),2) for M in left]
            elif node==1:
                x=[code(multiply(mat,M,b,b,a),2) for M in left]
                y=[code(multiply(M,inv,t,b,b),4) for M in right]
            else:
                y=[code(multiply(mat,M,t,t,b),4) for M in right]
            stages.append((x,y))
    def decode(rep):
        i,j=rep
        return ([encode_column(left[i],k,b,a,1) for k in range(a)],
                [encode_column(right[j],k,t,b,2) for k in range(b)])
    def encode(arrows):
        x,y=arrows
        return (code([(v>>j)&1 for j in range(b) for v in x],2),
                code([(v>>(2*j))&3 for j in range(t) for v in y],4))
    seen=set()
    sizes=[]
    for start in product(range(len(left)),range(len(right))):
        if start in seen:
            continue
        ordinary,cuts=multiplicities(dims,decode(start))
        recovered,arrows=canonical(2,ordinary,cuts)
        assert recovered==dims
        witness=encode(arrows)
        orbit,todo={start},[start]
        while todo:
            i,j=todo.pop()
            for u,v in stages:
                rep=(u[i],v[j])
                if rep not in orbit:
                    orbit.add(rep)
                    todo.append(rep)
        # Membership proves that the ranks actually select an isomorphic
        # sum, even for an orbit containing thousands of distinct matrices.
        assert witness in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        sizes.append(len(orbit))
        for rep in (min(orbit),max(orbit),witness):
            assert multiplicities(dims,decode(rep))==(ordinary,cuts)
    return len(seen),len(sizes)


def run():
    here=Path(__file__).resolve().parent
    sibling=here.parent/'valued-chains'
    if not sibling.exists():
        sibling=here.parent/'valued-models'
    sys.path.insert(0,str(sibling))
    cases=[dims for dims in product(range(4),range(4),range(3))
           if (1<<(dims[0]*dims[1]+2*dims[1]*dims[2]))<=32768]
    results=[orbit_test(dims) for dims in cases]
    # Longer chains including repeated bars, interior deaths, dormant terminal
    # lines and two terminal lines with the same first appearance.
    from random import Random
    rand=Random(20261201)
    for m in range(7):
        for _ in range(120):
            ordinary,cuts={},{}
            for __ in range(rand.randrange(8)):
                terminal=not m or rand.randrange(2)
                a,b=sorted(rand.choices(range(m+int(terminal)),k=2))
                counts=cuts if terminal else ordinary
                counts[a,b]=counts.get((a,b),0)+1
            dims,arrows=canonical(m,ordinary,cuts)
            assert multiplicities(dims,arrows)==(ordinary,cuts)
    print(json.dumps({'dimension_vectors':len(cases),'labelled_representations':sum(n for n,_ in results),
                      'independent_orbits':sum(k for _,k in results),'longer_direct_sums':840}))


if __name__=='__main__':
    run()
