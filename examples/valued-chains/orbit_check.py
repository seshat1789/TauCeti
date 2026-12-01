"""Independent exhaustive basis-change orbit and idempotent audit of two valued chains."""
from functools import cache
import argparse
from itertools import product
from math import prod
import json
from pathlib import Path

# Multiplication in the polynomial basis (1,a), a^2=a+1. F2 is its prime subfield.
MUL = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
ROOTS = {
    (2,2,4): ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1),
              (0,2,1),(1,2,1),(2,2,1)),
    (4,4,2): ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1),
              (0,1,2),(1,1,2),(1,2,2)),
}


def identity(n):
    return tuple(int(i==j) for i in range(n) for j in range(n))


def multiply(a,b,m,k,n):
    out=[]
    for i in range(m):
        for j in range(n):
            x=0
            for r in range(k):
                x ^= MUL[a[i*k+r]][b[r*n+j]]
            out.append(x)
    return tuple(out)


@cache
def matrices(q,n):
    return tuple(product(range(q),repeat=n))


@cache
def generators(q,n):
    """Elementary transvections and primitive diagonal scalings generate GL."""
    result=[]
    for i in range(n):
        for j in range(n):
            if i==j and q==2:
                continue
            coeffs=(2,) if i==j else range(1,q)
            for c in coeffs:
                mat=list(identity(n))
                mat[i*n+j]=c
                inv=mat.copy()
                if i==j:
                    inv[i*n+j]=3
                result.append((tuple(mat),tuple(inv)))
    return result


@cache
def idempotents(q,n):
    return [p for p in matrices(q,n*n) if multiply(p,p,n,n,n)==p]


def code(a,q):
    c=0
    for z in a:
        c=c*q+z
    return c


def classify(fields,dims,edges):
    arrows=[matrices(max(fields[i],fields[j]),dims[i]*dims[j]) for i,j in edges]
    sizes=list(map(len,arrows))
    actions=[]
    for v in range(3):
        for P,I in generators(fields[v],dims[v]):
            tables=[]
            for (i,j),mats in zip(edges,arrows):
                r,c=dims[j],dims[i]
                q=max(fields[i],fields[j])
                if v==i:
                    table=[code(multiply(a,I,r,c,c),q) for a in mats]
                elif v==j:
                    table=[code(multiply(P,a,r,r,c),q) for a in mats]
                else:
                    table=range(len(mats))
                tables.append(table)
            actions.append(tables)
    # A commutative square on a trace arrow is equivalent by the perfect
    # trace pairing to the same coefficient-matrix equation as on an ordinary arrow.
    def trace(x):
        return x ^ MUL[x][x]

    for a in range(4):
        assert all(trace(MUL[a][x]) == 0 for x in range(4)) == (a == 0)
    local=[idempotents(q,n) for q,n in zip(fields,dims)]
    def indecomp(rep):
        aa=[a[k] for a,k in zip(arrows,rep)]
        for P in product(*local):
            if all(not any(x) for x in P) or all(x==identity(n) for x,n in zip(P,dims)):
                continue
            if all(multiply(P[j],a,dims[j],dims[j],dims[i])==
                   multiply(a,P[i],dims[j],dims[i],dims[i]) for a,(i,j) in zip(aa,edges)):
                return False
        return True
    seen=set()
    orbits=[]
    good=None
    for start in product(*[range(n) for n in sizes]):
        if start in seen:
            continue
        orb={start}
        todo=[start]
        while todo:
            a,b=todo.pop()
            for u,v in actions:
                t=(u[a],v[b])
                if t not in orb:
                    orb.add(t)
                    todo.append(t)
        assert not seen.intersection(orb)
        seen.update(orb)
        result=indecomp(start)
        if result:
            assert good is None
            good=orb
        orbits.append((len(orb),result))
    assert good and len(seen)==prod(sizes)
    return good,{'dimensions':dims,'matrices':len(seen),'orbits':len(orbits),
                 'indecomposable_orbit_size':len(good),'orbits_by_size':sorted(orbits)}


def run():
    # The reflected construction enters only after independent orbit enumeration.
    from species import models
    rows=[]
    for fields,roots in ROOTS.items():
        for signs in product((False,True),repeat=2):
            edges=tuple((i+1,i) if rev else (i,i+1) for i,rev in enumerate(signs))
            results={d:classify(fields,d,edges) for d in roots}
            reflected=models(tuple(q.bit_length()-1 for q in fields),edges,9)
            assert len(reflected)==len(results) and {r.dims for r in reflected}==set(results)
            for model in reflected:
                good,row=results[model.dims]
                key=tuple(code([x for r in model.arrows[i,j] for x in r],max(fields[i],fields[j]))
                          for i,j in edges)
                assert key in good,(fields,edges,model.dims,key)
                rows.append(dict(fields=fields,edges=edges,**row))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,help="write per-case counts to this JSON file")
    args = parser.parse_args()
    rows=run()
    print(json.dumps({'root_orientation_cases':len(rows),'matrices':sum(r['matrices'] for r in rows),
                      'orbits':sum(r['orbits'] for r in rows),
                      'indecomposable_matrices':sum(r['indecomposable_orbit_size'] for r in rows)}))
    if args.output:
        args.output.write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
