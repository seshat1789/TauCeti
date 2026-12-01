"""Verify the finite matrix algebra action on all nine equioriented rank-three models."""
from functools import cache
from itertools import product
import json

from audit import canonical
from multiplicities import image,multiplicities

mul=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
ring=tuple(product(range(2),range(2),range(2),range(4),range(4),range(4)))
index={s:i for i,s in enumerate(ring)}
def times(r,s):
    a,b,c,d,e,f=r
    g,h,k,l,m,n=s
    return (a*g,b*g^c*h,c*k,d*g^e*h^mul[f][l],e*k^mul[f][m],mul[f][n])

@cache
def compose(left,right):
    return tuple(image(left,c) for c in right)

def action(dims,arrows,r):
    xdim,ydim,tdim=dims
    a,b,c,d,e,f=r
    first,last=arrows
    out=[]
    for k in range(xdim):
        x=1<<k
        y=first[k]
        u=image(last,y)
        out.append(a*x ^ (b*y<<xdim) ^ (mul[d][u]<<(xdim+ydim)))
    for k in range(ydim):
        y=1<<k
        out.append(c*y<<xdim ^ mul[e][last[k]]<<(xdim+ydim))
    for k in range(2*tdim):
        out.append(mul[f][1<<k]<<(xdim+ydim))
    return tuple(out)

def subspaces(q,dimension):
    """List subspaces with a coordinate lookup in one basis for each space."""
    whole=range(q**dimension)
    bits=1 if q==2 else 2
    def scalar(c,x):
        return sum(mul[c][(x>>(bits*j))&(q-1)]<<(bits*j) for j in range(dimension))
    spaces={frozenset({0}):((),{0:0})}
    todo=list(spaces)
    while todo:
        u=todo.pop()
        vectors,coords=spaces[u]
        for x in whole:
            if x in u:
                continue
            larger={y^scalar(c,x):a+(c<<(bits*len(vectors))) for y,a in coords.items() for c in range(q)}
            key=frozenset(larger)
            if key not in spaces:
                spaces[key]=(*vectors,x),larger
                todo.append(key)
    return spaces

def regular_ideals(product_indices):
    spaces=[subspaces(q,d) for q,d in [(2,1),(2,2),(4,3)]]
    assert [len(tab) for tab in spaces]==[2,5,44]
    def extend(x):
        return (x&1)|((x&2)<<1)
    ideals=set()
    for (u,(bu,cu)),(v,(bv,cv)),(w,(bw,cw)) in product(*(tab.items() for tab in spaces)):
        if not u<=v or not all(extend(y) in w for y in v):
            continue
        # All rows are obtained by applying the three diagonal idempotents.
        # The two forward generators impose exactly these inclusion tests.
        ideal=frozenset(i for i,(a,b,c,d,e,f) in enumerate(ring)
                        if a in u and b+2*c in v and d+4*e+16*f in w)
        assert ideal not in ideals
        assert all(row[j] in ideal for row in product_indices for j in ideal)
        ideals.add(ideal)
        dims=len(bu),len(bv),len(bw)
        ordinary,cuts=multiplicities(dims,([cv[x] for x in bu],[cw[extend(y)] for y in bv]))
        assert not ordinary and all(b==2 for _,b in cuts)
    return len(ideals)

def main():
    cases=[canonical(2,{(a,b):1},{}) for a in range(2) for b in range(a,2)]
    cases.extend(canonical(2,{},{(a,b):1}) for a in range(3) for b in range(a,3))
    actions=[[action(dims,arrows,r) for r in ring] for dims,arrows in cases]
    product_indices=[tuple(index[times(r,s)] for s in ring) for r in ring]
    for table in actions:
        for i,row in enumerate(product_indices):
            assert all(table[k]==compose(table[i],table[j]) for j,k in enumerate(row))
    # Images of the three diagonal idempotents give ordinary and terminal
    # blocks. Terminal scalar commutation makes the last block F4-linear.
    potential=natural=0
    for q,((a,b,t),(ab,bc)) in enumerate(cases):
        for p,((x,y,u),(xy,yz)) in enumerate(cases):
            for f,g,h in product(product(range(1<<x),repeat=a),
                                 product(range(1<<y),repeat=b),range(4 if t and u else 1)):
                potential+=1
                right_arrow=all(mul[h][bc[i]]==image(yz,g[i]) for i in range(b))
                left_arrow=all(image(g,ab[i])==image(xy,f[i]) for i in range(a))
                transform=(*f,*(v<<x for v in g),*(mul[h][1<<j]<<(x+y) for j in range(2*t)))
                full=all(compose(transform,rs)==compose(rt,transform)
                         for rs,rt in zip(actions[q],actions[p]))
                assert full==(right_arrow and left_arrow)
                natural+=full
    # Columns of the lower-triangular regular module give these three summands.
    assert multiplicities((1,2,3),((1,),(1,4)))==({}, {(0,2):1,(1,2):1,(2,2):1})
    radical=[r for r in ring if r[0]==r[2]==r[5]==0]
    square={times(r,s) for r,s in product(radical,repeat=2)}
    assert len(radical)==32 and len(square)==4 and all(not any(times(r,s)) for r,s in product(square,radical))
    print(json.dumps({'algebra_elements':len(ring),'action_products':len(cases)*len(ring)**2,
                      'candidate_corner_maps':potential,'intertwining_maps':natural,
                      'radical_elements':len(radical),'radical_square_elements':len(square),
                      'projective_left_ideals':regular_ideals(product_indices)}))

if __name__=='__main__':
    main()
