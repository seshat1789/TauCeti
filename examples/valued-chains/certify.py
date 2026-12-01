"""Verify the displayed representations by computing their full endomorphism rings."""
import argparse
from itertools import product
import json
from species import kernel, models, mul, positive_roots, trace


def endomorphism_basis(rep):
    variables = [(v,r,c,1<<k) for v,(d,n) in enumerate(zip(rep.degrees,rep.dims))
                 for r in range(n) for c in range(n) for k in range(d)]
    index = {x:i for i,x in enumerate(variables)}
    equations = []
    for (i,j),A in rep.arrows.items():
        src,dst = rep.dims[i],rep.dims[j]
        degree = max(rep.degrees[i],rep.degrees[j])
        for r in range(dst):
            for c in range(src):
                bits = [0]*degree
                # Commutation in the larger field. For a trace arrow this equivalence
                # follows by testing every input multiple and nondegeneracy of trace.
                for t in range(dst):
                    for k in range(rep.degrees[j]):
                        column = index[j,r,t,1<<k]
                        value = mul(degree,1<<k,A[t][c])
                        for bit in range(degree):
                            if value & (1<<bit):
                                bits[bit] ^= 1<<column
                for t in range(src):
                    for k in range(rep.degrees[i]):
                        column = index[i,t,c,1<<k]
                        value = mul(degree,A[r][t],1<<k)
                        for bit in range(degree):
                            if value & (1<<bit):
                                bits[bit] ^= 1<<column
                equations.extend(bits)
    # Row reduction on packed binary vectors; each returned vector gives a tuple of endomorphisms.
    pivots = {}
    for eq in equations:
        while eq:
            p = eq.bit_length()-1
            if p not in pivots:
                pivots[p] = eq
                break
            eq ^= pivots[p]
    basis = []
    for free in sorted(set(range(len(variables)))-pivots.keys()):
        x = 1<<free
        for p,row in sorted(pivots.items()):
            if (row & x).bit_count()%2:
                x |= 1<<p
        assert all((row & x).bit_count()%2==0 for row in equations)
        basis.append(x)
    return variables,basis


def certify_brick(rep):
    variables,basis = endomorphism_basis(rep)
    assert 1<=len(basis)<=3
    for mask in range(1,1<<len(basis)):
        coeff = 0
        for k,b in enumerate(basis):
            if mask & (1<<k):
                coeff ^= b
        matrices = [[[0]*n for _ in range(n)] for n in rep.dims]
        for k,(v,r,c,bit) in enumerate(variables):
            if coeff & (1<<k):
                matrices[v][r][c] ^= bit
        for i,matrix in enumerate(matrices):
            assert not kernel(rep.degrees[i],matrix,rep.dims[i]),(rep.dims,rep.arrows,matrix)
    return len(basis)


def entries(degrees, reversed_edges):
    edges = [(i+1,i) if flip else (i,i+1) for i,flip in enumerate(reversed_edges)]
    n = len(degrees)
    expected_count = 6 if max(degrees)==3 else 24 if degrees==(1,1,2,2) else n*n
    roots = positive_roots(degrees)
    assert len(roots)==expected_count
    result = []
    for rep in models(degrees,edges,expected_count):
        end_degree = certify_brick(rep)
        # The symmetrized Tits form q(dim) gives a separate check on the endomorphism size.
        q = sum(d*n*n for d,n in zip(degrees,rep.dims))
        q -= sum(max(degrees[i],degrees[j])*rep.dims[i]*rep.dims[j] for i,j in edges)
        assert q==end_degree
        result.append({"dimension":rep.dims,"endomorphisms":1<<end_degree,
                       "arrows":[{"source":i,"target":j,"matrix":rep.arrows[i,j]} for i,j in edges]})
    assert {r["dimension"] for r in result}==roots
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank",type=int,default=5,help="highest chain rank in the B/C checks")
    parser.add_argument("--all-orientations-through",type=int,default=5,
                        help="check every orientation up to this rank, then the line and alternating orientations")
    parser.add_argument("--example",choices=["B3","C3","F4","G2"],help="print all matrices in the forward orientation")
    args = parser.parse_args()
    if args.example:
        degrees = {"B3":(2,2,1),"C3":(1,1,2),"F4":(1,1,2,2),"G2":(3,1)}[args.example]
        print(json.dumps(entries(degrees,(False,)*(len(degrees)-1)),indent=2))
        return
    if not 2<=args.rank<=12:
        parser.error("--rank must be between 2 and 12")
    for k in (1,2,3):
        assert all(any(trace(k,mul(k,a,b)) for b in range(1<<k)) for a in range(1,1<<k))
    batches = [((3,1),"G2"),((1,1,2,2),"F4")]
    for n in range(2,args.rank+1):
        batches.extend([((2,)*(n-1)+(1,),f"B{n}"),((1,)*(n-1)+(2,),f"C{n}")])
    total = 0
    for degrees,label in batches:
        rank = len(degrees)
        counts = []
        orientations = (product((False,True),repeat=rank-1) if rank<=args.all_orientations_through or label=="F4" else
                        [(False,)*(rank-1),tuple(i%2==0 for i in range(rank-1))])
        for flips in orientations:
            counts.append(len(entries(degrees,flips)))
        total += sum(counts)
        print(f"{label}: {counts[0]} distinct positive roots, {len(counts)} orientations, {sum(counts)} verified models.")
    print(f"Verified the complete endomorphism rings of {total} displayed representations.")


if __name__=="__main__":
    main()
