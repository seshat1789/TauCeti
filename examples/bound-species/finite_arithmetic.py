"""Check all products in a nonsplit-base example with a cubic relation.

The base field is F2 and the coefficient field is F4. The arrow v has right
action v*a = a²*v. Words of degree three vanish. In degree at most two there
are 4³ different sums a+bv+cv².
"""
from itertools import product


def field_mul(a,b):
    p = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return p ^ (7 if p & 4 else 0)  # z²+z+1


def twisted_product(x,y):
    result = [0,0,0]
    for i,a in enumerate(x):
        for j,b in enumerate(y[:3-i]):
            coefficient = field_mul(b,b) if i % 2 else b
            result[i+j] ^= field_mul(a,coefficient)
    return tuple(result)


def operator(x):
    # Act on the left on truncated skew polynomials. Represent the F2-linear
    # operator by its six columns, one for each field basis element in each degree.
    columns = []
    for j in range(3):
        for basis in (1,2):
            answer = 0
            for i in range(3-j):
                twisted_basis = field_mul(basis,basis) if i==1 else basis
                answer ^= field_mul(x[i],twisted_basis) << (2*(i+j))
            columns.append(answer)
    return tuple(columns)


def apply(columns,v):
    result = 0
    for bit,c in enumerate(columns):
        if v & (1<<bit):
            result ^= c
    return result


def check_dual_number_representations():
    # A matrix acts on the two-dimensional F2 space through its two columns.
    matrices = list(product(range(4),repeat=2))
    identity,zero = (1,2),(0,0)
    def compose(a,b):
        return tuple(apply(a,v) for v in b)
    def value(x,a,b):
        return tuple((d if a else 0) ^ (v if b else 0) for d,v in zip(identity,x))
    actions = [x for x in matrices if compose(x,x)==zero]
    assert len(actions)==4
    for x,y,f in product(actions,actions,matrices):
        commutes = compose(f,x)==compose(y,f)
        commutes_all = all(compose(f,value(x,a,b))==compose(value(y,a,b),f)
                           for a,b in product(range(2),repeat=2))
        assert commutes==commutes_all
    print("Verified 4 actions of the dual numbers on the binary plane and 256 intertwiner tests.")


def main():
    elements = list(product(range(4),repeat=3))
    matrices = {x:operator(x) for x in elements}
    assert len(set(matrices.values()))==64
    for a,b in product(elements,repeat=2):
        compose = tuple(apply(matrices[a],column) for column in matrices[b])
        assert compose==matrices[twisted_product(a,b)]
    J = {x for x in elements if x[0]==0}
    one = (1,0,0)
    units = {a for a in elements if any(twisted_product(a,b)==one and twisted_product(b,a)==one for b in elements)}
    assert set(elements)-units==J and len(units)==48
    assert all(twisted_product(a,b) in J and twisted_product(b,a) in J for a,b in product(elements,J))
    J2 = {twisted_product(a,b) for a,b in product(J,repeat=2)}
    J3 = {twisted_product(a,b) for a,b in product(J2,J)}
    assert J2=={(0,0,c) for c in range(4)} and J3=={(0,0,0)}
    v,z = (0,1,0),(2,0,0)
    assert twisted_product(v,z)==(0,3,0) and twisted_product(z,v)==(0,2,0)
    assert twisted_product(v,v)==(0,0,1)
    print("Verified 4096 products against six-dimensional binary matrices, 48 units and radical sizes 16, 4, 1.")
    check_dual_number_representations()


if __name__=="__main__":
    main()
