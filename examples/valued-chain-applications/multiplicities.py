"""Recover all summand multiplicities of a binary chain ending over F4.

The m arrows are stored as columns of binary linear maps. The final target
uses the F4 basis (1,z) in each coordinate, with z²=z+1. A binary vector
is an integer whose successive bits are its coordinates.
"""
from itertools import chain


def image(columns, vector):
    value = 0
    while vector:
        bit = vector & -vector
        value ^= columns[bit.bit_length()-1]
        vector ^= bit
    return value


def basis(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            p = vector.bit_length()-1
            if p not in pivots:
                pivots[p] = vector
                break
            vector ^= pivots[p]
    return tuple(pivots.values())


def intersection(left, right):
    """Track elimination of independent right columns modulo the left space."""
    pivots = {x.bit_length()-1:(x,0) for x in basis(left)}
    common = []
    for vector in basis(right):
        x, y = vector, vector
        while x:
            p = x.bit_length()-1
            if p not in pivots:
                pivots[p] = x,y
                break
            a,b = pivots[p]
            x,y = x^a,y^b
        if not x:
            common.append(y)
    return tuple(common)


def multiply_z(vector, dimension):
    even = ((1 << (2*dimension))-1)//3
    hi = (vector >> 1) & even
    lo = vector & even
    return hi | ((lo ^ hi) << 1)


def multiplicities(dimensions, arrows):
    """Return dictionaries indexed by ordinary endpoints and terminal cuts."""
    m = len(arrows)
    if len(dimensions)!=m+1 or any(n<0 for n in dimensions):
        raise ValueError("Provide one nonnegative dimension per vertex.")
    term = dimensions[-1]
    widths = (*dimensions[:-1],2*term)
    for i,cols in enumerate(arrows):
        if len(cols)!=widths[i] or any(not 0<=c<1<<widths[i+1] for c in cols):
            raise ValueError("Invalid column count or coefficient outside the target space.")
    ranks, images = {}, []
    for i,width in enumerate(widths):
        cols = tuple(1<<j for j in range(width))
        ranks[i,i] = width
        for j in range(i,m):
            cols = basis(image(arrows[j],x) for x in cols)
            ranks[i,j+1] = len(cols)
        images.append(cols)
    # For ordinary bars, rank into the full terminal replaces the final
    # ordinary-arrow rank. Terminal-line summands cancel in the j-difference.
    ordinary = {}
    for i in range(m):
        for j in range(i,m):
            count = ranks[i,j]-ranks.get((i-1,j),0)-ranks[i,j+1]+ranks.get((i-1,j+1),0)
            assert count>=0
            if count:
                ordinary[i,j] = count
    spans, cores = [], []
    for u in images:
        zu = tuple(multiply_z(x,term) for x in u)
        spans.append(basis(chain(u,zu)))
        cores.append(intersection(u,zu))
    ranks = {}
    for i,left in enumerate(spans):
        for j,right in enumerate(cores):
            binary_dim = len(left)+len(right)-len(basis(chain(left,right)))
            assert binary_dim%2==0
            ranks[i,j] = binary_dim//2
    cuts = {}
    for i in range(m+1):
        for j in range(m+1):
            count = ranks[i,j]-ranks.get((i-1,j),0)-ranks.get((i,j-1),0)+ranks.get((i-1,j-1),0)
            assert count>=0 and (not count or i<=j)
            if count:
                cuts[i,j] = count
    return ordinary,cuts
