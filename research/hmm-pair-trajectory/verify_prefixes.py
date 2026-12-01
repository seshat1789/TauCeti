from fractions import Fraction as Q
from itertools import product
pairs=tuple(product(range(2),repeat=2))
# Nonsymmetric matrices make transposition and old-state emission distinguishable.
init=(Q(1,3),Q(2,3))
trans=((Q(1,4),Q(3,4)),(Q(2,5),Q(3,5)))
emit=((Q(1,7),Q(6,7)),(Q(4,5),Q(1,5)))
def joint(z):
    p=init[z[0][0]]*emit[z[0][0]][z[0][1]]
    for (old,_),(s,y) in zip(z,z[1:]):p*=trans[old][s]*emit[s][y]
    return p
def record(x,y):
    p=init[x[0]]
    for a,b in zip(x,x[1:]): p*=trans[a][b]
    for s,a in zip(x,y): p*=emit[s][a]
    return p
for length in range(1,5):
    mass=0
    for z in product(pairs,repeat=length):
        assert joint(z)==record(*(tuple(t) for t in zip(*z)))
        assert sum(joint((*z,r)) for r in pairs)==joint(z)
        mass+=joint(z)
    assert mass==1
assert trans[0][1]*emit[1][0]!=trans[0][1]*emit[0][0]
assert trans[0][1]*emit[1][0]!=trans[1][0]*emit[1][0]
print("340 pair prefixes checked at lengths 1 through 4, including every four-way extension.")
