from itertools import product
# Bit i is the coefficient of t^i in F2[t]. Coordinates are in the basis 1,x,x²,x³.
def mulpoly(a,b):
    v=0
    while b:
        if b&1:v ^= a
        a <<= 1
        b >>= 1
    return v
def add(a,b):return tuple(x^y for x,y in zip(a,b))
def mul(a,b):
    v=[0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]^=mulpoly(x,y)
    for k in (6,5,4):v[k-4]^=v[k]<<2  # x^4=t^2
    return tuple(v[:4])
d=(2,0,1,0); x=(0,1,0,0); t=(2,0,0,0)
assert mul(d,d)==(0,0,0,0) and d!=(0,0,0,0)
for a,b in product(range(16),repeat=2):
    lift=add(x,mul((a,b,0,0),d))
    assert add(mul(lift,lift),t)==d
print("256 lifted generators over F2[t] independently checked; square defect x²+t throughout.")
