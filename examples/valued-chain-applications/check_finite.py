"""Independent powerset oracle; no Gaussian elimination or precomputed cut models."""
import json,sys
from itertools import product
from pathlib import Path
w=Path(__file__).resolve().parent
if not (w/'multiplicities.py').is_file():
    sys.path.insert(0,str(w.parent/'valued-chain-ranks'))
from multiplicities import multiplicities
def linear(cols,x):
    bits=list(map(int,reversed(bin(x)[2:])))
    y=0
    for j,c in enumerate(cols):
        if j<len(bits) and bits[j]: y ^= c
    return y
def z_times(x,d):
    # Table of multiplication by the class of X modulo X^2+X+1.
    return sum((0,2,3,1)[x//(4**i)%4]*(4**i) for i in range(d))
def rank(space):
    n=len(space);assert n>0 and n&(n-1)==0
    return n.bit_length()-1
def check(dims,arrows):
    intervals,cuts=multiplicities(dims,arrows)
    m=len(arrows);d=dims[-1];widths=(*dims[:-1],2*d)
    images=[]
    for i in range(m+1):
        space=set(range(1<<widths[i]))
        for j in range(i,m):
            space={linear(arrows[j],x) for x in space}
        images.append(space)
    for i,u in enumerate(images):
        span={x^z_times(y,d) for x in u for y in u}
        for j,v in enumerate(images):
            # Characterize the core by closure under *all four* scalar multiples.
            core={x for x in v if {0,x,z_times(x,d),x^z_times(x,d)}<=v}
            assert core == v & {z_times(x,d) for x in v}
            assert rank(span&core)==2*sum(c for (a,b),c in cuts.items() if a<=i and b<=j)
    for i in range(m):
        space=set(range(1<<widths[i]))
        for j in range(i,m):
            expected=sum(c for (a,b),c in intervals.items() if a<=i and j<=b)
            expected+=sum(c*((a<=i)+(b<=i)) for (a,b),c in cuts.items())
            assert rank(space)==expected
            space={linear(arrows[j],x) for x in space}
    assert d==sum(cuts.values())
count=0
for m in range(4):
 for ordinary in product(range(3),repeat=m):
  for d in range(3):
   widths=ordinary+(2*d,)
   if sum(x*y for x,y in zip(widths,widths[1:]))>11: continue
   choices=[tuple(product(range(1<<y),repeat=x)) for x,y in zip(widths,widths[1:])]
   for arrows in product(*choices):
    check(ordinary+(d,),arrows)
    count+=1
print(json.dumps({'exhaustive_labeled_chains':count,'ordinary_vertices':'0..3','ordinary_dims':'0..2','terminal_dims':'0..2','matrix_encoding_max_bits':11}))
