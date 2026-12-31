"""Exact finite sign partitions. Run with Python 3.10+ and no dependencies."""
from fractions import Fraction as F
from math import gcd,lcm
from itertools import pairwise
import sys
def reduce3(x,y,z):
 g=gcd(x,y,z)
 return (x//g,y//g,z//g) if g else (0,0,0)
def dot(a,b):
 return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def ints(r):
 d=lcm(*(x.denominator for x in r))
 return reduce3(*(int(x*d) for x in r))
def lines(p,N):
 q=1-p
 a=b=F(0)
 for n in range(1,N+1):
  a=q*a+(1-q**n)/n
  b=p*b+(1-p**n)/n
  yield ints((n*(p**n*q*q+q**n*p*p)-p*q,
              n*q*q*b+(1-q*q)*q**n-q,n*p*p*a+(1-p*p)*p**n-p))
def split(v,r):
 u,w=[],[]
 for x,y in pairwise(v+[v[0]]):
  a,b=dot(x,r),dot(y,r)
  if a>=0:u.append(x)
  if a<=0:w.append(x)
  if a*b<0:
   z=reduce3(*(abs(b)*i+abs(a)*j for i,j in zip(x,y)))
   u.append(z); w.append(z)
 return u,w
def partition(p,N):
 if N<1 or not 0<p<1:raise ValueError("require N>=1 and 0<p<1")
 cells=[([(1,0,0),(0,1,0),(0,0,1)],0,[])]
 for n,r in enumerate(lines(p,N),1):
  if not any(r): continue
  new=[]
  for v,s,t in cells:
   vals=[dot(x,r) for x in v]
   lo,hi=min(vals),max(vals)
   if lo<0<hi:u,w=split(v,r)
   else:u=w=v
   if hi>0:new.append((u,1,t if s==1 else t+[n]))
   if lo<0:new.append((w,-1,t if s==-1 else t+[n]))
  cells=new
 v,s,t=max(cells,key=lambda x:len(x[2]))
 witness=reduce3(*map(sum,zip(*v)))
 transitions=[]; last=0
 for n,r in enumerate(lines(p,N),1):
  z=dot(r,witness)
  if z and (z*last<=0):transitions.append(n)
  if z:last=z
 if not t:
  assert not transitions and last==s==0
  return len(cells),0,t,witness
 assert transitions==t and last*s>0 and min(witness)>0
 return len(cells),len(t)-1,t,witness
if __name__=='__main__':
 N=int(sys.argv[1]) if len(sys.argv)>1 else 40
 for p in sorted({F(a,b) for b in range(2,13) for a in range(1,b//2+1)}|{F(1,b) for b in (16,32,64,128)}):
  k,m,t,v=partition(p,N)
  print(p,k,m,','.join(map(str,t)),','.join(map(str,v)),flush=True)
