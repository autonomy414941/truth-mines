"""Integer audit of the exact sign-arrangement separation test."""
from itertools import combinations,product
from math import gcd

def d3(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
T=list(product((1,2),(0,1),(0,1)))
v=[(2*h-1,2*k-1,1,2*s-3) for s,h,k in T]
plane=[tuple(int(i==j) for i in range(4)) for j in range(4)]+v
rays=set()
for M in combinations(plane,3):
    x=tuple((-1)**j*d3([row[:j]+row[j+1:] for row in M]) for j in range(4))
    if all(y<=0 for y in x):x=tuple(-y for y in x)
    if not any(x) or any(y<0 for y in x):continue
    a=gcd(*x)
    rays.add(tuple(y//a for y in x))
target={x for x in product((0,1),repeat=4) if sum(x) in (1,2,4)}
if rays!=target:raise ValueError('unexpected ray',rays^target)
for x in sorted(rays):
    c=[]
    for (s,h,k),row in zip(T,v,strict=True):
        z=(1-h,1-k,0,int(s==1))
        c.append(sum(a*b for a,b in zip(x,z,strict=True))+min(0,sum(a*b for a,b in zip(x,row,strict=True))))
    expect={
       (1,1,0,0):[int(h!=k) for s,h,k in T],
       (1,0,1,0):[1-h for s,h,k in T],(0,1,1,0):[1-k for s,h,k in T],
       (1,0,0,1):[int(h==s%2) for s,h,k in T],(0,1,0,1):[int(k==s%2) for s,h,k in T],
       (0,0,1,1):[int(s==1) for s,h,k in T],
       (1,1,1,1):[int(s==1)+int(h!=k)+2*int(s==2 and h==k==0) for s,h,k in T],
    }.get(x,[0]*8)
    if c!=expect:raise ValueError('resource coefficient',x,c,expect)
print('PASS 11 separating rays and every diagonal-lift resource coefficient')
