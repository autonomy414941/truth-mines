from math import comb
from collections import defaultdict
K=[8,9,10,11,12,13,15,16];Z=(0,)*8;one={Z:1}
def add(a,b,c=1):
 w=defaultdict(int,a)
 for k,v in b.items():w[k]=(w[k]+c*v)%19
 return {k:v for k,v in w.items() if v}
def mul(a,b):
 w=defaultdict(int)
 for k,x in a.items():
  for l,y in b.items():
   q=tuple(i+j for i,j in zip(k,l))
   if sum(q)<=3:w[q]=(w[q]+x*y)%19
 return {k:v for k,v in w.items() if v}
def power(k,n):
 if k not in K:return one
 return {tuple(j if i==K.index(k) else 0 for i in range(8)):comb(n,j)%19 for j in range(min(n,3)+1)}
a={}
for k in range(18,1,-1):
 w={}
 if k<8 or k in K:
  w=add(w,power(k,20-k),-(comb(20,k)//19))
  for j in range(k+1,19):w=add(w,mul(a[j],power(k,j-k)),-comb(j,k))
 a[k]=w
H=dict(one)
for j in range(2,19):H=add(H,a[j],j-1)
for k,v in H.items():
 if (k[5]==k[7]==0 or k[3] or sum(k)<3):print(k,v)

