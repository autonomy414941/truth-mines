from math import comb
from weighted_pivot import initial_forms
for l in open('mult7-m1-seed.in').read().splitlines()[1:]:
 M,G,n,*v=map(int,l.split());ks=v[:n];alpha=v[n:2*n];beta=v[2*n:];u={k:i for i,k in enumerate(ks)}
 h,Q=initial_forms(M,u,[1]*(n+1),11,13,7)
 q0=[[0]*n for i in range(n)];q1=[0]*n;h2=[[0]*n for i in range(n)];g2=None
 for (w,v,e),a in h.items():
  if w==13:
   assert v==1 and e[-1]==0 and sum(e)==2
   i,j=[k for k,m in enumerate(e) for _ in range(m)];h2[i][j]=a
 for (w,v,e),a in Q.items():
  if w==13 and v==1:
   if e[-1]==2:g2=a
   elif e[-1]==1:
    assert sum(e)==2
    q1[e[:-1].index(1)]=a
   else:
    assert e[-1]==0 and sum(e)==2
    i,j=[k for k,m in enumerate(e) for _ in range(m)];q0[i][j]=a
 print(M,G,n,*alpha,*beta,*q1,g2 or 0,*[x for a in h2 for x in a],*[x for a in q0 for x in a])

