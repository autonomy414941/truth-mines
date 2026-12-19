from itertools import product,combinations
from math import comb
from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,12,16]
def pals(n,m,k=0):
 if n==0:yield ();return
 for i in range(min(m,k+1)):
  for p in pals(n-1,m,max(k,i+1)):yield (i,)+p
def lift(P,K,Q,outer,inside,bases,tag):
 n=len(P)-1;O=(1,)+(0,)*(n-1);Z=(0,)*n
 R=Field(1,1,P);ad,mu=R.fadd,R.fmul
 def sc(x,u=O):return ad(Z,u,x)
 def power(a,k):
  p=O
  for _ in range(k):p=mu(p,a)
  return p
 def mult(x):
  return next(j for j in range(13) if any(__import__('functools').reduce(ad,[sc(comb(k,j),mu(Q[k],power(x,k-j))) for k in range(j,13)],Z)))
 for base,choices in bases:
  for f,r in product(choices,repeat=2):
   if f==r:continue
   lam=sc(13,mu(power(outer[4],2),R.finv(sc(r-f))));X=lambda u:sc(u,lam)
   raw=[(X(base),2) if i==inside else (v,1) for i,v in enumerate(outer)]+[(X(f),2),(X(r),2)]
   os=list(dict.fromkeys(x for x,w in raw if w==1));ids=[[i for i,rr in enumerate(raw) if rr==(x,1)] for x in os]
   for ps in product(*(pals(len(I),mult(x)) for x,I in zip(os,ids))):
    marks=[(*r,0) for r in raw]
    for I,p in zip(ids,ps):
     for i,d in zip(I,p):marks[i]=(*raw[i],d)
    rr=list(dict.fromkeys(r for r in marks if any(r[0])));W={k:(rr.index(x) if any(x[0]) else None) for k,x in zip(ks,marks)}
    T=FastExt(6,K,P,precision=5);T.hasse_mark=W[7]
    T.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][:2]==rr[j][:2] or (tag=="binner" and rr[i][1]==rr[j][1]==2)]
    # Conservative E rows; use normalized DD only for pairs with the same outer angular label.
    off=[8]+[12]*len(rr)+[11 if rr[i][1]==1 else 12 for i,j in T.pairs]+[11]
    F=lambda V:T.evaluation(575,W,V,[w for x,w,d in rr],7)
    V=[T.monomial(x,0) for x,w,d in rr]
    for m in range(1,8):
     if any(any(T.digit(q,k)) for q,p in zip(F(V),off) for k in range(p+m)):
      print(tag,'leading',m,raw,ps,flush=True);break
     B=[T.digit(q,p+m) for q,p in zip(F(V),off)];J=[]
     for j in range(len(V)):
      U=V[:];U[j]=T.add(U[j],T.monomial(O,m));J.append([T.fadd(T.digit(q,p+m),b,-1) for q,p,b in zip(F(U),off,B)])
     I,C,A=solve(T,list(map(list,zip(*J))),B)
     if len(I)!=len(V) or C is None:print(tag,'reject' if len(I)==len(V) else 'rank',m,len(I),len(V),C,raw,ps,rr,flush=True);break
     V=[T.add(x,T.monomial(w,m)) for x,w in zip(V,C)]
    else:print(tag,'open',raw,ps)
lift((0,1),(3,),[(q,) for q in [0,0,17,17,2,0,18,0,0,0,0,0,3]],[(1,),(0,),(1,),(1,),(1,)],1,[(0,[0,1,18]),(1,[0,1,8])],'binner')
for l in open('m6-575-zero-f-four-bouter-atlas.log'):
 if not l.startswith('CASE '):continue
 i,n,*v=map(int,l.split()[1:]);P=tuple(v[:n+1]);w=v[n+1:];q=[tuple(w[j:j+n]) for j in range(0,len(w),n)];W,K,Q=q[:6],q[6],q[7:]
 assert i==2 and any(Q[1])
 lift(P,K,Q+[(0,)*n]*5+[K],W[:5],i,[(0,[0,1]),(1,[0,1])],'cinner')
