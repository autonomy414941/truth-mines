from m6_575_inner_high_parameters import *
from m5_native_ring import FastExt
from sys import argv
mode_filter=int(argv[1]) if len(argv)>1 else 0
cnt=Counter()
for par in cases():
 mode,D,b,c,e,f,r,den,u,v,S,K,P,U,V,W,solve_e=par
 if mode_filter and mode!=mode_filter:continue
 nF=len(P)-1;O1=(1,)+(0,)*(nF-1);Z1=(0,)*nF
 FF=Field(1,1,P);mul=FF.fmul;add=FF.fadd
 sc1=lambda n,z=O1:add(Z1,z,n)
 pwr=lambda x,n:power_in(FF,x,n,O1)
 X=[(O1,u),(b,v),(c,v),(sc1(D),u),(e,v),(f,v),(r,v)]
 uniq=list(dict.fromkeys((z,w) for z,w in X if z!=Z1))
 A={j:(uniq.index((z,w)) if z!=Z1 else None) for j,(z,w) in zip([7,8,9,10,11,12,16],X)}
 n=len(uniq);Ws=[w for _,w in uniq]
 dfix=A[10] if D!=1 else None;efix=A[11] if solve_e else None
 qaoff=den+6*u
 qlow=[den+3*u+(3-j)*v for j in range(3)]
 h1off=den+(3*u if mode in (10,11,12) else den)
 Roff=den+7*u if mode in (9,13) else den+8*u+ (3*(v-u) if mode==11 else 4*(v-u))
 target=[h1off,Roff,qaoff,qlow[1],qlow[2]]+[qlow[0]]*sum(w==v for w in Ws)
 precision=max(target)//den+2
 R=FastExt(den,K,P,precision=7) if precision<=7 else ExtRing(den,K,P,precision=precision)
 mono=lambda x,h:R.monomial(mul(x,pwr(K,h//den)),h)
 k0=FF.finv(K)
 RV=[R.monomial(z if w==u else mul(S,z),0) for z,w in uniq]
 RV += [R.monomial(sc1(-1,mul(k0,mul(W,pwr(S,3)))),0),R.monomial(mul(k0,mul(V,pwr(S,2))),0),R.monomial(sc1(-1,mul(k0,mul(U,S))),0)]
 def polval(Q,x):
  a0=R.zero
  for t in reversed(Q):a0=R.add(R.mul(a0,x),t)
  return a0
 def descend(T):
  x=[R.mul(z,mono(O1,w)) for z,w in zip(T,Ws)]
  c=[R.zero]*21;c[20]=R.one
  for j in range(18,1,-1):
   if j>=7 and not(575>>(j-7)&1):continue
   a0=A.get(j);w=R.one if a0 is None else R.add(R.one,x[a0]);p=R.one
   for k in range(j+1,21):
    p=R.mul(p,w);c[j]=R.add(c[j],R.mul(c[k],p),-comb(k,j))
  h=R.monomial(O1,den)
  for j in range(2,19):h=R.add(h,c[j],j-1)
  Q=[]
  for j in range(14):
   z=R.zero
   for k in range(j+7,21):z=R.add(z,c[k],comb(k,j+7))
   Q.append(z)
  return x,h,Q
 def pivot_equation(T,j):
  x,h,Q=descend(T)
  if j==dfix:return polval(Q,x[A[7]])
  assert j==efix
  return R.add(polval(Q,x[A[11]]),polval(Q,x[A[8]]),-1)
 def solv_pivot(T,j,h0,lim):
  if j is None:return
  T[j]=R.monomial(uniq[j][0] if j==dfix else mul(uniq[j][0],S),0)
  z=pivot_equation(T,j);TT=T[:];TT[j]=R.add(TT[j],mono(O1,1))
  JT=R.fadd(R.digit(pivot_equation(TT,j),h0+1),R.digit(z,h0+1),-1);JT=mul(JT,pwr(k0,(h0+1)//den));JI=FF.finv(JT)
  for h in range(1,lim+1):
   v=R.digit(z,h0+h)
   if v!=Z1:
    delta=sc1(-1,mul(JI,mul(v,pwr(k0,(h0+h)//den))));T[j]=R.add(T[j],mono(delta,h))
    z=pivot_equation(T,j)
    assert R.digit(z,h0+h)==Z1
 def EV(T,n1):
  T=T[:]
  solv_pivot(T,efix,qlow[0],max(1,u+n1+1))
  solv_pivot(T,dfix,qaoff,max(u,Roff-qaoff-(2*u if mode in (10,11,12) else 0))+n1)
  x,h,Q=descend(T)
  a=x[A[7]]
  m=polval(Q,a) if dfix is None else R.add(R.zero,polval(Q,x[A[10]]),-5)
  if mode in (10,11,12):
   a2=R.mul(a,a);a6=R.mul(R.mul(a2,a2),a2);m=R.add(R.mul(a2,m),R.mul(a6,h),10 if mode==10 else 7)
  Q[:3]=[R.mul(tv,mono(O1,w)) for tv,w in zip(T[n:],qlow)]
  zz=lambda j:R.zero if A[j] is None else x[A[j]]
  hasse=lambda k:polval([R.add(R.zero,Q[j],comb(j+7,7+k)) for j in range(k,14)],zz(7+k))
  return [h,m,hasse(0),hasse(1),hasse(2)]+[polval(Q,z) for z,w in zip(x,Ws) if w==v]
 free=[i for i in range(len(RV)) if i not in (dfix,efix)]
 key=(mode,den)
 y=EV(RV,0)
 if any(any(R.digit(a,j)) for a,k in zip(y,target) for j in range(k+1)):
  cnt[key,'leading']+=1;print('LEAD',par,[(next((j for j in range(k+1) if any(R.digit(a,j))),None),k) for a,k in zip(y,target)],flush=True);continue
 for j in range(1,4):
  ry=EV(RV,j)
  if any(any(R.digit(a,i)) for a,k in zip(ry,target) for i in range(k+j)):
   cnt[key,'lower']+=1;print('LOWER',par,j,flush=True);break
  B=[R.digit(z,k+j) for z,k in zip(ry,target)];J=[]
  for i in free:
   V0=RV[:];V0[i]=R.add(V0[i],mono(O1,j));J.append([R.fadd(R.digit(z,k+j),b0,-1) for z,k,b0 in zip(EV(V0,j),target,B)])
  I,C,_=solve(R,list(map(list,zip(*J))),B)
  if C is None and len(I)==len(free):cnt[key,'rejected']+=1;break
  if C is None or len(I)!=len(free):
   cnt[key,'partial']+=1;print('PARTIAL',par,j,len(I),len(free),C is None,flush=True);break
  for i,z in zip(free,C):RV[i]=R.add(RV[i],mono(z,j))
 else:cnt[key,'live']+=1;print('LIVE',par,flush=True)
print('COUNTS',cnt,flush=True)
