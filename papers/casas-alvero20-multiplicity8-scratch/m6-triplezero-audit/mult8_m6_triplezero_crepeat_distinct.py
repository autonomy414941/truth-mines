from itertools import product,combinations
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
import sympy as S
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
mask=447;ks=[8,9,10,11,12,13,15,16];t=S.symbols('t');Q=S.Poly(2*t**8+t**3+16,t,modulus=19)
out=Counter()
for pol,m in Q.factor_list()[1]:
 d=max(2,pol.degree());F=(1,0,1) if d==2 else tuple(int(pol.nth(i)) for i in range(d+1))
 R=HasseDDRing(5,7,F,precision=20)
 O=R.one[:d];Z=R.zero[:d];alpha=(0,1)+Z[2:]
 g=((-int(pol.nth(0))%19,)+Z[1:]) if pol.degree()==1 else alpha
 def c(x):return (x%19,)+Z[1:]
 def scale(x,a):return R.fadd(Z,x,a)
 def power(x,n):
  y=O
  while n:
   if n&1:y=R.fmul(y,x)
   x=R.fmul(x,x);n//=2
  return y
 I=next(i for x in range(19) if R.fmul(i:=power(R.fadd(alpha,c(x)),(19**d-1)//4),i)==c(-1))
 assert R.fmul(I,I)==c(-1)
 def sq(n):return scale(I,next(j for j in range(19) if -j*j%19==n%19))
 delta=scale(R.fmul(g,g),8)
 branches=[(c(1),Z,(c(1),scale(R.fadd(c(-1),sq(-11)),10),scale(R.fadd(c(-1),sq(-11),-1),10))),
           (O,O,(O,scale(R.fadd(c(10),sq(72)),10),scale(R.fadd(c(10),sq(72),-1),10)))]
 for a in (1,-1):
  b=scale(R.fadd(c(-5),sq(145),a),16)
  branches.append((b,O,(b,O,R.fadd(c(10),b,-1))))
 for b,u,roots in [(Z,O,(O,c(9)))]:
  assert Z not in roots and len(set(roots))==2
  for e,f,y in product((Z,*roots),repeat=3):
   if f==y:continue
   k=R.fmul(delta,R.finv(R.fadd(f,y,-1)))
   def inner(x):return None if x==Z else (R.fmul(k,x),2)
   A=(O,1);G=(g,1);rep=[A,inner(b),inner(u),A,inner(e),inner(f),G,inner(y)]
   def visit(n,L,C):
    if n==len(rep):yield L;return
    h=rep[n]
    if h is None:yield from visit(n+1,L+[None],C);return
    v=C.get(h,0);bound=2 if h==A or h==inner(O) else 1
    for z in range(min(bound,v+1)):yield from visit(n+1,L+[(h,z)],{**C,h:max(v,z+1)})
   for L in visit(0,[],{}):
    U=list(dict.fromkeys(h for h in L if h is not None));v=[r for (r,w),j in U];ww=[w for (r,w),j in U]
    W={k:U.index(h) if h is not None else None for k,h in zip(ks,L)}
    R.pairs=[(i,j) for i,j in combinations(range(len(v)),2) if (v[i]==v[j] and ww[i]==ww[j]) or ww[i]==ww[j]==2]
    R.hasse_mark=W[8];off=[7]+[11]*len(ww)+[12 if ww[i]==2 else 10 for i,j in R.pairs]+[10]
    E=R.evaluation(mask,W,[R.monomial(r,0) for r in v],ww,8)
    bad=next((i for i,(z,P) in enumerate(zip(E,off)) if any(any(R.digit(z,k)) for k in range(P+1))),None)
    if bad is not None:out[('initial',bad)]+=1;continue
    try:
     z=rk(R,mask,W,ww,v,off,6,8)
     if z=='not-singular':z=R.reject(mask,W,ww,v,off,6,8)
    except (AssertionError,StopIteration):z='engine'
    good=isinstance(z,tuple) and (isinstance(z[0],int) and isinstance(z[1],tuple) or z==(1,2) or z[0]=='half-next' and z[1]==2)
    out['excl' if good else 'open']+=1
    if not good:print('open',pol.as_expr(),b,u,e,f,y,L,z,flush=True)
 print('factor',pol.as_expr(),dict(out),flush=True)

