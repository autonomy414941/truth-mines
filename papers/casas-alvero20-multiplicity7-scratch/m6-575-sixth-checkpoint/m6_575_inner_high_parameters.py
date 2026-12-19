from itertools import product
from collections import Counter
import sympy as sy
exec(open('m6_575_inner_two_scale_sigma1.py').read().split('count=Counter()')[0])
BB=F if isinstance(F,list) else list(product(range(19),repeat=2))
O=(1,0);Z=(0,0)
def inverse(x):return T.finv(x)
def export_field(n,k):
 v=next((v for v in BB if v!=Z and mu(k,power(v,n))[1]),None)
 assert v is not None
 a,b=mu(k,power(v,n));x=sy.symbols("x");poly=sy.Poly(x**(2*n)-2*a*x**n+a*a+b*b,x,modulus=19)
 for g,j in sy.factor_list(poly)[1]:
  N=g.degree();P=tuple(int(g.monic().nth(i))%19 for i in range(N+1))
  FF=Field(1,1,P);O1=(1,)+(0,)*(N-1);Z1=(0,)*N;base=(0,1)+(0,)*(N-2)
  if N==1:base=((-P[0])%19,)
  z=O1
  for _ in range(n):z=FF.fmul(z,base)
  I=FF.fadd(z,O1,-a)
  I=FF.fadd(Z1,I,pow(b,-1,19))
  assert FF.fmul(I,I)==FF.fadd(Z1,O1,-1)
  def emb(c):return FF.fadd(FF.fadd(Z1,O1,c[0]),I,c[1])
  S=FF.fmul(base,FF.finv(emb(v)))
  assert FF.fmul(emb(k),O1)==__import__('functools').reduce(FF.fmul,[S]*n)
  yield P,FF,emb,S
def shape(b,c):
 u=sc(10,c);v=ps(sc(90,mu(b,c)),sc(-45,power(b,2)));bc=c if c!=Z else b
 w=O if bc==Z else ps(power(bc,3),sc(-1,mu(u,power(bc,2))),mu(v,bc))
 rr=[Z]+[x for x in BB if ps(power(x,3),sc(-1,mu(u,power(x,2))),mu(v,x),sc(-1,w))==Z]
 assert len(rr)==4
 return u,v,w,rr
def cases():
 for D,Az in [(1,9),(7,-7),(11,-5)]:
  for b,c,e,f in sorted(rows):
   if c!=f:continue
   u0,v0,w0,fine=shape(b,c)
   for r in fine:
    rf=ad(r,f,-1);ef=ad(e,f,-1)
    mode=0
    if (D,b,c,e,f)==(1,O,Z,(16,0),Z):
     if r!=f:mode,den,u,v=9,5,4,5
     else:mode,den,u,v=9,10,4,5
     k=sc(-Az*pow(7,-1,19))
    elif (D,b,c,e,f,r)==(1,O,Z,(2,0),Z,Z):
     mode,den,u,v=10,8,2,3
    elif D==7 and b==c==f==r and e!=f:
     mode=12 if f==Z else 11;den,u,v=(8,2,3) if mode==12 else (9,2,3)
    elif c==e==f:
     if f==b==Z:continue
     if D==11 and f!=Z and b!=f:
      ell=3;cf=sc(6,mu(f,power(ad(b,f,-1),2)))
     elif b==f or (D==11 and f==Z):
      ell=4;cf=sc({1:-1,7:11,11:10}[D],power(f if f!=Z else b,4))
     else:continue
     mode=13;den,u,v=(ell+1,ell,ell+1) if r!=f else (3*ell,ell,ell+1)
     k=mu(sc(-Az),inverse(cf))
    if not mode:continue
    if mode in (9,13):
     for P,FF,emb,S in export_field(4 if mode==9 else ell,k):
      O1=emb(O);Z1=emb(Z);Vx=lambda m,x:FF.fadd(Z1,x,m)
      if r!=f:K=Vx(-1,FF.finv(Vx(6,FF.fmul(S,emb(rf)))))
      elif mode==9:K=FF.finv(Vx(2,power_in(FF,FF.fmul(S,emb(ef)),2,O1)))
      else:K=Vx(-1,O1)
      yield (mode,D,*[emb(x) for x in (b,c,e,f,r)],den,u,v,S,K,P,*[emb(x) for x in (u0,v0,w0)],b==O and c==Z and D==1)
    else:
     S=mu((0,6),inverse(sc(2,ef)))
     if mode==10:kk=[k for k in BB if ps(power(k,2),sc(15,k),sc(10))==Z]
     if mode==12:kk=[k for k in BB if ps(power(k,2),sc(8,k),sc(7))==Z]
     if mode==11:kk=[sc(8,mu(S,f))]
     for K in kk:
      yield(mode,D,b,c,e,f,r,den,u,v,S,K,(1,0,1),u0,v0,w0,mode==10)
     if mode==11:
      K=mu(sc(7),inverse(sc(8,mu(S,f))))
      yield(mode,D,b,c,e,f,r,7,2,3,S,K,(1,0,1),u0,v0,w0,False)
def power_in(FF,x,n,O):
 a=O
 for _ in range(n):a=FF.fmul(a,x)
 return a
if __name__=='__main__':
 cc=Counter()
 for c in cases():
  cc[c[0],c[7],len(c[12])-1]+=1
 print(cc)
