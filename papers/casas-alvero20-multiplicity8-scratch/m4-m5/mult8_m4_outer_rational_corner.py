import sympy as S
from math import comb
from itertools import product,combinations
from collections import Counter
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
t=S.symbols('t')
def handle(s,b,c,d):
 ks=[k for k in range(8,19) if s>>(k-8)&1]
 coeff=[0]*20
 for i in range(18,1,-1):
  if i<8 or i in ks:coeff[i]=(-comb(20,i)//19-sum(comb(j,i)*coeff[j] for j in range(i+1,19)))%19
 g4=(comb(20,12)//19+sum(comb(j,12)*coeff[j] for j in range(12,19)))%19
 A=[1,b,c,d];q=[0]*4+[1]
 for i in reversed(range(4)):q[i]=-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,5))%19
 l=-sum(q)%19;assert l
 E=S.Poly(l*t**11+sum(v*t**i for i,v in enumerate(q)),t,modulus=19);Q=E*S.Poly(t,t,modulus=19)
 if s==1103:G=S.gcd(Q,S.Poly(Q.as_expr().subs(t,17*d+3*t),t,modulus=19))
 else:
  if E.diff().eval(d)!=0 and d!=0 or E.eval(0)!=0 and d==0:
   G=S.gcd(Q,S.Poly((t-c)*(t-(2*d-c)),t,modulus=19))
  else:G=Q
 for f,m in G.factor_list()[1]:
  deg=f.degree();mod=tuple(int(f.nth(i)) for i in range(deg+1));R=HasseDDRing(7,l*g4%19,mod);R.hasse_mark=None
  Z=(0,)*deg;O=R.one[:deg];x=(-int(f.nth(0))%19,*Z[1:]) if deg==1 else (0,1,*Z[2:])
  v=lambda h:(h%19,*Z[1:])
  outer=list(map(v,A))+[x,R.fadd(v(17*d),x,3) if s==1103 else v(d)]
  opts={};unique=list(dict.fromkeys(outer))
  def poly(p,z):
   u=Z
   for k in p.all_coeffs():u=R.fadd(R.fmul(u,z),O,int(k))
   return u
  for z in unique:
   k=0;p=E
   while not p.is_zero and poly(p,z)==Z:
    k+=1;p=p.diff()
   assert (z==Z or k)
   opts[z]=k
  def layout(i,labels,used):
   if i==len(outer):yield labels;return
   a=outer[i]
   if a==Z and i!=0:yield from layout(i+1,labels+[None],used)
   k=used.get(a,0)
   for j in range(min(opts[a],k+1)):
    V=used if j<k else {**used,a:j+1}
    yield from layout(i+1,labels+[(a,j)],V)
  for L in layout(0,[],{}):
   U=list(dict.fromkeys(x for x in L if x is not None));rr=[x for x,j in U]
   if len(rr)==1:continue # at most 3 witnesses: H1 center, root zero, the one noncentral root.
   W={k:U.index(x) if x is not None else None for k,x in zip(ks,L)}
   R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i]==rr[j]]
   o=[8]+[11]*len(U)+[10]*len(R.pairs)
   ans=rk(R,s,W,[1]*len(U),rr,o,5,8)
   if ans=='not-singular':ans=R.reject(s,W,[1]*len(U),rr,o,5,8)
   yield L,ans
for l in open('mult8-m4-replay-v.out'):
 parts=l.split()
 if len(parts)<9 or parts[1]!='d=1' or 'p399=1' not in l and 'p1103=1' not in l:continue
 b,c,d=[int(i.strip(',')) for i in parts[-3:]]
 if (b,c,d) not in [(11,11,11),(8,10,0)]:continue
 for s in [399,1103]:
  if f'p{s}=1' not in l:continue
  dd=list(handle(s,b,c,d))
  print(s,b,c,d,len(dd),Counter(str(k[0]) if isinstance(k,tuple) and isinstance(k[-1],tuple) and k[0]!='half-next' else str(k) for _,k in dd),flush=True)
  for a,k in dd:
   if k[0]=='integer-corner' or not (isinstance(k,tuple) and (isinstance(k[-1],tuple) and k[0]!='half-next' or k==(1,2) or k[0]=='half-next' and k[1]==2)):print('open',s,b,c,d,a,k,flush=True)
