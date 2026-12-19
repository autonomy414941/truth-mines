import sympy as S
exec(open('mult8_m3_1127_dig.py').read().split('simple(15')[0])
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
t=S.symbols('t')
for b,c,x,y in ((13,0,14,13),(1,18,7,1)):
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0)
 Q=S.Poly(t*(l*t**11+t**3+q2*t*t+q1*t+q0),t,modulus=19)
 for f,m in Q.factor_list()[1]:
  d=f.degree();Z=(0,)*d;mod=tuple(int(f.nth(i)) for i in range(d+1))
  R=HasseDDRing(8,setup(b,c),mod); R.hasse_mark=None
  def v(n):return (n%19,*Z[1:])
  a=v(-f.nth(0)) if d==1 else (0,1,*Z[2:])
  iA='a';P={0:Z,1:v(1),b:v(b),c:v(c),x:v(x),y:v(y),iA:a}
  for bb,yy in ([(b,y)] if b==1 else [(13,13),(13,32)]):
   P[32]=v(13)
   reps=[iA]
   if a in (P.values()):reps=([z for z in (0,1,b,c,x,y,32) if z!=32 and P.get(z)==a][:1] or [iA])+([32] if a==v(13) and yy==32 else [])
   if a==v(13) and bb==13 and yy==13:reps=[13,32]
   for aa in reps:
    L=[1,bb,c,aa,x,yy];U=sorted(set(L)-{0},key=str); W={k:U.index(u) if u else None for k,u in zip(ks,L)}
    R.pairs=[(U.index(13),U.index(32))] if 13 in U and 32 in U else []
    off=[9]+[11]*len(U)+[10]*len(R.pairs)
    ans=rk(R,s,W,[1]*len(U),[P[i] for i in U],off,5,8)
    if ans=='not-singular':ans=R.reject(s,W,[1]*len(U),[P[i] for i in U],off,5,8)
    print(b,c,str(f.as_expr()),L,ans,flush=True)
for b,c,V in [(16,16,[1,16,16,1,1,17]),(15,1,[1,15,1,15,0,15])]:
 simple(b,c,V)
# Equal active high witnesses at the rational center, but the inactive one
# and the H9 witness can be distinct actual roots of the double ratio 13.
R=HasseDDRing(8,setup(13,0));U=[1,13,13];R.pairs=[(1,2)];R.hasse_mark=None
W={k:i for k,i in zip(ks,[0,1,None,2,None,None])};offs=[9,11,11,11,10]
a=rk(R,s,W,[1]*3,[(u,) for u in U],offs,6,8)
if a=='not-singular':a=R.reject(s,W,[1]*3,[(u,) for u in U],offs,6,8)
print('distinct inactive 13',a,flush=True)
