from mult7_fast_field import HasseDDRing as F
for line in open('m5-798-crit-split-r-special-detailed.log'):
 if not line.startswith('BEXT '):continue
 base,N,c,d,*P=map(int,line.split()[1:]);assert base==1
 R=F(1,1,P);z=(0,)*N;a=(1,)+z[1:];b=(0,1)+z[2:]
 mu=R.fmul;ad=R.fadd;sc=lambda k,x=a:ad(z,x,k)
 def pw(x,j):
  a=sc(1)
  while j:
   if j&1:a=mu(a,x)
   x=mu(x,x);j//=2
  return a
 q2=(-5*c**3-4*c*c-4*c*d*d+8*c*d)%19;q3=(8*d*d+3*d)%19
 q1=ad(ad(ad(sc(3,pw(b,4)),pw(b,3),7),pw(b,2),d*d-2*d),b,10*q2)
 K=sc(-8,ad(sc(-23+3*q3+2*q2),q1))
 if not any(K):continue
 q0=ad(ad(sc(5-q3-q2),q1,-1),K,-1)
 def Q(x):
  v=mu(K,pw(x,12))
  for i,j in [(1,q1),(2,sc(q2)),(3,sc(q3)),(4,sc(-2)),(5,sc(-3)),(0,q0)]:v=ad(v,mu(j,pw(x,i)))
  return v
 assert not any(Q(b)) and not any(Q(a))
 assert not c or not any(Q(sc(c)))
 assert not d or not any(Q(sc(d)))
 for u in (d,2-d):
  if u!=d and (u==d or u and any(Q(sc(u)))):continue
  print('CASE',N,int(not any(q0)),*P,*(v for x in (b,sc(c),sc(d),sc(u),K,q0) for v in x),flush=True)
