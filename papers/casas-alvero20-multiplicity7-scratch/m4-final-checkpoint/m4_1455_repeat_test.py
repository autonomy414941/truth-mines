from itertools import product
from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
fields={}
ks=[7,8,9,10,12,14,15,17]
for l in open('m4-3183-repeat-roots.log'):
 tag,*v=l.split();v=tuple(map(int,v))
 if tag=='FIELD':
  b,c,d,n,pivot,*G=v;key=(b,c,d);fields[key]=(pivot,tuple(G),[])
 else:fields[key][2].append(v)
for (b,c,d),(pivot,G,roots) in fields.items():
 N=len(G)-1;U=HasseDDRing(1,1,G);a=U.one[:N];z=U.zero[:N]
 v=-11*d;w=15*c*d+2*c*c;y=-9*w*b+d*b*b+6*b**3;k=7*y+16*w+5*v+6;Q0=-8*y-17*w-6*v-7
 def sc(q):return (q,)+(0,)*(N-1)
 def powr(x,n):
  y=a
  for _ in range(n):y=U.fmul(y,x)
  return y
 fr={y:powr(y,19) for y in roots};pairs={(x,z) for x in roots};orbits=[]
 while pairs:
  uv=min(pairs);orbits.append(uv);y=uv
  while y in pairs:
   pairs.remove(y);y=tuple(fr[t] for t in y)
 rs0={(18,18,1):[(0,1,12),(18,12,0),(12,18,12),(1,18,0),(1,1,1)],(0,7,8):[(0,8,1),(0,1,7),(2,7,7),(7,8,0),(8,8,8)],(0,1,5):[(0,1,1),(5,5,5)]}[b,c,d]
 for (r,t,s),(u,v) in product(rs0,orbits):
  values=[a,sc(b),sc(c),sc(d),sc(r),u,sc(t),sc(s)];repeat=[i for i,val in enumerate(values) if val==sc(pivot)]
  for bits in product(range(2),repeat=len(repeat)-1):
   mark=dict(zip(repeat,(0,)+bits)); rs=[];W={}
   for i,t in enumerate(values):
    if not any(t):W[ks[i]]=None;continue
    tag=(t,mark.get(i,0)); 
    if tag not in rs:rs.append(tag)
    W[ks[i]]=rs.index(tag)
   R=HasseDDRing(8,k*10%19,G,precision=3)
   vv=[q for q,j in rs]
   R.hasse_mark=W[7];R.pairs=[(i,j) for i in range(len(rs)) for j in range(i+1,len(rs)) if vv[i]==vv[j]]
   def F(V):return R.evaluation(1455,W,V,[1]*len(rs),7)
   V=[R.monomial(q,0) for q in vv];off=[9]+[12]*len(vv)+[11]*(1+len(R.pairs))
   def fn(V,n):return [R.digit(x,o+n) for x,o in zip(F(V),off)]
   assert not any(map(any,fn(V,0)))
   state='open'
   for n in range(1,5):
    B=fn(V,n);L=[]
    for j in range(len(V)):
     T=V[:];T[j]=R.add(T[j],R.monomial(sc(1),n));L.append([R.fadd(x,y,-1) for x,y in zip(fn(T,n),B)])
    P,C,A=solve(R,list(map(list,zip(*L))),B)
    if C is None:
     state=f'reject {n}' if len(P)==len(V) else f'singular inconsistent {n}';break
    if len(P)<len(V):state=f'singular consistent {n}';break
    V=[R.add(q,R.monomial(h,n)) for q,h in zip(V,C)]
   print(b,c,d,r,s,u,v,bits,len(P),len(V),state,flush=True)
