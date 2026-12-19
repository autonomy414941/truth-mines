exec(open('mult8_m3_1591_dig.py').read().split('simple(15')[0])
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
from itertools import product
def get(b,c,r,t,field=(0,1),KK=None,multiplicity=False):
 d=len(field)-1;R=HasseDDRing(8,setup(b,c) if KK is None else KK,field);R.hasse_mark=None
 conv=lambda u:(u,)+(0,)*(d-1) if isinstance(u,int) else u
 L=[1,b,c,r,c,t,c];labels={i:conv(i) for i in L};Z=(0,)*d
 ii=[j for j in range(2,len(L)) if L[j]==13] if multiplicity else []
 for vv in product([13,32],repeat=len(ii)):
  M=L[:]
  for j,w in zip(ii,vv):M[j]=w
  if ii:labels[32]=conv(13)
  U=sorted(set(M)-{i for i in M if labels[i]==Z},key=str)
  W={k:(U.index(i) if i in U else None) for k,i in zip(ks,M)}
  R.pairs=[(U.index(13),U.index(32))] if 13 in U and 32 in U else []
  off=[9]+[11]*len(U)+[10]*len(R.pairs)
  ans=rk(R,s,W,[1]*len(U),[labels[i] for i in U],off,5,8)
  if ans=='not-singular':ans=R.reject(s,W,[1]*len(U),[labels[i] for i in U],off,5,8)
  print(M,ans,flush=True)
for b,c,x,y in [(13,0,1,0),(13,0,10,1),(13,0,13,17),(13,0,14,14),(1,0,15,15),(0,1,4,1),(15,1,0,0),(1,18,7,7)]:
 get(b,c,x,y,multiplicity=(b==13))
F=(-5,3,1);R=HasseDDRing(1,1,F)
Z=(0,0);O=(1,0);a=(0,1);b=(16,14)
add=R.fadd;mul=R.fmul
q2=add(Z,a,8);q1=add(add(Z,mul(q2,b),9),mul(b,b),2);q0=add(add(add(Z,mul(O,q1),10),q2,12),O,6);l=add(Z,add(add(add(O,q2),q1),q0),-1)
KK=add(Z,l,g3)
print('K field',KK,flush=True)
Y=[]
for i,j in product(range(19),repeat=2):
 y=(i,j);g=l
 for k in reversed([q0,q1,q2,O]+[Z]*7):g=add(mul(g,y),k)
 v=add(add(add(add(add(add(Z,mul(b,b),5),mul(b,a),9),mul(a,a),-6),a,-1),mul(a,y),4),O,-9)
 v=add(v,mul(y,y),-2)
 if v==Z and (y==Z or g==Z):Y.append(y)
print('Y',Y,flush=True)
