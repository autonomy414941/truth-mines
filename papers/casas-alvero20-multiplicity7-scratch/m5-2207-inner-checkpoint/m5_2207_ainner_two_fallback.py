from mult7_fast_field import HasseDDRing as Field
from collections import Counter
cs={}
for l in open('m5-2207-ainner-two-atlas.log'):
 ws=l.split();assert ws[0]=='CASE'
 j,n=map(int,ws[1:3]);p=list(map(int,ws[3:]));t=tuple(p[:n+1]);p=p[n+1:];q=tuple(tuple(p[i:i+n]) for i in range(0,len(p),n));cs[j,n,q[:7]]=t
from ast import literal_eval
C=Counter()
for l in open('m5-2207-ainner-two-lift.log'):
 if ' rank ' not in l:continue
 j,n=map(int,l.split()[:2]);raw=literal_eval(l[l.index('['):l.index(']')+1]);k=tuple(raw);P=cs[j,n,k];R=Field(1,1,P);z=(0,)*n;o=(1,)+z[1:];ad=R.fadd
 a,b,c,d,e,u,r=raw
 if j==34:
  assert a==b==c==z and d==o and any(ad(ad(z,o,17),e,4))
  C['weighted cubic']+=1
 else:
  assert j==24 and n==1 and raw==[(0,),(0,),(1,),(0,),(13,),(13,),(13,)]
  assert (12*7*13**11+5*15*13**4+4*16*13**3)%19==1
  C['H1 simple alias']+=1
print(C)
