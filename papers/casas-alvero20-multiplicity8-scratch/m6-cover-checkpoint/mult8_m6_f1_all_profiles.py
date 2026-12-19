from pathlib import Path
import re
def v(x):return tuple(map(int,x.rstrip(',').split(',')))
def p(x):return [v(y) for y in x.rstrip(';').split(';')]
P=[]
for f in sorted(Path('.').glob('mult8-m6-f1-coeff-*-replay.out')):
 m=re.fullmatch(r'mult8-m6-f1-coeff-(0|6|13)(?:-(cs([0-3])|es([0-9]+)-([0-3])))?-replay',f.stem)
 if not m:continue
 F0=f.with_name(f.name.replace('-replay.out','-factors'))
 if not F0.exists():continue
 FF=[list(map(int,x.split())) for x in F0.read_text().splitlines()];j=-1
 for l in f.read_text().splitlines():
  if l.startswith('factor e '):j=int(l.split()[2])
  if not l.startswith('profile '):continue
  _,e,C,qq,aa,bb,dd=l.split();e,C=v(e),v(C);Q,A,B,D=map(p,(qq,aa,bb,dd))
  d,ml,*F=FF[j];Z=(0,)*d;O=(1,*Z[1:]);k=int(m[1]);v0=lambda x:(x%19,*Z[1:])
  if len(Q)!=12 or not any(Q[-1]):continue
  if m[4]:e=v0(int(m[4]))
  g=((1+k*(e[0]-1))%19,*[k*x%19 for x in e[1:]]) if k else Z
  if m[3]:C=[Z,O,e,g if k else e][int(m[3])]
  elif m[5]:
   j0=int(m[5]);h=(e if e!=Z else g) if k else O
   if j0:C=[None,Z,O,h][j0]
  def nzcount(P):
   while P and not any(P[0]):P=P[1:]
   return len(P)-1
  if nzcount(A)<=0 or (nzcount(B)<=0 and any(Q[1])) or (nzcount(D)<=0 and any(Q[3])):continue
  P.append((f.name,j,d,k,F,Q,A,B,D,e,C,g))
print(len(P))
for ix,(fn,j,d,k,F,Q,A,B,D,e,C,g) in enumerate(P):
 print(ix,d,k,*F)
 for W in [Q,A,B,D]:print(len(W),*(y for x in W for y in x))
 print(*e,*C,*g)
with open('mult8-m6-f1-all-profiles-index','w') as f:
 for ix,p in enumerate(P):f.write(f'{ix} {p[0]} {p[1]}\n')

