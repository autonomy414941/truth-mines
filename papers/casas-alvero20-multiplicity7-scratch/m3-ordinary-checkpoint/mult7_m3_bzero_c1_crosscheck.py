from itertools import islice
from subprocess import run
from pivot_lift_hasse_dd import HasseDDRing
f=open('mult7-m3-bzero-c1-fields.out')
d,*P=map(int,next(f).split());P=tuple(P);z=(0,)*d;o=(1,*z[1:]);assert len(P)==d+1
roots=[z,o]+[r for l in f if (r:=tuple(map(int,l.split())))!=o]
src=run(['python3','mult7_m3_bzero_c1_orbits.py'],text=True,stdout=-1,stderr=-1,check=True)
for l in islice(src.stdout.splitlines(),0,50,5):
 m,q,g,n,*r=map(int,l.split());ks=r[:n];r=r[n:];ix=list(dict.fromkeys(j for j in r if j));w={k:(ix.index(j) if j else None) for k,j in zip(ks,r)}
 R=HasseDDRing(9,(16*g)%19,P,precision=2);R.hasse_mark=w[7];R.pairs=[]
 v=[roots[i] for i in ix]
 a=R.reject(m,w,[1]*len(ix),v,[10]+[12]*len(ix)+[11],4,7)
 cli=['./mult7_m3_bzero_c1_native','mult7-m3-bzero-c1-fields.out','mult7-m3-bczero-seed.in']
 t=run(cli,input=l+'\n',text=True,stdout=-1,stderr=-1,check=True)
 assert not t.stdout and int(t.stderr.split()[0])==a[0]+1,(a,t)
 print(m,r,a[0],flush=True)
