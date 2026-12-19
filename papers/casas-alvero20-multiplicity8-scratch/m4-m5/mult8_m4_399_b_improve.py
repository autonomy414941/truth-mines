from itertools import product,combinations
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
s=399;ks=[k for k in range(8,19) if s>>(k-8)&1]
R=HasseDDRing(7,10);R.hasse_mark=0
for c,u in product(range(4),repeat=2):
 if c==3 and u!=2:continue
 # labels 1,2,3 are distinct actual roots reducing to zero.
 S=[1,4,c,5,u,5];U=sorted(set(S)-{0});W={k:(U.index(i) if i in U else None) for k,i in zip(ks,S)}
 rr=[((1 if j==4 else 13 if j==5 else 0),) for j in U]
 R.pairs=[(U.index(i),U.index(j)) for i,j in combinations(U,2) if j<4]
 o=[9]+[11]*len(U)+[10]*(1+len(R.pairs))
 ans=rk(R,s,W,[1]*len(U),rr,o,7,8)
 if ans=='not-singular':ans=R.reject(s,W,[1]*len(U),rr,o,7,8)
 print(S,ans,flush=True)
