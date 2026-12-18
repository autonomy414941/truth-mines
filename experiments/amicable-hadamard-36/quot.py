import itertools, numpy as np, sys
v=int(sys.argv[1]); n=4*v
odd=[x for x in range(-v,v+1) if x%2]
# all (r2,r3,r4) odd with 1+r2^2+r3^2+r4^2 = 4v
trip=[t for t in itertools.product(odd,repeat=3) if 1+sum(x*x for x in t)==n]
# symmetric Q with odd entries, Q^2 = n I
rows=[r for r in itertools.product(odd,repeat=4) if sum(x*x for x in r)==n]
Qs=[]
for d0,x01,x02,x03,d1,x12,x13,d2,x23,d3 in itertools.product(odd,repeat=10) if False else []:
    pass
# smarter: build row by row
R=np.array(rows)
for r0 in rows:
    for r1 in rows:
        if r1[0]!=r0[1] or np.dot(r0,r1)!=0: continue
        for r2 in rows:
            if r2[0]!=r0[2] or r2[1]!=r1[2] or np.dot(r0,r2) or np.dot(r1,r2): continue
            for r3 in rows:
                if r3[0]!=r0[3] or r3[1]!=r1[3] or r3[2]!=r2[3] or np.dot(r0,r3) or np.dot(r1,r3) or np.dot(r2,r3): continue
                Qs.append(np.array([r0,r1,r2,r3]))
print("v",v,"row-sum triples",len(trip),"symmetric odd Q with Q^2=nI:",len(Qs))
ok=0; ex=None
for (a,b,c) in trip:
    QS=np.array([[0,a,b,c],[-a,0,c,-b],[-b,-c,0,a],[-c,b,-a,0]])
    for Q in Qs:
        if (QS@Q==-Q@QS).all(): ok+=1; ex=((a,b,c),Q)
print("anticommuting (GS quotient, Q_N) pairs:",ok, ex)
