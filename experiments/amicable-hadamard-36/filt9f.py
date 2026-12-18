import partner as P, numpy as np, prop, time, pickle, itertools, sys
v=int(sys.argv[1])
t=time.time(); qs=P.gs_quads(v); print("quads",len(qs),"%.1fs"%(time.time()-t),flush=True)
def code(s): return int(sum((1<<i) for i,x in enumerate(s) if x<0))
orb={}; ss={}
for bits in itertools.product([1,-1],repeat=v):
    s=np.array(bits); c=code(s)
    if c not in orb:
        o=prop.orbit(s); rep=min(code(x) for x in o)
        for x in o: orb[code(x)]=rep
    ss[c]=prop.shiftsym(s)
good=[]
for i,(a1,a2,a3,a4) in enumerate(qs):
    c2,c3,c4=code(a2),code(a3),code(a4)
    if (ss[c2] and orb[c3]==orb[c4]) or (ss[c3] and orb[c2]==orb[c4]) or (ss[c4] and orb[c2]==orb[c3]): good.append(i)
print("with property",len(good),"%.1fs"%(time.time()-t),flush=True)
pickle.dump([qs[i] for i in good],open(f'good{v}.pkl','wb'))
