import nega2 as g, itertools, numpy as np, sys
n=int(sys.argv[1]); brute=len(sys.argv)>2
g.setup(n)
U=[m for m in range(1,g.M,4) if np.gcd(m,g.M)==1]
print("n",n,"|U1mod4|",len(U),flush=True)
def variants(order):
    if order%2: return [(0,1)]
    return [(0,1),(1,1),(0,-1),(1,-1)]
def inv(seq,G):
    ext=np.concatenate([seq,-seq])
    return all(ext[(h*j)%g.M]==c*ext[j]*(-1)**(j*e) for (h,e,c) in G for j in range(g.M))
if brute:
    allsol=[]
    m=n//2
    for abits in itertools.product([1,-1],repeat=m):
        a=np.zeros(n,int); a[0]=1
        for i in range(1,m): a[i]=abits[i-1]; a[n-i]=abits[i-1]
        a[m]=abits[m-1]
        for b in itertools.product([1,-1],repeat=n):
            b=np.array(b)
            if all(g.npaf(a,s_)+g.npaf(b,s_)==0 for s_ in range(1,n)): allsol.append((a,b))
for order in [d for d in range(1,len(U)+1) if len(U)%d==0]:
    for (ea,ca) in variants(order):
        for (eb,cb) in variants(order):
            Ga=g.twisted(order,ea,ca); Gb=g.twisted(order,eb,cb)
            if Ga is None or Gb is None: continue
            s=g.run(Ga,Gb,verbose=False)
            line=f" order {order} a(e,c)=({ea},{ca}) b(e,c)=({eb},{cb}) search {None if s is None else len(s)}"
            if brute:
                cnt=sum(1 for a,b in allsol if inv(a,Ga) and inv(b,Gb))
                line+=f" brute {cnt}"
            print(line,flush=True)
