import nega2 as g, numpy as np, sys
n=int(sys.argv[1]); g.setup(n)
U=[m for m in range(1,g.M,4) if np.gcd(m,g.M)==1]
print("n",n,"|U1mod4|",len(U),flush=True)
full=g.run(g.twisted(1,0,1),g.twisted(1,0,1),verbose=True)
def inv(seq,G):
    ext=np.concatenate([seq,-seq])
    return all(ext[(h*j)%g.M]==c*ext[j]*(-1)**(j*e) for (h,e,c) in G for j in range(g.M))
def variants(order):
    if order%2: return [(0,1)]
    return [(0,1),(1,1),(0,-1),(1,-1)]
for order in [d for d in range(2,len(U)+1) if len(U)%d==0]:
    Gtest=g.twisted(order,0,1)
    if Gtest is None: print("no cyclic subgroup of order",order); continue
    for (ea,ca) in variants(order):
        for (eb,cb) in variants(order):
            Ga=g.twisted(order,ea,ca); Gb=g.twisted(order,eb,cb)
            s=g.run(Ga,Gb,verbose=False)
            cnt=sum(1 for a,b in full if inv(a,Ga) and inv(b,Gb))
            if s is not None or cnt: print(f" order {order} a=({ea},{ca}) b=({eb},{cb}) search {None if s is None else len(s)} filtered-full {cnt}",flush=True)
