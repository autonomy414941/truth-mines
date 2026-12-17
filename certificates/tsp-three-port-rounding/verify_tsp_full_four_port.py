from fractions import Fraction as Q
from itertools import product

def ck(ok,msg):
    if not ok:raise ValueError(msg)
k=4
ports=[[(0,1),(3,2)],[(0,2),(1,3)],[(0,1),(3,2)],[(0,2),(1,3)]]
lengths=[(3,1,2,1),(1,3,1,1),(1,4,1,3),(1,1,3,1)]
def ei(u,v):
    if {u,v}=={0,3}:return 3
    ck(abs(u-v)==1,"nonadjacent")
    return min(u,v)
def P(i,b):return ports[i][0][b]
def R(i,b):return ports[i][1][b]
bits=[(0,0),(0,1),(1,0),(1,1)]
act=((1,)*8,(1,1,0,1,1,1,1,0))
bp=(0,0,0,1) # alternate-block omitted permutation
edges=[]; paths={}; N=16
for i in range(k):
    for j,L in enumerate(lengths[i]):
        V=[4*i+j]+list(range(N,N+L-1))+[4*i+(j+1)%4];N+=L-1
        paths[i,j]=[]
        for u,v in zip(V,V[1:]):
            paths[i,j].append(len(edges));edges.append((u,v))
def seam(i,r,l):return seams[i,r,l]
seams={}
for i,r,l in product(range(k),range(2),range(2)):
    seams[i,r,l]=len(edges);edges.append((4*i+R(i,r),4*((i+1)%k)+P((i+1)%k,l)))
def pair_list(layer,u,v,flip):
    return [((r,l),Q(1,2)**(1 if act[layer][u] and act[layer][v] else act[layer][u]+act[layer][v]))
            for r,l in bits if (act[layer][u] or not r) and (act[layer][v] or not l)
            and (not (act[layer][u] and act[layer][v]) or r^l==flip)]
def S(layer,i):return pair_list(layer,2*i+1,(2*i+2)%8,0)
def T(layer,i):return pair_list(layer,2*i,2*i+1,bp[i])
xs=[Q(0)]*len(edges)
inner={}
for h in range(2):
    for i in range(4):
        if i%2:
            xv=[Q(1)]*4
            for (l,r),p in T(h,i):xv[ei(P(i,l),R(i,r))]-=p
        else:
            xv=[1,Q(1,2),1,Q(1,2)] if i==0 else [Q(1,2),1,Q(1,2),1]
        inner[h,i]=xv
        for j,w in enumerate(xv):
            for e in paths[i,j]:xs[e]+=w/2
        for (r,l),p in S(h,i):xs[seam(i,r,l)]+=p/2
for i in range(4):
    for j in range(4):
        p=paths[i,j]
        if len(p)>1:ck(all(xs[e]==1 for e in p),"long arcs unit")
d=[Q(0)]*N
for (u,v),w in zip(edges,xs):d[u]+=w;d[v]+=w
ck(d==[2]*N,"fractional degrees")
E0=[(4*i+j,4*i+(j+1)%4,xs[paths[i,j][0]]) for i,j in product(range(4), repeat=2)]
E0 += [(4*i+R(i,r),4*((i+1)%k)+P((i+1)%k,l),xs[e]) for (i,r,l),e in seams.items()]
mn=min(sum(int(4*w) for u,v,w in E0 if ((s>>u)^(s>>v))&1) for s in range(1,1<<15))
ck(mn==8,"minimum weighted cut")

def internal_walks(h,i,l,r):
    u,v=P(i,l),R(i,r)
    arrays=[]
    if i%2 or (l==r):
        a=[1]*4;a[ei(u,v)]=0;arrays=[(Q(1),a)]
    else:
        for mid in sorted(set(range(4))-{u,v}):
            other=6-u-v-mid
            a=[0]*4;a[ei(u,mid)]=1;a[ei(mid,v)]=1
            e=next(ei(other,h) for h in (u,v) if ei(other,h)%2==(0 if i==0 else 1))
            a[e]=2;arrays.append((Q(1,2),a))
    for pr,a in arrays:
        dropped=[j for j in range(4) if not a[j] and lengths[i][j]>1]
        for skip in product(*(range(lengths[i][j]) for j in dropped)):
            b={}; z=pr
            for j,m in enumerate(a):
                if j in dropped:
                    z/=lengths[i][j]
                    for n,e in enumerate(paths[i,j]):
                        if n!=skip[dropped.index(j)]:b[e]=2
                elif m:
                    for e in paths[i,j]:b[e]=m
            yield z,b

use_tot=[Q(0)]*len(edges);total=Q(0);cnt=0
def tour(weight,use):
    global total,cnt
    d=[0]*N;p=list(range(N))
    def root(v):
        while p[v]!=v:v=p[v]
        return v
    for e,m in use.items():
        ck(xs[e]>0,"not in support")
        u,v=edges[e];d[u]+=m;d[v]+=m;p[root(u)]=root(v)
        use_tot[e]+=weight*m
    ck(all(v>=2 and v%2==0 for v in d) and len({root(v) for v in range(N)})==1,"Euler graph")
    total+=weight;cnt+=1

for h in range(2):
    law=[]
    for w in product(range(2),repeat=8):
        if any(w[j] and not act[h][j] for j in range(8)):continue
        l=w[::2];r=w[1::2]
        if any((r[i],l[(i+1)%k]) not in dict(S(h,i)) for i in range(k)):continue
        if h==0:
            n=sum(l[i]^r[i]^bp[i] for i in range(4))
            ck(n in (1,3),"odd mode defect parity")
            z=Q(1,48) if n==1 else Q(5,48)
        else:
            z=Q(1,4)
            for i in (0,2):
                z*=Q(2,3) if l[i]^r[i] else Q(1,3)
        law.append((z,l,r))
    ck(sum(w for w,_,_ in law)==1,"odd mode mass")
    for w,l,r in law:
        for comb in product(*(tuple(internal_walks(h,i,l[i],r[i])) for i in range(k))):
            use={seam(i,r[i],l[(i+1)%k]):1 for i in range(k)}
            wt=w/3
            for u,B in comb:wt*=u;use.update(B)
            tour(wt,use)
    for options in product(range(2),repeat=1 if h==0 else 3):
        use={}
        for i in range(k):
            for (r,l),prob in S(h,i):use[seam(i,r,l)]=int(2*prob)
            if i==0:
                mask={0:1,2:1,1+2*options[0]:2}
            elif i==2 or h==0:
                mask={j:1 for j,w in enumerate(inner[h,i]) if w==1}
            else:
                mask={j:1 for j,w in enumerate(inner[h,i]) if w==1}
                e=[j for j,w in enumerate(inner[h,i]) if w==Q(1,2)][options[1 if i==1 else 2]]
                mask[e]=2
            for j,m in mask.items():
                for e in paths[i,j]:use[e]=m
        tour(Q(1,6*2**len(options)),use)
ck(total==1 and all(a<=Q(4,3)*b for a,b in zip(use_tot,xs)),"four thirds")
print("PASS fully mixed port-order subdivisions",N,cnt,max(a/b for a,b in zip(use_tot,xs) if b))
