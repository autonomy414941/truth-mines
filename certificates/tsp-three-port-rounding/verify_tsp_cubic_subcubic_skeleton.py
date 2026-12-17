"""Replay exact tour covers on cyclic cubic assembly skeletons."""
from itertools import combinations

def ck(p, msg):
    if not p:
        raise ValueError(msg)



def components(n, E):
    p=list(range(n))
    def f(a):
        while p[a]!=a:
            p[a]=p[p[a]]
            a=p[a]
        return a
    for u,v,*_ in E:
        p[f(u)]=f(v)
    return [f(i) for i in range(n)]



def mk():
    E=[]
    for i in range(8):
        E.extend(((i,(i+1)%8),(i,8+i),(8+i,8+(i+3)%8)))
    C=[0,1,2,1,2,0,0,2,1,2,1,0,0,1,2,1,2,0,0,2,1,2,1,0]
    return 16,[(u,v,c) for (u,v),c in zip(E,C)]



def bipartition(n,E):
    seen={0:0}
    queue=[0]
    for u in queue:
        for a,b,c in E:
            if u not in (a,b):
                continue
            v=b if u==a else a
            if v not in seen:
                seen[v]=1-seen[u]
                queue.append(v)
            ck(seen[u]!=seen[v],"not bipartite")
    ck(len(seen)==n,"base piece disconnected")
    return seen



def relabel(Gs):
    N=0
    E=[]
    offsets=[]
    for n,F in Gs:
        offsets.append(N)
        E.extend((u+N,v+N,c) for u,v,c in F)
        N+=n
    return N,offsets,E



def find_pack(h,Q):
    if h==1:
        return [(),(),()]
    def greedy(S):
        C=list(range(h))
        out=[]
        for a,b,i in Q:
            if i in S or C[a]==C[b]:
                continue
            u,v=C[a],C[b]
            C=[u if j==v else j for j in C]
            out.append(i)
        return tuple(out) if len(out)==h-1 else None
    # Finite test fixtures have small quotients. Enumerate first two
    # trees as needed and use greedy completion for the third.
    alltrees=[]
    for U in combinations(Q,h-1):
        if len(set(components(h,U)))==1:
            alltrees.append(tuple(i for _,_,i in U))
    for a in alltrees:
        for b in alltrees:
            if set(a)&set(b):
                continue
            c=greedy(set(a)|set(b))
            if c is not None:
                return [a,b,c]
    raise ValueError("no three-tree packing")



def replay(N,gone,E):
    degree=[0]*N
    for u,v,_ in E:
        degree[u]+=1
        degree[v]+=1
    ck(all(d==(0 if i in gone else 3) for i,d in enumerate(degree)),"cubic degrees")
    for u in range(N):
        if u not in gone:
            ck(sorted(c for a,b,c in E if u in (a,b))==[0,1,2],"improper target coloring")
    sumuse=[0]*len(E)
    count=[]
    for c in range(3):
        A=[e for e in E if e[2]!=c]
        cl=components(N,A)
        idx={j:i for i,j in enumerate(sorted({cl[u] for u in range(N) if u not in gone}))}
        Q=[(idx[cl[u]],idx[cl[v]],i) for i,(u,v,z) in enumerate(E) if z==c and cl[u]!=cl[v]]
        h=len(idx)
        count.append(h)
        cut_floor = 4 if N-len(gone) == 52 else 6
        for mask in range(1, 1 << (h-1)):
            cut = sum(((mask >> u) ^ (mask >> v)) & 1 for u,v,_ in Q)
            ck(cut >= cut_floor, "quotient cut lower bound")
        for T in find_pack(h,Q):
            walks=[]
            deg=[0]*N
            for i,(u,v,z) in enumerate(E):
                mult=(z!=c)+2*(i in T)
                walks.extend([(u,v)]*mult)
                deg[u]+=mult
                deg[v]+=mult
                sumuse[i]+=mult
            ck(all(d>=2 and d%2==0 for u,d in enumerate(deg) if u not in gone),"tour parity")
            cl2=components(N,walks)
            ck(len({cl2[i] for i in range(N) if i not in gone})==1,"tour connectivity")
    ck(max(sumuse)<=8,"edgewise 8/9")
    return N-len(gone),count,max(sumuse)



def subcubic_assembly(p, D):
 n,E=mk();side=bipartition(n,E)
 Gs=[mk()]*p
 N,O,F=relabel(Gs)
 P={}
 gone=set()
 for v in range(p):
  U=[e for e in D if e[0]==v]
  V=[e for e in D if e[1]==v]
  caps=[0,4,10] if len(U)==2 else [1,5,11]
  ck(len(U)+len(V)==3,"cubic fixture skeleton")
  for u in caps:
   F1={w for a,b,c in E if u in (a,b) for w in (a,b)}
   F2={w for a,b,c in E if a in F1 or b in F1 for w in (a,b)}
   ck(all(w==u or w not in F2 for w in caps),"caps not separated")
  for L,s in [(U,0),(V,1)]:
   chosen=[u for u in caps if side[u]==s]
   ck(len(L)==len(chosen),"bipartition ports")
   for e,u in zip(L,chosen):
    P[v,e]=O[v]+u;gone.add(O[v]+u)
 G=[e for e in F if e[0] not in gone and e[1] not in gone]
 for e in D:
  u,v=e;a,b=P[u,e],P[v,e]
  for z in range(3):
   x=next(q for q in F if z==q[2] and a in q[:2])
   y=next(q for q in F if z==q[2] and b in q[:2])
   G.append((sum(x[:2])-a,sum(y[:2])-b,z))
 return N,gone,G



def main():
 K=[(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
 P=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,5+i) for i in range(5)]
 n,E = mk()
 ck(len(E) == len({tuple(sorted((u,v))) for u,v,_ in E}) == 24,
    "simple cubic base")
 for v in range(n):
  ck(sorted(c for u,w,c in E if v in (u,w)) == [0,1,2], "base colour")
 for mask in range(1, 1 << (n-1)):
  k = mask.bit_count()
  cut = sum(((mask >> u) ^ (mask >> v)) & 1 for u,v,_ in E)
  ck(cut >= (3 if min(k, n-k) == 1 else 4 if min(k,n-k) == 2 else 5),
     "base cut profile")
 result=[]
 for p,A in ((4,K),(10,P)):
  n,h,k=replay(*subcubic_assembly(p,A))
  ck(n==13*p and k==8,"assembled subcubic tours")
  result.append((n,h,k))
 print("PASS simple cubic assembly skeletons K4 and Petersen",result,flush=True)



if __name__ == "__main__":
    main()
