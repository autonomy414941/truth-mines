"""Exact check of the fixed-wiring obstruction and the mixed-wiring repair."""
from fractions import Fraction as Q
from itertools import combinations, product

def check(ok, message):
    if not ok:
        raise ValueError(message)

def fixed_wiring(k):
    return (1,) * (k-1) + (0,)

def graph(k, wire):
    return ([(4*i+j, 4*i+(j+1)%4) for i in range(k) for j in range(4)] +
            [(4*i+2+j, 4*((i+1)%k)+(j^wire[i])) for i in range(k) for j in range(2)])

def obstruction(k):
    E=graph(k,fixed_wiring(k)); n=4*k
    w=[3]*(4*k)+[2]*(2*k)
    check(min(sum(c for (u,v),c in zip(E,w) if ((S>>u)^(S>>v))&1)
              for S in range(1,1<<(n-1))) == 8,"weighted mincut")
    adj=[[ (i,u+v-a) for i,(u,v) in enumerate(E) if a in (u,v)] for a in range(n)]
    C=[0,0,0]
    def enumerate_matchings(S,c):
        if S==0:
            C[c]+=1
            return
        low=S&-S
        for e,b in adj[low.bit_length()-1]:
            if (S>>b)&1:
                enumerate_matchings(S^low^(1<<b),c+(4*k<=e<4*k+2))
    enumerate_matchings((1<<n)-1,0)
    check(tuple(C)=={4:(34,0,13),5:(89,0,34)}[k],"perfect matchings")
    print("PASS twisted square ring obstruction",k,C)

def square_edge(i,j):
    return 3 if {i,j}=={0,3} else min(i,j)

def repair():
    k=4; n=4*k
    a=[Q(1,2),Q(3,4),Q(7,8),Q(1)]
    wq=[Q(1,3),Q(1,2),Q(2,3),Q(1,4)]
    load=[Q(0)]*(8*k)
    total=Q(0); count=0
    for wire in product((0,1),repeat=k):
        E=graph(k,wire)
        wp=Q(1)
        for i,s in enumerate(wire):
            wp*=wq[i] if s else 1-wq[i]
        defect_sizes=((3,Q(1)),) if (k-sum(wire))%2 else ((2,Q(1,2)),(4,Q(1,2)))
        for m,mp in defect_sizes:
            D=list(combinations(range(k),m))
            for dd in D:
                for r0 in (0,1):
                    for options in product(product((0,1),repeat=2),repeat=m):
                        state=Q(1,2)*wp*mp/len(D)
                        use=[0]*(6*k)
                        prev=r0; j=0
                        for i in range(k):
                            l=prev^wire[i-1]
                            d=i in dd
                            r=l^(not d)
                            if not d:
                                for e in range(4):
                                    use[4*i+e]=int(e!=square_edge(l,2+r))
                            else:
                                pa,h=options[j]; j+=1
                                q=(10*a[i]-5)/6
                                state*=Q(1,2)*(q if h else 1-q)
                                mid=(1-l) if pa else 3-r
                                other=6-(l+(2+r)+mid)
                                use[4*i+square_edge(l,mid)]=1
                                use[4*i+square_edge(mid,2+r)]=1
                                e=next(square_edge(other,v) for v in (l,2+r)
                                       if square_edge(other,v)%2==(0 if h else 1))
                                use[4*i+e]=2
                            use[4*k+2*i+r]=1
                            prev=r
                        check(prev==r0,"lane recursion")
                        if not state:
                            continue
                        deg=[0]*n; parent=list(range(n))
                        def f(v):
                            while v!=parent[v]:
                                v=parent[v]
                            return v
                        for j,((u,v),b) in enumerate(zip(E,use)):
                            if not b: continue
                            deg[u]+=b; deg[v]+=b; parent[f(u)]=f(v)
                            if j<4*k:
                                load[j]+=state*b
                            else:
                                i,r=divmod(j-4*k,2)
                                load[4*k+4*i+2*r+(r^wire[i])]+=state*b
                        check(all(d>=2 and d%2==0 for d in deg) and len({f(v) for v in range(n)})==1,
                              "connected spanning Eulerian repair")
                        total+=state; count+=1
    check(total==1,"probability distribution")
    for i in range(k):
        check(load[4*i:4*i+4]==[Q(5,4)*a[i],Q(5,4)*(Q(3,2)-a[i])]*2,"internal exact marginals")
        check(load[4*k+4*i:4*k+4*i+4]==[(1-wq[i])/2,wq[i]/2,wq[i]/2,(1-wq[i])/2],
              "seam exact marginals")
    print("PASS nonuniform mixed square ring 5/4 repair",count)

if __name__=="__main__":
    obstruction(4)
    obstruction(5)
    repair()
