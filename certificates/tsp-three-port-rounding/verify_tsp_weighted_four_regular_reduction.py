"""Integer replay of the direct weighted winding-three HK lift."""
from itertools import combinations


def check(condition, message):
    if not condition:
        raise ValueError(message)


def mincut(n, edges):
    matrix = [[0]*n for _ in range(n)]
    live = list(range(n))
    for u,v,w in edges:
        matrix[u][v] += w
        matrix[v][u] += w
    best = sum(w for _,_,w in edges)
    while len(live)>1:
        totals = [0]*n
        todo = set(live)
        previous = -1
        for i in range(len(live)):
            v = max(todo, key=totals.__getitem__)
            if i==len(live)-1:
                best = min(best,totals[v])
                if best == 0:
                    return best
                for u in live:
                    if u not in (v,previous):
                        matrix[u][previous] += matrix[u][v]
                        matrix[previous][u] = matrix[u][previous]
                live.remove(v)
                break
            previous = v
            todo.remove(v)
            for u in todo:
                totals[u] += matrix[v][u]
    return best


def replay(n, den, x, K=3):
    check(mincut(n,x)==2*den,"input mincut")
    original=[0]*n
    clouds=[[] for _ in range(n)]
    owner=[]
    quotient=[]
    for u,v,w in x:
        original[u]+=w
        original[v]+=w
        a=len(owner)
        owner.extend((u,v))
        clouds[u].append(a)
        clouds[v].append(a+1)
        quotient.extend(((a,a+1,w),(a,a+1,w)))
    check(original==[2*den]*n,"input degree")
    for c in clouds:
        quotient.extend((u,v,2*den) for u,v in zip(c,c[1:]+c[:1]))
    check(mincut(len(owner),quotient)==4*den,"weighted quotient mincut")
    scale=4*K*den
    per=8*K
    pos=lambda u,g,i,a: u*per+2*K*g+2*i+a
    E=[]
    weights=[[] for _ in owner]
    for u,v,w in quotient:
        g,h=len(weights[u]),len(weights[v])
        weights[u].append(w)
        weights[v].append(w)
        for i in range(K):
            E.append((pos(u,g,i,0),pos(v,h,i,0),w))
            E.append((pos(u,g,i,1),pos(v,h,(i+1)%K,1),w))
    for u,groups in enumerate(weights):
        check(len(groups)==4,"not four-regular")
        for i,w in enumerate(groups):
            for j in range(K):
                a=pos(u,i,j,0)
                E.append((a,a+1,scale-w))
                E.append((a+1,u*per+(a+2)%per,scale))
    m=per*len(owner)
    deg=[0]*m
    projected={}
    for u,v,w in E:
        deg[u]+=w
        deg[v]+=w
        a,b=sorted((owner[u//per],owner[v//per]))
        if a!=b:
            projected[a,b]=projected.get((a,b),0)+w
    check(deg==[2*scale]*m,"lifted degree")
    check(projected=={(a,b):4*K*w for a,b,w in x},"projection")
    check(mincut(m,E)==2*scale,"lifted mincut")
    print("PASS exact nonuniform winding-three lift",n,m,scale)


def main():
    replay(4,3,[(a,b,2) for a,b in combinations(range(4),2)])
    # Half a Hamiltonian cycle plus half the all-1/2 K5 vector.
    replay(5,4,[(a,b,3 if b-a in (1,4) else 1)
                for a,b in combinations(range(5),2)])


if __name__=="__main__":
    main()
