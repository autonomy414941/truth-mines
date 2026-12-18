from cegar import odd_constraints, cross, prim
S8=[(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
# planar all-even check: every direction count even
import itertools
def planar_ok(P):
    if len(P)%2: return False
    for a,b in itertools.combinations(P,2):
        d=(b[0]-a[0],b[1]-a[1]); n=(-d[1],d[0])
        if len(set(n[0]*p[0]+n[1]*p[1] for p in P))%2: return False
    return True
print('S8 planar all-even:',planar_ok(S8))
K=[-16,-9,9,12,16]
S=[(k*x,k*y,k) for (x,y) in S8 for k in K]
viol,n=odd_constraints(S,10000)
lines=[v for v in viol if v[0]=='line']; planes=[v for v in viol if v[0]=='plane']
print('40-pt: odd lines',len(lines),'odd planes',len(planes), 'size', len(set(S)))
