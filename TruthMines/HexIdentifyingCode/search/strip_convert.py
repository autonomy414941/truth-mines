import sys, json
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lattices import hnf_pq
from torus import build
def eg(a,b):
    if b==0: return (a,1,0) if a>=0 else (-a,-1,0)
    g,s,t=eg(b,a%b); return g,t,s-(a//b)*t
def convert(vx,vy,bits):
    l=len(bits); B=[int(ch) for ch in bits]
    # w0 with vx*w0y - vy*w0x = 1 : eg(vx, -vy) gives vx*s + (-vy)*t = g -> w0=(t,s)
    g,s,t=eg(vx,-vy); assert g==1
    w0=(t,s); assert vx*w0[1]-vy*w0[0]==1
    a,c,d=hnf_pq(((vx,vy),(l*w0[0],l*w0[1])))
    assert a*d==l, (a,c,d,l)
    out=[]
    for t0 in (0,1):
        S=lambda t: B[(t-t0)%l]
        phi=lambda p: vx*p[1]-vy*p[0]
        pat=[S(phi((i,j))) for i in range(a) for j in range(d)]
        N,red,dom,clauses=build(a,c,d)
        sol=[k for k in range(N) if pat[k]]
        S_=set(sol); ok=all(any(k in S_ for k in cl) for cl in clauses)
        out.append((t0,ok,a,c,d,sol))
    return out
if __name__=='__main__':
    vx,vy=int(sys.argv[1]),int(sys.argv[2]); bits=open(sys.argv[3]).read().split('cycle_bits ')[1].split()[0]
    for t0,ok,a,c,d,sol in convert(vx,vy,bits):
        print('t0',t0,'valid',ok,'lattice',(a,c,d),'k',len(sol),'N',a*d)
        if ok: json.dump(dict(a=a,c=c,d=d,sol=sol,v=[vx,vy]),open(sys.argv[4],'w'))
