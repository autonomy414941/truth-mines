"""Rational inequalities for cutting odd Wilson tori. No external packages.
The large even/free ordinary and pinned moment bounds are inputs."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import factorial

def need(x):
    if not x: raise ArithmeticError
def logb(x):
    # alternating signs not needed; geometric tail for positive atanh.
    x=Q(x)
    if x<1:
        a,b=logb(1/x);return -b,-a
    n=0
    while x>2:x/=2;n+=1
    def reduced(x):
        v=(x-1)/(x+1)
        a=sum(2*v**i/i for i in range(1,61,2))
        return a,a+2*v**61/(61*(1-v*v))
    a,b=reduced(x)
    c,d=reduced(Q(2))
    return a+n*c,b+n*d
def bes(x,j,s):
    # A_j = j! sum_k (s*x^2/4)^k/[k!(k+j)!]
    w=s*Q(x)**2/4
    terms=[w**i*factorial(j)/(factorial(i)*factorial(i+j))for i in range(21)]
    need(abs(w)<Q(1,2))
    a=sum(terms[:-1]);return a,a+2*abs(terms[-1])
def r1(x,s):
    a,b=bes(x,2,s)
    c,d=bes(x,1,s)
    need(a>0 and c>0)
    return Q(x)*a/(4*d),Q(x)*b/(4*c)
def ratio(b,x,mu):
    b,x,mu=map(Q,(b,x,mu))
    need(0<x<=b<=Q('1.2') and mu>0)
    need(x*(6+b*b/8)<b*(6-x*x/7))
    need(r1(x,-1)[1]<mu*r1(b,1)[0])
def constants():
    I=Q('.020424');th=Q('.016345')
    need(Q('.016339')+Q('.000001')<th)
    need(Q('.020423')+Q('.000001')<=I)
    need(12<sum(Q(26,10)**i/factorial(i)for i in range(8)))
    need(50<sum(Q(4)**i/factorial(i) for i in range(9)))
    need(Q(1,50)**4/(1-Q(1,50))<Q('.000001'))
    t=Q(3,4)
    a,b=r1(t,-1)
    need(Q('.19205504')<a<b<Q('.19205506'))
    ratio(1,t,1)
    for n,r,mu,delta in [
        (320,'.750','.7515','.003'),
        (512,'.827','.83305','.0006'),
        (1024,'.897','.9084','.0014'),
        (2048,'.936','.951','.0012'),
        (8192,'.968','.9862','.0011'),
        (24576,'.976','.995','.0009'),
        (2**18,'.980546','1','.0002'),
        (2**21,'.980546','1','.0006'),
        (10**8,'.98115','1.00067','.00003')]:
        ratio('1.070',r,mu)
        z=th+Q(delta)+(Q(3,2)+Q(1,n))*I
        z+=(6*logb(n)[1]+56)/n+logb(Q(mu))[1]
        rest=logb(Q('1.04884'))[0]-z
        need(rest>0)
        print(n,r,mu,delta,'log slack per 10^9',int(rest*10**9))
    for n,delta in [(2**18,'.0002'),(2**21,'.0006')]:
        # log(96 theta n^4) -4 delta n
        need(logb(96*th)[1]+4*logb(n)[1]-4*Q(delta)*n<-159)
def geometry():
    edges={tuple(sorted(e))for e in [(0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15)]}
    need(sorted(sum((list(e)for e in edges),[]))==list(range(16)))
    mate={a:b for e in edges for a,b in [e,e[::-1]]}
    for i in range(16):need(i^mate[i] in (1,2,4,8))
    def step(x,i):
        return x[:i]+(x[i]+1,)+x[i+1:]
    def tag(x):return sum((t%2)<<j for j,t in enumerate(x))
    for n in (4,5,6,7):
        def red(x):return tuple(a%n for a in x)
        def cut(x,i):return x[i]==n-1
        def forest(x,i):return not cut(x,i) and mate[tag(x)]==tag(step(x,i))
        # A single crossing (base point, normal, tangent) determines two pins.
        copies={};ct=bad=0
        for x in product(range(n),repeat=4):
            for i,j in combinations(range(4),2):
                k=0
                for a,b in ((i,j),(j,i)):
                    y=step(x,a)
                    for p in [x,y]:
                        copies.setdefault((red(p),b),set()).add(p)
                        k+=forest(red(p),b)
                    if cut(x,a):
                        ct+=1
                        need(y[a]==n and red(y)[a]==0)
                        need(all(y[c]==red(y)[c]for c in range(4)if c!=a))
                if cut(x,i)or cut(x,j):bad+=1
                else:need(k==1)
        need(ct==12*n**3 and bad==6*(2*n**3-n**2))
        for (x,j),X in copies.items():
            need(x in X)
            for y in X-{x}:
                ids=[a for a in range(4)if x[a]!=y[a]]
                need(len(ids)==1 and ids[0]!=j and y[ids[0]]==n)
        print("geometry",n,ct,bad,len(copies))
if __name__=='__main__':
    constants()
    geometry()
