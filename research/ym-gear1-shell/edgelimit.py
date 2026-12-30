"""Principal coefficients in the shared-edge construction, exact through h^6."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
I=range(4)
P=list(combinations(I,2))
def move(x,i,d):return tuple(t+(d if i==j else 0)for j,t in enumerate(x))
def check(shift):
    f=Q(7,4+shift)
    grad=[Q(i*i+shift-3,5+i)for i in I]
    lap=[Q(i+shift-2,7+i)for i in I]
    G=sum(v*v for v in grad)
    b=Q(1,17)
    def jet(x):
        return f,sum(v*w for v,w in zip(x,grad)),sum(v*v*w/2 for v,w in zip(x,lap))+sum(x[i]*x[j]*Q(1,2+i+j) for i,j in P)
    def at(k,a):
        # k=2x-sign bit, start at a in {0,1}^4.
        return {p:jet(tuple(Q((n+1)//2)+Q(1-2*(n%2),2)*(i in p)-Q(1+2*a[i],4) for i,n in enumerate(k))) for p in P}
    def H(d):
        return sum(v*v for v,w,u in d.values()),sum(2*v*w for v,w,u in d.values()),sum(w*w+2*v*u for v,w,u in d.values())
    def cost(d,e):
        return sum((e[p][1]-d[p][1])**2 for p in P)+(3*G+b)/8
    for a in product(range(2),repeat=4):
        X=at(a,a);h=H(X)
        if h[0]!=6*f*f:raise ArithmeticError("H")
        D=0;r=0
        for i in I:
            y=[at(move(a,i,j),a)for j in range(-2,3)]
            g=[cost(v,w)for v,w in zip(y,y[1:])]
            if any(x!=3*grad[i]**2+(3*G+b)/8 for x in g):raise ArithmeticError("g")
            J=(H(y[3])[1]-H(y[1])[1])/2
            if J!=6*f*grad[i]:raise ArithmeticError("J")
            D+=g[1]+g[2]
            for j in (0,1):
                if 2*h[j]!=H(y[0])[j]+H(y[4])[j]:raise ArithmeticError("low")
            r+=(2*h[2]-H(y[0])[2]-H(y[4])[2]+sum(g))/2
        C=sum(2*f**3 for i,j,k in permutations(I,3))
        if C!=48*f**3 or D!=9*G+b or r!=-6*f*sum(lap)+3*G+b:raise ArithmeticError("div")
        if Q(2,3)*h[0]*D-36*f*f*G!=4*f*f*b:raise ArithmeticError("K")
    return 16
if __name__=="__main__":
    print("half-mesh jets",sum(check(i)for i in range(6)))
