"""First pressure difference coefficient and normalized zero moments.
Only standard Python, including both controls. No Monte Carlo or Fisher root finder."""
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as F
def need(q):
    if not q:raise ArithmeticError
def step(x,i,n):
    k=abs(i)-1
    return x[:k]+((x[k]+(1 if i>0 else -1))%n,)+x[k+1:]
def walks(D,n):
    # All nonbacktracking simple length-four loops from a transverse vertex.
    start=(0,)*(D-1);N=0
    dirs=tuple(range(1,D))+tuple(range(1-D,0))
    for dr in product(dirs,repeat=4):
        x=start;pts=set()
        for i in dr:pts.add(x);x=step(x,i,n)
        if len(pts)!=4 or x!=start:continue
        need(dr[2:]==(-dr[0],-dr[1])and abs(dr[0])!=abs(dr[1]))
        N+=1
    need(N==8*(D-1)*(D-2)//2)
    return N*n**(D-1)//8
def tube(D,n):
    # Tangential axes 2,3, extrusion along axis 1.
    C=Counter();V=set()
    for i in range(n):
        p=(i,)+(0,)*(D-1)
        for j in (2,3,-2,-3):
            x=p
            for a in (1,j,-1,-j):
                V.add(x)
                y=step(x,a,n)
                link=(x,a)if a>0 else(y,-a)
                C[link,a>0]+=1
                x=y
            need(x==p);p=step(p,j,n)
    need(len(V)==4*n and len(C)==16*n)
    need(all(c==1 and C[e,not b]==1 for (e,b),c in C.items()))
    # index loops of the Haar integration are the incident cyclic orders
    return len(V),len(C)//2
def leading(group,D,n):
    rings=walks(D,n);v,e=tube(D,n)
    if group=="U1":
        count=2;mass=F(1,2)**(4*n)*count
    else:
        count=1;mass=F(1,2)**(4*n)*F(2)**(v-e)
    J=D*(D-1)*(D-2)//2
    a=2 if group=="U1"else 4
    y=D*rings*mass/n**D
    need(y==F(J*count,n*a**(4*n)))
    need(-(4*n)*y==F(-4*J*count,a**(4*n)))
    print(group,D,n,D*rings,y)
def ln(q):
    t=(F(q)-1)/(F(q)+1)
    need(0<t<1)
    a=2*sum(t**(2*i+1)/(2*i+1)for i in range(256))
    return a,a+2*t**513/(513*(1-t*t))
def contour():
    a,b=F(8,20),F(9,20)
    v,w=ln(1/b)
    m=max(ln(2/a)[1],1+ln(4/(b-a))[1])+5*ln(2)[1]
    need(4*v/m>F('.360'))
    print("U1 disk lower per n >",float(4*v/m))
    pi,Pi=F('3.1415926'),F('3.1415927')
    k=F(51,121);alpha=F(11,3)/pi**2
    need(alpha*k<F('.16')and alpha*(1+k*ln(2)[1])<1)
    need(F('.583568')<F(11,6)/Pi<F(11,6)/pi<F('.583569'))
    need(k*F(11,3)**2==F(17,3))
    print("two-loop coefficient 17/(3 pi^4), width in (.583568,.583569)")
if __name__=="__main__":
    for group,D in [("U1",4),("SU2",5),("SU2",4)]:
        for n in (5,6,7,16):leading(group,D,n)
    contour()
