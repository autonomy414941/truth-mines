"""Rational bounds for the periodic four-dimensional Wilson integral."""
from fractions import Fraction as F
from functools import lru_cache

def require(ok, what):
    if not ok:
        raise ArithmeticError(what)

B = F(7,10)
c = F(19,2000)
a = 1/(1+6*c)
b = F(69,100)
p = F(71,100)
eta = F(4001,4000)
t = B/4*eta**2
T = t*a
m = 20

def local():
    h = 5*B
    for d in (4,6):
        upper = h/(d+h**2/(d+2+h**2/(d+4)))
        require(upper**2*d <= F(39,100)*4, "variance at low dimension")
    require(h**2/8 <= F(39,100)*4, "variance at higher dimension")
    factor = F(61,100)*B**2/(24+3*B**2)
    require(3*c**2 <= 2*factor**2, "paired orders")
    require(a>b and a-b+(b-1)*F(2,3)>=0, "first visit")
    require(p*a>=F(2,3), "second visit, dimension four")
    # A*u^2 + B*u + C is nonnegative on R if A>0 and 4AC>=B^2.
    for coeff,inc in [(p,F(1,2)), (p*F(4,5), F(1))]:
        A,C=coeff*inc*b,coeff*(a-b)
        D=coeff*(b+inc*(a-b))-1
        require(A>0 and 4*A*C>=D*D, "repeated visit")
    r=p*t*t
    require(c*(1+2*r) <= b*r, "vertex insertion")
    require(2*c*(1+2*r) <= a*r, "bond insertion")
    require((5+p)*t<1,"absolute convergence")

def vertex_moments():
    def move(x,i,d):
        return x[:i]+(x[i]+d,)+x[i+1:]
    def color(x,i):
        code=i
        for j in range(4):
            if x[j]%2:
                code ^= (0,2,3,1)[i^j]
        return code
    @lru_cache(None)
    def neighbours(edge):
        x,i=edge
        row=[]
        for j in range(4):
            if j==i: continue
            for off in (-1,0):
                y=move(x,j,off)
                face=((y,i),(y,j),(move(y,i,1),j),(move(y,j,1),i))
                links={color(*v):v for v in face}
                require(len(links)==4,"rainbow")
                row.append(links[color(x,i)^1])
        require(len(set(row))==6,"degree")
        return tuple(row)
    wave={((0,0,0,0),0):1}
    counts=[1]
    for k in range(m):
        layer={}
        for e,w in wave.items():
            for f in neighbours(e):
                layer[f]=layer.get(f,0)+w
        wave=layer
        counts.append(sum(w*w for w in wave.values()))
    return counts

def tree_moments():
    a=[1]+[0]*(2*m+2)
    counts=[1]
    for k in range(1,2*m+1):
        a=[6*a[1]]+[a[i-1]+5*a[i+1] for i in range(1,len(a)-1)]+[0]
        if k%2==0: counts.append(a[0])
    return counts

def polynomials(p,cycle):
    b=5+p
    P=[[2 if cycle else 1],[0,1]]
    for k in range(2,2*m+1):
        row=[0]+P[k-1]
        r=(1-p)*(6 if k==2 and not cycle else b)
        for i,v in enumerate(P[k-2]):
            row[i]-=r*v
        P.append(row)
    return P

def evaluate(poly,mom):
    return sum(x*mom[i//2] for i,x in enumerate(poly) if i%2==0)

def tails(p,x,mom):
    # Cauchy on the first and last m steps, row sums in between.
    P=polynomials(p,False)[m]
    h=sum(u*v*mom[(i+j)//2] for i,u in enumerate(P)
          for j,v in enumerate(P) if (i+j)%2==0)
    q=((5+p)*x)**2
    require(q<1 and h>=0,"tail data")
    front=F(6,5+p)*h*x**(2*m)
    return front*q/(1-q),front*q*(2*m+2-2*m*q)/(1-q)**2

def verify(mom):
    local()
    tree=tree_moments()
    P=polynomials(p,False)
    U=V=0
    for k in range(2,2*m+1,2):
        u=evaluate(P[k],mom)
        v=u-evaluate(P[k],tree)
        require(u>=v>=0,"rooted counts")
        scale=a*T**k*k*(1 if k==2 else F(4,5))
        U+=scale*u
        V+=scale*v
    tail=a*F(4,5)*tails(p,T,mom)[1]
    U+=tail
    V+=tail
    require(U<F(61,100),"ratio response")
    rho=V/(1-U)
    require(rho<F(56,100),"angular response")
    d=(1-p)*(5+p)*T*T
    z=F(1858,10000)
    require(5*z<1 and T/(1+d) <= z/(1+5*z*z),"change of variable")
    elasticity=(1-d)/(1+d)*(1+5*z*z)/(1-5*z*z)
    require(elasticity<F(13,10),"elasticity")
    C=polynomials(F(0),True)
    G,H=tails(F(0),z,mom)
    G*=F(6,5)
    H*=F(6,5)
    for k in range(2,2*m+1,2):
        n=4+evaluate(C[k],mom)
        require(n>=0,"cycle counts")
        G+=n*z**k
        H+=k*n*z**k
    G*=4
    H*=8*(1+elasticity*rho)
    require(G<F(3,40) and H<F(21,10),"gradient and Hessian")
    # pi<22/7. From the quadratic term onward exp has ratio at most x/3.
    x=F(22,7)*G
    D=H*(1+x+x*x/(2*(1-x/3)))/3
    require(D<F(9,10),"single-site contraction")
    Q=t*(5+p)
    A=F(2,1)/(1-Q)**2
    R=A/B/(1-U)
    X=4*A*(2+2*rho)/B
    Y=4*A*(1/B+R)/B
    C=Y+X*X/(1-D)
    require(C<10**22,"scalar responses")
    print("moments",mom)
    for key,val in dict(a=a,t=t,T=T,Q=Q,U=U,V=V,rho=rho,z=z,elasticity=elasticity,
                        G=G,H=H,D=D,A=A,R=R,X=X,Y=Y,C=C).items():
        print(key,float(val))

if __name__=='__main__':
    verify(vertex_moments())
