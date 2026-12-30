"""Independent path and stationary-star tests for the quartic estimate."""
from jacobiedge import data,axes
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,flip,face,product
from itertools import combinations
def cube():
    rng=Random(832);I=range(3);X=list(product([-1,1],repeat=3))
    for den in [6,128,433]:
        E={}
        for x in X:
            for i in I:
                if x[i]<0:continue
                v=tuple(rng.randint(-2,2) for _ in I);k=sq(v)
                r=scale(Q(1,den*den+k),(den*den-k,*scale(2*den,v)))
                E[x,i]=r;E[flip(x,i),i]=inv(r)
        for x in X:
            _,Y,_,_,_,tau=data(E,I,x)
            W=[scale(x[j]*x[k],face(E,x,j,k)[1:])for i,j,k in axes(I)]
            real=12*Y[0]*Y[1]*Y[2]
            T=dot(W[2],mul((0,*W[0]),(0,*W[1]))[1:])
            R=sum(8*Y[i]*Y[j]+12*x[i]*x[j]*dot(W[i],W[j])*Y[k]for i,j,k in axes(I))
            need(-12*T+R-real==sum(8*Y[i]*Y[j]-4*tau for i,j,k in axes(I)))
def family(d):
    I=range(4)
    t=Q(2*d,d*d+1);y=Q(2,d*d+1)
    z=2*y
    X={}
    for i in range(3):
        for a,b in [(i,3),((i+1)%3,(i+2)%3)]:
            X[a,b]=tuple(-t*int(i==j)for j in range(3))
            X[b,a]=scale(-1,X[a,b])
    def P(i,j,s,r):return (1-y,*scale(s*r,X[i,j]))
    for i,s in product(I,[-1,1]):
        need(add(*(P(i,j,s,r)[1:]for j in I if i!=j for r in [-1,1]))==(0,0,0))
    A=Q(0)
    for i,j,k in combinations(I,3):
        for s,r,l in product([-1,1],repeat=3):
            D=[(y,*scale(-1,p[1:]))for p in [P(i,j,s,r),P(j,k,r,l),P(k,i,l,s)]]
            tau=mul(mul(D[0],D[1]),D[2])[0]
            A+=(24*y*y-12*tau)/8
    need(A==48*t**3+24*z*z-6*z**3)
if __name__=='__main__':
    cube()
    for d in (19,21,23,51,193):family(d)
    print('24 path triangles and five stationary vertex stars passed')
