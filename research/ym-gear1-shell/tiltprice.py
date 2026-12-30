"""Quadratic instability of three RMS prices. Integer and rational arithmetic."""
from sharpforce import Q,need,add,scale,dot,sq,inv,mul,rot,flip,face,product
from jacobiedge import axes,combinations
class Jet(tuple):
    def __new__(cls,a,b=0,c=0):
        if isinstance(a,Jet):return a
        return tuple.__new__(cls,(a,b,c))
    def __add__(u,v):return Jet(*(a+b for a,b in zip(u,Jet(v))))
    __radd__=__add__
    def __neg__(u):return Jet(*(-a for a in u))
    def __sub__(u,v):return u+(-v)
    def __rsub__(u,v):return (-u)+v
    def __mul__(u,v):
        a,b,c=u;d,e,f=Jet(v)
        return Jet(a*d,a*e+b*d,a*f+b*e+c*d)
    __rmul__=__mul__
def tilt(w):
    T={}
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        a=tuple(int(j==i)for j in range(3))
        T[i,3]=T[j,k]=a;T[3,i]=T[k,j]=scale(-1,a)
    V=list(product((-1,1),repeat=4))
    A=range(4);d=w*w+3
    E={}
    for x in V:
        for i in A:
            t=x[3]*(i!=3)
            v=add(*(scale(x[i]*x[j],T[j,i])for j in A if i!=j))
            E[x,i]=scale(Jet(1,-2*w*t,(4*w*w-6)*t*t),(Jet(w,2*d*t),*v))
            need(sq(E[x,i])==Jet(d))
    for x,i in E:need(E[flip(x,i),i]==inv(E[x,i]))
    P={(x,i,j):face(E,x,i,j)for x in V for i in A for j in A if i!=j}
    U=sum(sq(P[x,i,j][1:])for x in V for i,j in combinations(A,2))
    L=2*sum(d**2-P[x,i,j][0]for x in V for i,j in combinations(A,2))
    Z=0;D=[]
    for tr in combinations(A,3):
        f={(x,i):scale(-x[i]*x[j]*x[k],P[x,j,k][1:])for x in V for i,j,k in axes(tr)}
        for s in (-1,1):
            W=R=0
            for x in V:
                if x[6-sum(tr)]!=s:continue
                F=add(*(f[x,i]for i in tr))
                b=add(scale(d,F),*(rot(E[x,i],f[flip(x,i),i])for i in tr))
                W+=sq(F);R+=dot(b,F)
                y=[d**2-P[x,j,k][0]for i,j,k in axes(tr)]
                tri=(1,0,0,0)
                for i,j,k in axes(tr):
                    z=flip(x,i)
                    tri=mul(tri,add(mul(E[z,i],E[x,j]),scale(-1,mul(E[z,j],E[flip(z,j),i]))))
                Z+=8*sum(y[i]*y[(i+1)%3]for i in range(3))-12*d*tri[0]
            D.append((W,R))
    return U,L,Z,D

polys=[
[3,102,1372,7248,-28720,-743136,-5833664,-27085056,-82399488,-166545920,-216091648,-163061760,-54353920],
[3,110,1660,11952,17424,-440160,-4431040,-22397184,-71048448,-146967040,-193121280,-146546688,-48848896],
[3,40,-128,-5696,-47472,-198016,-457856,-558592,-279296],
[3,4,-140,-592,-592]]
def poly(u,x):
    a=0
    for c in u:a=a*(x-3)+c
    return a
def verify(x):
    d=x*x+3;p=Q(2*(x-1),d)
    U,L,C,WR=tilt(x)
    W,R=map(sum,zip(*WR))
    U0=24*p*p*(1-p*p);T=384*p**3*(1+p)
    need(U[0]==16*d**4*U0 and L[0]==16*d**2*24*p*p)
    need(C[0]==16*d**4*T and C[1]==U[1]==L[1]==W[1]==R[1]==0)
    for w,r in WR:
        need(w[0]==8*48*(x-1)**2*(x+1)**4)
        need(r[0]==4*p*d*w[0])
    need((2*R[0]+8*p*p*d*W[0])==16*d**5*T*(1+p)**2)
    T2=8*p*(3+4*p)*U[2]/(16*d**4*(1-2*p*p))
    TL=8*p*(3+4*p)*L[2]/(16*d**2)
    C2=Q(C[2],16*d**4)
    H2=(2*R[2]+8*p*p*d*W[2])/(16*d**5*(1+p)**2)
    gain=sum((Q(r[1],8*d**5)-4*p*Q(w[1],8*d**4))**2/
                   (4*Q(w[0],8*d**4)*(1+p)**3) for w,r in WR)
    need(gain==Q(6144*(x-3)**2*(x-1)**2,d**3))
    K=Q(-768*(x-3)**2*(x-1),d**4);J=x**4-2*x**2+16*x+1
    den=[J*(x+1)**4,J*(x+1)**4,J,1]
    for P,b,t in zip(polys,den,[H2-T2,H2-gain-T2,C2-T2,C2-TL]):
        need(t==K*poly(P,x)/b)
def m2(x):
    p=2*(x-1)/(x*x+3)
    return 4*p*p*(1-p*p)
if __name__=='__main__':
    for x in range(4,37):verify(x)
    print("33 polynomial checks passed")
    for P,v,t in zip(polys,[116942523,102260822,156779354,109881975],
                     [3024787,3379791,2343334,3186404]):
        a=Q(v,10**7);b=a+Q(1,10**7)
        need(poly(P,a)<0<poly(P,b))
        need(sum(x*y<0 for x,y in zip(P,P[1:]))==1)
        c=Q(t,10**7);e=c+Q(1,10**7)
        need(c*c<m2(b)<m2(a)<e*e)
        print("bracket",float(a),float(b),"sine",float(c),float(e))
    x=Q('10.98')
    need(m2(x)<Q('.3195')**2 and 4*(x-1)/(x*x+3)<Q('.324'))
    need([poly(P,x)<0 for P in polys]==[True,False,True,True])
