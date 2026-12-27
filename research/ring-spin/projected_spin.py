"""High precision tests of projected curvature after eliminating a mixed two-form.

Order rho1,rho2,time,angle1,angle2. All transposes are bilinear, including
for complex directions. No scalar coupling or its derivatives are supplied.
"""
from stationary_metrics import mp, examples


def chart(name,data):
    seed=data[0]
    if name=='flat':
        return lambda p,q: mp.diag([1,1,-1,p*p,q*q]),mp.mpf(0)
    if name.startswith('MP'):
        mass=mp.mpf(10 if name=='MP' else 5)
    else:
        a,b={'ER':(1,2),'PS':(13,18),'PSext':(2,3)}[name]
        lam,nu=mp.mpf(a)/b,mp.mpf(0) if name=='ER' else mp.mpf(1)/9
        L=4*(1-lam+nu)/(1-nu)
        mass=8*lam/(1-lam+nu)

    def metric(p,q):
        z=p*p+q*q
        if name.startswith('MP'):
            x,y=p*p/z,z
            J=mp.matrix([[2*p*q*q/z**2,-2*q*p*p/z**2],[2*p,2*q]])
        else:
            x,y=-1+L*q*q/z**2,-1-L*p*p/z**2
            J=mp.matrix([[-4*L*p*q*q/z**3,2*L*q*(p*p-q*q)/z**3],
                         [2*L*p*(p*p-q*q)/z**3,4*L*q*p*p/z**3]])
        g=seed(x,y)
        r=mp.eye(5)
        r[0,0],r[0,2]=0,1
        r[1:3,0:2]=J
        r[1:3,2]=mp.zeros(2,1)
        return r.T*g*r
    return metric,mass


def jets(fun,p,q):
    h=mp.mpf('1e-25')
    def at(i,j):
        return fun(p+i*h,q+j*h)
    g=at(0,0)
    u,v,w,z=at(1,0),at(-1,0),at(0,1),at(0,-1)
    D=[(u-v)/(2*h),(w-z)/(2*h)]
    cross=(at(1,1)+at(-1,-1)-at(1,-1)-at(-1,1))/(4*h*h)
    H=[[(u+v-2*g)/h**2,cross],[cross,(w+z-2*g)/h**2]]
    return g,D,H


def comm(a,b):
    return a*b-b*a


def pairing(p,g,q):
    return (p.T*g*q)[0]


class Circular:
    def __init__(self,metric,p,q):
        g,D,H=jets(metric,p,q)
        self.radii=[p,q]
        self.g=g
        self.D=D
        inv=mp.inverse(g)
        zero=mp.zeros(5)
        gam=[]
        for i in range(2):
            dg=D+[zero]*3
            m=mp.matrix([[(D[i][a,b]+dg[b][a,i]-dg[a][i,b])/2
                           for b in range(5)] for a in range(5)])
            gam.append(inv*m)
        self.gam=gam

        def rotation(mu,D):
            d=mp.zeros(5)
            for j in range(2):
                d[:,j]=D[j][:,mu]
            return (d-d.T)/2
        self.M={mu:inv*rotation(mu,D) for mu in (2,3,4)}
        self.R={}
        for i in range(2):
            for mu,M in self.M.items():
                R=inv*(rotation(mu,H[i])-D[i]*M)+comm(gam[i],M)
                assert mp.norm(R.T*g+g*R)<mp.mpf('1e-39')
                self.R[i,mu]=R

    def projected(self,coeff,horizontal):
        U=mp.matrix([0,0,*coeff])
        g,D=self.g,self.D
        W=pairing(U,g,U)
        P=mp.eye(5)-U*U.T*g/W
        assert mp.norm(P*P-P)<mp.mpf('1e-80')
        b=2/(1+g[2,2]**2) if horizontal else 0
        theta=mp.matrix([0,0,1,-b*g[2,3],-b*g[2,4]])
        v=mp.inverse(g)*theta
        result={}
        for i in range(2):
            DU=self.gam[i]*U
            if horizontal:
                DU-=v*(D[i]*U)[2]/2
            for j in range(2):
                mu=3+j
                a=b*g[2,mu]
                da=b*D[i][2,mu]-b*b*g[2,2]*D[i][2,2]*g[2,mu]
                A=self.M[mu]+a*self.M[2]
                R=self.R[i,mu]+a*self.R[i,2]+da*self.M[2]
                AU=A*U
                K=P*(R+(DU*AU.T-AU*DU.T)*g/W)*P/self.radii[j]
                assert mp.norm(K.T*g+g*K)<mp.mpf('1e-35')
                assert mp.norm(K*U)<mp.mpf('1e-40')
                result[i,j]=K
        return result


def spin_det(L):
    S=L*L
    return (mp.fsum((S*S)[j,j] for j in range(5))-
            mp.fsum(S[j,j] for j in range(5))**2/4)/16


def test(metric,mass,radius):
    a,b=mp.mpf(3)/5,mp.mpf(4)/5
    g=Circular(metric,radius*a,radius*b)
    ans=[]
    for U in [(1,0,0),(1,2,0),(1,0,-1),(1,2,-1),(1,2,mp.j)]:
        for lift in (False,True):
            K=g.projected(U,lift)
            if not (U[1] and U[2]):
                j=1 if U[2]==0 else 0
                L=comm(K[0,j],K[1,j])
                scale=mass**8/(16*radius**32)
            else:
                L=comm(K[0,0],K[0,1])
                z=mp.sqrt(-((U[1]*a)**2+(U[2]*b)**2))
                k1,k2=U[1]*a/z,U[2]*b/z
                scale=(k1**3*k2**3/(a**3*b))**4/(16*radius**16)
            if scale:
                ans.append(abs(spin_det(L)/scale-1))
            else:
                assert mp.norm(L)<mp.mpf('1e-37')
    return max(ans)


def extra_controls():
    def sphere(a,b):
        def metric(x,y):
            A,B=y+a*a,y+b*b
            sigma=A*(1-x)+B*x
            D=A*B-5*y
            g=mp.diag([-1,sigma/(4*x*(1-x)),sigma/(4*D),A*x,B*(1-x)])
            v=mp.matrix([1,0,0,a*x,b*(1-x)])
            return g+5/sigma*v*v.T
        return (metric,)
    return [('MPequal',sphere(1,1),None),('MPopposite',sphere(1,-1),None),
            ('MPsingle',sphere(0,1),None),('MPstatic',sphere(0,0),None),
            ('flat',(None,),None)]


if __name__=='__main__':
    mp.dps=125
    for name,data,_ in examples()+extra_controls():
        metric,m=chart(name,data)
        results=[test(metric,m,mp.mpf(v)) for v in ('1e2','1e3','1e4')]
        print(name,mp.nstr(results,9),flush=True)
        assert results[-1]<mp.mpf('1e-4')
        assert results[-1]<results[0]/1000
