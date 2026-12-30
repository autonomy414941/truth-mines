"""Triple with three different bases, axial connector foil, and rotation tests."""
import numpy as np
from scipy.integrate import quad
from odd_kernel import Green, curl, vface, triple, magnetic, pairs, sh


def wedge(x,y):
    return np.array([x[i]*y[j]-x[j]*y[i] for i,j in pairs])


def continuum():
    rng = np.random.default_rng(7864)
    ts = [-.9,.27,1.62]
    rotations = [np.eye(4)]
    R = np.eye(4)
    R[2:,2:] = [[.8,.6],[-.6,.8]]
    rotations.append(R)
    for _ in range(15):
        rotations.append(np.linalg.qr(rng.normal(size=(4,4)))[0])
    for R in rotations:
        x = R@rng.normal(size=4)
        factor = 1.
        v,r = [],[]
        for (j,k),t in zip(magnetic,ts):
            a,b = R[:,j],R[:,k]
            z = x-t*R[:,3]
            h = np.linalg.norm(z)
            factor *= h**4
            v.append(((a@z)*b-(b@z)*a)/(2*np.pi**2*h**4))
            M = np.eye(4)-2*np.outer(z,z)/h**2
            r.append(wedge(M@a,M@b)/(np.pi**2*h**4))
        actual = sum(r[i]@(2*wedge(v[(i+1)%3],v[(i+2)%3])) for i in range(3))
        answer = np.linalg.norm((R.T@x)[:3])**2/(2*np.pi**6*factor)
        assert abs(actual-answer)<1e-11*answer
    print("reflection contraction in 17 frames passed")

    # Direct two-dimensional radial integral. Partition time by the nearest
    # center. Substitute z=t_i+rho*tan(a) on its Voronoi interval.
    def integral(t):
        t = np.asarray(t,dtype=float)
        mid = [-np.inf,(t[0]+t[1])/2,(t[1]+t[2])/2,np.inf]
        def shell(q):
            rho = q/(1-q)
            result = 0
            for j,x in enumerate(t):
                a,b = np.arctan((np.array(mid[j:j+2])-x)/rho)
                x1,x2 = [t[k] for k in range(3) if k!=j]
                def f(u):
                    y = x+rho*np.tan(u)
                    h = (rho*rho+(y-x1)**2)*(rho*rho+(y-x2)**2)
                    return rho*(np.cos(u)/h)**2
                result += quad(f,a,b,epsabs=2e-12,epsrel=2e-11)[0]
            return 4*np.pi*result/(1-q)**2
        y = quad(shell,0,1,epsabs=2e-10,epsrel=2e-10)[0]
        expected = (1.5*np.pi**2)/np.prod(np.diff(np.sort(t))**2)/(t[2]-t[0])**2
        assert abs(y/expected-1)<1.e-8
        print("time triple, direct integral, six-dimensional formula",t,y,expected)
    integral([-1,0,1])
    integral(ts)


def finite():
    n = 24
    G,_ = Green(n)
    P = curl(vface(G,0,1))
    old = np.inf
    for t in [2,3,4,5]:
        a = triple(n,[-t,0,t]).sum()
        # q_{31,12} with the directed minus sign, via direct spatial curl.
        b = -P[1,0,0,0,t]
        c = -P[1,0,0,0,2*t]
        increment = 2*(b**2-P[0,0,0,0,0]*c)
        ratio = a*t**6*(-16*np.pi**4/3)
        print("r, axial / limit, three turns / axial",t,ratio,1+3*increment/a)
        assert a<0 and a+3*increment>0 and abs(ratio-1)<.20
        if t>=3:
            assert abs(ratio-1)<old
            old=abs(ratio-1)
    assert old<.055


def off_component(n,t):
    # Spatial sums only, exact time transform. Zero mode is absent.
    h = 4*np.sin(np.arange(n)*np.pi/n)**2
    y,z = np.meshgrid(h,h,indexing='ij')
    out = 0.
    for q in h:
        s = q+y+z
        s[0,0] = 1.  # integrand vanishes on y=z=0
        a = 2*np.arcsinh(np.sqrt(s)/2)
        out += np.sum(y*z*np.exp(-t*a)/(2*np.sinh(a)))
    return -out/(4*n**3)


def far():
    for t in [4,8,16,32]:
        value = -off_component(8*t,t)*t**6*2*np.pi**2
        assert value>0
        print("t, scaled off-diagonal time component",t,value)
    assert abs(value-1)<.016
    assert 1-np.pi**2/8<0


if __name__=="__main__":
    continuum()
    finite()
    far()
