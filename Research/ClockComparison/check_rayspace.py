"""Volume comparison, radial cancellation and falsification checks for rayspace.tex."""
import sympy as sp
import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import expm

rng=np.random.default_rng(601230)
def shell():
    n,P,u,h,z0,z1,b0,b1,rho,delta=sp.symbols("n P u h z0 z1 b0 b1 rho delta",positive=True)
    p0,p1,r00,r01,r11=sp.symbols("p0 p1 r00 r01 r11")
    R=sp.Matrix([[r00,r01],[r01,r11]])
    b=sp.Matrix([b0,b1])
    g=sp.Matrix([[-0,-1,0,0],[-1,2*h,0,0],[0,0,0,0],[0,0,0,0]])
    E=sp.Matrix.hstack(sp.zeros(2,1),b,sp.eye(2))
    g=g+E.T*R*E
    assert sp.simplify(g.det()+R.det())==0
    momentum=sp.Matrix([-P,u,p0,p1])
    ham=(momentum.T*g.inv()*momentum)[0]/2
    assert sp.simplify(ham.diff(u)-P)==0
    D=sp.Matrix([1/rho,z0*delta/rho,z1*delta/rho]).jacobian([rho,z0,z1])
    assert sp.simplify(D.det()*rho+delta**2/rho**3)==0
    # Differentiate the limiting polar map on a nonconstant matrix family.
    a,tau,H,X0,X1=sp.symbols("a tau H X0 X1",positive=True)
    J=sp.Matrix([[2*H,H*a],[H*a,3*H+H**2+H*a**2]])
    z=sp.Matrix([z0,z1])
    B=J.inv()*z
    q=u+tau**2*H/2+delta**2*(z.dot(B))/2
    co=sp.Matrix([q,a+H,X0+delta*z0,X1+delta*z1,tau*H,tau,*B])
    det=co.jacobian([u,a,X0,X1,H,tau,z0,z1]).det(method="domain-ge")
    assert sp.simplify(det-tau/J.det())==0
    assert sp.simplify((tau*H)**3/rho**3*tau/(rho*H)).subs(rho,tau)==H**2
    print("shell including shift, eight-coordinate polar map and density factor")

def radial():
    s,w,x,y=sp.symbols("s w x y")
    # Mixed angular jets, independent of the equations of motion.
    m=2+s*w+x*y+x*w**2+w*y
    h=w*(x*y+y*s-w*x*s+3*w)
    B=[w*(x*y+s+w),w*(x+s*y+w*x)]
    D=[x,y]
    div=lambda v:sum(t.diff(d) for t,d in zip(v,D))
    tr=m.diff(s)/m-div([m*b for b in B])/m+h*m.diff(w)/(2*m)
    c=h.diff(w)/2+tr+div(B)/2
    test=m*c-m.diff(s)+div([m*b for b in B])/2+sum(b*m.diff(d) for b,d in zip(B,D))/2
    assert sp.simplify((m*h/2).diff(w)-test)==0
    # Smooth rescaling of the plane with changing sign of g_tt.
    v,U,eps=sp.symbols("v U eps",positive=True)
    k=sp.exp(sp.sin(2*v))
    assert sp.simplify((2*(k.diff(v)/k)*eps*k*U)/(2*eps*k**2)-k.diff(v)*U/k**2)==0
    print("weighted radial cancellation and nonmonotone transverse scaling")

def costs():
    # Check cost comparison after concatenation, and both orientations
    # of differentiation of the excess. Use independent noncommuting matrices.
    for _ in range(140):
        a=rng.uniform(-2,2)
        H,tau,U=rng.uniform(.04,5,3)
        a0=a-2*U/tau**2
        d0=(a-a0)*tau
        assert np.isclose((d0+H*tau)**2/(2*(a+H-a0)),U+tau**2*H/2)
        C=rng.normal(size=(2,2))
        A=C@C.T+.5*np.eye(2)
        C=rng.normal(size=(2,2))
        B=C@C.T+.5*np.eye(2)
        M=lambda t:t*A+(t**3/3)*B
        z=rng.normal(size=2)
        for rev in [False,True]:
            t=a+H if not rev else a
            J=lambda h: (M(a+H)-M(a+H-h) if rev else M(a+h)-M(a))
            q=lambda h:.5*z@np.linalg.solve(J(h),z)
            dh=H*1.e-5
            rate=(q(H+dh)-q(H-dh))/(2*dh)
            pi=np.linalg.solve(J(H),z)
            assert np.isclose(-rate,.5*pi@(A+t*t*B)@pi,rtol=1.e-6)
    print("140 concatenations and 280 excess derivatives")

def polar():
    # Nonconstant Rosen plane waves. K is trace free with a nonsymmetric
    # initial matrix and an arbitrary symmetric initial optical operator.
    flat=0
    gaps=[]
    for j in range(32):
        C=rng.normal(size=(2,2))*.09
        K=C+C.T
        K=K-np.eye(2)*np.trace(K)/2
        if j%4==0:
            K=np.zeros_like(K)
        L=rng.normal(size=(2,2))*.055
        L=L+L.T
        E=np.eye(2)+.14*rng.normal(size=(2,2))
        gen=np.block([[np.zeros((2,2)),np.eye(2)],[K,np.zeros((2,2))]])
        init=np.vstack([E,L@E])
        def Y(t):
            p=expm(t*gen)@init
            Y0,Y1=p[:2,:],p[2:,:]
            assert np.max(np.abs(Y0.T@Y1-Y1.T@Y0))<1.e-13
            assert np.linalg.det(Y0)>.15
            return Y0
        a,b=-.35,.61
        J=quad_vec(lambda w:np.linalg.inv(Y(w).T@Y(w)),a,b)[0]
        ratio=np.linalg.det(Y(a))*np.linalg.det(Y(b))*np.linalg.det(J)/(b-a)**2
        if j%4==0:
            assert abs(ratio-1)<1.e-11
            flat+=1
        else:
            assert 0<ratio<1
            gaps.append(1-ratio)
    # Dropping vacuum produces a returning face, fixed area, varying shape
    # and the wrong polar inequality. Its inward null Ricci curvature is negative.
    A=lambda s:np.diag(np.exp([np.sin(2*np.pi*s),-np.sin(2*np.pi*s)]))
    J=quad_vec(A,0,1)[0]
    assert np.linalg.det(J)>1.5
    assert np.linalg.det(J)**(-.5)<1-1/10
    print(flat,"flat equalities,",len(gaps),"shearing plane waves, smallest polar deficit",min(gaps))
    print("nonvacuum unit-area periodic shear, polar ratio",np.linalg.det(J))

def rearrange():
    for _ in range(64):
        A=rng.normal(size=(2,2))
        A=A@A.T+np.eye(2)
        m=np.linalg.det(A)**(-.5)
        T=rng.normal(size=(2,2))
        J=T@T.T+.1*np.eye(2)
        H,r=rng.uniform(.1,2,2)
        area=np.pi*r**2*np.sqrt(np.linalg.det(J))
        R2=area*m/(np.pi*H**2)
        # Uniform elliptic disk of squared radius R2 with planar density H^2/m^2
        assert np.isclose(area*R2/4,area**2*m/(4*np.pi*H**2))
        assert np.isclose(area*r**2/4,area**2/(4*np.pi*np.sqrt(np.linalg.det(J))))
    print("64 two-dimensional sharp moments on elliptic disks")

if __name__=="__main__":
    shell()
    radial()
    costs()
    polar()
    rearrange()
