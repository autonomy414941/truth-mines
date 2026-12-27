"""Bilinear null-resonance projection of vacuum Ricci on all 5 polarizations.

The basis is covariant, w.k = z.k = 0 and w.z = 1. No conjugation.
For every nonnegative i+j <=4 the mixed Ricci coefficient projected
to the output screen is Delta**2 binomial(i+j,i)/2 times H_{i+j}.
"""
from vacuum_triad import s, M, I, eta, T, eq, ricci_mixed, axes, z
L=M([1,1,0,0,0])
N=M([0,0,1,-I,0])
Ld=M([-1,1,0,0,0])/2
Nd=M([0,0,1,I,0])/2
def dot(u,v):return (u.T*eta*v)[0]

def frame(m,a):
    k=m*L+a*N
    w=m*Nd-a*Ld
    h=N/m if m!=0 else -L/a
    U=M.hstack(w,T,h)
    eq(U.T*eta*U-M([[0,0,1],[0,1,0],[1,0,0]]))
    eq(U.T*eta*k)
    V=[w,T,-h/2]
    H=[sum((V[i]*V[j].T for i in range(3) for j in range(3) if i+j==r),z)
       for r in range(5)]
    for P in H:
        eq((eta*P).trace())
        eq(P*eta*k)
    return k,U,H

def screen_test(m,a,n,b):
    k,X,H=frame(m,a)
    p,Y,J=frame(n,b)
    q,U,A=frame(m+n,a+b)
    eq(q-k-p)
    d=m*b-a*n
    assert d!=0
    for i in axes:
        for j in axes:
            R=ricci_mixed(k,H[i],p,J[j])
            target=d*d*s.binomial(i+j,i)*A[i+j]/2 if i+j<=4 else z
            eq(U.T*eta*(R-target)*eta*U)
    print("all 25 products verified",m,a,n,b,"output",m+n,a+b,"det",d)

def square_check():
    m,n,a,b,x,y,t=s.symbols("m n a b x y t")
    k,X,_=frame(m,a)
    p,Y,_=frame(n,b)
    q,U,_=frame(m+n,a+b)
    vec=lambda u:M([1,u,-u*u/2])
    A,B=X*vec(x),Y*vec(y)
    C=U*vec(t)
    R=dot(A,p)*B-dot(B,k)*A+dot(A,B)*k
    eq(dot(R,q))
    eq(U.T*eta*(R-(m*b-n*a)*U*vec(x+y)))
    eq(dot(C,R)**2-(m*b-n*a)**2*(x+y-t)**4/4)
    print("generic polarization product verified")

if __name__=="__main__":
    square_check()
    screen_test(2,1,-1,1)
    screen_test(3,1,-3,4)
    screen_test(0,1,1,1)
