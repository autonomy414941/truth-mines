"""Thermal moment interpolation in the fundamental eigenvalue ratio.
Run with python-flint and assertions. Input ceilings are external theorems.
"""
from flint import arb as R,ctx
ctx.prec=168
def I(x,n):return x.bessel_i(n)
def q(h):return I(h,2)/I(h,1)
lo=R(119)/100
hi=R(6)/5
C=R('.359082804406')
D=R('.449186990092')
G=R('1.47334572')
wbar=R('.020975')
def certify(n=64):
    mins=[R(10)]*11
    for i in range(n):
        a=lo+(hi-lo)*i/n
        b=lo+(hi-lo)*(i+1)/n
        t=a.union(b)
        # I_j(v) increases termwise.
        U=[I(a,k).union(I(b,k))for k in range(12)]
        B=[t*U[k+1]/U[k]for k in range(11)]
        E=[t*t-2*k*B[k]-B[k]*B[k]for k in range(11)]
        m=lambda j:j+B[j+1]-B[1]
        h=lambda j:E[j+1]-E[1]
        mins[0]=mins[0].min(m(1))
        mins[1]=mins[1].min(-h(1))
        for j in range(2,10):mins[j]=mins[j].min(h(j)*m(1)-m(j)*h(1))
        # q also log concave in the original variable
        assert (h(1)-m(1))<0 and m(1)<1 and h(1)<-R('.18')
    assert min(float(x)for x in mins[:10])>.04
    assert all(x>R('.04')for x in mins[:10])
    print('derivatives',*[round(float(x.lower()),5)for x in mins[:10]])
def bound(top,F=R('1.482309942')):
    a0=lo
    theta=(q(top)/q(a0)).log()/(q(hi)/q(a0)).log()
    assert 0<theta<1 and a0+(hi-a0)*theta>top
    A=48*G*(hi-a0)**2
    assert (D/C).log()>A
    N=C*((D/C).log()*theta+A*theta*(1-theta)).exp()
    return theta,(N/F)**3
if __name__=='__main__':
    certify()
    t,w=bound(R('1.19570'))
    print('theta, W', t,w)
    assert w<R('.020973')<wbar
