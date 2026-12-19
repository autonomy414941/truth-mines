"""Exact witnesses on the two-shared-row split O6+A6 detector."""
from itertools import combinations,permutations
from runpy import run_path
from pathlib import Path
V=run_path(str(Path(__file__).with_name('verify-interior-six-aux-triangle-partners.py')))
P=1009
inv=lambda a:pow(int(a)%P,-1,P)
sq={i*i%P:i for i in range(1,P//2+1)}
def triangle(x,y,theta,neg=False):
    A=x*x*(1+theta)**3%P; B=y*y*theta**3%P
    h2=A*B*inv(B-A)%P
    h=sq[h2]*(-1 if neg else 1)%P
    alpha=-h2*inv(B)%P
    rho=(y+h*alpha)*inv(x+y+h)%P
    assert alpha not in (0,1)
    return [x,y,h],alpha,rho,[-1-theta,theta,1]
def sample(P1,P2):
    a,alpha,rho,U=triangle(*P1)
    b,beta,tau,V=triangle(*P2)
    assert rho==tau and alpha!=beta
    t=(1-inv(rho))%P
    s=(1+alpha*(t-1))%P
    l=(1+beta*(t-1))%P
    assert len({0,1,t,s,l})==5
    z=[1,t,s,1,t,l]
    W=-sum(a)*inv(sum(b))%P
    mu=a[2]*inv(U[1]*inv(s-1)+U[0]*inv(s-t))%P
    nu=W*b[2]*inv(V[1]*inv(l-1)+V[0]*inv(l-t))%P
    assert sum(ai*zi for ai,zi in zip(a,z[:3]))%P==sum(bi*zi for bi,zi in zip(b,z[3:]))%P==0
    N=[(a[i]*z[i]*inv(2)-mu*U[i])%P for i in range(3)]
    N+=[(W*b[i]*z[i+3]*inv(2)-nu*V[i])%P for i in range(3)]
    assert sum(N[:3])%P==sum(N[3:])%P==0
    return a+b,N
def rho_derivative_y(params):
    x,y,theta,_=params
    m,alpha,rho,_=triangle(*params)
    h=m[2]
    A=x*x*(1+theta)**3%P
    B=y*y*theta**3%P
    B1=2*y*theta**3%P
    h1=-A*A*B1*inv((B-A)**2*2*h)%P
    alpha1=A*B1*inv((B-A)**2)%P
    return (1+h1*alpha+h*alpha1-rho*(1+h1))*inv(x+y+h)%P

def main():
    params=[
        ((1,2,14,True),(1,3,2,True)),
        ((1,2,12,False),(1,3,13,True)),
        ((1,1,3,False),(1,7,5,False)),
        ((1,1,7,True),(1,7,6,False)),
        ((1,3,11,False),(1,7,12,True)),
        ((1,1,7,True),(1,9,9,True)),
        ((1,7,6,False),(1,9,9,True)),
        ((1,7,7,False),(1,9,14,False)),
    ]
    S=[]
    for P1,P2 in params:
        assert rho_derivative_y(P1) or rho_derivative_y(P2)
        m,n=sample(P1,P2)
        assert all(m) and all(n)
        assert V['pure_split'](m,n)
        S.append((m,n))
    count=0
    for k in range(1,6):
        for ix in combinations(range(6),k):
            if ix in ((0,1,2),(3,4,5)):continue
            assert any(sum(n[i] for i in ix)%P for _,n in S),ix
            count+=1
    assert count==60
    for f in ('cubic','cube_mix'):
        cases=0
        for ix in permutations(range(6)):
            for m,_ in S:
                try:
                    if V[f]([m[i] for i in ix]):break
                except ValueError:pass
            else:raise AssertionError((f,ix))
            cases+=1
        assert cases==720
    print(f"F_{P}: eight liftable two-row samples, 60 normal-subset tests, and 720 assignments for each rival mass equation")

if __name__=='__main__':main()
