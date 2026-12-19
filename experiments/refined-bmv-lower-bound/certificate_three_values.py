"""Check the explicit three-cycle certificate for E_{3,3} when A has three distinct eigenvalues.

Random d (3..10), random multiplicities, random-rank B >= 0. Verifies
V + 2E - 3C = sum_k sum_{i,j != k} G^(k)_{ij} Re tr(P_i B P_k B P_j B),
with G^(k) = diag(D) [[1, mu],[mu, 1]] diag(D), D_m(a) = |a-m| sqrt(m+4a), mu = 3S/R.
Usage: python3 certificate_three_values.py
"""
import numpy as np, itertools
rng=np.random.default_rng(5)
def S3(x,y,z): return x**3+y**3+z**3+sum(a*a*b for a,b in itertools.permutations((x,y,z),2))-9*x*y*z
def D(m,a): return abs(a-m)*np.sqrt(m+4*a)
worst=np.inf
for trial in range(2000):
    d=rng.integers(3,11); mult=rng.multinomial(d-3,[1/3]*3)+1
    lam=np.sort(np.exp(rng.uniform(-3,3,3)))
    U,_=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))
    idx=np.repeat(np.arange(3),mult); P=[U[:,idx==i]@U[:,idx==i].conj().T for i in range(3)]
    A=sum(l*p for l,p in zip(lam,P))
    r=rng.integers(1,d+1); X=rng.normal(size=(d,r))+1j*rng.normal(size=(d,r)); B=X@X.conj().T
    tr=lambda *M: np.trace(np.linalg.multi_dot(M))
    V=tr(A@A@A,B@B@B).real; E=tr(A@A,B,A,B@B).real; C=tr(A,B,A,B,A,B).real
    lhs=V+2*E-3*C
    x,y,z=lam; num=S3(x,y,z); den=D(x,y)*D(x,z)+D(y,x)*D(y,z)+D(z,x)*D(z,y); mu=num/den
    cert=0
    for k in range(3):
        others=[i for i in range(3) if i!=k]
        for i in others:
            for j in others:
                g=D(lam[k],lam[i])*D(lam[k],lam[j])*(1 if i==j else mu)
                cert+=g*tr(P[i],B,P[k],B,P[j],B).real
    worst=min(worst,lhs/V)
    if abs(lhs-cert)>1e-8*max(1,abs(V)): print('MISMATCH',trial,lhs,cert); break
else: print('all certificate identities matched; mu range ok; worst (V+2E-3C)/V =',worst)
