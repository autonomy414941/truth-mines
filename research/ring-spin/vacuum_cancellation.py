"""Exact interference for the common-plane coefficient in projected Ricci."""
from itertools import combinations
from resonance_polarization import frame, ricci_mixed, s, eq, eta, z
a={2:1,-1:1,3:1,-2:-s.Rational(9,25)}
out=1
q,U,H=frame(out,2)
terms=[]
for m,n in combinations(a,2):
    if m+n==out:
        k,X,F=frame(m,1)
        p,Y,G=frame(n,1)
        eq(q-k-p)
        R=a[m]*a[n]*ricci_mixed(k,F[0],p,G[0])
        c=s.Rational((m-n)**2,2)*a[m]*a[n]
        eq(U.T*eta*(R-c*H[0])*eta*U)
        assert c!=0
        terms.append(R)
        print(m,n,c)
assert len(terms)==2
eq(U.T*eta*sum(terms,z)*eta*U)
print("projected coefficient at (1,2) cancels")
