"""Bound the sharp 4D GN constant by shooting on two sides of the ground state.
The enclosed shot between them supplies the L2 LOWER bound. python-flint.
"""
from flint import ctx,arb as A
ctx.prec=170
X=A('8.67193429998')
Y=A('8.67193429999')
def initialize(a):
    # t=r^2/8, u=sum c_j t^j. |c_j|<=9*10^j
    c=[a];w=[]
    for i in range(139):
        w.append(sum(c[j]*c[i-j] for j in range(i+1)))
        c.append(2*(c[i]-w[-1])/((i+1)*(i+2)))
    t=A(1)/32
    # integral r^3 u^2 dr=32 integral t u^2 dt
    e=A(0,2**-205)
    u=sum(v*t**i for i,v in enumerate(c))+e
    d=4*sum(i*v*t**i for i,v in enumerate(c))+e
    # dt/dr = r/4 = 1/8, t=1/32, d/dr =4 t d/dt
    z=32*sum(v*t**(i+2)/(i+2)for i,v in enumerate(w))+e
    return u,d,z
M=68
def horner(v,h):
    s=A(0)
    for x in reversed(v):s=s*h+x
    return s+A(0,2**-115)
def step(r,h,u,d,g):
    # bounds on complex disk radius 4h. for r<=3 take |u|<11, |d|<40
    # for r>=3 take |u|<2, |d|<4
    if r<3:
        assert abs(u)<9 and abs(d)<20 and h==A(1)/128
    else:
        assert abs(u)<1 and abs(d)<1 and h==A(1)/32
    w=[A(0)]*3;U=[u];D=[d];G=[g];F=[]
    for i in range(M):
        w.append(sum(U[j]*U[i-j]for j in range(i+1)))
        F.append(U[i]-w[-1])
        # r d'=r (u-u^2)-3d
        D.append((r*F[i]+(F[i-1]if i else 0)-(i+3)*D[i])/((i+1)*r))
        U.append(D[i]/(i+1))
        G.append((r**3*w[-1]+3*r*r*w[-2]+3*r*w[-3]+w[-4])/(i+1))
    return tuple(horner(x,h)for x in [U,D,G])
def solve(a,end):
    r=A(1)/2
    u,d,g=initialize(a)
    while r<end:
        h=A(1)/(128 if r<3 else 32)
        u,d,g=step(r,h,u,d,g)
        r+=h
    print(r,u,d,g,flush=True)
    return u,d,g
if __name__=='__main__':
    low=solve(X,19)
    high=solve(Y,19)
    assert low[0]>0 and low[1]>0 and high[0]<0
    v=solve(X.union(Y),8)
    C=3/(2*(2*A.pi()**2*v[2]).sqrt())
    print('C upper via interval',C)
    assert C<A('0.074184')
