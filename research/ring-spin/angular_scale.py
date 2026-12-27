"""Constants and sharp slab exponent in a normal energy comparison.
This checks model inequalities, not the existence of a black hole defect.
"""
from fractions import Fraction as Q
from math import log
from scipy.special import airye

r=Q(5,4)
theta=Q(6,5)
a=Q(49,200)
b=Q(1,500)
eps=Q(1,1000)
q=Q(999,1000)
phi=lambda x:a*x-b*x*x
assert theta**3 > r*r
assert a-2*b/theta>0 and b>0
assert r*q+phi(-1)>1+eps
assert 1/r+phi(1/theta)>1+eps
assert 2*q/r+phi(-1)>1+eps
print("strict comparison margins (target 1+1/1000)")
print(*(str(x) for x in (r*q+phi(-1),1/r+phi(1/theta),2*q/r+phi(-1))))

# Stationary Airy modes can be realized in linearized vacuum.
import sympy as S
s,x,u,v,t = coords = S.symbols("s x u v t",real=True)
g4=S.diag(1,1,s,0,0)
g4[2,3]=g4[3,2]=1
eta=S.Matrix((0,0,2,-1,1))
g=g4+eta*eta.T
G=g.inv()
assert G[4,4]==-3-s and g.det()==-1
Z=S.Matrix([0,0,1,-1,0])
assert (Z.T*g4*Z)[0]==s-2
M,U=S.symbols("M U",real=True)
k=S.Matrix([0,0,U,M,0])
assert S.expand((k.T*G*k)[0])==2*U*M-s*M**2
I=range(5)
gamma=[S.Matrix(5,5,lambda j,l:sum(G[i,p]*(
      S.diff(g[p,l],coords[j])+S.diff(g[p,j],coords[l])-S.diff(g[l,j],coords[p]))
      for p in I)/2) for i in I]
def R(i,l,j,h):
    return S.diff(gamma[i][h,l],coords[j])-S.diff(gamma[i][j,l],coords[h])+sum(
            gamma[i][j,p]*gamma[p][h,l]-gamma[i][h,p]*gamma[p][j,l] for p in I)
assert all(R(i,l,j,h)==0 for i in I for l in I for j in I for h in I)
assert all(gamma[i][j,h]==0 for i in I for j in I for h in (3,4))
# h=H phi. Parallel H, trace-reverse transversality on all stationary modes.
H=-g4+2*eta*eta.T
assert (G*(H-g*(G*H).trace()/2))[:4,:]==S.zeros(4,5)
assert H[4,4]==2
print("flat metric, stationary Lorenz gauge, parallel v and t directions verified")

# u''=m^2(d-s)u. Compare squared growth scale using the exact Airy solution.
# u(0)=exp(-L) at center, s=-d inward, s=d/theta outward.
# m can be an integer by choosing L and d along the sequence below.
for j in (1,2,4,8,16):
    d=Q(1,j*j)
    L=100*j
    m=24*j**4
    assert (m*d/2).denominator==1 and m*d/2<m
    assert Q(m,L)**2*d**3==Q(6,25)**2
    def logai(t):
        u=m**(2/3)*(float(d)-t)
        return log(airye(u)[0])-2*u**1.5/3
    scale=lambda t:1-(logai(t)-logai(0))/L
    inner,outer=scale(-float(d)),scale(float(d/theta))
    assert inner>r and outer>1/r
    print("m,L,d; normalized costs",m,L,str(d),f"{inner:.9f}",f"{outer:.9f}")

# The C-infinity countertest is a Fourier series. It supplies no field equation.
# a(m)=sqrt(m) gives summable cost powers. a(m)=m/log(m)^alpha
# gives j^(-2*alpha/3) on the geometric frequency scale m=e^j.
for a in (Q(1),Q(3,2),Q(2)):
    print("log exponent",a,"harmonic series exponent",a*Q(2,3))
