"""Outward interval verification for the fair-marginal Walsh l1 ball."""
from math import isqrt
S=10**20
K=512

def rat(a,b=1):
    return a*S//b, -((-a*S)//b)
def add(*terms):
    return sum(x[0] for x in terms),sum(x[1] for x in terms)
def sub(x,y):
    return x[0]-y[1], x[1]-y[0]
def mul(x,y):
    v=[a*b for a in x for b in y]
    return min(v)//S,-((-max(v))//S)
def div(x,y):
    if y[0]<=0: raise ValueError("nonpositive divisor")
    return mul(x,(S*S//y[1],-((-S*S)//y[0])))
def sqrt(x):
    if x[1]<0: raise ValueError("negative radical")
    return isqrt(max(x[0],0)*S),isqrt(x[1]*S)+1
def sq(x): return mul(x,x)
def cube(x): return mul(sq(x),x)
def min2(x,y): return min(x[0],y[0]),min(x[1],y[1])
def unit(i): return rat(i,K)[0],rat(i+1,K)[1]

# Rational enclosures of exact tilted moments.
s=sqrt(rat(6))
Z=add(rat(18),mul(rat(6),s))
A=div(rat(6),Z)
B=div(sub(mul(rat(2),s),rat(2)),Z) # magnitude
C=div(sub(mul(rat(6),s),rat(14)),Z)
b=rat(484,1000)
c=rat(242,1000)
if not (A[1]<rat(184,1000)[0]
        and sqrt(cube(A))[1]<rat(79,1000)[0]
        and div(B,A)[1]<b[0] and div(C,mul(b,A))[1]<c[0]
        and B[1]<c[0] and div(C,sq(A))[1]<rat(64,100)[0]
        and C[0]>0):
    raise RuntimeError("tilted moment enclosures")

# In the extra degree-three fraction y, the positive term has derivative
# no larger than this constant; the negative term has the stated slope.
positive_slope=div(mul(rat(16),sub(sq(rat(26,27)),sq(rat(8,9)))),rat(33,4))
negative_slope=mul(mul(rat(9),add(rat(1),sq(c))),sub(cube(b),mul(cube(b),sq(b))))
if positive_slope[1]>=negative_slope[0]:
    raise RuntimeError("degree-three monotonicity check failed")
N1=mul(rat(9),mul(cube(b),add(rat(1),sq(c))))
N2=mul(rat(6),cube(b))
N3=mul(rat(3,2),sq(sq(rat(64,100))))
xs=[]
for i in range(K):
    x=unit(i)
    q=sub(rat(1),x)
    uo,ue=sqrt(x),sqrt(q)
    base=mul(rat(4),sqrt(add(mul(sq(rat(8,9)),q),mul(sq(rat(26,27)),x))))
    xs.append((x,q,uo,ue,base))
least=S
for j in range(K):
    t=unit(j)
    E=mul(rat(184,1000),sub(rat(1),t))
    O=mul(rat(79,1000),t)
    eo=add(E,O)
    f=add(mul(rat(1,3),sub(rat(1),t)),div(t,mul(rat(3),sqrt(rat(3)))))
    for i,(x,q,uo,ue,base) in enumerate(xs):
        error=mul(rat(6),sqrt(add(sq(add(mul(E,ue),mul(O,uo))),
                                 sq(mul(rat(2),min2(mul(E,uo),mul(O,ue)))))))
        z=sub(base,add(error,mul(rat(4),sq(f)),cube(f)))
        if z[0]<=0:
            raise RuntimeError(("projection norm",i,j,z))
        positive=div(sq(z),add(rat(33,4),mul(rat(2),eo)))
        negative=add(mul(N1,x),
                     mul(N2,add(mul(E,q),mul(rat(3),min2(mul(E,x),mul(O,mul(ue,uo)))))),
                     mul(N3,sq(eo)))
        margin=positive[0]-negative[1]
        if margin<=0:
            raise RuntimeError(("nonpositive margin",i,j,margin))
        least=min(least,margin)
print(f"Certified {K*K} boxes; margin >= {least}/{S}")
