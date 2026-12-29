"""Sine peak .3195. Run beside radialgreen.py."""
from fractions import Fraction as F
from radialgreen import rows,cert
def need(z):
    if not z:raise ArithmeticError
m=F('.3195');k=2*m/3
c=F(281,200);h=F('.94758');q=F('.911')
need(h*h<1-m*m and h-m*m/(3*h)>q and q>4*m/c)
need(2*m/(10*c)>F('.045') and F(37,324)>F(1,20))
# Change only the price on z in the radial certificate.
B={a:r for a,j,r in rows()}
aux=[2*round(F(3*x+2*y,10)) for x,y in zip(B[F('.45')],B[F('.5')])]
kp=F(47,150)
d,count=cert(m,aux,k=kp)
s=kp-k
need(d>s>0 and d<F('.94279'))
print("modified upper",d,count)
# At v the risk function is convex. Replace sqrt by an upper tangent.
v=F('.756');h0=F('.97039')
# any positive tangent parameter, sqrt(a)<=h0/2+a/(2*h0)
a=1/(d-s*v)
# 1/(d-s*z) >= a + s*a*a*(z-v)
A=m*m/(2*h0)
B=s*a*a-k
C=a-s*a*a*v-h0/2-1/(2*h0)
need(C-B**2/(4*A)>F('.02206865'))
print("minimum >",int(10**8*(C-B**2/(4*A)))/10**8)
# variant uniform in imbalance
need(k>m*m/h and (F('.94759'))**2>1-m*m)
need(F('1.15027')+F('1.56')*F('.021')>F('.022')+k+F('.94759'))
