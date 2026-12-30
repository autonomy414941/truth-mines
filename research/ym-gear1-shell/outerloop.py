"""The conformal collar and both control geometries, exact fractions."""
from fractions import Fraction as Q
def need(q):
    if not q:raise ArithmeticError
def ceil(x):return -((-x.numerator)//x.denominator)
def lg(x):
    j=0
    while 2**j<x:j+=1
    return j
def verify():
    p=Q('3.14159');P=Q('3.14160')
    k=Q(51,121);a=11/(3*p**2)
    need(a*k<Q('.157') and 11/(6*p)<Q('.58357'))
    need(a*(1+k*Q('.694'))<Q('.481'))
    # |v| <= (pi alpha/2)/(1-alpha k/(2+u))
    height=lambda u:(11/(6*p))/(1-a*k/(2+Q(u)))
    need(height('-.481')<Q('.652'))
    need(height(0)<Q('.634') and height('.73')<Q('.620'))
    need(Q('.73')**2+Q('.652')**2<Q('.980')**2)
    need(Q('.73')**2+Q('.644')**2<Q('.974')**2)
    need(Q('.04')*(1/a-k/2)>k*Q('.652')**2/(2*3**2))
    # Horizontal and vertical sine minima at least 1/2. Last stretch costs at most 1/2.
    need(Q(1,6)<Q(5,22)<Q(10,22)<Q(5,6))
    need(Q(1,6)<Q(3,11)<Q(8,11)<Q(5,6))
    need(Q('.0024')/4>Q('.0003'))
    # Three systems. The five-dimensional strip here uses the action range alone.
    for D,height0 in [(4,'.644'),(4,'.549'),(5,'.314')]:
        N=12*4*(2*D-3)+6
        d=Q(1,10**8)
        need((2*d)**2+Q('.0025')**2<1/Q(N)**2)
        if D==5:need(10*Q(height0)<p)
    eta=Q(1,10**8)
    # w real part >= -eta, u <= 2e-8 implies |z|<.0025.
    z0=Q('.0024')
    need((2*eta/(11/(3*P**2))+eta)<k*z0**2/(2*(4+z0**2)))
    need(1/a-k>1 and (2*eta)**2+z0**2<Q('.0025')**2)
    need(2*sum((Q(1,3)**j)/j for j in range(1,14,2))>Q('.69314'))
    for x in ('2.48','8','18.5','19','57.5'):
        X=Q(x);D0=4*(X+3)
        T=(X-Q('.61'))/Q('.022')+Q('.632')/Q('.11')
        nbits=ceil(P*T/Q('.69314'))+lg((1+lg(400*D0))/Q('.0003'))
        print('X',x,'sufficient liminf pole fraction < 2^-',nbits)
if __name__=='__main__':verify()
