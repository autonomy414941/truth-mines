"""Radial envelope and imbalance. Run beside radialgreen.py, standard library."""
from fractions import Fraction as F
from radialgreen import rows,cert
def need(ok):
    if not ok:raise ArithmeticError
def lines(m,n=20,sub=2):
    entries=list(rows())
    prev_x=prev_y=F(0)
    forms=[]
    for j in range(1,n+1):
        s=F(j,n)
        _,_,b=min(entries,key=lambda r:abs(r[0]-m/s))
        q=[sub*round(u*s/sub) for u in b]
        d,count=cert(m*s,q,k=2*m/3,cap=s*s,sub=sub)
        x=s*s
        y=x/d
        slope=(y-prev_y)/(x-prev_x)
        forms.append((slope,y-slope*x))
        prev_x=x;prev_y=y
    return forms
def quad(A,B,C):
    # minimum on [0,1/2]
    return min(C,C+B/2+A/4,C-B*B/(4*A) if A>0 and -A<B<0 else C)
def profile(forms,a,d,l):
    v=w=F(10)
    for i,h in forms:
        for j,k in forms:
            t=h+k+i-a
            v=min(v,quad(d*l,j-i-d*l,t))
            w=min(w,quad(d*(i+j),j-i-d*(i+j),t))
    return v,w
def test(m,a,d,l):
    m,a,d,l=map(F,[m,a,d,l])
    v,w=profile(lines(m),a,d,l)
    z=F(74,81)
    need(a>0 and 0<d<1 and v>0 and w>0)
    need(3*l/4>=a*z/(2*(1-z*d/4)))
    print(m,a,d,l,'margins > 1e-8 times',int(v*10**8)-1,int(w*10**8)-1)
if __name__=="__main__":
    test('0.0685','1.30622','0.902','2.27')
    test('0.1','1.28522','0.876','2.24')
    test('0.15','1.25293','0.837','2.19')
    test('0.2','1.22148','0.793','2.16')
    test('0.25','1.19098','0.748','2.13')
    test('0.28','1.17321','0.722','2.11')
    test('0.315397','1.15263','0.692','2.09')
    test('0.3195','1.15027','0.688','2.08')
    test('0.33','1.14427','0.679','2.08')
    test('0.39217','1.10951','0.627','2.04')
    test('0.4','1.10522','0.621','2.03')
    test('0.45','1.07838','0.58','2.0')
    test('0.5','1.05235','0.542','1.96')
    test('0.55','1.02715','0.507','1.92')
    test('0.6','1.00272','0.473','1.89')
    test('0.605','1.00032','0.47','1.88')
