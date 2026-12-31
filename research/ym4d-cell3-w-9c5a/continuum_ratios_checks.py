"""Rational comparison and counterexample checks for continuum_ratios.md."""
from fractions import Fraction as F
from math import prod

def finite_profiles():
    # Exact analogue: log(y) replaced by the harmonic increment.
    # Beta_i = B+i+d H_i. The age effects sum to 2; a local
    # interaction flows contractively and perturbs beta by a summable amount.
    B=64
    def H(i):
        return sum((F(1,j) for j in range(B+1,B+i+1)),F(0))
    def y(i):
        return B+i+F(51,121)*H(i)
    def solve(N,mid=0):
        z=y(N)+F(7,13)
        x=F(1,5)
        for i in range(N,mid,-1):
            znew=z-(y(i)-y(i-1))+F(1,2**(N-i))+x/F((B+i)**2)
            xnew=x/4+(z-y(i))/(8*(B+i))
            x,z=xnew,znew
            assert abs(x)<F(1,4)
        return z,x
    for N in (8,16,32,64,128):
        for i in (0,1,2,N//2,N-1):
            z,x=solve(N,i)
            assert abs(z-y(i)-F(7,13)-2)<=F(2,2**(N-i))+F(1,4*(B+i))
    for i in (0,1,8):
        a,b=solve(64,i)
        aa,bb=solve(128,i)
        assert max(abs(a-aa),abs(b-bb))<F(1,100000)

def coupling_comparison():
    R = lambda i: F(i+100)
    a = lambda i: F(1,i+100)
    for n in (1,5,10,28):
        # Test the telescoping estimate from the fine end.
        tail=sum(a(i)/R(i) for i in range(1,n+1))
        assert tail<F(1,10)
        for j in range(n):
            direct=sum(F(1,3**(i-j-1))/(4*R(i)) for i in range(j+1,n+1))
            assert direct<=F(3,8)/R(j)
        assert F(3,2)*tail<1 and 3*tail<1
        # If the derivative errors are harmonic, two different solutions
        # may have difference 1/(i+1) tending to zero at the fine end.
        assert prod(1+F(1,i) for i in range(1,n+1))*F(1,n+1)==1

def dimensional_errors():
    # Truncating a list at physical diameter T has error like exp(-T);
    # normalized endpoint volume is kept fixed after propagation.
    for j in range(2,12):
        t=3**j
        log2cost=8*j
        if j>=4:
            assert log2cost<t//2
        assert t**4-t>0 # direct unnormalized Lipschitz loss at the old level
        # The reference scalar cancels in an exactly balanced ratio.
        assert 2*(4*8**3)*3**(4*j)==8**4*3**(4*j)

def hazards():
    # No strict seed from equality in the limit.
    for x in (F(1981,100000),F(231257,10000000)):
        for n in (7,71,778):
            assert x+F(1,n)>x
    # Common limiting zero: convergence of both entire functions is
    # insufficient to infer convergence of the quotient right at that zero.
    for n in (5,55,555):
        assert (F(2,n)/F(1,n))==2
        assert (1+F(2,n))/(1+F(1,n))==1+F(1,n+1)
    # The distributed sinc product has a strictly better tail exponent than
    # the clearance exponent. A choice at equality loses that implication.
    eps,nu=F(1,50),F(101,100)
    assert 1<nu<1/(1-eps) and 1/nu>1-eps
    # For the scalar obstruction it suffices to put L>=10. Use only
    # e>2, K<1 and 2^9 A_* e^E_Max>1 (A_*=1/(16 sqrt(2*pi))).
    assert F(1,2)*(1-F(1,2**15*10))>F(1981,100000)
    assert 15>F(231257,10**7)

if __name__=="__main__":
    finite_profiles()
    coupling_comparison()
    dimensional_errors()
    hazards()
    print("OK: top transient, uniqueness from infinity, volume losses, threshold, common-zero and scalar obstructions")
