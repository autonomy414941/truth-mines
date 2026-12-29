"""Exact arithmetic for the changes to estimates in bounded-kerr.md.

No PDE estimate or gluing theorem is tested here.
"""
from fractions import Fraction as F
from itertools import product


def require(ok, what):
    if not ok:
        raise AssertionError(what)


def margins(eta):
    alpha = eta/10000
    delta = eta/100
    e = delta/10
    nu = delta*10
    d = eta*200
    theta = F(".45")
    A, AH = F("1.36"), 1-eta
    p0, pH, pP = F(".64"), 1-eta/6, F("1.62")
    # Squared initial currents, unweighted auxiliary energy.
    require(min(1-p0, 1-pH, 3-pP, F(1)) > 2*alpha, 'initial integral')
    require((1-3*theta)/2 == F('-.175'), 'spacelike displacement')
    require(max(alpha, (e+delta*AH+1-AH)/2) < 2*eta, 'radial integration')
    require(theta < min(p0, pH), 'small cone interval')
    require(F(".52")+2*eta-1 < F("-.46"), 'inverse errors')
    # Weak exceptional range.
    q1, q2 = 1-theta+2*alpha*theta, theta+F(".021")
    require(-1+F(".3")+max(q1,q2) < F("-.149"), 'exceptional shell')
    require(9*d*nu < e/4 and 2*eta < theta, 'true directions')
    require(min(d, A-AH-7*d)*(theta-nu)/2 > 3*eta, 'outer gain')
    require(1 < A-7*d and pP-A == F(".26"), 'strong weight')
    q = e+delta*AH+nu*(1-AH)
    require(q == F(".011")*eta+F(".09")*eta**2, 'mixed kernel')
    require(q < F(".013")*eta < 1-pH, 'mixed margin')
    top = [-1+e+delta*AH+nu*(2-AH), 1-A+7*d+e+delta*AH+nu*(A-AH-7*d),
           -1+e+2*delta, -1+e+delta*(2-A)]
    require(max(top)+16*eta < -F(1,4), 'top summability')
    # Changing the loss to eta/10 fails at the weak initial current.
    require(pH - 1 + 2*(eta/10) > 0, 'negative control')


def branch_examples():
    # Use base-2 logarithms, so the input loss as small as 10^-40
    # needs no astronomical physical memory or restriction on the radius.
    cases = 0
    for n, p, q in product([12, 24, 40], [4, 13, 83], [8, 99, 1000]):
        alpha = F(1, 10**n)
        eps, B = -p, q
        change = (B-eps)/alpha
        for L in [0, change/3, change, change+1, 2*change, 10*change]:
            small = eps+alpha*L
            both = min(small, B)
            require(both <= B and both <= small, 'two branches')
            require((L <= change) == (small <= B), 'threshold')
            if L == 2*change:
                require(small > B, 'loss alone cannot prove a critical uniform bound')
            if L == 0:
                require(B > small, 'bound alone cannot give smallness')
            cases += 1
    print('PASS ', cases, 'two-branch comparisons across the change of scale')


def absorption():
    cases = 0
    for C, J in product([1, 10**3, 10**20], [1, 3, 33, 97]):
        a = [F(1, (2+4*C)**k) for k in range(J)]
        for k in range(J):
            require(C*sum(a[k+1:]) <= a[k]/4, 'prior block absorption')
        eps = min(a)/(4*sum(a))
        require(eps*sum(a) <= min(a)/4, 'same order absorption')
        cases += 1
    # Maximal simultaneous equalities with E=1, check the explicit bounds.
    for C, D, B in product([1, 2**40, 10**50], [0, 17, 3**89], [0, 19, 2**94]):
        eps0 = F(1, 8*(1+C))
        epsR = F(1, 4*(1+2*B+2*eps0*D))
        c = (eps0*D+B)/(1-eps0*(1+C))
        b = (eps0+1)/(1-eps0*(1+C))
        K = (epsR*b+1)/(1-epsR*(1+c))
        far = c*K+b
        acc = D*K+C*far+1
        require(K == epsR*(K+far)+1, 'compact equality')
        require(far == eps0*(far+acc)+B*K+1, 'far equality')
        require(far <= 2*(B+eps0*D)*K+2*(1+eps0), 'far absorption')
        require(0 < K <= 2*(1+2*epsR*(1+eps0)), 'compact absorption')
        cases += 1
    print('PASS ', cases, 'finite hierarchy and feedback absorption tests')


if __name__ == '__main__':
    for power in range(8, 101):
        margins(F(1, 10**power))
    print('PASS  93 rational exponent sets, including failure at a larger input loss')
    branch_examples()
    absorption()
