"""Numerical diagnostics for dyadic matching, with an independent inverse step.
No statement here estimates a Wilson step defect. Standard library.
"""
from math import exp, log, pi, sqrt

c = 11 / (3 * pi**2)
kappa = 51 / 121
s = c * log(2)
d = s * c * kappa

def check(ok):
    if not ok:
        raise ArithmeticError("orbit diagnostic failed")

def evolve(t, n):
    a, jac = t, 1.0
    for _ in range(n):
        jac *= 1 - d/(a*a)
        a += s + d/a
    return a, jac

def inverse(t, n):
    for _ in range(n):
        r = t - s
        t = (r + sqrt(r*r-4*d))/2
    return t

def run():
    L = 32
    for t in [1., 3., 7., 19.]:
        # The reference constant is a finite long-run approximation.
        N = 131072
        a, _ = evolve(t,N)
        x = log(L) + N*log(2)
        C = c*x+c*kappa*log(x)-a
        errs = []
        for n in (128,512,2048,8192,32768):
            x = log(L)+n*log(2)
            b, jac = evolve(t,n)
            # product(1-a_i) >= 1-sum(a_i) for 0 <= a_i < 1.
            check(1-d*(1/t**2 + 1/(s*t)) <= jac <= 1)
            matched = inverse(c*x+c*kappa*log(x)-C,n)
            check(abs(inverse(b,n)-t)<1.e-7)
            err = abs(matched-t)
            errs.append(err)
            if len(errs)>1:
                check(errs[-1] < 0.5*errs[-2])
            check(abs(c*x+c*kappa*log(x)-C-b) <= err + 1.e-7)
        print("start",int(t),"inverse errors",*[format(v,'.3g') for v in errs])
    # Stress the fallacy of inferring equality on nearby curves from
    # pointwise convergence. A unit spike centered at t+1/n retreats
    # from each fixed point, but is identically one on the moving curve.
    def spike(z, n):
        return exp(-n**4 * ((z-1.)-1./n)**2)
    for n in [16,32,64,128]:
        check(spike(1.,n)<1.e-80 and spike(1.+1/n,n)==1.)
        check(abs(spike(1.+1/n,n)-spike(1.+1/n,n+1))>.5)
    print("moving-spike negative control passed")
    print("ORBIT_DIAGNOSTICS_OK")

if __name__ == '__main__':
    run()
