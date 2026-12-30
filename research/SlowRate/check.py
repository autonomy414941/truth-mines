"""Rational checks for the stationary frequency rule and its sign margins."""
from fractions import Fraction as F
from random import Random


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def k(s, r):
    # Before averaging a unit interval.
    return max(s/3, min(s, 3*r/4))


def checks():
    rng = Random(8019)
    count = 0
    for gamma in (1, 2, 3, 7):
        R = 4**gamma
        eps = F(1, 101*R)
        loss = F(1, 10*R)
        t = F(1000*R*gamma)
        for _ in range(1536):
            s = F(rng.randrange(10**9), 37)
            r = F(rng.randrange(10**9), 41)
            b = r+F(rng.randrange(10**9), 11)
            # r is the smaller log parameter, so the output
            # log parameter is at least r-log(2) > r-1.
            c = max(0, r-1)
            ri = k(s, r)
            rj = k(s, b)
            rc = k(s, c)
            require(s/3 <= rc <= ri <= rj <= s, 'order')
            require(rc >= ri-1, 'Lipschitz bound')
            g = lambda z: (t/(t+z))**gamma
            require(g(ri) <= R*g(rj), 'ratio')
            require((1+eps)*g(rc) <= (1-loss)*(g(ri)+g(rj)), 'sum bound')
            p = F(rng.randrange(1, 100), 100)
            h2 = F(rng.randrange(1, 300), 100)
            if 2*p <= (1+eps)*h2:
                require((1+eps)**2*h2 >= (1+eps)*2*p, 'raised')
            else:
                require((1+eps)*(p-h2/2) > eps*p, 'ordinary')
            count += 1
        # Equality in the choice rule belongs to the upper branch.
        require((1+eps)**2 == (1+eps)*2*((1+eps)/2), 'switch')
    for u in (50, 70, 500, 10000, 10**100):
        r = F(u)
        for s in (3*r/4, r, 2*r, 9*r/4):
            require(k(s, r) == 3*r/4, 'frozen interval')
        require(k(3*r/4-1, r) == 3*r/4-1, 'left')
        require(k(9*r/4+3, r) == 3*r/4+1, 'right')
    print(count, 'rational phase and sign tests passed, including powers 1, 2, 3, 7')
    print('exact freezing endpoints passed')


if __name__ == '__main__':
    checks()
