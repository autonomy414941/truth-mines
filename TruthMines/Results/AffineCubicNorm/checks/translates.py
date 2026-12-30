"""Count degree-f monic coefficient lists admitting no irreducible completion.

Pass to depressed polynomials for p not dividing f, and group by the action
P(X) -> P(tX)/t^f. Only the constant coefficient is left unspecified.
"""

from itertools import product


def remainder(a, b, p):
    t = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = t*a[-1] % p
        d = len(a)-len(b)
        for i, v in enumerate(b):
            a[d+i] = (a[d+i]-c*v) % p
        while a and not a[-1]:
            a.pop()
    return a


def coprime(a, b, p):
    while b:
        a, b = b, remainder(a, b, p)
    return len(a) == 1


def mul(a, b, f, p):
    z = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            z[i+j] += u*v
    z = [u % p for u in z]
    while z and not z[-1]:
        z.pop()
    return remainder(z, f, p)


def irreducible(f, p):
    # A reducible polynomial has a factor of degree <= floor(deg(f)/2).
    if not f[0]:
        return False
    z = [0, 1]
    for _ in range((len(f)-1)//2):
        u, n = [1], p
        while n:
            if n % 2:
                u = mul(u, z, f, p)
            n //= 2
            if n:
                z = mul(z, z, f, p)
        z = u
        a = z+[0]*max(0, 2-len(z))
        a[1] = (a[1]-1) % p
        while a and not a[-1]:
            a.pop()
        if not coprime(list(f), a, p):
            return False
    return True


def count(p, degree):
    skip = 0 if degree % p == 0 else 1
    factors = [tuple(pow(t, i, p) for i in range(1+skip, degree))
               for t in range(1, p)]
    seen, missing = set(), 0
    for coeffs in product(range(p), repeat=degree-1-skip):
        if coeffs in seen:
            continue
        orbit = {tuple(a*b % p for a, b in zip(coeffs, f)) for f in factors}
        seen.update(orbit)
        tail = list(reversed(coeffs))+[0]*skip+[1]
        if not any(irreducible([c]+tail, p) for c in range(1, p)):
            missing += len(orbit)*p**skip
    assert len(seen) == p**(degree-1-skip)
    print(f"f={degree}, p={p}: {missing} missing regular lists of {p**(degree-1)}")
    return missing


if __name__ == "__main__":
    expected = {
        3: {2: 2, 3: 2, 5: 5, 7: 0},
        4: {2: 5, 3: 9, 5: 20, 7: 21, 11: 11, 13: 52, 17: 0, 19: 19, 29: 0},
        5: {11: 715, 31: 0, 41: 0, 61: 0},
        6: {7: 3738, 13: 26481},
    }
    for degree, cases in expected.items():
        for prime, missing in cases.items():
            actual = count(prime, degree)
            assert actual == missing
