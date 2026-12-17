"""Exact arithmetic-anchor checks for slices, affine masses and max amplitudes."""
from random import Random


def require(condition):
    if not condition:
        raise ValueError("arithmetic-anchor check failed")


def walsh(s, x):
    return (-1)**((s & x).bit_count() & 1)


Q = [48, 13, 13, 13, 14, 17, 20, 20]
P = [225] + [9] * 68 + [1] * 187


def slice_check():
    require(sum(a*a for a in Q) == 4096)
    count = 0
    for sign in range(256):
        v = [(-1)**((sign >> x) & 1) for x in range(8)]
        if abs(sum(v)) != 6:
            continue
        for s in range(1, 8):
            require(abs(sum(v[x]*walsh(s, x) for x in range(8))) == 2)
            count += 1
    return count


def affine_check():
    rng = Random(130914)
    checked = 0
    for m in range(1, 4):
        ambient = (8+3+10)*m
        for k in range(1, 7):
            S = 1 << k
            for _ in range(12):
                mass = [1] + [0]*(S-1)
                maxima = mass[:]
                denom = 1
                factors = [(P, 1024), ([x*x for x in Q], 4096), ([1]*1024, 1024)]
                for a, norm in factors*m:
                    rows = [rng.randrange(len(a)) for _ in range(k)]
                    hist = [0] * S
                    highest = [0] * S
                    for x, v in enumerate(a):
                        z = sum(((x & r).bit_count() & 1) << i for i, r in enumerate(rows))
                        hist[z] += v
                        highest[z] = max(highest[z], v)
                    mass = [sum(mass[y]*hist[y ^ z] for y in range(S)) for z in range(S)]
                    maxima = [max(maxima[y]*highest[y ^ z] for y in range(S)) for z in range(S)]
                    denom *= norm
                if not all(mass):
                    continue
                require(sum(mass) == denom)
                for v, heaviest in zip(mass, maxima):
                    require(v*v*2**(2*k-2) >= heaviest*denom)
                    require((v << (ambient+k-2)) % denom == 0)
                    checked += 2
    return checked


if __name__ == "__main__":
    print("Exact anchor slice and product-cell checks:", slice_check(), affine_check())
