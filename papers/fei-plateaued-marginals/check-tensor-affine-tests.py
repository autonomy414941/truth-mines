"""Exact tensor-affine tests on a finite rational-square fixture."""
from random import Random


def require(condition):
    if not condition:
        raise ValueError("tensor affine check failed")


def syndrome(x, rows):
    return sum(((x & row).bit_count() & 1) << i for i, row in enumerate(rows))


def verify():
    n, den = 8, 1024
    nums = [225] + [9] * 68 + [1] * 187
    require(len(nums) == 1 << n and sum(nums) == den)
    require(all(sum(v * (-1)**((x & s).bit_count() & 1)
                    for x, v in enumerate(nums)) >= 0 for s in range(1 << n)))
    # Uniform component 1/4, max nonzero amplitude 3/32.
    require(FLOOR == min(nums) and (1 << n) * FLOOR >= 2 * 3 * (1 << 5))
    rng = Random(394108)
    checks = 0
    for m in range(1, 5):
        for k in range(1, 7):
            for _ in range(20):
                rows = [[rng.randrange(1 << n) for j in range(k)] for i in range(m)]
                limits = 1 << k
                mass = [1] + [0] * (limits-1)
                maxima = mass[:]
                for block in rows:
                    hist = [0] * limits
                    best = [0] * limits
                    for x, v in enumerate(nums):
                        y = syndrome(x, block)
                        hist[y] += v
                        best[y] = max(best[y], v)
                    mass = [sum(mass[s] * hist[z ^ s] for s in range(limits)) for z in range(limits)]
                    maxima = [max(maxima[s] * best[z ^ s] for s in range(limits)) for z in range(limits)]
                if not all(mass):
                    continue  # Exclude dependent equations.
                denom = den**m
                require(sum(mass) == denom)
                for v, highest in zip(mass, maxima):
                    require(v*v*2**(2*k-2) >= highest*denom)
                    require((v << (n*m+k-2)) % denom == 0)
                    checks += 2
    return checks


def lattice_check():
    """Finite specialization to equal independent rows; entirely integer."""
    checks = 0
    for exponent in (8, 10, 12):
        r, root = 1 << exponent, 1 << (exponent//2)
        for m in range(1, exponent//4 + 1):
            weight, total = 1, 0
            scale, spacing = 1 << (m-1), root
            for j in range(r+1):
                scaled_value = (r - 2*j) * scale
                residue = scaled_value % spacing
                if 16 * min(residue, spacing-residue) <= spacing:
                    total += weight
                if j < r:
                    weight = weight * (r-j) // (j+1)
            require(total < 1 << (r-1))
            checks += 1
    return checks


FLOOR = 1
if __name__ == "__main__":
    print("Exact affine mass and granularity checks:", verify())
    print("Exact binomial lattice checks:", lattice_check())
