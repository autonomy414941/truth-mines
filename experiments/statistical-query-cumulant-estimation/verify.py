"""Exact finite checks for the statistical-query cumulant bounds."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def sign_factor(mask, width, root):
    """Multiply the Gaussian integers root + i*y_i before normalization."""
    a, b = 1, 0
    for j in range(width):
        y = 1 - 2 * ((mask >> j) & 1)
        a, b = root * a - y * b, y * a + root * b
    return F(b, 2 * root**width)


def walsh(values):
    coeff = list(values)
    stride = 1
    while stride < len(coeff):
        for start in range(0, len(coeff), 2 * stride):
            for j in range(start, start + stride):
                left, right = coeff[j], coeff[j + stride]
                coeff[j], coeff[j + stride] = left + right, left - right
        stride *= 2
    return [F(value, len(coeff)) for value in coeff]


def multiplier(k, root):
    if k % 2 == 0:
        return F(0)
    return F((-1)**((k - 1) // 2), 2 * root**k)


def check_fourier():
    for root in (1, 2, 3):
        width = root**2
        kernel = [sign_factor(i, width, root) for i in range(1 << width)]
        require(max(map(abs, kernel)) < 1, "bounded likelihood")
        require(walsh(kernel) == [multiplier(i.bit_count(), root)
                                  for i in range(1 << width)], "Walsh spectrum")
    width, root, order = 4, 2, 3
    block = [sign_factor(i, width, root) for i in range(1 << width)]
    kernel = [prod(block[(x >> (j * width)) & 15] for j in range(order))
              for x in range(1 << (width * order))]
    spec = walsh(kernel)
    for subset, coeff in enumerate(spec):
        counts = [((subset >> (width * j)) & 15).bit_count() for j in range(order)]
        require(coeff == prod(multiplier(k, root) for k in counts), "block multiplier")
    # A non-product query with cross-block dependence, compared in both domains.
    query = [int((x * 1741 % 4177) < 83) for x in range(len(kernel))]
    query_spec = walsh(query)
    for translate in (0, 7, 89, 1025, 2510, 4095):
        direct = sum(kernel[x ^ translate] for x, bit in enumerate(query) if bit) / len(query)
        transformed = sum(a*b*(-1)**((s & translate).bit_count())
                          for s, (a, b) in enumerate(zip(query_spec, spec)))
        require(direct == transformed, "null-query translation")
    # Reusing the same hidden block twice destroys the mean-zero property.
    require(sum(a*a for a in block) > 0, "repeated-block negative control")


def check_oracle_tolerance():
    # With one sign in each of three blocks the alternatives tilt by parity.
    outcomes = range(8)
    parity = [(-1)**i.bit_count() for i in outcomes]
    for direction in (-1, 1):
        mass = [F(1, 8) * (1 + direction * F(s, 32)) for s in parity]
        rejected = 0
        for event in range(256):
            selected = [i for i in outcomes if event & (1 << i)]
            null = F(len(selected), 8)
            alt = sum((mass[i] for i in selected), F(0))
            gap = abs(alt - null)
            require(gap**2 <= null * (1-null) / 1024, "centered-query correlation")
            for n in (16, 16384):
                legal = gap <= F(1, n) or n*gap**2 <= alt*(1-alt)
                if n == 16:
                    require(legal, "common oracle reply")
                elif not legal:
                    rejected += 1
        require(rejected > 0, "higher precision distinguishes parity")


def cumulants(raw):
    values = [F(0)]
    for n in range(1, len(raw)):
        values.append(raw[n] - sum(comb(n-1, j-1)*values[j]*raw[n-j]
                                   for j in range(1, n)))
    return values


def check_directional_signal():
    # Exact Gaussian-sign surrogate: absolute magnitudes are set to one.
    # Singletons then contribute 1/2, in place of E|G|/2 in the paper.
    for order in (3, 4, 5, 6):
        root, width = 2, 4
        atom = [(F(width - 2*i.bit_count(), root), sign_factor(i, width, root))
                for i in range(1 << width)]
        total = {F(0): F(1)}
        signed = dict(total)
        for _ in range(order):
            updated, weighted = {}, {}
            for old in total:
                for value, h in atom:
                    key = old + value
                    updated[key] = updated.get(key, 0) + total[old]/len(atom)
                    weighted[key] = weighted.get(key, 0) + signed[old]*h/len(atom)
            total, signed = updated, weighted
        eta = F(1, 4)
        null = [sum(mass*x**j for x, mass in total.items()) for j in range(order+1)]
        alt = [sum((mass + eta*signed[x])*x**j for x, mass in total.items())
               for j in range(order+1)]
        require(null[0] == alt[0] == 1 and null[:order] == alt[:order],
                "all lower directional moments")
        gap = cumulants(alt)[order] - cumulants(null)[order]
        require(gap == eta * F(factorial(order), 2**order), "directional cumulant signal")
        require(gap != eta * F(1, 2**order), "missing multinomial factor control")


def check_contraction():
    for ell in range(1, 25):
        for j in range(ell+1):
            require(comb(2*ell, 2*j) <= comb(ell, j)*(2*ell-1)**j,
                    "even-moment coefficient")
    require(comb(6, 2) > comb(3, 1)*4, "excess noise correlation control")
    # Sharp threshold between the multiplier and Cauchy-Schwarz branches.
    for root, order, s in product((1, 2, 3, 4), (3, 4, 5), range(2, 20, 2)):
        if s-1 <= root**2:
            for k in range(order, order*root**2+1, 2):
                ratio = F(s-1, root**2)
                require(ratio**k <= ratio**order, "weighted Fourier contraction")


def scalar_bounds(atoms, n):
    """Compute the clipped mean from exact expectations at square precision."""
    from math import isqrt
    root = isqrt(n)
    require(root**2 == n, "square precision in rational check")
    L = (root - 1).bit_length()
    central, fourth = F(0), sum(w*abs(y)**4 for y, w in atoms)
    for sign in (1, -1):
        for scale, offset in [(1, 0)] + [(2**l, 2**l) for l in range(L)]:
            def query(y):
                return min(F(1), max(F(0), (sign*y-offset)/scale))
            a = sum(w*query(y) for y, w in atoms)
            if offset:
                require(a*offset**4 <= fourth, "layer tail bound")
            central += sign*scale*a
    expected = sum(w*y for y, w in atoms)
    require(abs(central-expected) <= fourth/F(2**(3*L)), "dyadic clipping bias")
    return central


def check_recovery():
    atoms = [(F(-9, 4), F(1, 4)), (F(3, 4), F(1, 2)), (F(7), F(1, 4))]
    for n in (1, 4, 9, 25, 64, 169):
        scalar_bounds(atoms, n)
    require(scalar_bounds(atoms, 4) != sum(y*w for y, w in atoms),
            "clipping induces genuine bias")
    # A concrete rational block dictionary and a rank-one test tensor.
    # Each two-dimensional block has the signed coordinate basis as its net
    # for support >= 1/2.  The Euclidean/atomic norm ratio grows across blocks.
    for blocks in range(1, 9):
        x = [(-1)**j * (1+j%3) for j in range(2*blocks)]
        require(sum(map(abs, x))**2 <= 4*blocks*sum(v*v for v in x),
                "absolute convex hull norming inequality")
    spread = [1] * 8
    require(sum(map(abs, spread))**2 > 4*sum(x*x for x in spread),
            "omitting the number of blocks fails")


if __name__ == "__main__":
    check_fourier()
    check_oracle_tolerance()
    check_directional_signal()
    check_contraction()
    check_recovery()
    print("PASS: Walsh spectrum, translations and oracle tolerances; cumulants through order six;")
    print("even-moment contraction; dyadic means and block norming; negative controls.")
