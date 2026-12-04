"""Check curvature on exact product matrices and the two-column zero-entry path."""
from fractions import Fraction as F
from itertools import product


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def transpose(a):
    return list(zip(*a))


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in transpose(b)]
            for row in a]


def tensor(a, b):
    return [[x*y for x in left for y in right] for left in a for right in b]


def entries(a):
    return (x for row in a for x in row)


def sign(x):
    return (x > 0) - (x < 0)


def product_curvature(z):
    # C=iJ. For z=-1 take D=-iM, for z=1 take D=M. In both cases
    # B is either the real matrix T below or iT.
    u = [[F(3, 5), F(4, 5)], [-F(4, 5), F(3, 5)]]
    labels = list(product(range(2), repeat=2))
    h = [[F((-1)**(a*c+b*d) * z**(b*c), 2) for c, d in labels]
         for a, b in labels]
    masked = [[x * (-1)**(a+d) * (b == c) for x, (c, d) in zip(row, labels)]
              for row, (a, b) in zip(h, labels)]
    m = multiply(transpose(h), masked)
    t = tensor([[0, 1], [-1, 0]], m)
    w = tensor(u, h)
    wt = multiply(w, t)
    wtt = multiply(wt, t)
    real = z == -1
    square_term = sum(y*y / abs(x) for x, y in zip(entries(w), entries(wt))) if real else 0
    acceleration = sum(sign(x) * y for x, y in zip(entries(w), entries(wtt)))
    return square_term - acceleration if real else square_term + acceleration


require(product_curvature(-1) == F(14, 15), "aligned positive curvature")
require(product_curvature(1) == -F(56, 5), "perpendicular negative curvature")

for k in (4, 16, 64):
    t = F(1, 2**k)
    cosine = (1-t*t)/(1+t*t)
    sine = 2*t/(1+t*t)
    require(cosine*cosine+sine*sine == 1, "unitary column rotation")
    require(2*(cosine+sine) > 2, "identity with zeros gains to first order")
    require(2*(cosine**4+sine**4) < 2, "identity loses quartic energy")
    require(2*cosine < 2, "normalized energy ratio decreases from a flat two-column seed")

require(64*(1-F(22, 7)**2/(8*368**2)) > F("63.999414"), "large Fourier cutoff")
print("Exact curvatures 14/15 and -56/5; three rational rotations and cutoff passed.")


def check_walsh_blocks(size):
    # Omit 1/sqrt(size) and the common phase i of the skew basis vectors.
    h = [[(-1)**((i & j).bit_count()) for j in range(size)] for i in range(size)]
    images = []
    for k in range(size):
        for l in range(k, size):
            for flip in ([1] if k == l else [1, -1]):
                rows = [[0] * size for _ in range(size)]
                for i in range(size):
                    rows[i][l] = h[i][k] * h[i][l]
                    if k != l:
                        rows[i][k] = flip * h[i][l] * h[i][k]
                images.append((list(entries(rows)), size if k == l else 2*size))
    require(len(images) == size**2, "Hermitian generator count")
    for j, (v, norm) in enumerate(images):
        for k, (w, _) in enumerate(images[:j+1]):
            require(sum(a*b for a, b in zip(v, w)) == (norm if k == j else 0),
                    "real dephased Walsh images are orthogonal")


for size in (2, 4, 8):
    check_walsh_blocks(size)
print("Complete real and imaginary block orthogonality at Walsh orders 2, 4 and 8.")
