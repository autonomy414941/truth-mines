"""Interval certificates for the order-16 chain in Banica's Section 10."""
from flint import acb, arb, arb_mat, ctx

ctx.prec = 160
N = 16
SEED = """
0 6.240306560271 2.868822117139 2.389181994234
0.732512772865 4.623096445795 4.554149641546 5.351695847842
5.389932745529 3.194231298411 4.386957422709 5.151415954210
2.131057143608 5.024113455286 1.946536126847 5.434630538975
""".split()
MULTIPLIER = [13, -42, 26, -16, -6, 0, 50, -21, 1, -11, -29, 30, -16, 12, -26, 35]


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def root(k):
    return roots[k % N]


def positive_pivots(matrix):
    """Eliminate symmetric leading pivots; each exact Schur complement is enclosed."""
    for j in range(matrix.nrows()):
        pivot = matrix[j, j]
        require(pivot > 0, f"Schur pivot {j} not positive: {pivot}")
        for i in range(j + 1, matrix.nrows()):
            factor = matrix[i, j] / pivot
            for k in range(j + 1, i + 1):
                matrix[i, k] -= factor * matrix[k, j]


def check_quadrature_block(h):
    """Certify strict negativity at phase pi/2 on a Fourier-difference subspace."""
    generators = []
    penalties = []
    for k in range(N // 2 if 2*h == N else N):
        l = (k+h) % N
        for c in ([1] if h == 0 else [1, acb(0, 1)]):
            column = []
            for i in range(N):
                for j in range(N):
                    # Physical entry (i,i+j) of UC, times the conjugate seed phase.
                    v = polar[k]*c*root((k-l)*i-l*j)
                    if h:
                        v += polar[l]*acb(c).conjugate()*root((l-k)*i-k*j)
                    column.append((v*phase[j].conjugate()).imag / N)
            generators.append(column)
            penalties.append(abs(spectrum[k]) + (abs(spectrum[l]) if h else 0))
    y = arb_mat(generators)
    weighted = arb_mat([[v / radius[t % N] for t, v in enumerate(row)]
                        for row in generators])
    gram = -(weighted*y.transpose())
    for i, cost in enumerate(penalties):
        basis_norm_squared = 2 if h else 1
        gram[i, i] += cost - basis_norm_squared * arb(3)/2000
    positive_pivots(gram)
    return len(generators)


roots = [acb(0, 2*arb.pi()*k/N).exp() for k in range(N)]
angles = [arb(0)] + [arb(t, "1e-11") for t in SEED[1:]]
phase = [acb(0, angle).exp() for angle in angles]
spectrum = [sum(phase[j]*root(j*k) for j in range(N)) for k in range(N)]
polar = [v / abs(v) for v in spectrum]
gamma = [sum(polar[k]*root(-j*k) for k in range(N))/N for j in range(N)]
radius = [abs(v) for v in gamma]
require(all(r > 0 for r in radius), "positive entry moduli")
energy = N * sum(radius)
require(energy < arb(63999414)/1000000, "Fourier cutoff energy bound")
for j in range(N):
    possible_phase = gamma[j] / radius[j]
    require(possible_phase.overlaps(phase[j]), "phase of inverse polar transform")
print("Seed entrywise energy", energy)

v = [sum(MULTIPLIER[k]*polar[k]*root(-j*k) for k in range(N))
     * phase[j].conjugate()/N for j in range(N)]
penalty = sum(c*c*abs(a) for c, a in zip(MULTIPLIER, spectrum))
omega = acb(-1, arb(3).sqrt())/2
for label, eta, lo, hi in [("selected", omega, 12, 13),
                           ("real", acb(1), -100000, 0),
                           ("imaginary", acb(0, 1), -100000, 0)]:
    q = N*sum((eta*x).real**2/r for x, r in zip(v, radius)) - penalty
    require(lo < q and q < hi, f"{label} normalized curvature: {q}")
    print(f"{label} normalized curvature in ({lo}, {hi}): {q}")

dimensions = [check_quadrature_block(h) for h in range(N//2 + 1)]
require(sum(dimensions) == N*N, "Fourier block dimensions")
print("Quadrature below -3/2000 times squared HS norm, block dimensions", dimensions)
