"""Closed endpoint extension of the signed periodic test. Use with wallgate.py and dependencies."""

import wallcert
from chairbound import verify, Q
from slanttrial import checks, gate, tiltplane, n, nu, v, comb
from qbbridge import R, q, I, lo, hi, G, wbar, certify

if not __debug__:
    raise RuntimeError("Use assertions")


def trial(left, right):
    assert 119600 <= left < right <= 120000
    a, H = R(left) / 100000, R(right) / 100000
    t = R(0)
    h = a + t
    x = q(h)
    D = (1 + 3 * I(h, 3) / I(h, 1)) / (16 * q(H + t)) - q(H + t) / 4
    L = tiltplane(h)
    f = 1 - 1 / L
    m = 2 * x + D * f
    Cstar = nu * 2 * x * x * (1 - f)
    assert m > R(".5714")
    M = n * m
    y = q(a)
    r = I(a, 3) / I(a, 1)
    r3 = I(a, 4) / I(a, 1)
    r4 = I(a, 5) / I(a, 1)
    J = 17184 / y**8 + 864 / (r * y**6)
    N = n * m * m
    Var = R(127)
    k = (191 * N - n * v + Var - Cstar) / 2
    assert k > 0 and D > 0
    A = 2 * n * m * (y**4 + 191 * k / J)
    B = 2 * y**6 * Cstar / nu - k / J
    assert B > 0 and A * D > B * nu * 2 * x * x
    two = 1 + y**4 * N + y**6 * Cstar**2 / nu + k * k / J
    # Three marked plaquettes
    p = 2 * I(h, 1) / h
    err = (4 * n) ** 3 / p**n
    assert err < R(".0001")
    T = n * v + M * M / n
    assert (3 - 9 / R(n)) * M * M > 3 * n * v
    y3 = (M**3 + 2 * M * Var - err - 3 * M * T - 6 * n * (n * G).sqrt() + 4 * M) / 6
    d = y * y / r
    assert d > 1 and y**3 / r3 < d**3 and y**4 / r4 < d**6
    b3 = 953792 + 197376 * d + 9600 * d * d + 1792 * d**3
    assert y3 > 0
    three = y3**2 * y**12 / b3
    # Fourth degree, omitting quadruples complementary to a pair on a cube
    # E Phi^2 S2 <= M^2 T + 4 M n sqrt(nG) + 4n^2 G
    # E Phi S3 >= 2 M^2 - 8n sqrt(nG)
    assert (4 - 24 / R(n)) * M**3 > 12 * n * v * M + 24 * n * (n * G).sqrt()
    y4 = (
        M**4
        - 6 * (M * M * T + 4 * M * n * (n * G).sqrt() + 4 * n * n * G)
        + 8 * (2 * M * M - 8 * n * (n * G).sqrt())
        - 6 * 16 * n
    ) / 24 - 16 * 960
    b4 = comb(n, 4) + (d**6 - 1) * nu * comb(n - 2, 2) / 6 + 2 * 64 * 10 * 186 * d**6
    assert y4 > 0
    four = y4**2 * y**16 / b4
    cost = (-48 * G * t**2).exp()
    V = cost * (two + three + four)
    return m, Cstar / nu, two, three, four, cost, V


lines = [
    [
        "0",
        ".8",
        "0.5593204026",
        "1.2521919650",
        "1.3075128299",
        "1.3766066265",
        "39.5418366290",
        "4.4245031261",
        "3.7310447766",
        "4.2023011555",
        "0.3469979886",
        "0.0220712383",
        "0.0000000000",
    ],
    [
        ".8",
        ".92",
        "0.5312397609",
        "1.2679683811",
        "1.3133482270",
        "1.3762687524",
        "39.7607445920",
        "4.3579883884",
        "3.7335557801",
        "4.4397221520",
        "0.3530148829",
        "0.0221249902",
        "0.0048788867",
    ],
    [
        ".92",
        ".97",
        "0.4774553388",
        "1.3114517573",
        "1.3268338144",
        "1.3755039106",
        "42.0800571739",
        "4.2137080440",
        "3.7392569437",
        "4.5486421225",
        "0.3675818026",
        "0.0222467754",
        "0.0110035038",
    ],
    [
        ".97",
        ".99",
        "0.4517653688",
        "1.3407694889",
        "1.3346574983",
        "1.3750701906",
        "43.6360551226",
        "4.1355323289",
        "3.7425004562",
        "4.6151994576",
        "0.3764934268",
        "0.0223159053",
        "0.0140673730",
    ],
    [
        ".99",
        ".999",
        "0.4409677003",
        "1.3558547177",
        "1.3382657031",
        "1.3748718170",
        "44.3565042077",
        "4.1007417829",
        "3.7439865201",
        "4.6512782240",
        "0.3807570855",
        "0.0223475408",
        "0.0154373535",
    ],
    [
        ".999",
        "1",
        "0.4362214094",
        "1.3633195617",
        "1.3399307544",
        "1.3747813046",
        "44.7632804055",
        "4.0849454042",
        "3.7446651033",
        "4.6526758737",
        "0.3827316641",
        "0.0223619789",
        "0.0158937137",
    ],
]


def endpoint():
    prev = wallcert.rows

    def rows(j):
        a, b, c, d, u = prev(j)
        assert j == 120
        a[0][0] = Q(".059167")
        a[0][1] = Q(".147178")
        return a, b, c, d, u

    try:
        wallcert.rows = rows
        assert wallcert.endpoint(120, lines) <= Q(".415283565509")
    finally:
        wallcert.rows = prev


def intervals():
    certify()
    checks()
    X = wbar / (1 - R(".51") / 8)
    assert R(".51") * X * X < R(".013") * wbar
    assert 1 + R(".0204") > R(".51") * (1 + (1 + X * X).sqrt())
    C, D = R(".344195507297"), R(".415283565509")
    k = 48 * G * (hi - lo) ** 2
    assert (D / C).log() > k
    a = 119500
    for H in [119700, 119800, 119920, 119970, 119990, 119998, 119999, 120000]:
        F = R("1.482309942") if a == 119500 else trial(a, H)[-1]
        if H == 120000:
            N = D
        else:
            u = (q(R(H) / 100000) / q(lo)).log() / (q(hi) / q(lo)).log()
            assert 0 < u < 1
            N = C * (u * (D / C).log() + k * u * (1 - u)).exp()
        p = ((N / F) ** 3).max(R(".02041"))
        w = p * (1 + R(".013") * (1 - p / wbar))
        print("strip", a, H, "F", round(float(F), 10), "w", w, flush=True)
        assert R(".0204") < p < w < R(".020780")
        a = H
    assert a == 120000
    gate(".020780", ".000190")


if __name__ == "__main__":
    verify()
    endpoint()
    intervals()
    print("PASS through 1.20")
