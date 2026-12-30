"""Use the centered chair table, retaining uncentered upper bounds
for the Hilbert-Schmidt maps. Inputs from the spatial estimates through XXXVII."""

from chairgram import Q, root, cb, check, rat, analyze


def cost(third, old):
    if old:
        z = H = Q("6.8699" if third else "5.3654")
        R, r, K, u = map(Q, ("1.29794", ".0199824", "6.24130", ".0087872"))
        g, G, mr = map(Q, ("1", "1.08456", "7.14788"))
        Y, W = Q(".007257"), Q(".21122")
        L = 1
        x = Q(".2834782")
        M, m = 2 * x, 2 * x * x

        def s(v):
            return root(v) - Q(1, 10**12)

        def cr(v):
            return cb(v) - Q(8, 10**12)
    else:
        z = Q("6.4074" if third else "3.88301")
        H = Q("6.86993" if third else "5.36544")
        R, r, K, u = map(Q, ("1.288291", ".018462", "6.242", ".007219"))
        g, G, mr = map(Q, ("1.000006", "1.08457", "7.148"))
        Y, W = Q(".0072571"), Q(".044523")
        L = 1 + 64 * Q(".281366") ** 6
        x = Q(".2834783")
        M, m = 2 * x + 2 * x**15 / (1 - x**15), 2 * x * x + 2 * x**14 / (1 - x**14)
        s, cr = root, cb
    V = Q(256, 3)
    zeta = (x**4 * M * s(16 * g) + x**6 * m * s(32 * mr) + u) / (L * (1 - r))
    d = K * (r**2 * (R - 1 + 2 * s(R - 1)) + r**4 * (R - 1))
    y = R + K * (r + 2 * r**2) + 3 * d
    b = cr(Q(16)) if third else Q(1)
    p = zeta * s((2 if old else 1) * K * H)
    p += x * x * zeta * s(64 * ((2 + M * M / 2) ** 2 + (2 * M) ** 2 / 3))
    p += x * x * s(4 * (M * M / 4 + Q(1, 3)) * g * b)
    p += 2 * x**4 * G * s(V) + 2 * s(V * Y * W)
    p /= L
    v = 3 * (cr(Q(4)) if third else 1) * (y * z / L + 2 * p * p)
    if old and third:
        v = min(v, 6 * cr(Q(4)) * (R + K * r + d) * H)
    print("price", old, third, *[round(float(t), 8) for t in (zeta, p, v)])
    return v


def verify():
    v, w = analyze()
    check(v < Q("3.88301") and w < Q("6.4074"), "centered")
    x = rat(Q("1.2"), 1)[1]
    s = rat(Q("1.2"), 2)[1] / x
    a, b = Q("1.02"), Q("1.06")
    y = (
        x**6 * (1 + x * x * a * s / (3 * a - 4 * s))
        + x**10 * b * (192 * (2 * x) ** 2 + 6 * s * s / (3 * b - 4 * s * s))
    ) / Q(".96")
    check(0 < s < Q(".75") and y > Q(".00087221"), "six-strand coefficient")
    for i, h in enumerate([Q(".07030706"), Q(".16032936")]):
        z = cost(i, True)
        p = cost(i, False)
        cap = h - y * (z - p)
        print("new", i, float(cap), flush=True)
        check(cap < Q(".147178" if i else ".059167"), "replaced sector")


if __name__ == "__main__":
    verify()
