"""Mixed fourth moment on the doubled four-plane cycle, in rational upper arithmetic."""

from fractions import Fraction as Q
from math import prod, factorial, isqrt
from itertools import product
from functools import lru_cache

den = 10**12


def high(x):
    return Q(-((-x * den) // 1), den)


def rt(x):
    return Q(1 + isqrt(int(x * den**2)), den)


def trace(f, n, kops, S, M, R, r, V):
    # f_i and n_i bound |<Psi,F^i Psi>| and ||F^i Psi||^2.
    # A, C: first insertions, B: same-link residual
    A, B = kops
    key = {"J": 1, "Q": r, "A": A, "C": A, "B": B}
    costs = {"A": A / 2, "B": (B - Q(4, 3) * V * V * A) / 2}
    assert min(costs.values()) > 0

    # Interval midpoint contraction for a path with endpoints Psi
    @lru_cache(None)
    def path(v, e):
        if not e:
            return f[v[0]]
        if (v[0] == 0 and e[0] == "Q") or (v[-1] == 0 and e[-1] == "Q"):
            return Q(0)
        b = (
            rt(n[v[0]] * n[v[-1]])
            * (16 * (4 + V**2)) ** sum(v[1:-1])
            * prod(key[t] for t in e)
        )
        for i, t in enumerate(e):
            if t in costs:
                c = costs[t]
                base = path(v[:i] + (v[i] + v[i + 1],) + v[i + 2 :], e[:i] + e[i + 1 :])
                # isolate the t-th operator while taking simple bounds on others
                other = (
                    rt(n[v[0]] * n[v[-1]])
                    * (16 * (4 + V**2)) ** sum(v[1:-1])
                    * prod(key[u] for u in e)
                )
                b = min(b, c * base + (key[t] - c) * other / key[t])
        return high(b)

    @lru_cache(None)
    def ring(v, e):
        if "P" in e:
            start = e.index("P")
            x = v[start + 1 :] + v[: start + 1]
            t = e[start + 1 :] + e[: start + 1]
            run = 0
            total = Q(1)
            for i, j in enumerate(t):
                if j == "P":
                    total *= path(x[run : i + 1], t[run:i])
                    run = i + 1
            return high(
                min(
                    [total]
                    + [
                        sum(ring(v, e[:i] + s + e[i + 1 :]) for s in "PQ")
                        for i, j in enumerate(e)
                        if j == "J"
                    ]
                )
            )
        bounds = []
        for choice in product((0, 1), repeat=len(e)):
            powers = [0] * len(e)
            for i, k in enumerate(v):
                powers[i - choice[i]] += k
            if any(k and t not in "JQ" for k, t in zip(powers, e)):
                continue
            mandatory = prod(R * rt(M[2 * k]) for k in powers if k)
            hs = max(0, 2 - sum(k > 0 for k in powers))
            free = sorted(key[t] for t, k in zip(e, powers) if not k and t in "JQ")
            assert len(free) >= hs
            bounds.append(
                mandatory
                * R**hs
                * prod(free[: len(free) - hs])
                * prod(key[t] for t in e if t not in "JQ")
            )
        if not bounds:
            assert e in ("AAJJ", "CCJJ") and v[1] and sum(v) == 2
            # one or two powers at the junction of adjacent marks
            z = min(S * S * M[2], rt(M[4]) * A * S)
            return high(R**2 * (z if v[1] == 2 else A * rt(z * M[2])))
        for i, t in enumerate(e):
            if t == "J":
                bounds.append(sum(ring(v, e[:i] + s + e[i + 1 :]) for s in "PQ"))
        return high(min(bounds))

    def total(k, e):
        return high(
            sum(
                factorial(k) // prod(map(factorial, v)) * ring(v, e)
                for v in product(range(k + 1), repeat=4)
                if sum(v) == k
            )
        )

    fourth = total(4, "JJJJ")
    power = total(2, "JJJJ")
    odd = 4 * total(3, "AJJJ")
    even = 4 * total(2, "BJJJ")
    for i, c in [(1, 8), (2, 4)]:
        for t, w in [("A", 1), ("C", Q(1, 3))]:
            word = t + "J" * (i - 1) + t + "J" * (3 - i)
            even += c * w * total(2, word)
    return fourth, power, odd, high(even)


def mixed(H, display=True):
    M = [
        Q(i)
        for i in ("1 .00000023 20.081 1.992 1220 382 124357 82062 18077342").split()
    ]
    x, D, g, t, R, r, s2, u0, u1, u2 = map(
        Q,
        (
            ".281367 113.566 6.984 9.971 1.262905 .017279 .000888 .006535 .05994 .57508"
            if H == 119
            else ".283479 121.448 7.148 10.190 1.288291 .018462 .001003 .007219 .06646 .64059"
        ).split(),
    )
    L = 1 + 64 * Q(".281366") ** 6
    G = Q("1.013")
    M1 = 2 * x + Q(".000001")
    E = 2 * x * x + Q(".000001")
    h = Q("1.19")
    delta = Q("1.51")
    b = Q("1.681")
    P = Q("1.167")
    m = 2 * x
    a = x**4 * (G + 16 * M1**2)
    z = x**6 * max(g, t)
    Z = (delta * (4 * a + 6 * z) + b * u1) / L
    T = (delta**2 * (16 * a + 36 * z) + b * b * u2) / L
    A = high(2 * m * Z + Z**2 / 4)
    B = high(
        2 * m * m * (T + Z**2) + m * T * Z + T * T / 16 + Q(4, 3) * P * u2 / (h * h * L)
    )
    row = (
        delta
        * (
            4 * x**4 * rt(96 * G + (32 * M1) ** 2)
            + 6 * x**6 * rt(4 * (32 * g + 96 * t))
        )
        + b * rt(D * s2)
    ) / L
    link = (
        delta
        * (
            x**4 * rt(96 * 4 * G + 32 * (4 * M1) ** 2)
            + x**6 * rt(24 * (32 * g + 96 * t))
        )
        + b * rt(D * s2 / 4)
    ) / L
    S = high(2 * m * row * rt(R) + link**2)
    skew = (x**4 * M1 * rt(16 * G) + x**6 * E * rt(32 * g) + u0) / L / (1 - r)
    chi = rt((1 + 4 * R * skew**2) ** 2 - 1)
    c = [1] + [high(M[i] + chi * rt(M[2 * i])) for i in range(1, 5)]
    n = [1, c[2], c[4], high(R * R * M[6]), high(R * R * M[8])]
    fourth, power, odd, even = trace(c, n, (A, B), S, M, R, r, m)
    vm = Q("1.256")
    cap = high(3 * fourth + 12 * odd + Q(27, 2) * (even + Q(256, 3) * vm * power))
    if display:
        print(
            "paired",
            H,
            *[
                round(float(i), 7)
                for i in [A, B, S, chi, fourth, power, odd, even, cap, rt(rt(cap))]
            ],
            flush=True,
        )
    return rt(rt(cap))


if __name__ == "__main__":
    for h in (119, 120):
        mixed(h)
