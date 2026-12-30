"""Hinge constants following the five-shell maximum test. Exact arithmetic."""

from fractions import Fraction as Q
from quadgreen import base, check
from sphericalcost import mixed, cone


def main():
    base()
    mixed()
    cone()
    p, P = Q("3.14159"), Q("3.14160")
    B = 24 * P * P / 11
    a = Q(".928")
    check(1 - a * a / 2 + a**4 / 24 - a**6 / 720 + a**8 / 40320 < Q(".6"), "angle")
    check(a / Q(".8") == Q("1.16") and a * a * B / Q(".8") < Q("4.82") ** 2, "log")
    check((Q(".0993") - Q(".010126") / 6) ** 2 > Q(9, 16) / 6 / p**2, "angular")
    check(3 * Q(".01") ** 2 == Q(".0003"), "low divergence")
    check(Q(".4") ** 2 < Q(".50") ** 2 and 3 * Q(".4") > Q(".75"), "cap")
    check((40 * Q(".40") - 7) ** 2 + (40 * Q(".35") - 7) ** 2 + 49 == 179, "divergence")
    check(1 - Q(".142") ** 2 / 2 + Q(".142") ** 4 / 24 < Q(".99"), "low angle")
    check(
        1 / (1 - Q(".142") ** 2 / 6) < Q("1.004")
        and B / (1 - Q(".142") ** 2 / 24) ** 2 < Q("4.65") ** 2,
        "low log",
    )
    w = Q("0.000018")
    for u, R, A, K, C, m, r in [
        (".80", "1.16", "4.82", "13.86", "15.815", "0.02", Q(910, 1089)),
        (".142", "1.004", "4.65", "7.70", "13.21", str(Q(".086") ** 2), Q(".9997")),
    ]:
        u, R, A, K, C, m = map(Q, (u, R, A, K, C, m))
        check(K**2 > 6 * (2 * Q("1.021") * R**2) ** 2 * (1 + (1 + u) ** 2), "Bianchi")
        check(C**2 > 8 * (R * A) ** 2, "mixed")
        lower = m * (1 - m / 4) * 6 / (5 * Q(".155"))
        slack = r * lower - K * K * w
        check(slack > 0 and slack * slack > C * C * w, "absolute")
    check(3 * Q(".4") < 2, "monotonicity")
    check(6 * Q(".4") * Q("1.6") ** 2 * B / 2 < Q("8.14") ** 2, "mass")
    g = Q(".0993")
    check(g * Q("8.14") + Q(".84") * Q(".64") < Q("1.346"), "cost")
    for U, T, S2 in [
        (".155", ".2052", Q(".0509") ** 2),
        (".0925", ".174", Q(4, 3) * Q(".0448") ** 2),
    ]:
        x = Q(T)
        check(x * (x - g) > Q(".14") * Q(U), "point")
        slack = Q(910, 1089) - Q("13.86") ** 2 * Q("1.346") * S2
        check(slack > 0 and slack * slack > (Q("15.815") * x) ** 2 * S2, "relative")
    print("PASS W > .000018, sqrt(W) > .0509 B, Theta > .0448", flush=True)


if __name__ == "__main__":
    main()
