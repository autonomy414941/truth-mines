"""Exact interval certificate for the four-adder complement-odd theorem."""
from fractions import Fraction as F


def require(value, label):
    if not value:
        raise ValueError(label)


def power_box(base, k):
    """Enclose base**(k/1000) by rational bounds, using integer powers only."""
    scale = 10**9
    target = base**k * scale**1000
    lo, hi = 0, 20 * scale
    require(target < hi**1000, "initial bracket")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**1000 <= target:
            lo = mid
        else:
            hi = mid
    return F(lo, scale), F(hi, scale)


def verify():
    s, j = F(7, 8), F(1027, 1000)
    require(F(15, 8) < j**24, "dual penalty cap")
    minimum = F(1)
    for k in range(1492, 1505):
        a, z = F(k, 1000), F(k + 1, 1000)
        u, _ = power_box(4, k)
        _, U = power_box(4, k + 1)
        v, _ = power_box(6, k)
        _, V = power_box(6, k + 1)
        zl, zh = 2 + 2*u + v, 2 + 2*U + V
        al, ah = (2+u/2)/zh, (2+U/2)/zl
        bl, bh = (v/3-2)/zh, (V/3-2)/zl
        ql = (u/2-2)/zh/(ah*bh)
        qh = (U/2-2)/zl/(al*bl)
        require(0 < bl and 1 < ql <= qh < 5, (k, "moments"))
        require(bh**2 < (2-2*U+v)/zh, (k, "PSD"))
        require(bh < al, (k, "spectral ratio"))
        require(3**6*ah**14 < bl**7, (k, "probe contraction"))
        require(3**6*5*bh**7 < 1, (k, "other contraction"))
        require(3**18*5**3*bh**21 < al**14, (k, "interpolation cap"))
        c = next((F(i, 1000) for i in range(800,1000)
                  if 3**24*5**3*bh**14 < F(i,1000)**14), None)
        require(c is not None, (k, "product contraction"))
        beta = a/(a-1)
        require(beta - 2 <= F(25, 24), (k, "dual power"))
        qcost = s**2*beta*(beta-1)*j/2
        margin = 4*a*s*(1-c**3)-6*z*(bh/al)**3-(z-1)*qcost
        require(margin > F(9, 1000), (k, "positive margin"))
        minimum = min(minimum, margin)
    print(f"13 subintervals; lower margin > {int(minimum*10**6)}/1000000")


if __name__ == "__main__":
    verify()

