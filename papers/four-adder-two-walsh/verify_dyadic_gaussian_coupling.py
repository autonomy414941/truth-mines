"""Exact finite sanity checks of the dyadic Gaussian coupling constants."""

from fractions import Fraction


def check():
    count = 0
    for h in (2, 4, 8, 16, 32, 64, 128):
        for i in range(1, 18):
            A = Fraction(1, 2 * h - 1) + Fraction(i, 18) * (
                Fraction(1, h) - Fraction(1, 2 * h - 1))
            B = (h * A - 1) / (h - 1)
            tau = 1 - B
            a = 1 - 1 / tau
            V_G = h * h * A
            lam = (1 / V_G - 1 / (h * tau)) / 2
            if not (lam > 0 and lam * V_G == a * h / 2):
                raise ValueError(("Gaussian reference tilt", h, i))
            r = 1
            while r < h:
                c = -r * B / (1 + (r - 1) * B)
                det_r = (1 - B) ** (r - 1) * (1 + (r - 1) * B)
                det_2r = (1 - B) ** (2*r - 1) * (1 + (2*r - 1) * B)
                if not (0 < c < 1 and det_2r == det_r ** 2 * (1 - c * c)):
                    raise ValueError(("dyadic determinant", h, i, r))
                count += 1
                r *= 2
    print(f"{count} exact dyadic coupling identities")


if __name__ == "__main__":
    check()
