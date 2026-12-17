"""Exact finite checks for the tribes witnesses, not the asymptotic upper bound."""
from fractions import Fraction


def main():
    small = 0
    for width in range(1, 7):
        for count in range(1, 12 // width + 1):
            n = width * count
            mask = (1 << width) - 1
            values = [
                1 if any((x >> (width*j)) & mask == mask
                         for j in range(count)) else -1
                for x in range(1 << n)
            ]
            expected = 2 * Fraction(1, 1 << width) * (
                1 - Fraction(1, 1 << width)
            ) ** (count - 1)
            for i in range(n):
                walsh = Fraction(
                    sum(v if x & (1 << i) else -v
                        for x, v in enumerate(values)), len(values)
                )
                influence = Fraction(
                    sum(v != values[x ^ (1 << i)]
                        for x, v in enumerate(values)), len(values)
                )
                if walsh != expected or influence != expected:
                    raise ValueError("tribes singleton formula mismatch")
                small += 1
    tuning = 0
    for width in range(1, 10):
        fail = 1 - Fraction(1, 1 << width)
        initial = 2 * (1 - fail)
        for numerator in range(16, 33):
            target = initial * Fraction(numerator, 32)
            amplitude = initial
            while amplitude > target:
                amplitude *= fail
            if not target * fail <= amplitude <= target:
                raise ValueError("threshold witness lost its target")
            tuning += 1
    print(f"{small} singleton and influence checks; {tuning} target choices")


if __name__ == "__main__":
    main()
