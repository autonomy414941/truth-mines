"""Exact finite check for the local product bound."""


def main() -> None:
    count = 0
    for gate in range(256):
        for p in range(1, 8):
            for q in range(1, 8):
                rows = []
                for t in range(4):
                    z, y = t & 1, t >> 1
                    lo = 2 * ((gate >> (2 * t)) & 1) - 1
                    hi = 2 * ((gate >> (2 * t + 1)) & 1) - 1
                    weight = (p if z else 8 - p) * (q if y else 8 - q)
                    rows.append((weight, (hi + lo) // 2, (hi - lo) // 2,
                                 8 * z - p, 8 * y - q))
                variance = 64 * sum(w * d * d for w, _, d, _, _ in rows)
                variance -= sum(w * d for w, _, d, _, _ in rows) ** 2
                for label in range(1, 4):
                    aa = dd = 0
                    for w, a, d, v1, v2 in rows:
                        v = (v1 if label & 1 else 1) * (v2 if label & 2 else 1)
                        aa += w * a * v
                        dd += w * d * v
                    norm = (p * (8 - p) if label & 1 else 1)
                    norm *= q * (8 - q) if label & 2 else 1
                    right = 6 * 2 ** label.bit_count() * norm * variance
                    if abs(aa * dd) > right:
                        raise ValueError((gate, p, q, label, aa, dd, right))
                    count += 1
    print(f"{count:,} exact three-input gate inequalities passed")


if __name__ == "__main__":
    main()
