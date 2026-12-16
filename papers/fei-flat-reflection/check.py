"""Exact integer Walsh checks before and after a physical point flip."""
from collections import Counter
from math import log2


def transform(values):
    walsh = values[:]
    width = 1
    while width < len(walsh):
        for start in range(0, len(walsh), 2 * width):
            for i in range(start, start + width):
                a, b = walsh[i], walsh[i + width]
                walsh[i], walsh[i + width] = a + b, a - b
        width *= 2
    return Counter(walsh)


for m, padding in ((2, 0), (2, 1), (2, 2), (2, 3), (4, 0), (6, 0), (8, 0)):
    size = 1 << m
    base = size * size
    domain = base << padding
    label = [0] * size
    count = 0
    for v in range(1, size):
        if label[v]:
            continue
        w = 0
        for j in range(0, m, 2):
            a, b = (v >> j) & 1, (v >> (j + 1)) & 1
            w |= (b | ((a ^ b) << 1)) << j
        count += 1
        for z in (v, w, v ^ w):
            label[z] = count
    values = [1 - 2 * ((u & label[v]).bit_count() % 2)
              for v in range(size) for u in range(size)] * (1 << padding)
    expected = Counter({size << padding: size, (3*size) << padding: count*size//4,
                        (-size) << padding: 3*count*size//4,
                        0: domain-(count+1)*size})
    if transform(values) != expected or count != (size-1)//3 or values[0] != 1:
        raise SystemExit(f"incorrect starting spectrum at m={m}, padding={padding}")
    values[0] = -1
    after = transform(values)
    if after != Counter({a-2: n for a, n in expected.items()}):
        raise SystemExit(f"incorrect flipped spectrum at m={m}, padding={padding}")
    for spectrum in (expected, after):
        if sum(n*a*a for a, n in spectrum.items()) != domain**2:
            raise SystemExit(f"mass mismatch at m={m}, padding={padding}")

    def entropy(spectrum):
        return sum(-n*(a/domain)**2 * log2((a/domain)**2)
                   for a, n in spectrum.items() if a)

    print(f"m={m}, padding={padding}: both exact spectra OK; scaled shift "
          f"{domain**0.5*(entropy(after)-entropy(expected)):.9f}")
