"""Exact integer Walsh verification of the point-flip spectra."""
from collections import Counter
from math import log2

for m in (2, 4, 6, 8):
    size = 1 << m
    domain = size * size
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
    walsh = [1 - 2 * ((u & label[v]).bit_count() % 2)
             for v in range(size) for u in range(size)]
    width = 1
    while width < domain:
        for start in range(0, domain, 2 * width):
            for i in range(start, start + width):
                a, b = walsh[i], walsh[i + width]
                walsh[i], walsh[i + width] = a + b, a - b
        width *= 2
    expected = Counter({size: size, 3*size: count*size//4,
                        -size: 3*count*size//4,
                        0: domain-(count+1)*size})
    if Counter(walsh) != expected or count != (size-1)//3:
        raise SystemExit(f"incorrect spectrum at m={m}")
    after = {a-2: n for a, n in expected.items()}
    for spectrum in (expected, after):
        if sum(n*a*a for a, n in spectrum.items()) != domain**2:
            raise SystemExit(f"mass mismatch at m={m}")
    def entropy(spectrum):
        return sum(-n*(a/domain)**2 * log2((a/domain)**2)
                   for a, n in spectrum.items() if a)
    print(f"m={m}: exact spectrum OK; scaled shift "
          f"{size*(entropy(after)-entropy(expected)):.9f}")
