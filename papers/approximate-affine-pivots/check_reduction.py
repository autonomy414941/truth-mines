"""Exact finite regression for the relative affine-pivot FEI construction."""
from fractions import Fraction


def parity(x):
    return (-1) ** x.bit_count()


def walsh(values):
    result = list(values)
    step = 1
    while step < len(result):
        for offset in range(0, len(result), 2 * step):
            for j in range(offset, offset + step):
                a, b = result[j], result[j + step]
                result[j], result[j + step] = a + b, a - b
        step *= 2
    return result


def check(table):
    # Tiny test: four original inputs, one G bit, two A bits, two selector bits.
    # These large trigger probabilities test the error formulas, not delta.
    f, base = [], []
    for x in range(512):
        y, aux = x & 15, x >> 4
        g, a, rot = aux & 1, (aux >> 1) & 3 == 3, aux >> 3
        rotated = ((y << rot) | (y >> (4 - rot))) & 15
        pedestal = parity(y) if a else 1
        h = 1 - 2 * ((table >> rotated) & 1)
        f.append(parity(aux) * (h if g else pedestal))
        base.append(parity(aux) * pedestal)

    changed = sum((f[x] - parity(x >> 4)) ** 2 for x in range(512))
    energies = []
    for i in range(9):
        err = 0
        energy = 0
        for x in range(512):
            b = x ^ (1 << i)
            d = (f[x] - f[b]) // 2
            ref = ((base[x] - base[b]) // 2 if i < 4
                   else parity(x >> 4))
            err += (d - ref)**2
            energy += d*d
        e = Fraction(energy, 512)
        energies.append(e)
        if i < 4:
            u = Fraction(sum(((table >> y) ^ (table >> (y ^ (1 << j)))) & 1
                             for y in range(16) for j in range(4)), 64)
            assert e == u/2 + Fraction(1, 8)
            assert Fraction(err, 512) <= u + Fraction(1, 4)
        else:
            assert err <= changed

    whole = walsh(f)
    assert sum(whole[s]**2 * s.bit_count() for s in range(512)) == sum(energies) * 512**2
    restricted = [walsh(f[z:z + 16]) for z in range(0, 512, 16)]
    for original_label in range(16):
        assert sum(whole[s]**2 for s in range(original_label, 512, 16)) == (
            32 * sum(w[original_label]**2 for w in restricted))


if __name__ == "__main__":
    for table in range(0, 65536, 509):
        check(table)
    print("Checked 129 truth tables, nine derivative directions, and all 16 marginal labels.")


def superset_sums(values):
    result = list(values)
    for i in range((len(result) - 1).bit_length()):
        for a in range(len(result)):
            if not a & (1 << i):
                result[a] += result[a | (1 << i)]
    return result


def check_compatible(table):
    # Two original bits, one A bit, and separate three-bit majorities for G,R.
    f, q = [], []
    for x in range(512):
        y, a = x & 3, (x >> 2) & 1
        gate = ((x >> 3) & 7).bit_count() >= 2
        rotate = ((x >> 6) & 7).bit_count() >= 2
        original = ((y >> 1) | (y << 1 & 3)) if rotate else y
        q.append(parity(x & ~(1 << 2)) if a else 1)
        f.append(1 - 2 * ((table >> original) & 1) if gate else q[-1])
    err = superset_sums([v*v for v in walsh([a-b for a, b in zip(f, q)])])
    ref = superset_sums([v*v for v in walsh(q)])
    size = 512**2
    p = r = beta = Fraction(1, 2)
    u = Fraction(sum(((table >> y) ^ (table >> (y ^ (1 << j)))) & 1
                     for y in range(4) for j in range(2)), 8)
    first = [2*p*(u+r)]*2 + [p*r] + [4*beta+p*r]*3 + [2*p*(beta+r)]*3
    for b in range(1, 512):
        a_in_b = bool(b & (1 << 2))
        c = b & ~(1 << 2)
        norm = (r/2) * (1 if c else 2) if a_in_b else r
        assert ref[b] == size * norm
        if a_in_b:
            assert err[b] <= size * (r/2) * 4*p
        else:
            assert err[b] <= size * min(first[i] for i in range(9) if b & (1 << i))


if __name__ == "__main__":
    for table in range(16):
        check_compatible(table)
    print("Checked 16 compatible-reference tables and all 511 nonempty mixed derivatives.")
