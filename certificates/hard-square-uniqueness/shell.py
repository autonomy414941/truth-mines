"""Exact local observations for the hard-square uniqueness certificate.

This part enumerates the independent sets in the central diamond. It also
checks all identities used to translate boundary observations to the center.
The compiled checker integrates out the remaining shells and tests all flips.
"""
import math
import subprocess
import sys
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rot(z):
    x, y = z
    return -y, x


def transformations(points):
    for _ in range(4):
        yield points
        yield [(x, -y) for x, y in points]
        points = list(map(rot, points))


def shell(r):
    side = [(r-i, i) for i in range(r)]
    result = []
    for _ in range(4):
        result.extend(side)
        side = list(map(rot, side))
    return result


def adjacent(u, v):
    return sum(abs(x-y) for x, y in zip(u, v)) == 1


def bits(points, m):
    require(0 < m < 1 << len(points), "invalid observation mask")
    return [p for i, p in enumerate(points) if m >> i & 1]


def canonical(points):
    x, y = min(points)
    return {(a-x, b-y) for a, b in points}


def outer_sites(d, b):
    # The vacancy event on these exterior sites is exactly D & d == 0.
    blocked = bits(shell(7), d)
    exterior = [p for p in shell(8) if any(adjacent(p, q) for q in blocked)]
    central = bits(shell(3), b)
    require(any(canonical(exterior) == canonical(g)
                for g in transformations(central)), "wrong translated event")
    # All sites move from odd parity to even parity.
    return [sum(1 << shell(7).index(p) for p in g)
            for g in transformations(blocked)]


def power(a, b, j):
    return [math.comb(j, k) * a**(j-k) * b**k for k in range(j+1)]


def read_witness(path):
    header, *records = Path(path).read_text().splitlines()
    lo, hi, degree = map(int, header.split())
    require(275 <= lo < hi <= 300 and 0 <= degree <= 20, "bad band")
    tables = {"O": {}, "E": {}}
    exterior = []
    for line in records:
        tag, *fields = line.split()
        i, *rest = map(int, fields)
        if tag == "B":
            b, value = rest
            exterior.append((outer_sites(i, b), b, value))
        else:
            require(0 <= i < 1024 and len(rest) == degree+1, "bad table key")
            require(i not in tables[tag], "repeated table key")
            tables[tag][i] = rest
    require(exterior, "missing exterior terms")
    return lo, hi, degree, tables, exterior


def independent_masks(neighbors, allowed):
    if not allowed:
        yield 0
        return
    bit = allowed & -allowed
    rest = allowed-bit
    yield from independent_masks(neighbors, rest)
    for m in independent_masks(neighbors, rest & ~neighbors[bit.bit_length()-1]):
        yield bit | m


def local_terms(tables, degree):
    # In each case the chosen window is preserved by the stated isometry.
    right = [shell(3)[i] for i in range(-2, 3)]
    odd = right + [(1-x, -y) for x, y in right]
    even = [z for z in shell(3) if sum(z) >= -1]
    even += [z for z in shell(1) if sum(z) == -1]
    sites = shell(3) + shell(2) + shell(1) + [(0, 0)]
    inside = sites[12:]
    neighbors = [sum(1 << j for j, q in enumerate(inside) if adjacent(p, q))
                 for p in inside]
    active = (1 << len(inside))-1
    zero = [0]*(degree+1)
    terms = []
    # The two signed projections have zero difference of expectations.
    for window, table, iso, sign in [
        (odd, tables["O"], lambda x, y: (1-x, -y), 1),
        (even, tables["E"], lambda x, y: (1-y, 1-x), -1)
    ]:
        perm = [window.index(iso(*z)) for z in window]
        values = []
        for pat in range(1024):
            reflected = sum(((pat >> j) & 1) << i for i, j in enumerate(perm))
            values.append([2*(a+sign*b) for a, b in
                           zip(table.get(pat, zero), table.get(reflected, zero))])
        for shape in transformations(window):
            # Split the pattern index into contributions from the boundary
            # and from the interior to keep the enumeration small.
            def projection(domain):
                weights = [1 << shape.index(z) if z in shape else 0 for z in domain]
                v = [0]
                for w in weights:
                    v += [x+w for x in v]
                return v
            terms.append((projection(sites[:12]), projection(inside), values))

    for b in range(4096):
        blocked = 0
        for i, p in enumerate(sites[:12]):
            if b >> i & 1:
                blocked |= sum(1 << j for j, q in enumerate(inside) if adjacent(p, q))
        group = {}
        for m in independent_masks(neighbors, active & ~blocked):
            n = b.bit_count()+m.bit_count()
            if n not in group:
                group[n] = [0, zero.copy()]
            group[n][0] += 1
            row = group[n][1]
            for a, c, values in terms:
                for j, value in enumerate(values[a[b] | c[m]]):
                    row[j] += value
        yield group


def central(lo, hi, degree, tables, exterior, p, step):
    # The file gives polynomials in s=(100*lambda-lo)/(hi-lo). Substitute
    # lambda=(p+step*t)/128 and multiply both polynomials by the same
    # positive denominator Q^degree * 128^25.
    q = 128*(hi-lo)
    subs = [power(100*p-128*lo, 100*step, j) for j in range(degree+1)]
    weights = [[w*128**(25-n) for w in power(p, step, n)] for n in range(26)]
    orbit = []
    for _, b, value in exterior:
        for g in transformations(bits(shell(3), b)):
            orbit.append((sum(1 << shell(3).index(z) for z in g), value))

    rows = []
    for b, group in enumerate(local_terms(tables, degree)):
        extra = sum(value for m, value in orbit if not b & m)
        denominator = [0]*26
        numerator = [0]*(26+degree)
        for n, (count, obs) in group.items():
            obs[0] += count*extra
            f = [0]*(degree+1)
            for j, val in enumerate(obs):
                for i, u in enumerate(subs[j]):
                    f[i] += val*q**(degree-j)*u
            for i, w in enumerate(weights[n]):
                denominator[i] += count*w*q**degree
                for j, x in enumerate(f):
                    numerator[i+j] += w*x
        rows.append(denominator+numerator)

    # Sum over the subsets of the unblocked shell sites.
    for i in range(12):
        for b in range(4096):
            if b >> i & 1:
                rows[b] = [x+y for x, y in zip(rows[b], rows[b ^ (1 << i)])]
    return [(v[:26], v[26:]) for v in reversed(rows)]


def encode(witness, order):
    lo, hi, degree, tables, exterior = witness
    p = lo*128 // 100
    step = (hi*128+99)//100 - p
    rows = central(lo, hi, degree, tables, exterior, p, step)
    # Choose the power of two as a numerical scale, not a bound on the test.
    norm = max(sum(abs(x) for x in a)//sum(z) for z, a in rows)
    scale = max(norm, sum(8*abs(c) for _, _, c in exterior)).bit_length()
    yield f"{lo} {hi} {scale} {len(exterior)}"
    for masks, _, c in exterior:
        yield " ".join(map(str, [c]+masks))

    for z, a in rows:
        z = [v << scale for v in z]
        bound = max(sum(z), sum(map(abs, a)))
        shift = max(0, bound.bit_length()-51)
        tail = max(sum(z[order:]), sum(map(abs, a[order:])))
        error = (tail >> shift)+order+1
        vals = [v >> shift for v in z[:order]+a[:order]]
        yield " ".join(map(str, [shift, error]+vals))


def main(binary, start, end, *paths):
    n = int(start)
    require(paths and 275 <= n < int(end) <= 300, "bad range")
    for path in paths:
        witness = read_witness(path)
        lo, hi = witness[:2]
        require(lo == n, "gap in activity coverage")
        print(f"Checking [{lo}/100, {hi}/100]", flush=True)
        data = "\n".join(encode(witness, 18))+"\n"
        subprocess.run([binary], check=True, text=True, input=data)
        n = hi
    require(n == int(end), "wrong upper endpoint")
    print(f"Verified the continuous interval [{start}/100, {end}/100].")


if __name__ == "__main__":
    try:
        main(*sys.argv[1:])
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
