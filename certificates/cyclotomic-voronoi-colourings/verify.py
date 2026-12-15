"""Exact sharp sublattice-coloring obstruction for the cyclotomic quaternary forms."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess

ROOT = Path(__file__).resolve().parent
DEN = 10000
TYPES = {5: (Fraction(-1, 4), Fraction(0), 53),
         8: (Fraction(0), Fraction(1, 2), 48),
         12: (Fraction(0), Fraction(1, 2), 48)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def form(m, x):
    coeff = {5: (1, x, -Fraction(1, 2)-x, -Fraction(1, 2)-x),
             8: (1, x, 0, -x), 12: (1, x, Fraction(1, 2), 0)}[m]
    scale = lcm(*(v.denominator for v in coeff))
    q = tuple(tuple(int(scale*coeff[abs(i-j)]) for j in range(4)) for i in range(4))
    return q, scale


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def apply(q, v):
    return tuple(dot(row, v) for row in q)


def norm(q, v):
    return dot(v, apply(q, v))


def minor(mat, i, j):
    return tuple(row[:j]+row[j+1:] for row in mat[:i]+mat[i+1:])


def det(mat):
    if len(mat) == 1:
        return mat[0][0]
    if len(mat) == 2:
        return mat[0][0]*mat[1][1]-mat[0][1]*mat[1][0]
    return sum((-1)**j * e * det(minor(mat, 0, j)) for j, e in enumerate(mat[0]) if e)


def positive(q):
    return all(det(tuple(row[:n] for row in q[:n])) > 0 for n in range(1, 5))


def positive_half(v):
    return next((a for a in v if a), 0) > 0


def short(q, cap):
    # Cauchy-Schwarz gives x_i^2 <= (Q^-1)_ii * cap in the ellipsoid.
    determinant = det(q)
    ranges = []
    for i in range(4):
        bound = isqrt(int(Fraction(cap * det(minor(q, i, i)), determinant)))
        ranges.append(range(-bound, bound+1))
    return [v for v in product(*ranges) if positive_half(v) and norm(q, v) <= cap]


def validate_base(m, entry):
    lo, hi, z, rows = entry
    z = tuple(z)
    require(len(z) == 4 and all(type(x) is int for x in z), "invalid diameter witness")
    for row in rows:
        require(len(row) == 8 and all(type(x) is int for x in row) and any(row[:4]),
                "invalid period/point pair")
    ys = {z, *(tuple(row[4:]) for row in rows)}
    for x in (lo, hi):
        q, _ = form(m, Fraction(x))
        require(positive(q), "nonpositive Gram matrix")
        cap = Fraction(max(norm(q, y) for y in ys), DEN**2)
        tests = [(apply(q, v), DEN*norm(q, v)) for v in short(q, cap)]
        for y in ys:
            require(all(abs(dot(y, n)) <= b for n, b in tests), "point outside doubled cell")
        for row in rows:
            delta = tuple(DEN*v-y for v, y in zip(row[:4], row[4:]))
            require(norm(q, delta) < norm(q, z), "non-strict cell conflict")
    return [(row[:4], 1) for row in rows]


def radius_mask(low, high, den):
    if high < 4*den:
        return (1 << 38)-1
    mask = 0
    for i in range(38):
        # (5+i)/2 and (8+i)/2 are U-1 and L+1.
        j = 1 + isqrt(((5+i)**2*den)//(4*low))
        if 4*j*j*high < (8+i)**2*den:
            mask |= 1 << i
    return mask


def annuli(m, lo, hi):
    (q, s), (p, t) = form(m, lo), form(m, hi)
    den = lcm(s, t)
    rows = []
    for w in product(range(-6, 7), repeat=4):
        if not positive_half(w):
            continue
        low, high = sorted((norm(q, w)*(den//s), norm(p, w)*(den//t)))
        mask = radius_mask(low, high, den)
        if mask:
            rows.append((w, mask))
    rows.sort(key=lambda row: -row[1].bit_count())
    return rows


def count_hnfs(first, last):
    return sum(b*c*c*d**3 for k in range(first, last+1)
               for a in range(1, k+1) if k % a == 0
               for b in range(1, k//a+1) if k//a % b == 0
               for c in range(1, k//a//b+1) if k//a//b % c == 0
               for d in [k//a//b//c])


def coverage(exe, first, last, bins, rows):
    lines = [f'{first} {last} {len(rows)} {bins}']
    lines.extend(' '.join(map(str, (*v, mask))) for v, mask in rows)
    out = subprocess.run([exe], input='\n'.join(lines)+'\n', capture_output=True, text=True)
    require(out.returncode == 0, out.stderr or 'invalid coverage input')
    require(int(out.stdout) == count_hnfs(first, last), "wrong number of normal forms")


def in_lattice(v, basis):
    v = list(v)
    for i, row in enumerate(basis):
        if v[i] % row[i]:
            return False
        k = v[i] // row[i]
        v = [x-k*y for x, y in zip(v, row)]
    return not any(v)


def upper(m, record):
    x = Fraction(record['parameter'])
    lo, hi, k = TYPES[m]
    require(lo <= x <= hi, "attaining parameter outside its family")
    q, scale = form(m, x)
    basis = record['basis']
    require(len(basis) == 4 and all(len(row) == 4 and all(type(v) is int for v in row)
                                    for row in basis), "invalid period matrix")
    require(all(basis[i][i] > 0 and all(v == 0 for v in basis[i][:i]) for i in range(4))
            and det(basis) == k+1, "wrong attainment index")
    require(all(len(row) == 4 and all(type(v) is int for v in row) for row in record['facets']),
            'invalid integral facet vector')
    facets = {tuple(r) for r in record['facets']}
    require(all(len(r) == 4 and tuple(-x for x in r) in facets for r in facets), "unbounded facet list")
    inequalities = [(apply(q, r), norm(q, r)) for r in facets]
    vertices = set()
    for active in combinations(inequalities, 4):
        a, b = zip(*active)
        d = det(a)
        if not d:
            continue
        # Cramer's rule on the transposed system, replacing one row by b.
        at = tuple(zip(*a))
        y = tuple(det(at[:j]+(b,)+at[j+1:]) * (1 if d > 0 else -1) for j in range(4))
        if all(dot(y, n) <= abs(d)*lim for n, lim in inequalities):
            vertices.add(tuple(Fraction(yj, abs(d)) for yj in y))
    # Symmetric inequalities and a full-rank active set ensure boundedness.
    require(vertices, "empty outer-polytope vertex list")
    diam2 = max(norm(q, y) for y in vertices)
    require(diam2 == 2*scale, "wrong normalized outer radius")
    require(all(len(row) == 8 and all(type(v) is int for v in row) for row in record['separators']),
            'invalid integral separator')
    separators = {tuple(row[:4]): tuple(row[4:]) for row in record['separators']}
    ratio = Fraction(1001, 1000)
    periods = [v for v in short(q, (1+ratio)**2 * diam2) if in_lattice(v, basis)]
    for v in periods:
        normal = separators[v]
        functional = apply(q, normal)
        gap = dot(v, functional)-max(dot(y, functional) for y in vertices)
        require(gap > 0 and gap**2 > ratio**2*diam2*norm(q, normal), "insufficient separating gap")
    return len(vertices), len(periods)


def verify(m, exe, data_dir=ROOT):
    data_dir = Path(data_dir)
    lo, hi, k = TYPES[m]
    for x in (lo, hi):
        q, s = form(m, x)
        require(positive(q) and all(norm(q, v) >= s for v in short(q, s)), "minimum below one")
    records = json.loads((data_dir/f'order-{m}.json').read_text())
    cursor = lo
    for entry in records:
        a, b = (Fraction(v) for v in entry[:2])
        require(cursor == a < b <= hi, "gap in parameter domain")
        coverage(exe, k//2+1, k, 1, validate_base(m, entry))
        cursor = b
    require(cursor == hi, "incomplete parameter domain")
    for i in range(8):
        a, b = (lo+(hi-lo)*j/8 for j in (i, i+1))
        coverage(exe, k//2+1, k, 38, annuli(m, a, b))
    vertices, periods = upper(m, json.loads((data_dir/'attainment.json').read_text())[str(m)])
    print(f'order {m}: minimum index {k+1}; {len(records)} base intervals, '
          f'304 radius rectangles, {vertices} outer vertices, {periods} period separators', flush=True)


def verify_attainment(m, data_dir=ROOT):
    data_dir = Path(data_dir)
    _, _, k = TYPES[m]
    vertices, periods = upper(m, json.loads((data_dir/'attainment.json').read_text())[str(m)])
    print(f'order {m}: attainment index {k+1}; {vertices} outer vertices, {periods} period separators', flush=True)


def run_with_exe(args, exe):
    if args.self_test:
        from controls import controls
        controls(exe)
    elif args.attainment_only:
        for m in ([args.order] if args.order else TYPES):
            verify_attainment(m, data_dir=args.data_dir)
    else:
        for m in ([args.order] if args.order else TYPES):
            verify(m, exe, data_dir=args.data_dir)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int, choices=TYPES, nargs='?')
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--attainment-only', action='store_true')
    parser.add_argument('--cover-exe', help='Path to prebuilt cover binary')
    parser.add_argument('--data-dir', type=Path, default=ROOT,
                        help='Directory containing order-*.json and attainment.json')
    args = parser.parse_args()
    if args.attainment_only:
        run_with_exe(args, None)
    elif args.cover_exe:
        run_with_exe(args, str(Path(args.cover_exe).resolve()))
    else:
        with TemporaryDirectory() as tmp:
            exe = str(Path(tmp)/'cover')
            subprocess.run(['c++', '-std=c++17', '-O2', str(ROOT/'cover.cpp'), '-o', exe], check=True)
            run_with_exe(args, exe)


if __name__ == '__main__':
    main()
