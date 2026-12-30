"""Flat representatives and exact linearized ranks for the common scalar zero.

Represent links by powers of one quaternion unit modulo four. The adjoint
is +1 on its axis and (-1)^k on the two perpendicular components. Sparse
integer elimination gives ranks over the rationals, without a tolerance.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("verify_sheet.py")))
(check, add, plus, edges, support, ring, sites, head, sweep, negative_edges,
 halves, aux, reflected, wrap, O, B, T, C) = (
    base[n] for n in ("check", "add", "plus", "edges", "support", "ring",
                      "sites", "head", "sweep", "negative_edges", "halves",
                      "aux", "reflected", "wrap", "O", "B", "T", "C"))


def scalar(f, values):
    return sum(s*values[e] for e, s in edges(f)) % 4


def peel(fs, known):
    """Solve the chosen coordinates, leaving the other parameters at zero."""
    fs = set(fs)
    history = []
    values = dict(known)
    all_links = support(fs)
    while fs:
        count = Counter(e for f in fs for e, s in edges(f))
        opts = [(e, f, s) for f in fs for e, s in edges(f)
                if count[e] == 1 and e not in known]
        check(opts, "elimination stalled")
        e, f, s = min(opts)
        fs.remove(f)
        history.append((e, f, s))
    for e in all_links:
        values.setdefault(e, 0)
    for e, f, s in reversed(history):
        values[e] = -s*sum(t*values[y] for y, t in edges(f) if y != e) % 4
    return values, len(history)


def cylinder(face_set, values):
    known = {e: values[e] for e in support(face_set) if e in values}
    check(len(known) == 8)
    chosen = min(face_set)
    answer, k = peel(face_set-{chosen}, known)
    check(k == len(face_set)-1)
    check(all(scalar(f, answer) == 0 for f in face_set))
    values.update(answer)


def prototype(sign):
    core = head() | sweep(ring(add(O, 3, -4)), 3, 4)
    values = {e: sign*2*int(e in negative_edges()) for e in support(core)}
    check(all(scalar(f, values) == 0 for f in core))
    check(scalar((O, 0, 1), values) == 2*sign)
    A = ring(O)
    fixed = {e: sign*int(e == min(A)) for e in A}
    # The 53 main coordinates of the core work with its own A rim held.
    check(peel(core-{C}, fixed)[1] == 53)
    raw, count = peel(head()-{C}, fixed)
    check(count == 37 and scalar(C, raw) == 2*sign)
    for (x, i), k in raw.items():
        y, a, b = aux((x, i, i))
        check(a == b and (y, a) not in values)
        values[y, a] = k
    other = {aux(f) for f in head()-{C}}
    conn = sweep(ring(plus(B, T)), 3, 1)
    cylinder(conn, values)
    fs = core | other | conn
    check(len(fs) == 95)
    for (direction, turn), (tube, lo, hi) in halves().items():
        marked = min(ring(hi))
        for e in ring(hi):
            values[e] = 2*sign*int(e == marked)
        cylinder(tube, values)
        # A dangling rim allows the remaining word to be charged as well.
        check(peel(tube, {e: 0 for e in ring(lo)})[1] == len(tube))
        fs |= tube
    check(len(fs) == 203 and values.keys() == support(fs))
    check(all(scalar(f, values) == 0 for f in fs))
    # One wrong aperture sign cannot be joined by a flat connector.
    broken = values.copy()
    broken[min(ring(add(B, 3, 2)))] += 2
    check(any(scalar(f, broken) != 0 for f in conn))
    return fs, values


def combine(sign, width, length):
    fs, initial = prototype(sign)
    sizes = (64*width,)*3+(16*length,)
    values, faces = {}, set()
    for z, t in product(range(width), range(length)):
        off = 8, 8, 8*width+8+16*z, 8+16*t
        for (x, i), k in initial.items():
            for a, odd in ((2, z % 2), (3, t % 2)):
                if odd:
                    x = add(x, a, -2*x[a]-int(i == a))
                    if i == a:
                        k = -k
            y = wrap((plus(x, off), i, i), sizes)[0]
            check(values.setdefault((y, i), k % 4) == k % 4)
        for f in fs:
            if z % 2:
                f = reflected(f, 2)
            if t % 2:
                f = reflected(f, 3)
            x, a, b = f
            faces.add(wrap((plus(x, off), a, b), sizes))
    check(len(faces) == 203*width*length)
    ordered = []
    for f in sorted(faces):
        row = [( (wrap((x, i, i), sizes)[0], i), s) for (x, i), s in edges(f)]
        check(sum(values[e]*s for e, s in row) % 4 == 0)
        ordered.append(row)
    for (x, i) in values:
        for v in (x, add(x, i)):
            check(2 < v[0] < 14 and 2 < v[1] < 14 and 2 < v[2] < 32*width-2)
    return values, ordered


def rank(values, rows, perp):
    pivots = {}
    for boundary in rows:
        row, k = {}, 0
        for e, orientation in boundary:
            if orientation < 0:
                k -= values[e]
            row[e] = orientation * (-1 if perp and k % 2 else 1)
            if orientation > 0:
                k += values[e]
        check(k % 4 == 0)
        while row:
            p = min(row)
            if p not in pivots:
                pivots[p] = row
                break
            old = pivots[p]
            a, b = old[p], row[p]
            q = {e: a*row.get(e, 0)-b*old.get(e, 0) for e in row.keys() | old.keys()}
            divisor = gcd(*q.values()) or 1
            row = {e: k//divisor for e, k in q.items() if k}
    return len(pivots)


def verify_trial(width, length):
    m = width*length
    for sign in (0, 1):
        values, rows = combine(sign, width, length)
        axis, perp = rank(values, rows, False), rank(values, rows, True)
        check(axis == 201*m+length)
        check(perp == axis-sign*m)
        total = axis+2*perp
        check(total == 3*(201*m+length)-2*sign*m)
        print(f"{width} x {length}, sign {(-1)**sign:+d}: {len(values)} links,",
              f"{len(rows)} flat faces, real linearized rank {total}")


def margins():
    check(6*16**2*32*16 < 2**20 and 2**21*F(1, 2**32) < F(1, 1024))
    check(53+37+3 == 93 and 95+108-2 == 201)
    check(2**44*4//16 == 2**42)
    check(F(1, 2**34) < F(1, 2**32)/2)
    check(F(1, 2**32) < F(1, 2**21) <= F(1, 2) < 2**26)
    for i in range(257):
        p = F(i, 256)
        check(2*(p*p+(1-p)**2)-1 == (2*p-1)**2)
    # A row and its opposite are separated to within one row at all faces.
    for t in (2048, 4096):
        for j in range(t//32):
            a, b = 16*j, 16*j+t//2
            for s, r in product(range(17), repeat=2):
                check(t//2-16 <= b+r-(a+s) <= t//2+16)
    check(F(1, 2)/(2**20*2**20) > F(1, 2**42))
    # Derivative of the two-phase mean at equal weights is -d^2/4.
    for d in (2, 5, 2**12, 2**21):
        mean, second = F(d, 2), F(d*d, 2)
        check(second-mean*mean == F(d*d, 4) >= 1)
    print("counts, energy, likelihood, shorter trace and antipodal pair margins passed")


if __name__ == "__main__":
    for shape in ((2, 2), (2, 4), (3, 4)):
        verify_trial(*shape)
    margins()
