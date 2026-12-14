"""Exact 5-face scores, integer layer counts, and 6-face consistency."""

from functools import cache
from itertools import combinations
import argparse
import json
from pathlib import Path
import subprocess

from verify_faces import (
    FourFaces, Weights, check_witness, isometries, move, project, reject_float, require, sections,
)

UNIT = 10**16
SIX_UNIT = 10**10
# Edge bounds, with the cycle first.
TARGETS = {9: (220, 221), 10: (446, 447), 11: (898, 900),
           12: (1808, 1811), 13: (3636, 3639)}


def three_frames():
    """For each labelled A, store every Q3 isometry taking it to its minimum."""
    group = [tuple(move(x, p) for x in range(256)) for p in isometries(3)]
    frames = {}
    for a in range(256):
        least = min(g[a] for g in group)
        frames[a] = [g for g in group if g[a] == least]
    return frames


FRAMES = three_frames()


@cache
def canonical(a, b, c):
    frames = FRAMES[a]
    x, y = min((min(g[b], g[c]), max(g[b], g[c])) for g in frames)
    return frames[0][a], x, y


def integer(x):
    require(type(x) is int, "expected integer")
    return x


class Certificate:
    def __init__(self, faces, data):
        self.n = integer(data["n"])
        require(self.n in TARGETS and data["kind"] in ("coil", "snake"), "unknown case")
        self.snake = data["kind"] == "snake"
        for field in ("root", "cut"):
            for row in data[field]:
                for v in row:
                    integer(v)
        self.facets = Weights(faces, dict(root=data["root"], cut=data["cut"], mom=[]), self.n)
        self.flags = {}
        for a, shift, weight, terms in data["flags"]:
            require(0 <= integer(a) < 256 and FRAMES[a][0][a] == a, "bad three-face base")
            require(integer(weight) >= 0, "negative flag multiplier")
            if shift is not None:
                integer(shift)
            h = {}
            for b, value in terms:
                require(0 <= integer(b) < 256 and b not in h, "bad layer mask")
                h[b] = integer(value)
            self.flags.setdefault(a, []).append((shift, weight, h))

        constant, rows = data["six"]
        self.default = integer(constant), 0, 0
        self.six = {}
        for mask, h, b0, b1 in rows:
            require(integer(mask) not in self.six, "duplicate six-face coefficient")
            self.six[mask] = integer(h), integer(b0), integer(b1)

    @cache
    def moment(self, a, b, c):
        r = self.n - 3
        total = 0
        for g in FRAMES[a]:
            for shift, weight, h in self.flags.get(a, ()):
                x, y = h.get(g[b], 0), h.get(g[c], 0)
                value = x*x + 2*(r-1)*x*y + y*y
                if shift is not None:
                    value = r * (value - (2*shift + 1)*(x + y)) + 2*shift*(shift + 1)
                total += weight * value
        return total

    def score(self, mask, sides, triples):
        h = self.six.get(mask, self.default)[0]
        return (UNIT * mask.bit_count() + (UNIT // SIX_UNIT) * h
                + sum(self.facets.side(*s) for s in sides)
                + sum(self.moment(*t) for t in triples))

    def bound(self, total, samples=1):
        """Apply the endpoint correction to the mean of one or more scores."""
        n = self.n
        w0, w1 = self.facets.endpoint
        # The six-face terms enter with the opposite sign. Including zero
        # in the minimum is conservative, even for a fully populated table.
        b0, b1 = (min([0] + [v[d] for v in self.six.values()]) for d in (1, 2))
        correction = (5*((n-4)*w0 + 4*w1) - (UNIT // SIX_UNIT)*((n-5)*b0 + 5*b1))
        num = n * (1 << (n-5)) * total + 2 * self.snake * correction * samples
        den = n * UNIT * samples
        edges = num // den - 1 if self.snake else 2*(num // (2*den))
        return num, den, edges


def verify_six(program, masks, certificates):
    allowed = set(masks)
    for cert in certificates:
        require(cert.six.keys() <= allowed, "unknown five-face coefficient")
    lines = [" ".join(str(cert.n) for cert in certificates)]
    for mask in masks:
        row = [mask]
        for cert in certificates:
            row.extend(cert.six.get(mask, cert.default))
        lines.append(" ".join(map(str, row)))
    subprocess.run([str(program.resolve())], input="\n".join(lines) + "\n", text=True, check=True)


def describe(faces, mask, splits, ridges):
    sides = [faces.descriptor(base, other) for x, y in splits
             for base, other in ((x, y), (y, x))]
    triples = [canonical(block[i], block[i ^ 1], block[i ^ 2])
               for block in project(mask, ridges) for i in range(4)]
    return sides, triples


def witness_test(cert, faces, facets, ridges, scores):
    """Test the averaging and frame conventions on every slice of a known Q9 example."""
    data = json.loads(Path(__file__).with_name("lower-witnesses.json").read_text(encoding="utf-8"))
    steps = data["snake" if cert.snake else "coil"]
    require(check_witness(steps, 191 if cert.snake else 192, not cert.snake), "invalid witness")
    v = 0
    occupied = {v}
    for step in steps:
        v ^= 1 << int(step)
        occupied.add(v)
    total = samples = 0
    for axes in combinations(range(9), 5):
        fixed = [i for i in range(9) if i not in axes]
        layers = [0] * 16
        for v in occupied:
            i = sum((v >> j & 1) << k for k, j in enumerate(fixed))
            u = sum((v >> j & 1) << k for k, j in enumerate(axes))
            layers[i] |= 1 << u
        for mask in layers:
            splits = project(mask, facets)
            a, b = min((faces.representative[l], faces.least_partner(l, r))
                       for x, y in splits for l, r in ((x, y), (y, x)))
            rep = a | b << 16
            value = cert.score(rep, *describe(faces, mask, splits, ridges))
            require(value == scores[rep], "score depends on orientation")
            total += value
            samples += 1
    num, den, _ = cert.bound(total, samples)
    require(num >= den * len(occupied), "witness violates averaging bound")


def check(program, path):
    data = json.loads(path.read_text(encoding="utf-8"), parse_float=reject_float,
                      parse_constant=reject_float)
    faces = FourFaces()
    certificates = [Certificate(faces, d) for d in data]
    expected = [(n, flag) for n in TARGETS for flag in (False, True)]
    require([(c.n, c.snake) for c in certificates] == expected, "incomplete case list")
    facets = list(sections(5, 1))
    ridges = list(sections(5, 2))
    representatives = list(faces.representatives(facets))
    require(len(faces.reps) == 102 and len(faces.representative) == 14911
            and len(representatives) == 20594, "incomplete face census")
    verify_six(program, [m for m, _ in representatives], certificates)

    maxima = {}
    witness_scores = {c: {} for c in certificates if c.n == 9}
    for mask, splits in representatives:
        sides, triples = describe(faces, mask, splits, ridges)
        for cert in certificates:
            value = cert.score(mask, sides, triples)
            maxima[cert] = max(maxima.get(cert, value), value)
            if cert.n == 9:
                witness_scores[cert][mask] = value
    for cert, scores in witness_scores.items():
        witness_test(cert, faces, facets, ridges, scores)
    for cert in certificates:
        num, den, edges = cert.bound(maxima[cert])
        target = TARGETS[cert.n][cert.snake]
        name = "snake" if cert.snake else "coil"
        print(cert.n, name, "maximum score", maxima[cert], "vertices", f"{num}/{den}",
              "edge bound", edges)
        require(16*(cert.n-3) <= target and edges <= target, "layer certificate misses target")
    print("All ten layer bounds verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, help="compiled extensions.cpp")
    parser.add_argument("--weights", type=Path, default=Path(__file__).with_name("layers.json"))
    args = parser.parse_args()
    check(args.program, args.weights)
