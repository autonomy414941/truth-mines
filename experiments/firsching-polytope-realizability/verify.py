"""Exact check of every claim in this experiment, with the Python standard library only.

Run: python3 -E -B -O verify.py

The checks rest on one lemma, proved in README.md. Let K be a set of 4-element facets on a vertex set V in which
every 3-element subset of a facet lies in exactly two facets, and let p: V -> R^4 be such that for every facet F
the points p(F) are affinely independent and all points p(v), v outside F, lie strictly on one side of the
hyperplane through p(F). Then conv p(V) is a simplicial 4-polytope whose facets are exactly the simplices
conv p(F), F in K.
"""
import hashlib
import itertools
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

# SHA-256 of the source files, which are copied from the primary sources named in README.md.
SOURCES = {
    "sources/f374225-facets.txt": "8633b4e95b2351dcdb460ff4b095772c174c78f1f25157270705a80ac463073e",
    "sources/t2775-facets.txt": "af9d775c9186d0715a4de62f0923d48cdb6737f755b18ed087c609294f5c3821",
    "sources/lutz10-open-inscribability.txt": "c7ac1f83330fceb9a55bc79d744cc92aab9d0da67a5a1508f78c47a7ba5f100a",
}

# The thirteen spheres of Firsching's Question 2, in Lutz's numbering.
OPEN_INSCRIBABILITY = (2458, 7037, 8059, 8062, 116369, 116370, 116407, 116434, 116437, 134098, 136359, 136366,
                       136376)


class CheckFailed(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckFailed(message)


def source_text(name, data=None, digest=None):
    data = (HERE / name).read_bytes() if data is None else data
    digest = SOURCES[name] if digest is None else digest
    require(hashlib.sha256(data).hexdigest() == digest, f"{name} does not have the recorded SHA-256")
    return data.decode("ascii")


def parse_facets(text):
    """Facets written as bracketed vertex lists, such as [0 1 4 8]."""
    facets = [tuple(sorted(int(x) for x in m.split())) for m in re.findall(r"\[([0-9 ]+)\]", text)]
    require(facets, "no facets found")
    require(all(len(F) == 4 and len(set(F)) == 4 for F in facets), "a facet does not have 4 distinct vertices")
    require(len(set(facets)) == len(facets), "a facet is listed twice")
    return sorted(facets)


def sphere_combinatorics(facets):
    """Check that the facets form a closed pseudomanifold with a connected facet graph; return its numbers."""
    vertices = sorted(set(itertools.chain.from_iterable(facets)))
    require(vertices == list(range(len(vertices))), "the vertices are not 0, 1, ..., n-1")
    containing = {}
    for i, F in enumerate(facets):
        for R in itertools.combinations(F, 3):
            containing.setdefault(R, []).append(i)
    require(all(len(fs) == 2 for fs in containing.values()), "a ridge does not lie in exactly two facets")
    seen, stack = {0}, [0]
    while stack:
        i = stack.pop()
        for R in itertools.combinations(facets[i], 3):
            for j in containing[R]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
    require(len(seen) == len(facets), "the facet graph is not connected")
    edges = {E for F in facets for E in itertools.combinations(F, 2)}
    return {"vertices": len(vertices), "edges": len(edges), "ridges": len(containing), "facets": len(facets)}


def det(rows):
    """Determinant of a square matrix of Fractions or ints, by Gaussian elimination."""
    M = [[Fraction(x) for x in row] for row in rows]
    n, result = len(M), Fraction(1)
    for c in range(n):
        r = next((r for r in range(c, n) if M[r][c] != 0), None)
        if r is None:
            return Fraction(0)
        if r != c:
            M[c], M[r] = M[r], M[c]
            result = -result
        result *= M[c][c]
        for r2 in range(c + 1, n):
            f = M[r2][c] / M[c][c]
            if f:
                for k in range(c, n):
                    M[r2][k] -= f * M[c][k]
    return result


def rank(rows):
    M = [[Fraction(x) for x in row] for row in rows]
    rk, cols = 0, len(M[0]) if M else 0
    for c in range(cols):
        r = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if r is None:
            continue
        M[rk], M[r] = M[r], M[rk]
        for r2 in range(len(M)):
            if r2 != rk and M[r2][c]:
                f = M[r2][c] / M[rk][c]
                M[r2] = [a - f * b for a, b in zip(M[r2], M[rk])]
        rk += 1
    return rk


def side(points, F, v):
    """Sign of det[1 p_F; 1 p_v]: on which side of the hyperplane through p(F) the point p(v) lies."""
    d = det([[1] + list(points[u]) for u in F] + [[1] + list(points[v])])
    return (d > 0) - (d < 0)


def check_realization(facets, points):
    """Check the hypotheses of the lemma; return the number of strict inequalities checked."""
    n = len(points)
    require(n == 1 + max(max(F) for F in facets), "the number of points is not the number of vertices")
    require(all(len(p) == 4 for p in points), "a point is not in R^4")
    count = 0
    for F in facets:
        base = points[F[0]]
        require(rank([[a - b for a, b in zip(points[u], base)] for u in F[1:]]) == 3,
                f"the points of facet {F} are affinely dependent")
        signs = {side(points, F, v) for v in range(n) if v not in F}
        require(0 not in signs, f"a point lies on the hyperplane of facet {F}")
        require(len(signs) == 1, f"points lie on both sides of the hyperplane of facet {F}")
        count += n - 4
    return count


def hull_facets(points):
    """The 4-element sets of points that span a hyperplane with all other points strictly on one side."""
    n = len(points)
    facets = []
    for F in itertools.combinations(range(n), 4):
        if rank([[a - b for a, b in zip(points[u], points[F[0]])] for u in F[1:]]) != 3:
            continue
        signs = {side(points, F, v) for v in range(n) if v not in F}
        if len(signs) == 1 and 0 not in signs:
            facets.append(F)
    return facets


def parse_rational_points(text):
    """Points written as [[x, y, z, w], ...] with rational entries such as -3/7."""
    points = [[Fraction(x.strip()) for x in m.split(",")] for m in re.findall(r"\[([^\[\]]+)\]", text)]
    require(points, "no points found")
    return points


def parse_labelled_realizations(text):
    """Lines 'r2458:  [[...], ...]' from Firsching's file of realizations of simplicial 3-spheres."""
    found = {}
    for line in text.splitlines():
        label, _, body = line.partition(":")
        require(re.fullmatch(r"r[0-9]+", label) is not None, f"unexpected label {label!r}")
        found[int(label[1:])] = parse_rational_points(body)
    return found


def integer_points(path):
    """The points of a certificate file {"points": [[x, y, z, w], ...]} with integer coordinates."""
    with open(path) as f:
        points = json.load(f)["points"]
    require(all(type(x) is int for p in points for x in p), f"{path.name} has a coordinate that is not an integer")
    return points


def main():
    try:
        report = []
        f374225 = parse_facets(source_text("sources/f374225-facets.txt"))
        numbers = sphere_combinatorics(f374225)
        require(numbers == {"vertices": 12, "edges": 66, "ridges": 108, "facets": 54},
                f"F374225 has unexpected numbers {numbers}")
        report.append(f"F374225: closed pseudomanifold with connected facet graph, {numbers}, neighborly")

        points = integer_points(HERE / "certificates/f374225-realization.json")
        count = check_realization(f374225, points)
        report.append(f"F374225 realization: {count} strict inequalities hold; largest coordinate "
                      f"{max(abs(x) for p in points for x in p)}")

        t2775 = parse_facets(source_text("sources/t2775-facets.txt"))
        numbers = sphere_combinatorics(t2775)
        require(numbers["vertices"] == 14 and numbers["facets"] == 49, f"T2775 has unexpected numbers {numbers}")
        report.append(f"T2775: closed pseudomanifold with connected facet graph, {numbers}")

        realizations = parse_labelled_realizations(source_text("sources/lutz10-open-inscribability.txt"))
        require(sorted(realizations) == sorted(OPEN_INSCRIBABILITY), "the source does not hold the thirteen spheres")
        for label in OPEN_INSCRIBABILITY:
            points = realizations[label]
            facets = hull_facets(points)
            numbers = sphere_combinatorics(facets)
            check_realization(facets, points)
            report.append(f"Lutz {label}: source realization spans a simplicial 4-polytope {numbers}")

        for line in report:
            print(line)
        print("all checks passed")
        return 0
    except CheckFailed as e:
        print(f"CHECK FAILED: {e}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
