"""Exact check of every claim in this experiment, with the Python standard library only.

Run: python3 -E -B -O verify.py

The checks rest on one lemma, proved in README.md. Let K be a nonempty set of 4-element facets on a vertex set V
in which every vertex lies in a facet and every 3-element subset of a facet lies in exactly two facets, and let
p: V -> R^4 be such that for every facet F the points p(F) are affinely independent and all points p(v), v outside
F, lie strictly on one side of the hyperplane through p(F). Then conv p(V) is a simplicial 4-polytope whose facets
are exactly the simplices conv p(F), F in K.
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
    "sources/lutz10-current-entries.txt": "06ecde2cbfb747639f41879f0e7f845f57999b5ef3854ba3c60df5cf88f12bd5",
}

# The thirteen spheres of Firsching's Question 2: his label (an older order of Lutz's enumeration) and the entry
# manifold_3_10_<entry> of Lutz's current list 3_manifolds_10_all.txt.gz with the same sphere.
OPEN_INSCRIBABILITY = {2458: 248506, 7037: 248821, 8059: 242919, 8062: 242922, 116369: 210033, 116370: 210034,
                       116407: 210071, 116434: 210098, 116437: 210101, 134098: 227762, 136359: 230023,
                       136366: 230030, 136376: 230040}

# The largest absolute value of a coordinate in the F374225 certificate, as stated in README.md.
LARGEST_COORDINATE = 70794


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


def parse_facets(text, name=None):
    """Facets written as bracketed vertex lists, such as [0 1 4 8], or as 'NAME = { ... }' with the given name."""
    body = text
    if name is not None:
        named = re.fullmatch(r"\s*([A-Z] [0-9]+) = \{(.*)\}\s*", text, re.S)
        require(named is not None and named.group(1) == name, f"the facet list is not headed {name!r}")
        body = named.group(2)
    require(re.fullmatch(r"\s*(\[[0-9]+(?: [0-9]+)*\]\s*)+", body) is not None, "the facet list is malformed")
    facets = [tuple(sorted(int(x) for x in m.split())) for m in re.findall(r"\[([0-9 ]+)\]", body)]
    require(all(len(F) == 4 and len(set(F)) == 4 for F in facets), "a facet does not have 4 distinct vertices")
    require(len(set(facets)) == len(facets), "a facet is listed twice")
    return sorted(facets)


def sphere_combinatorics(facets):
    """Check that the facets form a closed pseudomanifold with a connected facet graph; return its numbers."""
    require(len(set(facets)) == len(facets), "a facet is listed twice")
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


RATIONAL = r"\s*-?[0-9]+(?:/[0-9]+)?\s*"
POINT = rf"\[{RATIONAL}(?:,{RATIONAL})*\]"


def parse_rational_points(text):
    """Points written as [[x, y, z, w], ...] with rational entries such as -3/7."""
    require(re.fullmatch(rf"\s*\[\s*{POINT}(?:\s*,\s*{POINT})*\s*\]\s*", text) is not None,
            "the list of points is malformed")
    return [[Fraction(x.strip()) for x in m.split(",")] for m in re.findall(r"\[([^\[\]]+)\]", text)]


def parse_lutz_entries(text):
    """Blocks 'manifold_3_10_<k>=[[1,2,3,4],...]' of Lutz's list, with vertices shifted to start at 0."""
    entries = {}
    facet = r"\[\s*[0-9]+\s*(?:,\s*[0-9]+\s*)*\]"
    for m in re.finditer(r"manifold_3_10_([0-9]+)=(\[[^=]*\])", text):
        body = m.group(2)
        require(re.fullmatch(rf"\[\s*{facet}(?:\s*,\s*{facet})*\s*\]", body) is not None,
                f"entry {m.group(1)} is malformed")
        require(int(m.group(1)) not in entries, f"entry {m.group(1)} appears twice")
        entries[int(m.group(1))] = sorted(tuple(sorted(int(x) - 1 for x in f.split(",")))
                                          for f in re.findall(r"\[([0-9,\s]+)\]", body))
    require(re.sub(r"manifold_3_10_[0-9]+=\[[^=]*\]", "", text).strip() == "", "the list has stray text")
    return entries


def isomorphic(A, B):
    """Whether a bijection from the vertices of A to those of B maps the facets of A onto the facets of B.

    A and B are collections of facets without repeats, each facet a collection of vertices in any order. Backtracking
    over all degree-preserving bijections, cut off when a facet whose vertices are all mapped leaves B.
    """
    A = [tuple(sorted(F)) for F in A]
    target = {tuple(sorted(F)) for F in B}
    vertices_a = sorted(set(itertools.chain.from_iterable(A)))
    vertices_b = sorted(set(itertools.chain.from_iterable(target)))
    require(len(set(A)) == len(A) and len(target) == len(B), "a facet is listed twice")
    if len(A) != len(target) or len(vertices_a) != len(vertices_b):
        return False
    degree_a = {v: sum(v in F for F in A) for v in vertices_a}
    degree_b = {v: sum(v in F for F in target) for v in vertices_b}
    order = sorted(vertices_a, key=lambda v: -degree_a[v])
    image = {}

    def consistent():
        return all(tuple(sorted(image[v] for v in F)) in target for F in A if all(v in image for v in F))

    def extend(i):
        if i == len(order):
            return True
        a = order[i]
        for b in vertices_b:
            if b not in image.values() and degree_b[b] == degree_a[a]:
                image[a] = b
                if consistent() and extend(i + 1):
                    return True
                del image[a]
        return False

    return extend(0)


def parse_labelled_realizations(text):
    """Lines 'r2458:  [[...], ...]' from Firsching's file of realizations of simplicial 3-spheres."""
    found = {}
    for line in text.splitlines():
        label, _, body = line.partition(":")
        require(re.fullmatch(r"r[0-9]+", label) is not None, f"unexpected label {label!r}")
        require(int(label[1:]) not in found, f"label {label} appears twice")
        found[int(label[1:])] = parse_rational_points(body)
    return found


def no_repeated_keys(pairs):
    keys = [k for k, _ in pairs]
    require(len(set(keys)) == len(keys), "a JSON object repeats a key")
    return dict(pairs)


def integer_points(path):
    """The points of a certificate file {"points": [[x, y, z, w], ...]} with integer coordinates."""
    with open(path) as f:
        cert = json.load(f, object_pairs_hook=no_repeated_keys)
    require(list(cert) == ["points"], f"{path.name} must hold exactly the key points")
    points = cert["points"]
    require(all(type(x) is int for p in points for x in p), f"{path.name} has a coordinate that is not an integer")
    return points


def main():
    try:
        report = []
        f374225 = parse_facets(source_text("sources/f374225-facets.txt"), name="F 374225")
        numbers = sphere_combinatorics(f374225)
        require(numbers == {"vertices": 12, "edges": 66, "ridges": 108, "facets": 54},
                f"F374225 has unexpected numbers {numbers}")
        report.append(f"F374225: closed pseudomanifold with connected facet graph, {numbers}, neighborly")

        points = integer_points(HERE / "certificates/f374225-realization.json")
        count = check_realization(f374225, points)
        largest = max(abs(x) for p in points for x in p)
        require(largest == LARGEST_COORDINATE, f"the largest coordinate is {largest}, not {LARGEST_COORDINATE}")
        report.append(f"F374225 realization: {count} strict inequalities hold; largest coordinate {largest}")
        require(hull_facets(points) == f374225, "the hull facets of the points are not the facets of F374225")
        report.append("F374225 realization: of all 495 sets of 4 points, exactly the 54 facets of F374225 span "
                      "a hyperplane with the other 8 points strictly on one side")

        t2775 = parse_facets(source_text("sources/t2775-facets.txt"), name="T 2775")
        numbers = sphere_combinatorics(t2775)
        require(numbers["vertices"] == 14 and numbers["facets"] == 49, f"T2775 has unexpected numbers {numbers}")
        report.append(f"T2775: closed pseudomanifold with connected facet graph, {numbers}")

        realizations = parse_labelled_realizations(source_text("sources/lutz10-open-inscribability.txt"))
        require(sorted(realizations) == sorted(OPEN_INSCRIBABILITY), "the source does not hold the thirteen spheres")
        lutz = parse_lutz_entries(source_text("sources/lutz10-current-entries.txt"))
        require(sorted(lutz) == sorted(OPEN_INSCRIBABILITY.values()), "the Lutz entries are not the thirteen")
        for label, entry in OPEN_INSCRIBABILITY.items():
            points = realizations[label]
            facets = hull_facets(points)
            require(facets, f"Lutz {label}: the source points span no facet")
            numbers = sphere_combinatorics(facets)
            require(numbers["vertices"] == 10, f"Lutz {label}: the polytope does not have 10 vertices")
            check_realization(facets, points)
            require(isomorphic(facets, lutz[entry]), f"Lutz {label}: not isomorphic to manifold_3_10_{entry}")
            report.append(f"Lutz {label}: source realization spans a simplicial 4-polytope {numbers}, "
                          f"isomorphic to manifold_3_10_{entry}")

        for line in report:
            print(line)
        print("all checks passed")
        return 0
    except CheckFailed as e:
        print(f"CHECK FAILED: {e}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
