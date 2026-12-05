"""Census of edge 3-paintability for small graphs of maximum degree 3 (needs nauty's geng on the PATH and
paint_game compiled in this directory: gcc -O2 -o paint_game paint_game.c).

  python3 paintability_census.py max-degree-3 8
      connected graphs with maximum degree exactly 3 on 4..8 vertices: how many there are, how many are
      3-edge-colourable, and which of those are not edge 3-paintable;
  python3 paintability_census.py cubic 4 6 8 10 [12]
      connected cubic graphs: 3-edge-colourable ones, those with signed one-factorization sum 0 (only these can
      fail, by Schauz's paintability Nullstellensatz), the ones that are not edge 3-paintable, and for each of
      those whether deleting any single edge makes it edge 3-paintable.  n = 12 takes several CPU hours.
Graphs are printed in graph6."""
import itertools
import subprocess
import sys


def parse(s):
    n = ord(s[0]) - 63
    bits = [((ord(ch) - 63) >> (5 - k)) & 1 for ch in s[1:] for k in range(6)]
    E, b = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[b]:
                E.append((i, j))
            b += 1
    return n, E


def geng(*args):
    res = subprocess.run(["geng", "-cq"] + list(args), capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError("geng failed: " + res.stderr.strip())
    return res.stdout.split()


def line_graph(E):
    return [(i, j) for i, j in itertools.combinations(range(len(E)), 2) if set(E[i]) & set(E[j])]


def edge_colourable(E, k):
    m = len(E)
    adj = [[] for _ in range(m)]
    for i, j in line_graph(E):
        adj[j].append(i)
    col = [-1] * m
    def rec(i):
        if i == m:
            return True
        for c in range(k):
            if all(col[j] != c for j in adj[i]):
                col[i] = c
                if rec(i + 1):
                    return True
        col[i] = -1
        return False
    return rec(0)


def signed_sum(n, E):
    """sum over unordered one-factorizations of the product of the matchings' crossing signs"""
    def crossing_sign(M):
        s = 1
        for (a, b), (c, d) in itertools.combinations(M, 2):
            if a < c < b < d or c < a < d < b:
                s = -s
        return s
    pms = []
    def rec(left, M):
        if not left:
            pms.append(frozenset(M))
            return
        v = min(left)
        for e in E:
            w = e[0] if e[1] == v else e[1] if e[0] == v else None
            if w is not None and w in left:
                rec(left - {v, w}, M + [e])
    rec(frozenset(range(n)), [])
    total = 0
    for A, B, C in itertools.combinations(pms, 3):
        if len(A | B | C) == len(E):
            total += crossing_sign(sorted(A)) * crossing_sign(sorted(B)) * crossing_sign(sorted(C))
    return total


def paintable(E):
    HE = line_graph(E)
    inp = "%d %d\n" % (len(E), len(HE)) + "".join("%d %d\n" % e for e in HE) + " ".join(["3"] * len(E)) + "\n"
    res = subprocess.run(["./paint_game"], input=inp, capture_output=True, text=True)
    out = res.stdout.split()
    if res.returncode != 0 or not out or out[0] not in ("paintable", "not"):
        raise RuntimeError("paint_game failed: " + res.stderr.strip())
    return out[0] == "paintable"


def max_degree_three(nmax):
    for n in range(4, nmax + 1):
        total = class1 = 0
        bad = []
        for g in geng("-D3", str(n)):
            nn, E = parse(g)
            if max(sum(v in e for e in E) for v in range(nn)) != 3:
                continue
            total += 1
            if not edge_colourable(E, 3):
                continue
            class1 += 1
            if not paintable(E):
                bad.append(g)
        print("n=%d max-degree-3=%d class1=%d not-edge-3-paintable=%d %s" % (n, total, class1, len(bad), " ".join(bad)),
              flush=True)


def cubic(orders):
    for n in orders:
        graphs = geng("-d3", "-D3", str(n))
        class1 = zero = 0
        for g in graphs:
            nn, E = parse(g)
            if not edge_colourable(E, 3):
                continue
            class1 += 1
            if signed_sum(nn, E) != 0:
                continue
            zero += 1
            if paintable(E):
                continue
            critical = all(paintable([f for f in E if f != e]) for e in E)
            print("  %s not edge 3-paintable; %s" % (g, "every edge deletion makes it paintable" if critical
                                                      else "some edge deletion keeps it non-paintable"), flush=True)
        print("n=%d cubic=%d class1=%d zero-sum=%d" % (n, len(graphs), class1, zero), flush=True)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "max-degree-3":
        max_degree_three(int(sys.argv[2]))
    elif len(sys.argv) >= 3 and sys.argv[1] == "cubic":
        cubic([int(x) for x in sys.argv[2:]])
    else:
        sys.exit(__doc__)
