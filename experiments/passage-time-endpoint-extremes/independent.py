"""Exact periodic-lattice cut enumeration from the blind verifier."""
from collections import Counter
from itertools import combinations
from math import comb


def bit_indices(m):
    out = []
    i = 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


def torus_graph(n_rows, n_cols):
    """Discrete torus Z_n_rows x Z_n_cols, vertex (r, c) -> r * n_cols + c.

    Edge r*n_cols + c is horizontal (r,c)-(r,c+1). Edge n_rows*n_cols + r*n_cols + c
    is vertical (r,c)-(r+1,c). Both coordinates wrap around.
    """
    def vid(r, c):
        return (r % n_rows) * n_cols + (c % n_cols)

    edges = [(vid(r, c), vid(r, c + 1)) for r in range(n_rows) for c in range(n_cols)]
    edges += [(vid(r, c), vid(r + 1, c)) for r in range(n_rows) for c in range(n_cols)]
    return n_rows * n_cols, edges


def star_masks(nv, edges):
    """star[v] = bitmask of the edges incident to v."""
    st = [0] * nv
    for i, (u, v) in enumerate(edges):
        st[u] |= 1 << i
        st[v] |= 1 << i
    return st


def all_cuts_gray(nv, st):
    """cut[S] = delta(S) for every vertex subset S. Computed as the XOR of the stars of
    the vertices in S (an edge with both ends in S cancels) along a Gray-code walk."""
    n = 1 << nv
    cut = [0] * n
    visited = bytearray(n)
    visited[0] = 1
    s = 0
    m = 0
    for i in range(1, n):
        b = (i & -i).bit_length() - 1
        s ^= 1 << b
        m ^= st[b]
        cut[s] = m
        visited[s] = 1
    return cut, sum(visited) == n


def cut_direct(S, edges):
    """delta(S) straight from the definition: edges with exactly one end in S."""
    m = 0
    for i, (u, v) in enumerate(edges):
        if ((S >> u) ^ (S >> v)) & 1:
            m |= 1 << i
    return m


def counts_to_power_basis(counts, n):
    """Integer coefficients of sum_k counts[k] q^k (1-q)^(n-k) in the basis 1, q, ..., q^n."""
    out = [0] * (n + 1)
    for k, a in enumerate(counts):
        if a:
            for j in range(n - k + 1):
                out[k + j] += a * comb(n - k, j) * (-1) ** j
    return out


def union_event_power_basis(st, x, y):
    """Power-basis coefficients of P(A_x or A_y), found by enumerating every failure
    pattern of the edges in star(x) U star(y)."""
    idx = bit_indices(st[x] | st[y])
    n = len(idx)
    counts = [0] * (n + 1)
    for bits in range(1 << n):
        F = 0
        for j in range(n):
            if (bits >> j) & 1:
                F |= 1 << idx[j]
        if (F & st[x]) == st[x] or (F & st[y]) == st[y]:
            counts[bits.bit_count()] += 1
    return counts_to_power_basis(counts, n)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def enumerate_cuts(rows, cols):
    nv, edges = torus_graph(rows, cols)
    stars = star_masks(nv, edges)
    cuts, covered = all_cuts_gray(nv, stars)
    require(covered, "Gray code missed a subset")
    require(all(cut_direct(vertices, edges) == boundary
                for vertices, boundary in enumerate(cuts)), "edge incidence")
    # Each nontrivial boundary is represented by a set and its complement.
    require(set(Counter(cuts).values()) == {2}, "complementary subsets")
    small = {boundary for boundary in cuts if 0 < boundary.bit_count() <= 6}
    return edges, stars, small


def check():
    edges, stars, small = enumerate_cuts(4, 4)
    dominoes = {stars[u] ^ stars[v] for u, v in edges}
    require(len(stars) == 16 and all(s.bit_count() == 4 for s in stars), "singletons")
    require(len(dominoes) == 32 and all(d.bit_count() == 6 for d in dominoes), "dominoes")
    require(small == set(stars) | dominoes, "classification of all small cuts")

    adjacent = {frozenset(pair) for pair in edges}
    for u, v in combinations(range(16), 2):
        joint_size = 7 if frozenset((u, v)) in adjacent else 8
        poly = union_event_power_basis(stars, u, v)
        expected = [0] * (joint_size + 1)
        expected[4] = 2
        expected[joint_size] = -1
        require(poly == expected, "union polynomial for a pair of stars")

    # A narrow periodic strip has non-domino six-edge cuts.
    edges34, stars34, small34 = enumerate_cuts(3, 4)
    dominoes34 = {stars34[u] ^ stars34[v] for u, v in edges34}
    extra = small34 - set(stars34) - dominoes34
    require(bool(extra) and all(e.bit_count() == 6 for e in extra), "strip control")
    # Removing an edge gives a three-edge singleton boundary.
    damaged_stars = star_masks(16, edges[1:])
    require(min(s.bit_count() for s in damaged_stars) == 3, "deleted-edge control")
    print("65536 torus subsets; 16 singleton and 32 domino cuts; 120 pair polynomials")
    print("4096 thin-torus subsets; extra six-edge cuts and deleted-edge controls")


if __name__ == "__main__":
    check()
