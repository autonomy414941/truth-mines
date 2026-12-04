"""Certificates that the prism of a triangle-free graph with an isolatable vertex is not well-covered.

The prism of G has two copies of G (layer 1 and layer 2) and an edge between the two copies of every
vertex. A vertex x of G is isolatable when some independent set J has V(G) - N[J] = {x}; such a J is
an isolating set of x. A certificate is an independent set S of the prism together with a vertex w
of the prism that has two neighbours of degree one in the prism minus N[S]. A graph with such a
certificate is not well-covered (Lemma 1 of README.md).

`certificate(adj, n, x, far)` follows the proof in README.md step by step and returns a certificate
for a triangle-free graph and an isolatable vertex x that has a neighbour. `check_certificate`
verifies a certificate from the definitions alone.

Reads graph6 lines on stdin. For every graph, every isolatable vertex x with a neighbour, and every
admissible choice of the set Q of the proof, it builds a certificate and checks it. It also checks
every certificate that Lemmas 2, 3 and 4 give for any isolating set (`local_certificates`). The last
line reports how many certificates each step of the proof produced.
"""
import sys
from collections import Counter

from enumerate_well_covered_prisms import decode_graph6, maximal_independent_sets


def members(mask):
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def open_neighbourhood(adj, mask):
    out = 0
    for v in members(mask):
        out |= adj[v]
    return out


def isolating_sets(adj, n, x):
    """All independent sets J with V - N[J] = {x}."""
    rest = ((1 << n) - 1) & ~adj[x] & ~(1 << x)
    return [J for J in maximal_independent_sets(adj, rest) if not adj[x] & ~open_neighbourhood(adj, J)]


def far_parts(adj, n, x):
    """The inclusion-maximal sets among the far parts J - N(N(x)) of the isolating sets J of x."""
    second = open_neighbourhood(adj, adj[x])
    parts = {J & ~second for J in isolating_sets(adj, n, x)}
    return sorted(q for q in parts if not any(q != other and q & ~other == 0 for other in parts))


def certificate(adj, n, x, far=None):
    """Return (step, layer1, layer2, support, leaf, leaf) for an isolatable vertex x with a neighbour.

    layer1 and layer2 are bit sets of vertices of G: the certificate set S consists of the copies in
    layer 1 of the vertices of layer1 and the copies in layer 2 of the vertices of layer2. The support
    and the leaves are (vertex, layer) pairs. `far` is the set Q of the proof, an inclusion-maximal
    far part; by default the first one.
    """
    full = (1 << n) - 1
    nbrs = adj[x]
    ys = members(nbrs)
    second = open_neighbourhood(adj, nbrs)
    outside = full & ~nbrs & ~(1 << x)
    if far is None:
        far = far_parts(adj, n, x)[0]
    # The isolating sets whose far part is Q. By the choice of Q these are the ones that contain Q.
    family = [J for J in isolating_sets(adj, n, x) if J & far == far]
    assert family and ys
    assert all(J & ~second == far for J in family)
    # R: the vertices outside N[x] and outside N[Q].
    remote = outside & ~far & ~open_neighbourhood(adj, far)

    for J in family:
        near = J & ~far
        # Lemma 2: a maximal independent set of G - N[x] - near that contains Q and misses N(y).
        for extra in maximal_independent_sets(adj, remote & ~near):
            chosen = extra | far
            missed = nbrs & ~open_neighbourhood(adj, chosen)
            if missed:
                return 'vertical', chosen, near, (x, 1), (x, 2), (members(missed)[0], 1)
        hit = {y: J & adj[y] for y in ys}
        # Lemma 3: two neighbours of x with the same neighbours in J.
        for i, y in enumerate(ys):
            for y2 in ys[i + 1:]:
                if hit[y] == hit[y2]:
                    return 'twins', J & ~hit[y], hit[y], (x, 1), (y, 1), (y2, 1)
        # Lemma 4: no hit[z] lies inside hit[y], and a vertex of hit[y] has a second neighbour in N(x).
        for y in ys:
            if any(hit[z] & ~hit[y] == 0 for z in ys if z != y):
                continue
            for a in members(hit[y]):
                others = adj[a] & nbrs & ~(1 << y)
                if others:
                    inner = 0
                    for u in members(adj[a] & ~nbrs):
                        if adj[u] & J & ~hit[y] == 0:
                            inner |= 1 << u
                    return ('shared', J & ~hit[y], inner | 1 << members(others)[0],
                            (y, 1), (x, 1), (a, 1))

    # Lemma 6: every vertex of R lies in a member of the family and has exactly one neighbour in N(x).
    assert all(any(J >> v & 1 for J in family) for v in members(remote))
    assert all((adj[v] & nbrs).bit_count() == 1 for v in members(remote))

    for J in family:
        near = J & ~far
        for y in ys:
            out = members(adj[y] & remote & ~J)
            # Lemma 7: y has a neighbour in R outside J.
            assert out
            # Lemma 8: two neighbours of y in R outside J.
            if len(out) >= 2:
                return 'star', far | nbrs & ~(1 << y), near, (y, 1), (out[0], 1), (out[1], 1)

    # Lemmas 9 and 10 for one member J of the family: y has exactly one neighbour b[y] in R outside J,
    # these vertices form an independent set, the set J* of Lemma 9 is in the family, and y has a
    # neighbour t[y] in J that is adjacent to some b[z]. There is exactly one such t[y], because the
    # search for Lemma 8 above covered J* as well.
    J = family[0]
    near = J & ~far
    b, t = {}, {}
    for y in ys:
        b[y] = members(adj[y] & remote & ~J)[0]
    everyone = sum(1 << v for v in b.values())
    assert everyone == remote & ~J
    assert not everyone & open_neighbourhood(adj, everyone)
    assert everyone | far | near & ~open_neighbourhood(adj, everyone) in family
    for y in ys:
        touching = members(adj[y] & J & open_neighbourhood(adj, everyone))
        assert len(touching) == 1
        t[y] = touching[0]
    # Lemma 11: write y -> z when t[y] is adjacent to b[z]. Some w -> y -> z has no arrow w -> z.
    for y in ys:
        heads = [z for z in ys if adj[t[y]] >> b[z] & 1]
        tails = [w for w in ys if adj[t[w]] >> b[y] & 1]
        assert heads
        for z in heads:
            for w in tails:
                if not adj[t[w]] >> b[z] & 1:
                    return ('path', far | nbrs & ~(1 << y), 1 << b[z] | 1 << t[w],
                            (y, 1), (t[y], 1), (b[y], 1))
    raise AssertionError('the relation -> is transitive, which the proof excludes')


def local_certificates(adj, n, x):
    """Yield every certificate that Lemmas 2, 3 and 4 give, over all isolating sets of x."""
    full = (1 << n) - 1
    nbrs = adj[x]
    ys = members(nbrs)
    second = open_neighbourhood(adj, nbrs)
    outside = full & ~nbrs & ~(1 << x)
    for J in isolating_sets(adj, n, x):
        near = J & second
        for chosen in maximal_independent_sets(adj, outside & ~near):
            for y in members(nbrs & ~open_neighbourhood(adj, chosen)):
                yield 'vertical', chosen, near, (x, 1), (x, 2), (y, 1)
        hit = {y: J & adj[y] for y in ys}
        for i, y in enumerate(ys):
            for y2 in ys[i + 1:]:
                if hit[y] == hit[y2]:
                    yield 'twins', J & ~hit[y], hit[y], (x, 1), (y, 1), (y2, 1)
        for y in ys:
            if any(hit[z] & ~hit[y] == 0 for z in ys if z != y):
                continue
            for a in members(hit[y]):
                for y2 in members(adj[a] & nbrs & ~(1 << y)):
                    inner = 0
                    for u in members(adj[a] & ~nbrs):
                        if adj[u] & J & ~hit[y] == 0:
                            inner |= 1 << u
                    yield 'shared', J & ~hit[y], inner | 1 << y2, (y, 1), (x, 1), (a, 1)


def check_certificate(adj, n, layer1, layer2, support, leaf_a, leaf_b):
    """True when (layer1, layer2) is independent in the prism and both leaves hang at the support."""
    if layer1 & layer2:
        return False
    for mask in (layer1, layer2):
        if any(adj[v] & mask for v in members(mask)):
            return False
    closed1 = layer1 | open_neighbourhood(adj, layer1) | layer2
    closed2 = layer2 | open_neighbourhood(adj, layer2) | layer1

    def present(vertex):
        v, layer = vertex
        return not (closed1 if layer == 1 else closed2) >> v & 1

    def remaining_neighbours(vertex):
        v, layer = vertex
        found = [(u, layer) for u in members(adj[v]) if present((u, layer))]
        if present((v, 3 - layer)):
            found.append((v, 3 - layer))
        return found

    if leaf_a == leaf_b or not all(present(v) for v in (support, leaf_a, leaf_b)):
        return False
    return remaining_neighbours(leaf_a) == [support] and remaining_neighbours(leaf_b) == [support]


def has_triangle(adj, n):
    return any(adj[u] & adj[v] for u in range(n) for v in members(adj[u]) if v > u)


def main():
    steps = Counter()
    graphs = pairs = choices = local = failed = 0
    for line in sys.stdin:
        if not line.strip() or line.startswith('>'):
            continue
        n, adj = decode_graph6(line)
        if has_triangle(adj, n):
            raise SystemExit('not triangle-free: %s' % line.strip())
        graphs += 1
        for x in range(n):
            if not adj[x] or not isolating_sets(adj, n, x):
                continue
            pairs += 1
            for far in far_parts(adj, n, x):
                choices += 1
                step, layer1, layer2, support, leaf_a, leaf_b = certificate(adj, n, x, far)
                steps[step] += 1
                if not check_certificate(adj, n, layer1, layer2, support, leaf_a, leaf_b):
                    failed += 1
                    print('FAILED %s x=%d step=%s' % (line.strip(), x, step), flush=True)
            for step, layer1, layer2, support, leaf_a, leaf_b in local_certificates(adj, n, x):
                local += 1
                if not check_certificate(adj, n, layer1, layer2, support, leaf_a, leaf_b):
                    failed += 1
                    print('FAILED %s x=%d local step=%s' % (line.strip(), x, step), flush=True)
    print('graphs=%d pairs=%d choices=%d local=%d failed=%d %s' % (
        graphs, pairs, choices, local, failed,
        ' '.join('%s=%d' % kv for kv in sorted(steps.items()))), flush=True)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
