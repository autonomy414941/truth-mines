"""Exhaustive check of well-covered prisms.

Reads graph6 lines on stdin (one graph per line, at most 62 vertices). For each graph G it decides
whether the prism of G (the Cartesian product of G with K2) is well-covered, that is, whether all
maximal independent sets of the prism have the same size. For every graph with a well-covered prism
it prints one line with the graph6 string, the order, the size, whether G itself is well-covered,
whether G contains a 4-cycle, and the isolatable vertices of G. A vertex x is isolatable when some
independent set J satisfies V(G) - N[J] = {x}. The last line is a summary.
"""
import sys


def decode_graph6(line):
    data = [ord(c) - 63 for c in line.strip()]
    n = data[0]
    adj = [0] * n
    k = 0
    for j in range(1, n):
        for i in range(j):
            if data[1 + k // 6] >> (5 - k % 6) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return n, adj


def maximal_independent_sets(adj, region):
    """Yield every maximal independent set of the subgraph induced on the bit set `region`."""
    nadj = {}
    r = region
    while r:
        low = r & -r
        v = low.bit_length() - 1
        nadj[v] = region & ~adj[v] & ~low
        r ^= low
    stack = [(region, 0, 0)]
    while stack:
        cand, excl, chosen = stack.pop()
        if cand == 0:
            if excl == 0:
                yield chosen
            continue
        best, pivot = -1, 0
        r = cand | excl
        while r:
            low = r & -r
            u = low.bit_length() - 1
            c = (cand & nadj[u]).bit_count()
            if c > best:
                best, pivot = c, u
            r ^= low
        r = cand & ~nadj[pivot]
        while r:
            low = r & -r
            v = low.bit_length() - 1
            stack.append((cand & nadj[v], excl & nadj[v], chosen | low))
            cand ^= low
            excl |= low
            r ^= low


def greedy_size(adj, order):
    avail, size = -1, 0
    for v in order:
        if avail >> v & 1:
            size += 1
            avail &= ~(adj[v] | 1 << v)
    return size


def is_well_covered(adj, n, orders=()):
    sizes = {greedy_size(adj, order) for order in orders}
    if len(sizes) > 1:
        return False
    target = None
    for chosen in maximal_independent_sets(adj, (1 << n) - 1):
        size = chosen.bit_count()
        if target is None:
            target = size
        elif size != target:
            return False
    return True


def prism(adj, n):
    padj = [0] * (2 * n)
    for v in range(n):
        padj[v] = adj[v] | 1 << (v + n)
        padj[v + n] = adj[v] << n | 1 << v
    return padj


def isolatable_vertices(adj, n):
    full = (1 << n) - 1
    found = []
    for x in range(n):
        rest = full & ~adj[x] & ~(1 << x)
        for chosen in maximal_independent_sets(adj, rest):
            dominated, r = 0, chosen
            while r:
                low = r & -r
                dominated |= adj[low.bit_length() - 1]
                r ^= low
            if adj[x] & ~dominated == 0:
                found.append(x)
                break
    return found


def has_four_cycle(adj, n):
    return any((adj[u] & adj[v]).bit_count() >= 2 for u in range(n) for v in range(u))


def prism_orders(n):
    layer1, layer2 = list(range(n)), list(range(n, 2 * n))
    mixed = [v for pair in zip(layer1, reversed(layer2)) for v in pair]
    return [layer1 + layer2, layer1[::-1] + layer2[::-1], mixed, mixed[::-1],
            layer1[::2] + layer2[1::2] + layer1[1::2] + layer2[::2]]


def main():
    read = kept = with_isolatable = base_not_well_covered = 0
    orders = {}
    for line in sys.stdin:
        if not line.strip() or line.startswith('>'):
            continue
        n, adj = decode_graph6(line)
        read += 1
        if n not in orders:
            orders[n] = prism_orders(n)
        if not is_well_covered(prism(adj, n), 2 * n, orders[n]):
            continue
        kept += 1
        iso = isolatable_vertices(adj, n)
        base = is_well_covered(adj, n)
        with_isolatable += bool(iso)
        base_not_well_covered += not base
        print('%s n=%d m=%d base_well_covered=%s four_cycle=%s isolatable=%s' % (
            line.strip(), n, sum(a.bit_count() for a in adj) // 2, base, has_four_cycle(adj, n), iso),
            flush=True)
    print('summary: graphs=%d well_covered_prisms=%d with_isolatable_vertex=%d base_not_well_covered=%d' % (
        read, kept, with_isolatable, base_not_well_covered), flush=True)


if __name__ == '__main__':
    main()
