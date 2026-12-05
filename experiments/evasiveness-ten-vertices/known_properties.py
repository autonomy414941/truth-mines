"""Well-known monotone graph properties, as tests "is the graph a face of the complex?".

Each function takes the number of vertices and the list of adjacency bit masks and returns
True when the graph belongs to the complex (the family is closed under removing edges).
"""
import itertools


def components(n, adj):
    seen, count = 0, 0
    for start in range(n):
        if seen >> start & 1:
            continue
        count += 1
        stack = [start]
        seen |= 1 << start
        while stack:
            v = stack.pop()
            rest = adj[v] & ~seen
            while rest:
                w = (rest & -rest).bit_length() - 1
                rest &= rest - 1
                seen |= 1 << w
                stack.append(w)
    return count


def hamiltonian_path_ends(n, adj):
    """reach[S]: the vertices where a path through exactly the set S can end."""
    reach = [0] * (1 << n)
    for v in range(n):
        reach[1 << v] = 1 << v
    for subset in range(1, 1 << n):
        ends = reach[subset]
        while ends:
            v = (ends & -ends).bit_length() - 1
            ends &= ends - 1
            rest = adj[v] & ~subset
            while rest:
                w = (rest & -rest).bit_length() - 1
                rest &= rest - 1
                reach[subset | 1 << w] |= 1 << w
    return reach


def has_hamiltonian_path(n, adj):
    return hamiltonian_path_ends(n, adj)[(1 << n) - 1] != 0


def has_hamiltonian_cycle(n, adj):
    reach = [0] * (1 << n)
    reach[1] = 1
    for subset in range(1, 1 << n, 2):
        ends = reach[subset]
        while ends:
            v = (ends & -ends).bit_length() - 1
            ends &= ends - 1
            rest = adj[v] & ~subset
            while rest:
                w = (rest & -rest).bit_length() - 1
                rest &= rest - 1
                reach[subset | 1 << w] |= 1 << w
    return reach[(1 << n) - 1] & adj[0] != 0


def has_perfect_matching(n, adj):
    good = [False] * (1 << n)
    good[0] = True
    for subset in range(1, 1 << n):
        v = (subset & -subset).bit_length() - 1
        rest = adj[v] & subset
        while rest:
            w = (rest & -rest).bit_length() - 1
            rest &= rest - 1
            if good[subset & ~(1 << v) & ~(1 << w)]:
                good[subset] = True
                break
    return good[(1 << n) - 1]


def two_connected(n, adj):
    if components(n, adj) != 1:
        return False
    for v in range(n):
        reduced = [0 if u == v else adj[u] & ~(1 << v) for u in range(n)]
        if components(n, reduced) != 2:   # v alone and the rest
            return False
    return True


def has_complete_bipartite_half(n, adj):
    half = n // 2
    for part in itertools.combinations(range(1, n), half - 1):
        side = 1 | sum(1 << v for v in part)
        other = (1 << n) - 1 & ~side
        if all(adj[v] & other == other for v in range(n) if side >> v & 1):
            return True
    return False


def edges(n, adj):
    return sum(bin(a).count("1") for a in adj) // 2


def complement(n, adj):
    full = (1 << n) - 1
    return [full & ~adj[v] & ~(1 << v) for v in range(n)]


FACES = {
    "disconnected": lambda n, adj: components(n, adj) > 1,
    "complement-connected": lambda n, adj: components(n, complement(n, adj)) == 1,
    "no-hamiltonian-cycle": lambda n, adj: not has_hamiltonian_cycle(n, adj),
    "no-hamiltonian-path": lambda n, adj: not has_hamiltonian_path(n, adj),
    "no-perfect-matching": lambda n, adj: not has_perfect_matching(n, adj),
    "not-two-connected": lambda n, adj: not two_connected(n, adj),
    "isolated-vertex": lambda n, adj: any(a == 0 for a in adj),
    "min-degree-at-most-4": lambda n, adj: min(bin(a).count("1") for a in adj) <= 4,
    "no-k55": lambda n, adj: not has_complete_bipartite_half(n, adj),
    "at-most-20-edges": lambda n, adj: edges(n, adj) <= 20,
    "at-most-22-edges": lambda n, adj: edges(n, adj) <= 22,
    "at-most-24-edges": lambda n, adj: edges(n, adj) <= 24,
}


def adjacency(n, mask):
    adj = [0] * n
    for i, (a, b) in enumerate(itertools.combinations(range(n), 2)):
        if mask >> i & 1:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    return adj
