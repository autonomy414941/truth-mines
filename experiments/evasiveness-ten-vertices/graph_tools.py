"""Small graph helpers (standard library only): edge lists, isomorphisms, embeddings."""
import itertools


def pairs_of(n):
    return list(itertools.combinations(range(n), 2))


def adjacency(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def apply(permutation, edges):
    """The image of an edge list, as a sorted list of sorted pairs."""
    return sorted(tuple(sorted((permutation[a], permutation[b]))) for a, b in edges)


def _search(n, a, b, onto):
    """A map of the vertices of a with an edge into b that sends edges to edges."""
    degree_a = [bin(v).count("1") for v in a]
    degree_b = [bin(v).count("1") for v in b]
    around_a = [sorted((degree_a[w] for w in range(n) if a[v] >> w & 1), reverse=True)
                for v in range(n)]
    around_b = [sorted((degree_b[w] for w in range(n) if b[v] >> w & 1), reverse=True)
                for v in range(n)]
    domain = [0] * n
    todo = 0
    for v in range(n):
        if degree_a[v] == 0 and not onto:
            continue
        todo |= 1 << v
        for w in range(n):
            if onto:
                fits = around_a[v] == around_b[w]
            else:
                fits = degree_a[v] <= degree_b[w] and all(
                    x <= y for x, y in zip(around_a[v], around_b[w]))
            if fits:
                domain[v] |= 1 << w
        if not domain[v]:
            return None
    image = [None] * n

    def extend(todo, domain):
        if not todo:
            return True
        best, fewest, union = None, 99, 0
        rest = todo
        while rest:
            v = (rest & -rest).bit_length() - 1
            rest &= rest - 1
            size = bin(domain[v]).count("1")
            if size == 0:
                return False
            union |= domain[v]
            if size < fewest:
                best, fewest = v, size
        if bin(union).count("1") < bin(todo).count("1"):
            return False
        left = todo & ~(1 << best)
        places = domain[best]
        while places:
            w = (places & -places).bit_length() - 1
            places &= places - 1
            following = list(domain)
            alive = True
            rest = left
            while rest:
                u = (rest & -rest).bit_length() - 1
                rest &= rest - 1
                following[u] &= ~(1 << w)
                if a[best] >> u & 1:
                    following[u] &= b[w]
                if not following[u]:
                    alive = False
                    break
            if alive:
                image[best] = w
                if extend(left, following):
                    return True
        return False

    if not extend(todo, domain):
        return None
    # The vertices without an edge take the places that are left.
    unused = [w for w in range(n) if w not in image]
    return [image[v] if image[v] is not None else unused.pop() for v in range(n)]


def embedding(n, small, big, onto):
    """A permutation s of the vertices with s(small) inside big (equal to big when onto),
    or None when there is none."""
    if len(small) > len(big) or (onto and len(small) != len(big)):
        return None
    if onto or len(small) + len(big) <= n * (n - 1) // 2:
        return _search(n, adjacency(n, small), adjacency(n, big), onto)
    # small is inside big exactly when the complement of big is inside the complement of
    # small; the inverse of that permutation maps small into big.
    everything = set(pairs_of(n))
    small_rest = sorted(everything - set(map(tuple, small)))
    big_rest = sorted(everything - set(map(tuple, big)))
    found = _search(n, adjacency(n, big_rest), adjacency(n, small_rest), False)
    if found is None:
        return None
    back = [0] * n
    for v, w in enumerate(found):
        back[w] = v
    return back


class Classes:
    """Isomorphism classes of graphs on n vertices, numbered in order of first use. The
    first graph of a class is its representative."""

    def __init__(self, n, representatives=()):
        self.n = n
        self.representatives = []
        self.by_invariant = {}
        self.seen = {}
        for edges in representatives:
            edges = sorted(tuple(e) for e in edges)
            self.by_invariant.setdefault(self.invariant(edges), []).append(
                len(self.representatives))
            self.representatives.append(edges)

    def invariant(self, edges):
        adj = adjacency(self.n, edges)
        degree = [bin(a).count("1") for a in adj]
        around = sorted((degree[v], tuple(sorted(degree[w] for w in range(self.n)
                                                 if adj[v] >> w & 1))) for v in range(self.n))
        triangles = sum(bin(adj[a] & adj[b]).count("1") for a, b in edges)
        return (len(edges), tuple(around), triangles)

    def find(self, edges, create=True):
        """(class number, permutation of the vertices that maps the edges onto the
        representative of the class); (None, None) when create is False and no class fits."""
        edges = sorted(tuple(e) for e in edges)
        key = tuple(edges)
        if key in self.seen:
            return self.seen[key]
        candidates = self.by_invariant.setdefault(self.invariant(edges), [])
        for ident in candidates:
            permutation = embedding(self.n, edges, self.representatives[ident], True)
            if permutation is not None:
                self.seen[key] = (ident, permutation)
                return self.seen[key]
        if not create:
            return None, None
        ident = len(self.representatives)
        self.representatives.append(edges)
        candidates.append(ident)
        self.seen[key] = (ident, list(range(self.n)))
        return self.seen[key]
