"""Reduced homology of a small simplicial complex with coefficients modulo a prime
(standard library only).

A face is a bit mask of vertices. A chain is a dict face -> coefficient in 1, ..., p-1.
The boundary of a face removes one vertex at a time, with alternating signs in increasing
order of the vertices; the boundary of a single vertex is the empty face.
"""


def boundary(chain, p):
    result = {}
    for face, coefficient in chain.items():
        sign = 1
        rest = face
        while rest:
            low = rest & -rest
            value = (result.get(face ^ low, 0) + sign * coefficient) % p
            if value:
                result[face ^ low] = value
            else:
                result.pop(face ^ low, None)
            sign = -sign
            rest ^= low
    return result


class Span:
    """A subspace of chains, kept in echelon form: the largest face of every stored chain
    has coefficient 1 and is the largest face of no other stored chain."""

    def __init__(self, p):
        self.p = p
        self.pivots = {}

    def reduce(self, chain, track=None):
        """Subtract stored chains until the largest face of the rest is no pivot. With
        track = (combination, stored combinations), the same steps are applied there."""
        chain = dict(chain)
        while chain:
            top = max(chain)
            if top not in self.pivots:
                break
            factor = chain[top]
            for face, coefficient in self.pivots[top].items():
                value = (chain.get(face, 0) - factor * coefficient) % self.p
                if value:
                    chain[face] = value
                else:
                    chain.pop(face, None)
            if track is not None:
                combination, stored = track
                for face, coefficient in stored[top].items():
                    value = (combination.get(face, 0) - factor * coefficient) % self.p
                    if value:
                        combination[face] = value
                    else:
                        combination.pop(face, None)
        return chain

    def add(self, chain):
        """Add a reduced, non-zero chain; returns its largest face and the scaling factor."""
        top = max(chain)
        factor = pow(chain[top], self.p - 2, self.p)
        self.pivots[top] = {face: coefficient * factor % self.p
                            for face, coefficient in chain.items()}
        return top, factor

    def contains(self, chain):
        return not self.reduce(chain)


def span_of_boundaries(faces, p):
    span = Span(p)
    for face in faces:
        rest = span.reduce(boundary({face: 1}, p))
        if rest:
            span.add(rest)
    return span


def cycles(faces, p):
    """A basis of the chains on the given faces with boundary zero."""
    span = Span(p)
    stored = {}
    result = []
    for face in faces:
        combination = {face: 1}
        rest = span.reduce(boundary({face: 1}, p), (combination, stored))
        if rest:
            top, factor = span.add(rest)
            stored[top] = {f: c * factor % p for f, c in combination.items()}
        else:
            result.append(combination)
    return result


def nonbounding_cycle(vertices, is_face, p):
    """(k, chain): a cycle of faces with k vertices that is no boundary, for the smallest
    such k; None when the complex has no reduced homology modulo p.

    is_face(mask) must be closed under taking subsets, and the empty mask must be a face.
    """
    by_size = {}
    for mask in range(1 << vertices):
        if is_face(mask):
            by_size.setdefault(bin(mask).count("1"), []).append(mask)
    for size in sorted(by_size):
        image = span_of_boundaries(by_size.get(size + 1, []), p)
        for cycle in cycles(by_size[size], p):
            rest = image.reduce(cycle)
            if rest:
                return size, cycle
    return None


def is_nonbounding(cycle, larger_faces, p):
    """True when the chain has boundary zero and is no combination of the boundaries of the
    given faces (each with one vertex more)."""
    if not cycle or boundary(cycle, p):
        return False
    return not span_of_boundaries(larger_faces, p).contains(cycle)
