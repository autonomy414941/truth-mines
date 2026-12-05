"""Certificates for systems of fixed-point conditions on graph complexes (standard library
only): how they are written and how they are checked.

A certificate is a JSON object for graphs on n <= 10 vertices 0, ..., n-1.

    classes     representatives of isomorphism classes of graphs; a graph is a string of
                edges "ab" (a < b), separated by blanks
    groups      for every group its generators (a permutation is the string of the images
                of 0, ..., n-1) and the rules that say which fixed-point theorem applies
                (see permutation_groups.rule_modulus)
    equations   group, state and edge, and for every set of free orbits the class of its
                graph with a permutation that maps the graph onto the representative
    homology    group, state, edge, prime p, size k, and two lists "inside" and "outside"
                of [set of free orbits, class, permutation]
    covers      [big, small, permutation]: the permutation maps the representative of small
                into the representative of big
    assume      [class, value]: extra values that the system is asked to have (optional)
    forced      [class, value]: values that every solution of the system has (optional;
                verify_ten_vertices.py tests this claim for two-k5-core.json)

The orbits of a group are its orbits on the pairs, each a sorted list of pairs, in sorted
order. A state is "root" (all orbits are free, no base), or "link" or "deletion" of an edge
that the group fixes (the other orbits are free; the base of a link is the edge). A set of
free orbits is a bit mask in their order, and its graph is the union of the orbits and the
base.

Meaning, for a complex of graphs that is invariant, monotone and nonevasive, with x_c = 1
when the graphs of class c are faces: an equation says that the sum of (-1)^|U| x(graph of U)
over all sets U of free orbits is 0, or 0 modulo q, as the rules of the group say. A
homology entry says: if all its inside classes are faces and none of its outside classes is,
then the complex of the sets U whose graph is a face has reduced homology modulo p; so not
all of these values can hold. check() verifies that the listed data justify these
statements and returns the system.
"""
import itertools

import finite_system
import mod_p_homology
import permutation_groups as groups


def edges_of(text):
    return [(int(word[0]), int(word[1])) for word in text.split()]


def text_of(edges):
    return " ".join(f"{a}{b}" for a, b in sorted(edges))


def moved(edges, permutation):
    """The image of a set of edges, as a frozenset of sorted pairs."""
    result = set()
    for a, b in edges:
        c, d = permutation[a], permutation[b]
        result.add((c, d) if c < d else (d, c))
    return frozenset(result)


def state_orbits(orbits, state, edge):
    """(base edges, free orbits) of a state of a group with the given orbits."""
    if state == "root":
        return [], orbits
    if state not in ("link", "deletion"):
        raise ValueError("unknown state")
    edge = tuple(edge)
    if [edge] not in orbits:
        raise ValueError("the group does not fix the edge of the state")
    free = [orbit for orbit in orbits if orbit != [edge]]
    return ([edge] if state == "link" else []), free


def graph_of(base, free, subset):
    edges = list(base)
    for index, orbit in enumerate(free):
        if subset >> index & 1:
            edges += orbit
    return edges


class Checked:
    """The system that a certificate justifies."""

    def __init__(self, certificate):
        n = certificate["n"]
        if not 2 <= n <= 10:
            raise ValueError("the number of vertices is out of range")
        self.n = n
        pairs = set(itertools.combinations(range(n), 2))
        self.representatives = []
        for text in certificate["classes"]:
            edges = edges_of(text)
            if len(set(edges)) != len(edges) or not set(edges) <= pairs:
                raise ValueError("a representative is no graph")
            self.representatives.append(frozenset(edges))
        self.empty = self._class_with(frozenset())
        self.complete = self._class_with(frozenset(pairs))
        self.group_data = []
        for entry in certificate["groups"]:
            generators = [self._permutation(g) for g in entry["generators"]]
            moduli = [groups.rule_modulus(generators, rule, n) for rule in entry["rules"]]
            self.group_data.append((generators, groups.pair_orbits(generators, n), moduli))
        self.implications = []
        for big, small, text in certificate["covers"]:
            permutation = self._permutation(text)
            if not moved(self.representatives[small], permutation) <= self.representatives[big]:
                raise ValueError("a cover is no inclusion")
            self.implications.append((big, small))
        self.equalities, self.congruences = [], []
        for entry in certificate["equations"] + certificate.get("homology", []):
            if type(entry["group"]) is not int \
                    or not 0 <= entry["group"] < len(self.group_data):
                raise ValueError("an entry names no listed group")
        for equation in certificate["equations"]:
            _, orbits, moduli = self.group_data[equation["group"]]
            if not moduli:
                raise ValueError("an equation names a group without a rule")
            base, free = state_orbits(orbits, equation["state"], equation["edge"])
            if len(equation["terms"]) != 1 << len(free):
                raise ValueError("an equation does not list every set of free orbits")
            coefficient = {}
            for subset, (ident, text) in enumerate(equation["terms"]):
                self._same(graph_of(base, free, subset), ident, text)
                sign = -1 if bin(subset).count("1") % 2 else 1
                coefficient[ident] = coefficient.get(ident, 0) + sign
            row = sorted((c, v) for c, v in coefficient.items() if v)
            if 0 in moduli:
                self.equalities.append(row)
            else:
                self.congruences += [(row, q) for q in moduli]
        self.clauses = []
        for entry in certificate.get("homology", []):
            self.clauses.append(self._homology_clause(entry))
        self.fixed = {self.empty: 1, self.complete: 0}
        for ident, value in certificate.get("assume", []):
            if value not in (0, 1) or self.fixed.get(ident, value) != value:
                raise ValueError("the assumed values contradict the fixed ones")
            self.fixed[ident] = value

    def _permutation(self, text):
        permutation = tuple(int(ch) for ch in text)
        if sorted(permutation) != list(range(self.n)):
            raise ValueError("a permutation is none")
        return permutation

    def _class_with(self, edges):
        for ident, representative in enumerate(self.representatives):
            if representative == edges:
                return ident
        raise ValueError("the empty or the complete graph is no representative")

    def _same(self, edges, ident, text):
        if moved(edges, self._permutation(text)) != self.representatives[ident] \
                or len(set(edges)) != len(self.representatives[ident]):
            raise ValueError("a graph is not in the class that the certificate names")

    def _homology_clause(self, entry):
        generators, orbits, _ = self.group_data[entry["group"]]
        prime, size = entry["prime"], entry["size"]
        order = groups.group_order(generators, self.n)
        if prime < 2 or any(prime % d == 0 for d in range(2, prime)) or order == 1 \
                or not groups.is_power(order, prime):
            raise ValueError("a homology entry names a group that is no p-group")
        base, free = state_orbits(orbits, entry["state"], entry["edge"])
        inside, outside = {}, {}
        for target, key, weight in ((inside, "inside", size), (outside, "outside", size + 1)):
            for subset, ident, text in entry[key]:
                if not 0 <= subset < 1 << len(free) or bin(subset).count("1") != weight:
                    raise ValueError("a homology entry lists a set of the wrong size")
                self._same(graph_of(base, free, subset), ident, text)
                target[subset] = ident
        larger = [subset for subset in range(1 << len(free))
                  if bin(subset).count("1") == size + 1 and subset not in outside]
        image = mod_p_homology.span_of_boundaries(larger, prime)
        if all(image.contains(cycle) for cycle in mod_p_homology.cycles(sorted(inside), prime)):
            raise ValueError("a homology entry has no cycle that bounds nothing")
        # A link is a complex only when its edge is a face.
        needed = set(inside.values())
        if entry["state"] == "link":
            needed.add(self._class_of_edge(base))
        return [(c, 0) for c in sorted(needed)] + [(c, 1) for c in sorted(set(outside.values()))]

    def _class_of_edge(self, base):
        for ident, representative in enumerate(self.representatives):
            if len(representative) == 1:
                return ident
        raise ValueError("the class of a single edge is missing")

    def system(self):
        return finite_system.System(self.implications, self.equalities, self.congruences,
                                    self.fixed, self.clauses)

    def variables(self):
        return self.system().variables


def equation_entry(classes, group_index, orbits, state, edge):
    """An entry for "equations"; classes is a graph_tools.Classes that may grow."""
    base, free = state_orbits(orbits, state, edge)
    terms = []
    for subset in range(1 << len(free)):
        ident, permutation = classes.find(graph_of(base, free, subset))
        terms.append([ident, groups.perm_text(permutation)])
    return {"group": group_index, "state": state, "edge": list(edge) if edge else None,
            "terms": terms}


def row_of(entry):
    """The coefficients of an equation entry, as sorted (class, coefficient) pairs."""
    coefficient = {}
    for subset, (ident, _) in enumerate(entry["terms"]):
        sign = -1 if bin(subset).count("1") % 2 else 1
        coefficient[ident] = coefficient.get(ident, 0) + sign
    return sorted((c, v) for c, v in coefficient.items() if v)
