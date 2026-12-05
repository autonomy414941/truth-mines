"""Stage A: classes, states and equations for the fixed-point test on graphs with n vertices.

A state is a pair (Y, N) of disjoint edge sets: the edges answered "yes" and "no" so far.
Its complex K(Y, N) has the faces U (sets of other edges) such that U + Y is a face of the
complex of the property. A listed group G acts on K(Y, N) when Y and N are unions of
G-orbits. If K(Y, N) is nonevasive, then

    sum over unions U of the other orbits of (-1)^|U| x(U + Y) = 0     (type t2)

and the same sum is 0 modulo q for the groups that are only of type t3 with the prime q.
The sum is also 0 when Y is not a face (every term is 0).

For the groups of prime power order the script also lists the pairs (state, group); stage C
tests that the fixed complex of such a pair has no homology with coefficients modulo p.

Output files in OUT: classes.txt (one representative edge mask per class), level.txt (for
every class the smallest number of orbits of a group that has it as a union), lattice.txt
(pairs "H G" of classes, G a subgraph of H, found inside one group), states.json (the states
up to the depth, their children, their equations, the pairs for the homology test) and
lat/GROUP.npy (the class of every union of orbits of a group of prime power order).

Usage: state_equations.py N GROUPS.jsonl MAX_ORBITS DEPTH OUT
"""
import itertools
import json
import os
import sys
import time

import numpy as np
import pynauty


class Classes:
    """Isomorphism classes of graphs on n vertices, numbered in order of first use."""

    def __init__(self, n):
        self.n = n
        self.pairs = list(itertools.combinations(range(n), 2))
        self.bit = {pair: i for i, pair in enumerate(self.pairs)}
        self.ident = {}
        self.representative = []

    def mask(self, edges):
        value = 0
        for a, b in edges:
            value |= 1 << self.bit[(a, b) if a < b else (b, a)]
        return value

    def of_mask(self, mask):
        adjacency = {v: [] for v in range(self.n)}
        for i, (a, b) in enumerate(self.pairs):
            if mask >> i & 1:
                adjacency[a].append(b)
        key = pynauty.certificate(pynauty.Graph(self.n, adjacency_dict=adjacency))
        ident = self.ident.get(key)
        if ident is None:
            ident = self.ident[key] = len(self.representative)
            self.representative.append(mask)
        return ident


def state_key(n, yes, no):
    """A canonical key of the labelled configuration: yes edges and no edges on n vertices."""
    adjacency = {v: [] for v in range(n)}
    extra = n
    colours = [set(range(n)), set(), set()]
    for label, edges in ((1, yes), (2, no)):
        for a, b in sorted(map(tuple, edges)):
            adjacency[extra] = [a, b]
            colours[label].add(extra)
            extra += 1
    colouring = [c for c in colours if c]
    graph = pynauty.Graph(extra, adjacency_dict=adjacency, vertex_coloring=colouring)
    return f"{len(yes)}.{len(no)}." + pynauty.certificate(graph).hex()


def prime_of(order):
    """The prime p when the order is a power of p with exponent at least 1, otherwise 0."""
    for p in (2, 3, 5, 7):
        rest = order
        while rest % p == 0:
            rest //= p
        if rest == 1 and order > 1:
            return p
    return 0


def assignments(small, sizes, position, budget):
    """The ways to put some of the small orbits into Y or N with at most budget edges."""
    if position == len(small):
        yield 0, 0
        return
    j = small[position]
    yield from assignments(small, sizes, position + 1, budget)
    if sizes[j] <= budget:
        for yes_bits, no_bits in assignments(small, sizes, position + 1, budget - sizes[j]):
            yield yes_bits | 1 << j, no_bits
            yield yes_bits, no_bits | 1 << j


def main():
    n, path, max_orbits, depth, out = (int(sys.argv[1]), sys.argv[2], int(sys.argv[3]),
                                       int(sys.argv[4]), sys.argv[5])
    os.makedirs(os.path.join(out, "lat"), exist_ok=True)
    classes = Classes(n)
    started = time.time()

    # The states up to the depth, by breadth-first search from the empty state.
    states = {}
    root = state_key(n, [], [])
    states[root] = {"yes": [], "no": [], "choices": [], "equations": []}
    frontier = [root]
    for _ in range(depth):
        following = []
        for key in frontier:
            state = states[key]
            used = set(map(tuple, state["yes"])) | set(map(tuple, state["no"]))
            groups = {}
            for edge in classes.pairs:
                if edge in used:
                    continue
                with_yes = state_key(n, state["yes"] + [list(edge)], state["no"])
                with_no = state_key(n, state["yes"], state["no"] + [list(edge)])
                groups.setdefault((with_yes, with_no), []).append(edge)
            for (with_yes, with_no), edges in sorted(groups.items()):
                edge = list(edges[0])
                state["choices"].append({"edge": edge, "count": len(edges),
                                         "yes": with_yes, "no": with_no})
                for child, yes, no in ((with_yes, state["yes"] + [edge], state["no"]),
                                       (with_no, state["yes"], state["no"] + [edge])):
                    if child not in states:
                        states[child] = {"yes": yes, "no": no, "choices": [], "equations": []}
                        following.append(child)
        frontier = following
    for state in states.values():
        state["face"] = classes.of_mask(classes.mask(state["yes"]))
    print(f"states {len(states)}", flush=True)

    seen = set()
    level = {}
    lattice = set()
    homology = []
    used_groups = 0
    for index, line in enumerate(open(path)):
        group = json.loads(line)
        orbits = group["orbits"]
        m = len(orbits)
        if m > max_orbits or (group["t2"] == 0 and not group["t3"]):
            continue
        used_groups += 1
        orbit_mask = [classes.mask(orbit) for orbit in orbits]
        ids = np.zeros(1 << m, dtype=np.int64)
        union = [0] * (1 << m)
        for mask in range(1, 1 << m):
            low = mask & -mask
            union[mask] = union[mask ^ low] | orbit_mask[low.bit_length() - 1]
        for mask in range(1 << m):
            ids[mask] = classes.of_mask(union[mask])
        for ident in np.unique(ids):
            level[int(ident)] = min(level.get(int(ident), m), m)
        masks = np.arange(1 << m, dtype=np.int64)
        for i in range(m):
            lower = masks[(masks >> i) & 1 == 0]
            pairs = np.unique(np.stack([ids[lower | (1 << i)], ids[lower]], axis=1), axis=0)
            lattice.update((int(a), int(b)) for a, b in pairs if a != b)
        parity = np.zeros(1 << m, dtype=np.int64)
        for i in range(m):
            parity ^= (masks >> i) & 1
        sign = 1 - 2 * parity
        sizes = [len(orbit) for orbit in orbits]
        small = [j for j in range(m) if sizes[j] <= depth]
        modulus = [] if group["t2"] else group["t3"]
        prime = prime_of(group["order"])
        if prime:
            np.save(os.path.join(out, "lat", f"{index}.npy"), ids.astype(np.int32))
        for yes_bits, no_bits in assignments(small, sizes, 0, depth):
            yes = [e for j in range(m) if yes_bits >> j & 1 for e in orbits[j]]
            no = [e for j in range(m) if no_bits >> j & 1 for e in orbits[j]]
            key = state_key(n, yes, no)
            blocked = yes_bits | no_bits
            if prime:
                homology.append({"state": key, "group": index, "p": prime, "m": m,
                                 "yes": yes_bits, "no": no_bits})
            selected = masks[(masks & blocked) == 0]
            targets = ids[selected | yes_bits]
            # The sign of U is the parity of the free orbits in it.
            values, inverse = np.unique(targets, return_inverse=True)
            totals = np.bincount(inverse, weights=sign[selected]).astype(np.int64)
            coefficient = tuple((int(v), int(t)) for v, t in zip(values, totals) if t)
            signature = (key, tuple(modulus), coefficient)
            if signature in seen:
                continue
            seen.add(signature)
            states[key]["equations"].append({"mod": modulus, "coef": coefficient,
                                             "group": index})
    with open(os.path.join(out, "classes.txt"), "w") as handle:
        handle.write(f"{n} {len(classes.representative)}\n")
        for mask in classes.representative:
            handle.write(f"{mask}\n")
    with open(os.path.join(out, "level.txt"), "w") as handle:
        for ident in range(len(classes.representative)):
            handle.write(f"{level.get(ident, 99)}\n")
    with open(os.path.join(out, "lattice.txt"), "w") as handle:
        for big, small_class in sorted(lattice):
            handle.write(f"{big} {small_class}\n")
    complete = classes.ident.get(pynauty.certificate(pynauty.Graph(
        n, adjacency_dict={v: list(range(v + 1, n)) for v in range(n)})))
    with open(os.path.join(out, "states.json"), "w") as handle:
        json.dump({"n": n, "root": root, "complete": complete, "states": states,
                   "homology": homology}, handle)
    count = sum(len(state["equations"]) for state in states.values())
    print(f"groups used {used_groups}, classes {len(classes.representative)}, equations {count}, "
          f"lattice pairs {len(lattice)}, homology pairs {len(homology)}, "
          f"seconds {time.time() - started:.1f}", flush=True)


if __name__ == "__main__":
    main()
