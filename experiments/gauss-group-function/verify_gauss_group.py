#!/usr/bin/env python3
"""Exact verifier for small values of the group-theoretical Gauss function.

Checks 13 benchmark groups from arXiv:2611.36760v1 (the 9 rows of Table 1,
2 inversion-action examples from Section 6, and 2 modular 2-group values from
Section 3.3), complete p-group enumeration at orders 8, 16, 27, and 32
(75 isomorphism classes), the exact closed-form Z-group formula on 24 split
metacyclic groups, boundary families V_4 rtimes Z_{3^k} and Q_8 rtimes Z_{3^k}
(with order-3 automorphism action), cyclic-maximal Sylow-2 and non-solvable
groups (S_4, GL_2(3), A_5, SL_2(5)), and coprime semidirect monotonicity
f(K rtimes P) >= f(P).

All arithmetic uses exact integers and fractions.Fraction, with no floats and
no assert-based checks so python3 -O runs identical verifications.
"""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Callable, Dict, FrozenSet, Iterable, List, Sequence, Set, Tuple


@dataclass(frozen=True)
class OrderCensusResult:
    order: int
    class_count: int
    below_three: Dict[str, Fraction]
    min_noncyclic: Fraction


@dataclass(frozen=True)
class PGroupCensusResult:
    counts: Dict[int, int]
    by_order: Dict[int, OrderCensusResult]


@dataclass(frozen=True)
class BoundaryFamiliesResult:
    boundary: Dict[str, Fraction]
    structural: Dict[str, Fraction]
    monotonicity: Dict[str, Tuple[Fraction, Fraction]]


@dataclass(frozen=True)
class VerificationSummary:
    benchmarks: Dict[str, Fraction]
    p_group_census: PGroupCensusResult
    z_groups: List[Tuple[Tuple[int, int, int], Fraction]]
    families: BoundaryFamiliesResult


def euler_phi(n: int) -> int:
    """Return Euler's totient phi(n) for a positive integer n."""
    if n < 1:
        raise ValueError(f"euler_phi requires n >= 1, got {n}")
    result = n
    remaining = n
    divisor = 2
    while divisor * divisor <= remaining:
        if remaining % divisor == 0:
            while remaining % divisor == 0:
                remaining //= divisor
            result -= result // divisor
        divisor += 1
    if remaining > 1:
        result -= result // remaining
    return result


def prime_factorization(n: int) -> Dict[int, int]:
    """Return the prime factorization {p: exponent} of a positive integer n."""
    if n < 1:
        raise ValueError(f"prime_factorization requires n >= 1, got {n}")
    factors: Dict[int, int] = {}
    remaining = n
    divisor = 2
    while divisor * divisor <= remaining:
        while remaining % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            remaining //= divisor
        divisor += 1
    if remaining > 1:
        factors[remaining] = factors.get(remaining, 0) + 1
    return factors


def multiplicative_order(base: int, modulus: int) -> int:
    """Return the smallest positive k with base^k == 1 (mod modulus)."""
    if modulus <= 1 or math.gcd(base, modulus) != 1:
        raise ValueError(f"base={base} is not a unit modulo {modulus}")
    order = 1
    current = base % modulus
    while current != 1:
        current = (current * base) % modulus
        order += 1
    return order


class FiniteGroup:
    """Finite group represented by a Cayley table with 0 as the identity."""

    def __init__(self, mul: Sequence[Sequence[int]], name: str = "") -> None:
        self.mul: List[List[int]] = [list(row) for row in mul]
        self.n: int = len(self.mul)
        self.name: str = name
        if self.n < 1:
            raise ValueError("Group order must be at least 1")
        for row_idx, row in enumerate(self.mul):
            if len(row) != self.n:
                raise ValueError(f"Cayley table for {name!r} is not square")
            for col_idx, entry in enumerate(row):
                if isinstance(entry, bool) or not isinstance(entry, int) or not (0 <= entry < self.n):
                    raise ValueError(
                        f"Entry out of range in {name!r} at ({row_idx}, {col_idx}): {entry!r}"
                    )
        self.inv: List[int] = [-1] * self.n
        for elem in range(self.n):
            for cand in range(self.n):
                if self.mul[elem][cand] == 0:
                    self.inv[elem] = cand
                    break
            if self.inv[elem] == -1:
                raise ValueError(f"Element {elem} in {name!r} has no right inverse")
        self.orders: List[int] = [0] * self.n
        for elem in range(self.n):
            cur = elem
            order = 1
            while cur != 0:
                cur = self.mul[cur][elem]
                order += 1
                if order > self.n:
                    raise ValueError(f"Element {elem} in {name!r} does not close to identity")
            self.orders[elem] = order

    def verify_axioms(self) -> None:
        """Raise ValueError if the Cayley table violates any finite group axiom."""
        n = self.n
        mul = self.mul
        for a in range(n):
            if mul[0][a] != a or mul[a][0] != a:
                raise ValueError(f"Identity axiom failed in {self.name!r} at element {a}")
            inv_a = self.inv[a]
            if mul[a][inv_a] != 0 or mul[inv_a][a] != 0:
                raise ValueError(f"Inverse axiom failed in {self.name!r} at element {a}")
            for b in range(n):
                ab = mul[a][b]
                if not (0 <= ab < n):
                    raise ValueError(f"Entry out of range in {self.name!r} at ({a}, {b})")
                for c in range(n):
                    if mul[ab][c] != mul[a][mul[b][c]]:
                        raise ValueError(
                            f"Associativity failed in {self.name!r} at ({a}, {b}, {c})"
                        )

    def closure(self, elements: Iterable[int]) -> FrozenSet[int]:
        """Return the subgroup generated by elements."""
        mul = self.mul
        gens = list(elements)
        subgroup: Set[int] = {0}
        for gen in gens:
            subgroup.add(gen)
        queue = deque(subgroup)
        while queue:
            cur = queue.popleft()
            for gen in gens:
                nxt = mul[cur][gen]
                if nxt not in subgroup:
                    subgroup.add(nxt)
                    queue.append(nxt)
        return frozenset(subgroup)

    def all_subgroups(self) -> Set[FrozenSet[int]]:
        """Enumerate every subgroup via cyclic subgroups and BFS extension."""
        mul = self.mul
        n = self.n
        cyclics: Dict[FrozenSet[int], Tuple[int, ...]] = {}
        cyclic_gens: List[int] = []
        for elem in range(n):
            members: Set[int] = set()
            cur = 0
            while cur not in members:
                members.add(cur)
                cur = mul[cur][elem]
            frozen = frozenset(members)
            if frozen not in cyclics:
                if len(frozen) == 1:
                    cyclics[frozen] = ()
                else:
                    gen = next(x for x in frozen if self.orders[x] == len(frozen))
                    cyclics[frozen] = (gen,)
                    cyclic_gens.append(gen)

        subgroups: Set[FrozenSet[int]] = set(cyclics.keys())
        queue: deque[Tuple[FrozenSet[int], Tuple[int, ...]]] = deque(
            (sub, gens) for sub, gens in cyclics.items() if len(sub) > 1
        )
        while queue:
            subgroup, sub_gens = queue.popleft()
            if len(subgroup) == n:
                continue
            for gen in cyclic_gens:
                if gen in subgroup:
                    continue
                extended: Set[int] = set(subgroup)
                frontier: deque[int] = deque()
                for member in subgroup:
                    shifted = mul[member][gen]
                    if shifted not in extended:
                        extended.add(shifted)
                        frontier.append(shifted)
                step_gens = sub_gens + (gen,)
                while frontier:
                    cur = frontier.popleft()
                    for step in step_gens:
                        nxt = mul[cur][step]
                        if nxt not in extended:
                            extended.add(nxt)
                            frontier.append(nxt)
                frozen_ext = frozenset(extended)
                if frozen_ext not in subgroups:
                    subgroups.add(frozen_ext)
                    queue.append((frozen_ext, step_gens))
        return subgroups

    def subgroup_conjugacy_classes(
        self, subgroups: Iterable[FrozenSet[int]]
    ) -> List[Tuple[FrozenSet[int], int]]:
        """Partition subgroups into conjugacy classes (representative, class_size)."""
        mul = self.mul
        inv = self.inv
        n = self.n
        remaining = set(subgroups)
        classes: List[Tuple[FrozenSet[int], int]] = []
        while remaining:
            rep = next(iter(remaining))
            orbit: Set[FrozenSet[int]] = set()
            for g in range(n):
                inv_g = inv[g]
                orbit.add(frozenset(mul[mul[g][h]][inv_g] for h in rep))
            for member in orbit:
                remaining.discard(member)
            classes.append((rep, len(orbit)))
        return classes

    def induced_subgroup(self, elements: FrozenSet[int]) -> FiniteGroup:
        """Return the induced FiniteGroup on a subgroup subset."""
        ordered = sorted(elements)
        index_of = {elem: idx for idx, elem in enumerate(ordered)}
        size = len(ordered)
        sub_mul = [
            [index_of[self.mul[ordered[i]][ordered[j]]] for j in range(size)]
            for i in range(size)
        ]
        return FiniteGroup(sub_mul)

    def is_cyclic(self) -> bool:
        return self.n in self.orders

    def is_abelian(self) -> bool:
        mul = self.mul
        n = self.n
        for a in range(n):
            for b in range(a + 1, n):
                if mul[a][b] != mul[b][a]:
                    return False
        return True

    def center(self) -> List[int]:
        mul = self.mul
        n = self.n
        return [a for a in range(n) if all(mul[a][b] == mul[b][a] for b in range(n))]

    def element_invariants(self) -> List[Tuple[int, int, int]]:
        """Return isomorphism-invariant tuples (order, centralizer_size, square_roots)."""
        mul = self.mul
        n = self.n
        sq_roots = [0] * n
        for a in range(n):
            sq_roots[mul[a][a]] += 1
        return [
            (
                self.orders[a],
                sum(1 for b in range(n) if mul[a][b] == mul[b][a]),
                sq_roots[a],
            )
            for a in range(n)
        ]

    def minimal_generating_set(self) -> List[int]:
        """Return a small generating set prioritizing rare element invariants."""
        if self.n == 1:
            return []
        invs = self.element_invariants()
        counts = Counter(invs)
        candidates = sorted(
            range(1, self.n), key=lambda x: (counts[invs[x]], -self.orders[x], x)
        )
        gens: List[int] = []
        generated: Set[int] = {0}
        for elem in candidates:
            if elem not in generated:
                gens.append(elem)
                generated = set(self.closure(gens))
                if len(generated) == self.n:
                    break
        return gens

    def _generator_layers(
        self, gens: Sequence[int]
    ) -> List[Tuple[int, List[int], List[int], Dict[int, Tuple[int, int]], Tuple[int, ...]]]:
        """Build incremental Cayley spanning layers over a generating sequence."""
        mul = self.mul
        layers = []
        prev_list = [0]
        prev_set: Set[int] = {0}
        for depth, gen in enumerate(gens):
            cur_gens = tuple(gens[: depth + 1])
            parents: Dict[int, Tuple[int, int]] = {}
            cur_set = set(prev_set)
            queue = deque(prev_list)
            for member in prev_list:
                nxt = mul[member][gen]
                if nxt not in cur_set:
                    cur_set.add(nxt)
                    parents[nxt] = (member, depth)
                    queue.append(nxt)
            while queue:
                cur = queue.popleft()
                for idx_g, step in enumerate(cur_gens):
                    nxt = mul[cur][step]
                    if nxt not in cur_set:
                        cur_set.add(nxt)
                        parents[nxt] = (cur, idx_g)
                        queue.append(nxt)
            layers.append((gen, list(cur_set), list(parents.keys()), parents, cur_gens))
            prev_list = list(cur_set)
            prev_set = cur_set
        return layers

    def abelian_aut_order(self) -> int:
        """Compute |Aut(G)| for an abelian group via primary torsion filtration."""
        if not self.is_abelian():
            raise ValueError(f"abelian_aut_order called on non-abelian group {self.name!r}")
        n = self.n
        if n == 1:
            return 1
        orders = self.orders
        result = 1
        for prime in prime_factorization(n):
            max_power = 1
            while n % (max_power * prime) == 0:
                max_power *= prime
            torsion = [1]
            cur_power = 1
            while cur_power < max_power:
                cur_power *= prime
                count = sum(1 for order in orders if cur_power % order == 0)
                torsion.append(count)
                if count == max_power:
                    break
            ranks: List[int] = []
            for idx in range(1, len(torsion)):
                ratio = torsion[idx] // torsion[idx - 1]
                rank = 0
                while ratio > 1:
                    ratio //= prime
                    rank += 1
                ranks.append(rank)
            ranks.append(0)
            for idx in range(1, len(ranks)):
                rank_cur = ranks[idx - 1]
                rank_next = ranks[idx]
                multiplicity = rank_cur - rank_next
                if multiplicity > 0:
                    result *= torsion[idx - 1] ** multiplicity
                    for step in range(multiplicity):
                        result *= prime ** rank_cur - prime ** (rank_next + step)
        return result

    def backtrack_aut_order(self) -> int:
        """Compute |Aut(G)| directly by backtracking over a generating set."""
        n = self.n
        if n == 1:
            return 1
        mul = self.mul
        invs = self.element_invariants()
        by_inv: Dict[Tuple[int, int, int], List[int]] = {}
        for elem in range(n):
            by_inv.setdefault(invs[elem], []).append(elem)

        gens = self.minimal_generating_set()
        num_gens = len(gens)
        layers = self._generator_layers(gens)

        phi = [-1] * n
        phi[0] = 0
        used = [False] * n
        used[0] = True
        gen_imgs = [-1] * num_gens
        total = 0

        def backtrack(depth: int) -> None:
            nonlocal total
            if depth == num_gens:
                total += 1
                return
            gen, sub_list, new_elems, parents, cur_gens = layers[depth]
            for img in by_inv[invs[gen]]:
                if used[img]:
                    continue
                gen_imgs[depth] = img
                assigned: List[int] = []
                valid = True
                for elem in new_elems:
                    parent, idx_g = parents[elem]
                    mapped = mul[phi[parent]][gen_imgs[idx_g]]
                    if used[mapped]:
                        valid = False
                        break
                    phi[elem] = mapped
                    used[mapped] = True
                    assigned.append(elem)
                if valid:
                    for x in sub_list:
                        fx = phi[x]
                        for idx_g, step in enumerate(cur_gens):
                            if phi[mul[x][step]] != mul[fx][gen_imgs[idx_g]]:
                                valid = False
                                break
                        if not valid:
                            break
                if valid:
                    backtrack(depth + 1)
                for elem in assigned:
                    used[phi[elem]] = False
                    phi[elem] = -1

        backtrack(0)
        return total

    def aut_order(self, use_abelian_formula: bool = True) -> int:
        """Return exact |Aut(G)|."""
        if self.n == 1:
            return 1
        if use_abelian_formula:
            if self.is_cyclic():
                return sum(1 for a in range(self.n) if self.orders[a] == self.n)
            if self.is_abelian():
                return self.abelian_aut_order()
        return self.backtrack_aut_order()

    def compute_gauss_value(self, use_abelian_formula: bool = True) -> Tuple[int, Fraction]:
        """Return exact (S(G), f(G)) and verify the cyclic Gauss identity."""
        subgroups = self.all_subgroups()
        classes = self.subgroup_conjugacy_classes(subgroups)
        total_sum = 0
        cyclic_sum = 0
        for rep, class_size in classes:
            if len(rep) == 1:
                total_sum += class_size
                cyclic_sum += class_size
                continue
            sub_group = self.induced_subgroup(rep)
            aut = sub_group.aut_order(use_abelian_formula=use_abelian_formula)
            contribution = class_size * aut
            total_sum += contribution
            if sub_group.is_cyclic():
                cyclic_sum += contribution
        if cyclic_sum != self.n:
            raise ValueError(
                f"Gauss cyclic sum mismatch in {self.name!r}: got {cyclic_sum}, expected {self.n}"
            )
        return total_sum, Fraction(total_sum, self.n)


def group_fingerprint(group: FiniteGroup) -> Tuple[object, ...]:
    """Return a fast isomorphism invariant tuple for pre-filtering."""
    n = group.n
    mul = group.mul
    inv = group.inv
    order_hist = tuple(sorted(Counter(group.orders).items()))
    center_size = len(group.center())
    commutators = {
        mul[mul[mul[a][b]][inv[a]]][inv[b]] for a in range(n) for b in range(n)
    }
    derived_size = len(group.closure(commutators))
    sq_counts = Counter(mul[a][a] for a in range(n))
    sq_hist = tuple(sorted(Counter(sq_counts.values()).items()))
    cent_hist = tuple(
        sorted(
            Counter(
                sum(1 for b in range(n) if mul[a][b] == mul[b][a]) for a in range(n)
            ).items()
        )
    )
    return (n, order_hist, center_size, derived_size, sq_hist, cent_hist)


def are_isomorphic(source: FiniteGroup, target: FiniteGroup) -> bool:
    """Return True if source and target are isomorphic finite groups."""
    if source.n != target.n:
        return False
    n = source.n
    if n == 1:
        return True
    invs_src = source.element_invariants()
    invs_tgt = target.element_invariants()
    if Counter(invs_src) != Counter(invs_tgt):
        return False

    by_inv_tgt: Dict[Tuple[int, int, int], List[int]] = {}
    for elem in range(n):
        by_inv_tgt.setdefault(invs_tgt[elem], []).append(elem)

    gens = source.minimal_generating_set()
    num_gens = len(gens)
    layers = source._generator_layers(gens)
    mul_src = source.mul
    mul_tgt = target.mul

    phi = [-1] * n
    phi[0] = 0
    used = [False] * n
    used[0] = True
    gen_imgs = [-1] * num_gens

    def backtrack(depth: int) -> bool:
        if depth == num_gens:
            return True
        gen, sub_list, new_elems, parents, cur_gens = layers[depth]
        for img in by_inv_tgt[invs_src[gen]]:
            if used[img]:
                continue
            gen_imgs[depth] = img
            assigned: List[int] = []
            valid = True
            for elem in new_elems:
                parent, idx_g = parents[elem]
                mapped = mul_tgt[phi[parent]][gen_imgs[idx_g]]
                if used[mapped]:
                    valid = False
                    break
                phi[elem] = mapped
                used[mapped] = True
                assigned.append(elem)
            if valid:
                for x in sub_list:
                    fx = phi[x]
                    for idx_g, step in enumerate(cur_gens):
                        if phi[mul_src[x][step]] != mul_tgt[fx][gen_imgs[idx_g]]:
                            valid = False
                            break
                    if not valid:
                        break
            if valid and backtrack(depth + 1):
                return True
            for elem in assigned:
                used[phi[elem]] = False
                phi[elem] = -1
        return False

    return backtrack(0)


def deduplicate_up_to_isomorphism(groups: Sequence[FiniteGroup]) -> List[FiniteGroup]:
    """Return one representative per isomorphism class in deterministic order."""
    buckets: Dict[Tuple[object, ...], List[FiniteGroup]] = {}
    unique: List[FiniteGroup] = []
    for group in groups:
        fp = group_fingerprint(group)
        bucket = buckets.setdefault(fp, [])
        if not any(are_isomorphic(group, seen) for seen in bucket):
            bucket.append(group)
            unique.append(group)
    return unique


def cyclic_group(order: int) -> FiniteGroup:
    if order < 1:
        raise ValueError(f"Cyclic group order must be positive, got {order}")
    mul = [[(a + b) % order for b in range(order)] for a in range(order)]
    return FiniteGroup(mul, f"Z_{order}")


def direct_product(
    left: FiniteGroup, right: FiniteGroup, name: str | None = None
) -> FiniteGroup:
    n_left, n_right = left.n, right.n
    mul = []
    for a_l in range(n_left):
        for a_r in range(n_right):
            row = []
            for b_l in range(n_left):
                c_l = left.mul[a_l][b_l] * n_right
                for b_r in range(n_right):
                    row.append(c_l + right.mul[a_r][b_r])
            mul.append(row)
    return FiniteGroup(mul, name or f"({left.name} x {right.name})")


def semidirect_product(
    normal: FiniteGroup,
    complement: FiniteGroup,
    action: Callable[[int, int], int],
    name: str = "",
) -> FiniteGroup:
    """Build normal rtimes complement with action(h, n) = h n h^{-1}."""
    n_norm, n_comp = normal.n, complement.n
    mul = []
    for a in range(n_norm):
        for h_left in range(n_comp):
            row = []
            for b in range(n_norm):
                prod_norm = normal.mul[a][action(h_left, b)] * n_comp
                for h_right in range(n_comp):
                    row.append(prod_norm + complement.mul[h_left][h_right])
            mul.append(row)
    return FiniteGroup(mul, name)


def split_metacyclic_group(
    u: int, v: int, r: int, name: str | None = None
) -> FiniteGroup:
    """Build Z_u rtimes_r Z_v with b a b^{-1} = a^r (requires r^v == 1 mod u)."""
    if u < 1 or v < 1 or pow(r, v, u) != (1 % u) or math.gcd(r, u) != 1:
        raise ValueError(f"Invalid split metacyclic parameters (u={u}, v={v}, r={r})")
    normal = cyclic_group(u)
    complement = cyclic_group(v)
    r_pows = [pow(r, h, u) for h in range(v)]

    def action(h: int, a: int) -> int:
        return (a * r_pows[h]) % u

    return semidirect_product(normal, complement, action, name or f"Z_{u} rtimes_{r} Z_{v}")


def dihedral_group(half_order: int) -> FiniteGroup:
    """Build D_{2m} of order 2m."""
    if half_order < 2:
        raise ValueError(f"Dihedral parameter must be >= 2, got {half_order}")
    return split_metacyclic_group(half_order, 2, half_order - 1, f"D_{2 * half_order}")


def quaternion_group(exponent: int) -> FiniteGroup:
    """Build generalized quaternion group Q_{2^n} of order 2^n (n >= 3)."""
    if exponent < 3:
        raise ValueError(f"Quaternion exponent must be >= 3, got {exponent}")
    cyclic_ord = 1 << (exponent - 1)
    half = 1 << (exponent - 2)
    size = 2 * cyclic_ord
    mul = [[0] * size for _ in range(size)]
    for i in range(cyclic_ord):
        for j in range(2):
            left_idx = i * 2 + j
            for k in range(cyclic_ord):
                for l in range(2):
                    right_idx = k * 2 + l
                    if j == 0:
                        ni = (i + k) % cyclic_ord
                        nj = l
                    else:
                        ni = (i - k + (half if l == 1 else 0)) % cyclic_ord
                        nj = 1 - l
                    mul[left_idx][right_idx] = ni * 2 + nj
    return FiniteGroup(mul, f"Q_{size}")


def semidihedral_group(exponent: int) -> FiniteGroup:
    """Build SD_{2^n} of order 2^n (n >= 4)."""
    if exponent < 4:
        raise ValueError(f"Semidihedral exponent must be >= 4, got {exponent}")
    cyclic_ord = 1 << (exponent - 1)
    r = (1 << (exponent - 2)) - 1
    return split_metacyclic_group(cyclic_ord, 2, r, f"SD_{1 << exponent}")


def modular_p_group(prime: int, exponent: int) -> FiniteGroup:
    """Build modular p-group M_{p^n} of order p^n (n >= 3; n >= 4 for p = 2)."""
    if exponent < 3 or (prime == 2 and exponent < 4):
        raise ValueError(f"Invalid modular p-group parameters (p={prime}, n={exponent})")
    base_ord = prime ** (exponent - 1)
    r = 1 + prime ** (exponent - 2)
    return split_metacyclic_group(base_ord, prime, r, f"M_{prime ** exponent}")


def group_from_permutations(
    generators: Sequence[Tuple[int, ...]], degree: int, name: str = ""
) -> FiniteGroup:
    """Build the permutation subgroup generated by generators on 0..degree-1."""
    ident = tuple(range(degree))

    def compose(left: Tuple[int, ...], right: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple(left[right[i]] for i in range(degree))

    seen: Dict[Tuple[int, ...], int] = {ident: 0}
    elems: List[Tuple[int, ...]] = [ident]
    queue = deque([ident])
    while queue:
        cur = queue.popleft()
        for gen in generators:
            nxt = compose(cur, gen)
            if nxt not in seen:
                seen[nxt] = len(elems)
                elems.append(nxt)
                queue.append(nxt)
    size = len(elems)
    mul = [[seen[compose(elems[i], elems[j])] for j in range(size)] for i in range(size)]
    return FiniteGroup(mul, name)


def matrix_group_mod(
    dim: int,
    modulus: int,
    generators: Sequence[Tuple[Tuple[int, ...], ...]],
    name: str = "",
) -> FiniteGroup:
    """Build the finite matrix group generated by generators over Z/modulus Z."""

    def matmul(
        left: Tuple[Tuple[int, ...], ...], right: Tuple[Tuple[int, ...], ...]
    ) -> Tuple[Tuple[int, ...], ...]:
        return tuple(
            tuple(
                sum(left[i][k] * right[k][j] for k in range(dim)) % modulus
                for j in range(dim)
            )
            for i in range(dim)
        )

    ident = tuple(tuple(1 if i == j else 0 for j in range(dim)) for i in range(dim))
    seen: Dict[Tuple[Tuple[int, ...], ...], int] = {ident: 0}
    elems: List[Tuple[Tuple[int, ...], ...]] = [ident]
    queue = deque([ident])
    while queue:
        cur = queue.popleft()
        for gen in generators:
            nxt = matmul(cur, gen)
            if nxt not in seen:
                seen[nxt] = len(elems)
                elems.append(nxt)
                queue.append(nxt)
    size = len(elems)
    mul = [[seen[matmul(elems[i], elems[j])] for j in range(size)] for i in range(size)]
    return FiniteGroup(mul, name)


def build_v4_rtimes_z3_power(k: int) -> FiniteGroup:
    """Build V_4 rtimes Z_{3^k} with nontrivial order-3 action on V_4."""
    if k < 1:
        raise ValueError(f"k must be >= 1, got {k}")
    v4 = direct_product(cyclic_group(2), cyclic_group(2), "V_4")
    cycle = (0, 2, 3, 1)

    def action(h: int, x: int) -> int:
        for _ in range(h % 3):
            x = cycle[x]
        return x

    return semidirect_product(v4, cyclic_group(3 ** k), action, f"V_4 rtimes Z_{3 ** k}")


def build_q8_rtimes_z3_power(k: int) -> FiniteGroup:
    """Build Q_8 rtimes Z_{3^k} with nontrivial order-3 action permuting i -> j -> k."""
    if k < 1:
        raise ValueError(f"k must be >= 1, got {k}")
    q8 = quaternion_group(3)
    cycle = {0: 0, 4: 4, 2: 1, 1: 3, 3: 2, 6: 5, 5: 7, 7: 6}
    for x in range(8):
        for y in range(8):
            if cycle[q8.mul[x][y]] != q8.mul[cycle[x]][cycle[y]]:
                raise ValueError("Invalid Q_8 order-3 automorphism map")

    def action(h: int, x: int) -> int:
        for _ in range(h % 3):
            x = cycle[x]
        return x

    return semidirect_product(q8, cyclic_group(3 ** k), action, f"Q_8 rtimes Z_{3 ** k}")


def build_z3_rtimes_with_index_two_kernel(
    acting_group: FiniteGroup, kernel: FrozenSet[int], name: str
) -> FiniteGroup:
    """Build Z_3 rtimes acting_group where kernel acts trivially and the outer coset inverts."""
    if len(kernel) * 2 != acting_group.n:
        raise ValueError(f"Kernel must have index 2 in {acting_group.name!r}")
    z3 = cyclic_group(3)

    def action(h: int, a: int) -> int:
        return a if h in kernel else (-a) % 3

    return semidirect_product(z3, acting_group, action, name)


def build_z15_rtimes_v4_faithful() -> FiniteGroup:
    """Build Z_15 rtimes V_4 with faithful diagonal inversion on Z_3 x Z_5."""
    z15 = cyclic_group(15)
    v4 = direct_product(cyclic_group(2), cyclic_group(2), "V_4")
    multipliers = (1, 4, 11, 14)

    def action(h: int, a: int) -> int:
        return (a * multipliers[h]) % 15

    return semidirect_product(z15, v4, action, "Z_15 rtimes V_4 (faithful)")


def _f2_nullspace(rows_int: Sequence[int], num_vars: int) -> List[int]:
    pivots: Dict[int, int] = {}
    for row in rows_int:
        cur = row
        while cur:
            pivot = cur.bit_length() - 1
            if pivot in pivots:
                cur ^= pivots[pivot]
            else:
                pivots[pivot] = cur
                break
    pivot_cols = sorted(pivots.keys())
    for col in pivot_cols:
        row_col = pivots[col]
        for upper in pivot_cols:
            if upper > col and ((pivots[upper] >> col) & 1):
                pivots[upper] ^= row_col
    free_cols = [col for col in range(num_vars) if col not in pivots]
    basis: List[int] = []
    for free in free_cols:
        vec = 1 << free
        for col, row_col in pivots.items():
            if (row_col >> free) & 1:
                vec |= 1 << col
        basis.append(vec)
    return basis


def _f2_independent_quotient(z_basis: Sequence[int], b_gens: Sequence[int]) -> List[int]:
    b_pivots: Dict[int, int] = {}
    for vec in b_gens:
        cur = vec
        while cur:
            pivot = cur.bit_length() - 1
            if pivot in b_pivots:
                cur ^= b_pivots[pivot]
            else:
                b_pivots[pivot] = cur
                break
    combined = dict(b_pivots)
    reps: List[int] = []
    for vec in z_basis:
        cur = vec
        while cur:
            pivot = cur.bit_length() - 1
            if pivot in combined:
                cur ^= combined[pivot]
            else:
                combined[pivot] = cur
                reps.append(vec)
                break
    return reps


def _central_extensions_by_z2(quotient: FiniteGroup) -> List[FiniteGroup]:
    m = quotient.n
    mul = quotient.mul
    d = m - 1
    num_vars = d * d

    def vid(x: int, y: int) -> int:
        return (x - 1) * d + (y - 1)

    eqs: Set[int] = set()
    for x in range(1, m):
        for y in range(1, m):
            xy = mul[x][y]
            v_xy = vid(x, y)
            for z in range(1, m):
                yz = mul[y][z]
                mask = (1 << v_xy) ^ (1 << vid(y, z))
                if xy != 0:
                    mask ^= 1 << vid(xy, z)
                if yz != 0:
                    mask ^= 1 << vid(x, yz)
                if mask:
                    eqs.add(mask)

    z_basis = _f2_nullspace(list(eqs), num_vars)
    b_gens: List[int] = []
    for a in range(1, m):
        mask = 0
        for x in range(1, m):
            for y in range(1, m):
                val = (1 if x == a else 0) ^ (1 if y == a else 0) ^ (1 if mul[x][y] == a else 0)
                if val:
                    mask |= 1 << vid(x, y)
        if mask:
            b_gens.append(mask)

    h2_reps = _f2_independent_quotient(z_basis, b_gens)
    rank = len(h2_reps)
    extensions: List[FiniteGroup] = []
    for bits in range(1 << rank):
        cocycle = 0
        for idx in range(rank):
            if (bits >> idx) & 1:
                cocycle ^= h2_reps[idx]
        size = 2 * m
        ext_mul = [[0] * size for _ in range(size)]
        for x in range(m):
            for y in range(m):
                xy = mul[x][y]
                c = 0 if (x == 0 or y == 0) else ((cocycle >> vid(x, y)) & 1)
                base_xy = 2 * xy
                for e_left in range(2):
                    row = ext_mul[2 * x + e_left]
                    for e_right in range(2):
                        row[2 * y + e_right] = base_xy + (e_left ^ e_right ^ c)
        extensions.append(FiniteGroup(ext_mul, f"Z_2.({quotient.name})"))
    return extensions


def _fp_nullspace(rows: Sequence[Dict[int, int]], num_vars: int, prime: int) -> List[List[int]]:
    pivots: Dict[int, Dict[int, int]] = {}
    for row in rows:
        cur = {col: val % prime for col, val in row.items() if val % prime != 0}
        while cur:
            col = max(cur.keys())
            if col in pivots:
                factor = cur[col]
                piv_row = pivots[col]
                for col_other, val_other in piv_row.items():
                    updated = (cur.get(col_other, 0) - factor * val_other) % prime
                    if updated == 0:
                        cur.pop(col_other, None)
                    else:
                        cur[col_other] = updated
            else:
                inv_val = pow(cur[col], prime - 2, prime)
                pivots[col] = {c: (v * inv_val) % prime for c, v in cur.items()}
                break
    pivot_cols = sorted(pivots.keys())
    for col in pivot_cols:
        piv_row = pivots[col]
        for upper in pivot_cols:
            if upper > col and col in pivots[upper]:
                factor = pivots[upper][col]
                upper_row = pivots[upper]
                for col_other, val_other in piv_row.items():
                    updated = (upper_row.get(col_other, 0) - factor * val_other) % prime
                    if updated == 0:
                        upper_row.pop(col_other, None)
                    else:
                        upper_row[col_other] = updated
    free_cols = [col for col in range(num_vars) if col not in pivots]
    basis: List[List[int]] = []
    for free in free_cols:
        vec = [0] * num_vars
        vec[free] = 1
        for col, piv_row in pivots.items():
            if free in piv_row:
                vec[col] = (-piv_row[free]) % prime
        basis.append(vec)
    return basis


def central_extensions_by_prime(quotient: FiniteGroup, prime: int) -> List[FiniteGroup]:
    """Return every central extension 1 -> Z_p -> G -> quotient -> 1 over H^2(Q, F_p)."""
    if prime == 2:
        return _central_extensions_by_z2(quotient)
    m = quotient.n
    mul = quotient.mul
    d = m - 1
    num_vars = d * d

    def vid(x: int, y: int) -> int:
        return (x - 1) * d + (y - 1)

    rows: List[Dict[int, int]] = []
    for x in range(1, m):
        for y in range(1, m):
            xy = mul[x][y]
            v_xy = vid(x, y)
            for z in range(1, m):
                yz = mul[y][z]
                row: Dict[int, int] = {}
                row[v_xy] = (row.get(v_xy, 0) + 1) % prime
                row[vid(y, z)] = (row.get(vid(y, z), 0) - 1) % prime
                if xy != 0:
                    row[vid(xy, z)] = (row.get(vid(xy, z), 0) + 1) % prime
                if yz != 0:
                    row[vid(x, yz)] = (row.get(vid(x, yz), 0) - 1) % prime
                if any(val % prime != 0 for val in row.values()):
                    rows.append(row)

    z_basis = _fp_nullspace(rows, num_vars, prime)
    b_pivots: Dict[int, Dict[int, int]] = {}

    def insert_pivot(pivs: Dict[int, Dict[int, int]], vec: Sequence[int]) -> bool:
        cur = {idx: val % prime for idx, val in enumerate(vec) if val % prime != 0}
        while cur:
            col = max(cur.keys())
            if col in pivs:
                factor = cur[col]
                piv_row = pivs[col]
                for col_other, val_other in piv_row.items():
                    updated = (cur.get(col_other, 0) - factor * val_other) % prime
                    if updated == 0:
                        cur.pop(col_other, None)
                    else:
                        cur[col_other] = updated
            else:
                inv_val = pow(cur[col], prime - 2, prime)
                pivs[col] = {c: (v * inv_val) % prime for c, v in cur.items()}
                return True
        return False

    for a in range(1, m):
        vec = [0] * num_vars
        for x in range(1, m):
            for y in range(1, m):
                vec[vid(x, y)] = (
                    (1 if x == a else 0)
                    + (1 if y == a else 0)
                    - (1 if mul[x][y] == a else 0)
                ) % prime
        insert_pivot(b_pivots, vec)

    combined = dict(b_pivots)
    h2_reps: List[List[int]] = []
    for vec in z_basis:
        if insert_pivot(combined, vec):
            h2_reps.append(vec)

    rank = len(h2_reps)
    extensions: List[FiniteGroup] = []

    def enumerate_cocycles(idx: int, cur_cocycle: List[int]) -> None:
        if idx == rank:
            size = prime * m
            ext_mul = [[0] * size for _ in range(size)]
            for x in range(m):
                for y in range(m):
                    xy = mul[x][y]
                    c = 0 if (x == 0 or y == 0) else cur_cocycle[vid(x, y)]
                    base_xy = prime * xy
                    for e_left in range(prime):
                        row = ext_mul[prime * x + e_left]
                        for e_right in range(prime):
                            row[prime * y + e_right] = base_xy + ((e_left + e_right + c) % prime)
            extensions.append(FiniteGroup(ext_mul, f"Z_{prime}.({quotient.name})"))
            return
        rep = h2_reps[idx]
        for coeff in range(prime):
            nxt = [(cur_cocycle[i] + coeff * rep[i]) % prime for i in range(num_vars)]
            enumerate_cocycles(idx + 1, nxt)

    enumerate_cocycles(0, [0] * num_vars)
    return extensions


def enumerate_p_groups(prime: int, max_exponent: int) -> Dict[int, List[FiniteGroup]]:
    """Inductively enumerate all isomorphism classes of groups of order p^k (1 <= k <= max_exponent)."""
    if max_exponent < 1:
        raise ValueError(f"max_exponent must be >= 1, got {max_exponent}")
    by_order: Dict[int, List[FiniteGroup]] = {prime: [cyclic_group(prime)]}
    cur_groups = by_order[prime]
    for exp in range(2, max_exponent + 1):
        raw: List[FiniteGroup] = []
        for quotient in cur_groups:
            raw.extend(central_extensions_by_prime(quotient, prime))
        cur_groups = deduplicate_up_to_isomorphism(raw)
        by_order[prime ** exp] = cur_groups
    return by_order


def z_group_closed_form(u: int, v: int, r: int) -> Fraction:
    """Return exact f(Z_u rtimes_r Z_v) for a Z-group with gcd(u, v) = 1 and [U, V] = U."""
    if u < 1 or v < 1 or math.gcd(u, v) != 1 or pow(r, v, u) != (1 % u):
        raise ValueError(f"Invalid Z-group parameters (u={u}, v={v}, r={r})")
    if u == 1:
        return Fraction(1, 1)
    factors = prime_factorization(u)
    primes = sorted(factors.keys())
    for prime in primes:
        if r % prime == 1:
            raise ValueError(
                f"Action does not satisfy [U, V] = U: r={r} == 1 (mod {prime})"
            )

    total = Fraction(1, 1)
    divisors_v = [e for e in range(1, v + 1) if v % e == 0]
    for e in divisors_v:
        re = pow(r, v // e, u)
        active: List[int] = []
        action_orders: Dict[int, int] = {}
        for prime in primes:
            if re % prime != 1:
                active.append(prime)
                action_orders[prime] = multiplicative_order(re, prime)
        if not active:
            continue
        phi_e = euler_phi(e)
        num_active = len(active)
        for subset_mask in range(1, 1 << num_active):
            prod_pa_minus_one = 1
            lcm_order = 1
            for bit in range(num_active):
                if (subset_mask >> bit) & 1:
                    prime = active[bit]
                    prod_pa_minus_one *= prime ** factors[prime] - 1
                    lcm_order = math.lcm(lcm_order, action_orders[prime])
            total += Fraction(phi_e * prod_pa_minus_one, v * euler_phi(lcm_order))
    return total


def verify_paper_benchmarks() -> Dict[str, Fraction]:
    """Verify 13 benchmark groups from Table 1, Section 6, and Section 3.3 of arXiv:2611.36760v1."""
    benchmarks: List[Tuple[str, FiniteGroup, int, Fraction]] = [
        ("S_3", dihedral_group(3), 6, Fraction(2, 1)),
        ("Z_3 rtimes Z_4", split_metacyclic_group(3, 4, 2, "Z_3 rtimes Z_4"), 12, Fraction(2, 1)),
        ("V_4", direct_product(cyclic_group(2), cyclic_group(2), "V_4"), 4, Fraction(5, 2)),
        ("Z_4 x Z_2", direct_product(cyclic_group(4), cyclic_group(2), "Z_4 x Z_2"), 8, Fraction(11, 4)),
        ("D_8", dihedral_group(4), 8, Fraction(7, 2)),
        ("D_12", dihedral_group(6), 12, Fraction(9, 2)),
        ("A_4", group_from_permutations([(1, 2, 0, 3), (1, 0, 3, 2)], 4, "A_4"), 12, Fraction(7, 2)),
        ("Q_8", quaternion_group(3), 8, Fraction(4, 1)),
        ("Q_8 x Z_2", direct_product(quaternion_group(3), cyclic_group(2), "Q_8 x Z_2"), 16, Fraction(167, 8)),
        ("Z_9 rtimes Z_2", split_metacyclic_group(9, 2, 8, "Z_9 rtimes Z_2"), 18, Fraction(5, 1)),
        ("Z_9 rtimes Z_4", split_metacyclic_group(9, 4, 8, "Z_9 rtimes Z_4"), 36, Fraction(5, 1)),
        ("M_16", modular_p_group(2, 4), 16, Fraction(23, 8)),
        ("M_32", modular_p_group(2, 5), 32, Fraction(47, 16)),
    ]
    results: Dict[str, Fraction] = {}
    for label, group, expected_order, expected_value in benchmarks:
        if group.n != expected_order:
            raise ValueError(
                f"Benchmark order mismatch for {label}: got {group.n}, expected {expected_order}"
            )
        group.verify_axioms()
        _, f_backtrack = group.compute_gauss_value(use_abelian_formula=False)
        _, f_formula = group.compute_gauss_value(use_abelian_formula=True)
        if f_backtrack != expected_value or f_formula != expected_value:
            raise ValueError(
                f"Benchmark mismatch for {label}: backtrack={f_backtrack}, "
                f"formula={f_formula}, expected={expected_value}"
            )
        results[label] = f_backtrack
    return results


def _classify_small_p_group(group: FiniteGroup) -> str:
    """Identify a p-group known to lie in the Theorem 1 classification list."""
    if group.is_cyclic():
        return f"Z_{group.n}"
    if group.n >= 4 and (group.n & (group.n - 1)) == 0:
        exponent = group.n.bit_length() - 1
        abelian_model = direct_product(cyclic_group(group.n // 2), cyclic_group(2))
        if are_isomorphic(group, abelian_model):
            return f"Z_{group.n // 2} x Z_2"
        if exponent >= 4 and are_isomorphic(group, modular_p_group(2, exponent)):
            return f"M_{group.n}"
    raise ValueError(
        f"Unexpected p-group of order {group.n} outside Theorem 1 classification list"
    )


def verify_p_group_census() -> PGroupCensusResult:
    """Verify complete p-group enumeration at orders 8, 16, 27, 32 against Theorem 1."""
    two_groups = enumerate_p_groups(2, 5)
    three_groups = enumerate_p_groups(3, 3)

    expected_counts = {4: 2, 8: 5, 16: 14, 32: 51, 9: 2, 27: 5}
    all_by_order: Dict[int, List[FiniteGroup]] = {**two_groups, **three_groups}
    for order, expected_count in expected_counts.items():
        actual_count = len(all_by_order[order])
        if actual_count != expected_count:
            raise ValueError(
                f"Isomorphism class count mismatch at order {order}: "
                f"got {actual_count}, expected {expected_count}"
            )

    expected_below_seven_halves: Dict[int, Dict[str, Fraction]] = {
        8: {"Z_8": Fraction(1, 1), "Z_4 x Z_2": Fraction(11, 4)},
        16: {
            "Z_16": Fraction(1, 1),
            "Z_8 x Z_2": Fraction(23, 8),
            "M_16": Fraction(23, 8),
        },
        27: {"Z_27": Fraction(1, 1)},
        32: {
            "Z_32": Fraction(1, 1),
            "Z_16 x Z_2": Fraction(47, 16),
            "M_32": Fraction(47, 16),
        },
    }

    census_by_order: Dict[int, OrderCensusResult] = {}
    for order in (8, 16, 27, 32):
        below_three: Dict[str, Fraction] = {}
        below_seven_halves: Dict[str, Fraction] = {}
        noncyclic_values: List[Fraction] = []
        for group in all_by_order[order]:
            group.verify_axioms()
            _, f_val = group.compute_gauss_value()
            if not group.is_cyclic():
                noncyclic_values.append(f_val)
            if f_val < Fraction(7, 2):
                kind = _classify_small_p_group(group)
                if kind in below_seven_halves:
                    raise ValueError(f"Duplicate classification {kind} at order {order}")
                below_seven_halves[kind] = f_val
                if f_val < Fraction(3, 1):
                    below_three[kind] = f_val
                else:
                    raise ValueError(
                        f"Found p-group of order {order} in [3, 7/2): {kind} with f={f_val}"
                    )
        if below_three != expected_below_seven_halves[order]:
            raise ValueError(
                f"Groups with f < 3 mismatch at order {order}: "
                f"got {below_three}, expected {expected_below_seven_halves[order]}"
            )
        if below_seven_halves != below_three:
            raise ValueError(
                f"Found p-group of order {order} with f in [3, 7/2): {below_seven_halves}"
            )
        min_noncyclic = min(noncyclic_values)
        if order == 27 and min_noncyclic < Fraction(37, 9):
            raise ValueError(
                f"Order-27 noncyclic p-group violated 37/9 bound: min={min_noncyclic}"
            )
        census_by_order[order] = OrderCensusResult(
            order=order,
            class_count=len(all_by_order[order]),
            below_three=below_three,
            min_noncyclic=min_noncyclic,
        )

    return PGroupCensusResult(
        counts={order: len(all_by_order[order]) for order in (8, 16, 27, 32)},
        by_order=census_by_order,
    )


def verify_z_group_closed_form() -> List[Tuple[Tuple[int, int, int], Fraction]]:
    """Cross-check the Theorem 3 Z-group formula against brute-force Cayley evaluation."""
    z_cases: List[Tuple[int, int, int]] = [
        (3, 2, 2),
        (3, 4, 2),
        (3, 8, 2),
        (5, 2, 4),
        (5, 4, 2),
        (5, 4, 4),
        (5, 8, 2),
        (7, 2, 6),
        (7, 3, 2),
        (7, 6, 3),
        (7, 9, 2),
        (9, 2, 8),
        (9, 4, 8),
        (11, 2, 10),
        (11, 5, 4),
        (13, 3, 3),
        (13, 4, 5),
        (15, 2, 14),
        (15, 4, 14),
        (15, 4, 2),
        (21, 2, 20),
        (21, 4, 20),
        (35, 2, 34),
        (35, 4, 27),
    ]
    results: List[Tuple[Tuple[int, int, int], Fraction]] = []
    for u, v, r in z_cases:
        group = split_metacyclic_group(u, v, r)
        _, f_brute = group.compute_gauss_value()
        f_formula = z_group_closed_form(u, v, r)
        if f_brute != f_formula:
            raise ValueError(
                f"Z-group formula mismatch for (u={u}, v={v}, r={r}): "
                f"brute={f_brute}, formula={f_formula}"
            )
        if (Fraction(2, 1) < f_brute < Fraction(3, 1)) or (
            Fraction(3, 1) < f_brute < Fraction(4, 1)
        ):
            raise ValueError(
                f"Z-group (u={u}, v={v}, r={r}) landed in forbidden gap with f={f_brute}"
            )
        results.append(((u, v, r), f_brute))
    return results


def verify_boundary_and_structural_families() -> BoundaryFamiliesResult:
    """Verify sharp boundary families, classical/non-solvable groups, and semidirect monotonicity."""
    boundary_specs: List[Tuple[str, FiniteGroup, int, Fraction]] = [
        ("V_4 rtimes Z_3", build_v4_rtimes_z3_power(1), 12, Fraction(7, 2)),
        ("V_4 rtimes Z_9", build_v4_rtimes_z3_power(2), 36, Fraction(7, 2)),
        ("Q_8 rtimes Z_3", build_q8_rtimes_z3_power(1), 24, Fraction(3, 1)),
        ("Q_8 rtimes Z_9", build_q8_rtimes_z3_power(2), 72, Fraction(3, 1)),
    ]
    boundary_results: Dict[str, Fraction] = {}
    for label, group, expected_order, expected_value in boundary_specs:
        if group.n != expected_order:
            raise ValueError(
                f"Boundary group order mismatch for {label}: got {group.n}, expected {expected_order}"
            )
        group.verify_axioms()
        _, f_val = group.compute_gauss_value()
        if f_val != expected_value:
            raise ValueError(
                f"Boundary family mismatch for {label}: got {f_val}, expected {expected_value}"
            )
        boundary_results[label] = f_val

    structural_specs: List[Tuple[str, FiniteGroup, int, Fraction]] = [
        (
            "S_4",
            group_from_permutations([(1, 2, 3, 0), (1, 0, 2, 3)], 4, "S_4"),
            24,
            Fraction(6, 1),
        ),
        (
            "GL_2(3)",
            matrix_group_mod(
                2,
                3,
                [((1, 1), (0, 1)), ((0, 1), (2, 0)), ((2, 0), (0, 1))],
                "GL_2(3)",
            ),
            48,
            Fraction(29, 4),
        ),
        (
            "A_5",
            group_from_permutations([(1, 2, 0, 3, 4), (0, 1, 3, 4, 2)], 5, "A_5"),
            60,
            Fraction(17, 2),
        ),
        (
            "SL_2(5)",
            matrix_group_mod(
                2,
                5,
                [((1, 1), (0, 1)), ((0, 1), (4, 0))],
                "SL_2(5)",
            ),
            120,
            Fraction(7, 1),
        ),
    ]
    structural_results: Dict[str, Fraction] = {}
    for label, group, expected_order, expected_value in structural_specs:
        if group.n != expected_order:
            raise ValueError(
                f"Structural group order mismatch for {label}: got {group.n}, expected {expected_order}"
            )
        group.verify_axioms()
        _, f_val = group.compute_gauss_value()
        if f_val != expected_value:
            raise ValueError(
                f"Structural group mismatch for {label}: got {f_val}, expected {expected_value}"
            )
        structural_results[label] = f_val

    monotonicity_results: Dict[str, Tuple[Fraction, Fraction]] = {}
    two_group_actors = [
        direct_product(cyclic_group(2), cyclic_group(2), "V_4"),
        direct_product(cyclic_group(4), cyclic_group(2), "Z_4 x Z_2"),
        dihedral_group(4),
        quaternion_group(3),
        modular_p_group(2, 4),
    ]
    for actor in two_group_actors:
        _, f_actor = actor.compute_gauss_value()
        index_two_subgroups = [
            sub for sub in actor.all_subgroups() if len(sub) * 2 == actor.n
        ]
        selected: Dict[bool, FrozenSet[int]] = {}
        for sub in sorted(index_two_subgroups, key=lambda s: tuple(sorted(s))):
            is_cyc = actor.induced_subgroup(sub).is_cyclic()
            if is_cyc not in selected:
                selected[is_cyc] = sub
        for is_cyc, kernel in sorted(selected.items()):
            tag = "cyc_ker" if is_cyc else "noncyc_ker"
            label = f"Z_3 rtimes {actor.name} ({tag})"
            semi = build_z3_rtimes_with_index_two_kernel(actor, kernel, label)
            semi.verify_axioms()
            if math.gcd(3, actor.n) != 1:
                raise ValueError(f"Expected coprime orders for {label}")
            _, f_semi = semi.compute_gauss_value()
            if f_semi < f_actor:
                raise ValueError(
                    f"Semidirect monotonicity violated for {label}: "
                    f"f(K rtimes P)={f_semi} < f(P)={f_actor}"
                )
            if f_semi <= Fraction(3, 1):
                raise ValueError(
                    f"Expected f(K rtimes P) > 3 for non-nilpotent {label}, got {f_semi}"
                )
            monotonicity_results[label] = (f_semi, f_actor)

    v4 = direct_product(cyclic_group(2), cyclic_group(2), "V_4")
    _, f_v4 = v4.compute_gauss_value()
    z15_v4 = build_z15_rtimes_v4_faithful()
    z15_v4.verify_axioms()
    _, f_z15_v4 = z15_v4.compute_gauss_value()
    if f_z15_v4 < f_v4 or f_z15_v4 <= Fraction(3, 1):
        raise ValueError(
            f"Faithful Z_15 rtimes V_4 monotonicity check failed: f={f_z15_v4}, f(V_4)={f_v4}"
        )
    monotonicity_results[z15_v4.name] = (f_z15_v4, f_v4)

    for label, f_semi in boundary_results.items():
        if f_semi < Fraction(1, 1):
            raise ValueError(f"Semidirect monotonicity violated for {label}: {f_semi} < 1")
        monotonicity_results[label] = (f_semi, Fraction(1, 1))

    return BoundaryFamiliesResult(
        boundary=boundary_results,
        structural=structural_results,
        monotonicity=monotonicity_results,
    )


def verify_all() -> VerificationSummary:
    """Run all four verification suites and return their exact summary."""
    return VerificationSummary(
        benchmarks=verify_paper_benchmarks(),
        p_group_census=verify_p_group_census(),
        z_groups=verify_z_group_closed_form(),
        families=verify_boundary_and_structural_families(),
    )


def main() -> int:
    summary = verify_all()
    counts = summary.p_group_census.counts
    order_twenty_seven = summary.p_group_census.by_order[27]

    print(
        f"Benchmarks: {len(summary.benchmarks)}/13 arXiv:2611.36760v1 rows "
        "verified via backtracking |Aut|."
    )
    print(
        "p-group census: "
        f"order 8 ({counts[8]}), order 16 ({counts[16]}), "
        f"order 27 ({counts[27]}, min noncyclic = {order_twenty_seven.min_noncyclic} >= 37/9), "
        f"order 32 ({counts[32]}). Only cyclic, Z_{{2^k}} x Z_2, and M_{{2^n}} lie below 7/2."
    )
    print(
        f"Z-group closed form: {len(summary.z_groups)} split metacyclic groups matched exactly; "
        "0 values in (2, 3) U (3, 4)."
    )
    boundary_str = ", ".join(
        f"{name}={val}" for name, val in summary.families.boundary.items()
    )
    structural_str = ", ".join(
        f"{name}={val}" for name, val in summary.families.structural.items()
    )
    print(f"Sharp boundary families: {boundary_str}.")
    print(f"Cyclic-maximal Sylow-2 and non-solvable groups: {structural_str}.")
    print(
        f"Coprime semidirect monotonicity: {len(summary.families.monotonicity)} "
        "coprime semidirect products verified with f(K rtimes P) >= f(P)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
