#!/usr/bin/env python3
"""Independent verification engine for Theorems 1-5 and Proposition 6.1.

Built with zero shared implementation code from verify.py:
  1. Stallings subgroup-graph folding and fiber-product pullback (Stallings 1983)
     to decide malnormal collections in free groups and explicitly extract the
     off-diagonal intersection cycle word (b a b^-1, shift b) for the height-2
     witness H = <a, b a b^-1> <= F_2 (Theorem 2, Proposition 6.1).
  2. Exact 3x3 integer matrix realizations in GL_3(Z) for Heis_3(Z):
     (a) constructs a matrix amalgamated product K(Heis_3(Z), H; {0, 1}) with a
         strict inclusion N < H < Heis_3(Z) where H is non-normal (index 9) and
         N = {heis(3a, 3b, 3c)} is normal (index 27), verifying Theorem 3(2)'s
         amalgam conjugation-folding identity and embedding iota(X, m) = (X fold(k)^m, m)
         (with both a wrong-folding-element negative control and a non-normal
         h in H \\ N non-collapse witness);
     (b) builds a matrix-valued two-sided engine for Theorem 4(2)'s twisted
         infinite-orbit isomorphism Theta/Xi on the non-normal, non-almost-malnormal
         retract pair (Heis_3(Z), <t>) (testing both W-side and independent
         K * <u>-side composite words, plus an untwisted negative control).
  3. Exact rational linear algebra (exact Fraction Gaussian elimination) on the
     full 0-, 1-, and 2-chain complexes of Z_Gamma(Cone(E), E) for Gamma in {P_3, C_4}
     (Lemma 5.1): verifies all four chain-map identities, asserts exact Betti
     numbers (b_1 = 1 -> 4 on P_3; b_1 = 2 -> 3 on C_4), verifies r_* o iota_* = I
     on H_1(X; Q), and includes a constant-leaf non-retraction negative control.
  4a. Independent Theorem 1 Case-2 (finite cyclic) cubical homology and genuine
      BFS covering-graph lifting pullback check: builds full 0-, 1-, and 2-chain
      complexes of Y = Z_L((tilde_A_i, tilde_B_i)) and X_F = Z_L(Cone(F_i), F_i)
      for L in {S^0, P_3, C_4}, verifies both chain-map identities (d1X o phi1 ==
      phi0 o d1Y and d2X o phi2 == phi1 o d2Y) and exact rational H_1-isomorphism
      Phi_* : H_1(Y; Q) -> H_1(X_F; Q) via Fraction Gaussian elimination, and on
      S^0 constructs the explicit 32-vertex 4-sheeted cover tilde_X_4 -> X_F and
      72-vertex pullback cover tilde_Y_4 = Phi^*(tilde_X_4) -> Y, computing all 24
      lifts in tilde_calG_4 and 8 lifts in calG_4 by BFS edge-lifting and verifying
      the fiber-product isomorphism (q, Phi_bar): tilde_calG_4 -> C x_{Cbar} calG_4
      under actual vertex-permutation composition (plus kernel negative controls).
  4b. Independent Theorem 5 finite-quotient / Bass-Serre / coset-equivariance checks:
      permutation quotient pi_9: S_4 *_{V_4} (V_4 x F_2) -> S_9 certifying exact
      stabilizer recovery and double-coset disjointness, paired with direct
      Bass-Serre subtree disjointness Y cap t_1^2 Y = empty (and t_1 Y negative
      control) in (S_4/V_4) * F_2, plus full D_6-equivariance and retraction check
      across all 6 elements of D_6 on Q = D_6 x (Z/5)^3 for Theorem 5(2) with an
      exhaustive check over all 375 cosets of Q/(H_1 x {0}) confirming zero cosets
      are fixed by H_2.

Contains zero bare assert statements and explicit negative controls throughout.
"""

from __future__ import annotations

import itertools
import sys
from collections import deque
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"INDEPENDENT CHECK FAILED: {msg}")


def fg_reduce_list(w: list[int]) -> list[int]:
    out: list[int] = []
    for x in w:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return out


# =============================================================================
# 1. Stallings subgroup-graph folding & fiber-product malnormality decider
# =============================================================================

class StallingsGraph:
    """Directed labeled graph over alphabet {1, ..., r} with Stallings folding."""

    def __init__(self, rank: int):
        self.rank = rank
        self.adj: dict[int, dict[int, set[int]]] = {0: {}}
        self.next_id = 1

    def new_vertex(self) -> int:
        v = self.next_id
        self.next_id += 1
        self.adj[v] = {}
        return v

    def add_edge(self, u: int, label: int, v: int) -> None:
        self.adj.setdefault(u, {}).setdefault(label, set()).add(v)
        self.adj.setdefault(v, {}).setdefault(-label, set()).add(u)

    def add_word_loop(self, word: list[int], base: int = 0) -> None:
        if not word:
            return
        cur = base
        for i, lbl in enumerate(word):
            nxt = base if i == len(word) - 1 else self.new_vertex()
            self.add_edge(cur, lbl, nxt)
            cur = nxt

    def fold(self) -> None:
        """Iterative Stallings folding until every (vertex, label) has out-degree <= 1."""
        while True:
            merge_pair = None
            for nbrs in self.adj.values():
                for targets in nbrs.values():
                    if len(targets) > 1:
                        t_sorted = sorted(targets)
                        merge_pair = (t_sorted[0], t_sorted[1])
                        break
                if merge_pair is not None:
                    break
            if merge_pair is None:
                break
            keep, drop = merge_pair
            if drop == 0:
                keep, drop = drop, keep
            for lbl, targets in list(self.adj[drop].items()):
                for w in list(targets):
                    self.adj[w][-lbl].discard(drop)
                    target_w = keep if w == drop else w
                    self.adj[keep].setdefault(lbl, set()).add(target_w)
                    self.adj[target_w].setdefault(-lbl, set()).add(keep)
            del self.adj[drop]

    def prune_core(self) -> None:
        """Prune valence-1 vertices other than basepoint 0."""
        while True:
            leaf = None
            for u, nbrs in self.adj.items():
                if u == 0:
                    continue
                deg = sum(len(t) for t in nbrs.values())
                if deg <= 1:
                    leaf = u
                    break
            if leaf is None:
                break
            for lbl, targets in list(self.adj[leaf].items()):
                for w in list(targets):
                    self.adj[w][-lbl].discard(leaf)
            del self.adj[leaf]

    def deterministic_step(self, u: int, lbl: int) -> int | None:
        targets = self.adj.get(u, {}).get(lbl, set())
        require(len(targets) <= 1, "graph must be folded before stepping")
        return next(iter(targets)) if targets else None

    def shortest_path_word(self, start: int, goal: int) -> list[int]:
        """Shortest directed word in this Stallings graph from start to goal."""
        q = deque([(start, [])])
        vis = {start}
        while q:
            u, path = q.popleft()
            if u == goal:
                return path
            for lbl, targets in self.adj[u].items():
                for w in targets:
                    if w not in vis:
                        vis.add(w)
                        q.append((w, path + [lbl]))
        raise RuntimeError(f"No path from {start} to {goal}")

    def fiber_product_cycles(
        self, other: StallingsGraph, same_subgroup: bool
    ) -> list[tuple[int, list[int], list[int]]]:
        """Compute every non-tree component of Gamma_1 x_{R_r} Gamma_2 (excluding the
        diagonal component containing (0, 0) when same_subgroup=True).
        Returns (beta_1, cycle_word_at_0, shift_word) where cycle_word_at_0
        lies in H_1 cap shift * H_2 * shift^{-1}."""
        verts = [(u, v) for u in self.adj for v in other.adj]
        visited: set[tuple[int, int]] = set()
        non_tree_comps: list[tuple[int, list[int], list[int]]] = []

        for start in verts:
            if start in visited:
                continue
            comp_v: set[tuple[int, int]] = set()
            comp_edges: set[tuple[tuple[int, int], int, tuple[int, int]]] = set()
            parent: dict[tuple[int, int], tuple[tuple[int, int] | None, int]] = {start: (None, 0)}
            cycle_edge: tuple[tuple[int, int], int, tuple[int, int]] | None = None
            q = deque([start])
            visited.add(start)
            comp_v.add(start)
            while q:
                u, v = q.popleft()
                for lbl in list(range(1, self.rank + 1)) + list(range(-self.rank, 0)):
                    u2 = self.deterministic_step(u, lbl)
                    v2 = other.deterministic_step(v, lbl)
                    if u2 is not None and v2 is not None:
                        canon_edge = ((u, v), lbl, (u2, v2)) if lbl > 0 else ((u2, v2), -lbl, (u, v))
                        comp_edges.add(canon_edge)
                        if (u2, v2) not in visited:
                            visited.add((u2, v2))
                            comp_v.add((u2, v2))
                            parent[(u2, v2)] = ((u, v), lbl)
                            q.append((u2, v2))
                        else:
                            par_node, par_lbl = parent[(u, v)]
                            if not (par_node == (u2, v2) and par_lbl == -lbl) and cycle_edge is None:
                                cycle_edge = ((u, v), lbl, (u2, v2))
            if same_subgroup and (0, 0) in comp_v:
                continue
            beta1 = len(comp_edges) - len(comp_v) + 1
            if beta1 > 0:
                require(cycle_edge is not None, "positive beta_1 component must yield a cycle edge")
                a_node, edge_lbl, b_node = cycle_edge  # type: ignore[misc]

                def tree_path(node: tuple[int, int]) -> list[int]:
                    w_rev: list[int] = []
                    cur = node
                    while parent[cur][0] is not None:
                        p_node, p_lbl = parent[cur]
                        w_rev.append(p_lbl)
                        cur = p_node  # type: ignore[assignment]
                    return list(reversed(w_rev))

                pa = tree_path(a_node)
                pb = tree_path(b_node)
                loop_at_start = fg_reduce_list(pa + [edge_lbl] + [-x for x in reversed(pb)])
                u0, v0 = start
                p1 = self.shortest_path_word(0, u0)
                p2 = other.shortest_path_word(0, v0)
                w_in_H1 = fg_reduce_list(p1 + loop_at_start + [-x for x in reversed(p1)])
                shift_g = fg_reduce_list(p1 + [-x for x in reversed(p2)])
                non_tree_comps.append((beta1, w_in_H1, shift_g))
        return non_tree_comps

    def accepts(self, word: list[int]) -> bool:
        cur = 0
        for lbl in fg_reduce_list(word):
            nxt = self.deterministic_step(cur, lbl)
            if nxt is None:
                return False
            cur = nxt
        return cur == 0


def check_stallings_malnormality() -> None:
    print("[Independent 1] Stallings folding & fiber-product malnormality certification...")

    def build_subgroup_graph(rank: int, gens: list[list[int]]) -> StallingsGraph:
        G = StallingsGraph(rank)
        for w in gens:
            G.add_word_loop(w, 0)
        G.fold()
        G.prune_core()
        return G

    # 1a. Verify orientable surfaces Sigma_{g,b} (0 <= g <= 3, 1 <= b <= 4) with chi < 0 + annulus negative control
    for g in range(0, 4):
        for b in range(1, 5):
            chi = 2 - 2 * g - b
            rank = 2 * g + b - 1
            if rank <= 0:
                continue
            words = [[2 * g + j] for j in range(1, b)]
            wb = []
            for i in range(1, g + 1):
                wb.extend([i, g + i, -i, -(g + i)])
            for j in range(1, b):
                wb.append(2 * g + j)
            words.append(wb)
            graphs = [build_subgroup_graph(rank, [w]) for w in words]
            off_diag_cycles = []
            for i in range(len(graphs)):
                for j in range(i, len(graphs)):
                    off_diag_cycles.extend(graphs[i].fiber_product_cycles(graphs[j], same_subgroup=(i == j)))
            if chi < 0:
                require(len(off_diag_cycles) == 0, f"Sigma_{{{g},{b}}} should have 0 off-diagonal Stallings cycles")
            else:
                require(len(off_diag_cycles) > 0, "Annulus Sigma_{0,2} must have non-trivial Stallings pullback cycle")

    # 1b. Verify non-orientable surfaces N_{k,b} (1 <= k <= 3, 1 <= b <= 4) with chi < 0 + Mobius negative control
    for k in range(1, 4):
        for b in range(1, 5):
            chi = 2 - k - b
            rank = k + b - 1
            words = [[k + j] for j in range(1, b)]
            wb = []
            for i in range(1, k + 1):
                wb.extend([i, i])
            for j in range(1, b):
                wb.append(k + j)
            words.append(wb)
            graphs = [build_subgroup_graph(rank, [w]) for w in words]
            off_diag_cycles = []
            for i in range(len(graphs)):
                for j in range(i, len(graphs)):
                    off_diag_cycles.extend(graphs[i].fiber_product_cycles(graphs[j], same_subgroup=(i == j)))
            if chi < 0:
                require(len(off_diag_cycles) == 0, f"N_{{{k},{b}}} should have 0 off-diagonal Stallings cycles")
            else:
                require(len(off_diag_cycles) > 0, "Mobius band N_{1,1} must have off-diagonal pullback cycle (proper power)")

    # 1c. Negative control: height-2 quasiconvex subgroup H = <a, b a b^-1> <= F_2
    G_ht2 = build_subgroup_graph(2, [[1], [2, 1, -2]])
    cycles_ht2 = G_ht2.fiber_product_cycles(G_ht2, same_subgroup=True)
    require(len(cycles_ht2) == 2, f"Expected 2 symmetric off-diagonal pullback cycles for H_ht2, got {len(cycles_ht2)}")
    extracted = []
    for b1, w_in_H, shift_g in cycles_ht2:
        require(b1 == 1, "Each off-diagonal component of H_ht2 pullback must have beta_1 = 1")
        require(len(w_in_H) > 0 and G_ht2.accepts(w_in_H), f"Extracted witness {w_in_H} must lie in H_ht2")
        require(not G_ht2.accepts(shift_g), f"Extracted shift {shift_g} must lie OUTSIDE H_ht2")
        conj_back = fg_reduce_list([-x for x in reversed(shift_g)] + w_in_H + shift_g)
        require(G_ht2.accepts(conj_back), f"g^-1 w g = {conj_back} must also lie in H_ht2")
        extracted.append((tuple(w_in_H), tuple(shift_g)))
    shifts = {s for _, s in extracted}
    require((2,) in shifts and (-2,) in shifts, f"Expected shifts b and b^-1, got {shifts}")
    words_found = {w for w, s in extracted if s == (2,)}
    require(words_found <= {(2, 1, -2), (2, -1, -2)}, f"Expected b a^{{+-1}} b^-1 for shift b, got {words_found}")
    print("  PASS: Stallings fiber-product decision procedure matched surfaces and extracted H_ht2 witness (b a b^-1, shift b).")


# =============================================================================
# 2. Exact GL_3(Z) matrix amalgam & twisted free-wreath realizations (Thms 3, 4)
# =============================================================================

Mat = tuple[tuple[int, ...], ...]
I3: Mat = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def mm(A: Mat, B: Mat) -> Mat:
    n = len(A)
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n))
        for i in range(n)
    )


def mpow(A: Mat, k: int, A_inv: Mat) -> Mat:
    n = len(A)
    res = tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))
    base = A if k >= 0 else A_inv
    e = abs(k)
    while e > 0:
        if e & 1:
            res = mm(res, base)
        base = mm(base, base)
        e >>= 1
    return res


def heis_mat(x: int, y: int, z: int) -> Mat:
    return ((1, x, z), (0, 1, y), (0, 0, 1))


def heis_mat_inv(M: Mat) -> Mat:
    x, y, z = M[0][1], M[1][2], M[0][2]
    return ((1, -x, x * y - z), (0, 1, -y), (0, 0, 1))


def check_matrix_realizations() -> None:
    print("[Independent 2] Exact GL_3(Z) matrix amalgam (N < H non-normal) & twisted iso (Thms 3, 4)...")

    # 2a. Theorem 3(2): Actual 3x3 integer-matrix amalgamated product K(Heis_3(Z), H; {0, 1})
    #     with strict inclusion N < H < Heis_3(Z), where:
    #       H = {heis(3a, b, 3c)}  (index 9, NOT normal in Heis_3(Z)),
    #       N = {heis(3a, 3b, 3c)} (index 27, normal in Heis_3(Z)).
    #     Left coset representatives of Heis_3(Z) / H are heis(r, 0, s) for r, s in {0, 1, 2}.
    def in_H(M: Mat) -> bool:
        return (M[0][1] % 3 == 0) and (M[0][2] % 3 == 0)

    def in_N(M: Mat) -> bool:
        return (M[0][1] % 3 == 0) and (M[1][2] % 3 == 0) and (M[0][2] % 3 == 0)

    def split_H(M: Mat) -> tuple[Mat, Mat]:
        if in_H(M):
            return I3, M
        x, y, z = M[0][1], M[1][2], M[0][2]
        r = x % 3
        s = (z - r * y) % 3
        rep = heis_mat(r, 0, s)
        h_part = mm(heis_mat_inv(rep), M)
        require(in_H(h_part), "split_H remainder must lie in H")
        return rep, h_part

    # Certify strictness N < H < Heis_3(Z) and non-normality of H
    y_in_H_minus_N = heis_mat(0, 1, 0)
    x_outside_H = heis_mat(1, 0, 0)
    require(in_H(y_in_H_minus_N) and not in_N(y_in_H_minus_N), "heis(0,1,0) must lie in H \\ N")
    require(not in_H(x_outside_H), "heis(1,0,0) must lie outside H")
    conj_non_norm = mm(mm(x_outside_H, y_in_H_minus_N), heis_mat_inv(x_outside_H))
    require(not in_H(conj_non_norm), "H must not be normal in Heis_3(Z)")

    def amalg_reduce(factors: list[tuple[int, Mat]], h_tail: Mat = I3) -> tuple[tuple[tuple[int, Mat], ...], Mat]:
        syls = list(factors)
        cur_h = h_tail
        changed = True
        while changed:
            changed = False
            nxt: list[tuple[int, Mat]] = []
            carry = I3
            for idx, M in syls:
                eff = mm(carry, M)
                carry = I3
                if in_H(eff):
                    carry = eff
                    changed = True
                    continue
                if nxt and nxt[-1][0] == idx:
                    merged = mm(nxt[-1][1], eff)
                    if in_H(merged):
                        nxt.pop()
                        carry = merged
                    else:
                        nxt[-1] = (idx, merged)
                    changed = True
                else:
                    nxt.append((idx, eff))
            cur_h = mm(carry, cur_h)
            syls = nxt
        canon: list[tuple[int, Mat]] = []
        carry = I3
        for idx, M in syls:
            eff = mm(carry, M)
            rep, hp = split_H(eff)
            canon.append((idx, rep))
            carry = hp
        cur_h = mm(carry, cur_h)
        return tuple(canon), cur_h

    def amalg_mul(a: tuple[tuple[tuple[int, Mat], ...], Mat], b: tuple[tuple[tuple[int, Mat], ...], Mat]):
        sa, ha = a
        sb, hb = b
        if not sb:
            return amalg_reduce(list(sa), mm(ha, hb))
        sb_l = list(sb)
        sb_l[0] = (sb_l[0][0], mm(ha, sb_l[0][1]))
        return amalg_reduce(list(sa) + sb_l, hb)

    def amalg_inv(a: tuple[tuple[tuple[int, Mat], ...], Mat]):
        sa, ha = a
        rev = [(idx, heis_mat_inv(M)) for idx, M in reversed(sa)]
        return amalg_mul(((), heis_mat_inv(ha)), amalg_reduce(rev, I3))

    def amalg_fold(a: tuple[tuple[tuple[int, Mat], ...], Mat]) -> Mat:
        sa, ha = a
        res = I3
        for _, M in sa:
            res = mm(res, M)
        return mm(res, ha)

    # Multi-letter amalgam word k = iota_0(g1) * iota_1(g2) * iota_0(g3) of amalgam length 3
    g1, g2, g3 = heis_mat(1, 2, 1), heis_mat(1, 1, 2), heis_mat(2, 1, 1)
    k_amalg = amalg_reduce([(0, g1), (1, g2), (0, g3)], I3)
    require(len(k_amalg[0]) == 3, f"expected amalgam length 3, got {len(k_amalg[0])}")
    k_amalg_inv = amalg_inv(k_amalg)
    g_fold = amalg_fold(k_amalg)
    g_fold_inv = heis_mat_inv(g_fold)

    N_mats = [heis_mat(3 * a, 3 * b, 3 * c) for a in (-1, 0, 1) for b in (-1, 1) for c in (0, 1)]
    for X in N_mats:
        require(in_N(X), "sample X must lie in N")
        # Compute k * X * k^-1 directly inside K(Heis_3(Z), H; {0, 1}) and verify collapse into N < H
        conj_amalg = amalg_mul(amalg_mul(k_amalg, ((), X)), k_amalg_inv)
        require(len(conj_amalg[0]) == 0 and in_N(conj_amalg[1]), "k X k^-1 must collapse into normal subgroup N")
        require(conj_amalg[1] == mm(mm(g_fold, X), g_fold_inv), "matrix amalgam conjugation != fold(k) conjugation")

    # Negative control A: for h in H \ N (non-normal), k h k^-1 fails to collapse into H
    conj_non_N = amalg_mul(amalg_mul(k_amalg, ((), y_in_H_minus_N)), k_amalg_inv)
    require(len(conj_non_N[0]) > 0, "negative control: conjugation of non-normal h in H \\ N must not collapse into H")

    # Verify folding embedding iota(X, m) = (X * g_fold^m, m) against amalgam conjugation k^{m1} X2 k^{-m1}
    def iota_mat(X: Mat, m: int) -> tuple[Mat, int]:
        return (mm(X, mpow(g_fold, m, g_fold_inv)), m)

    for X1 in N_mats[:5]:
        for X2 in N_mats[:5]:
            for m1, m2 in [(1, 2), (-2, 3), (2, -1)]:
                k_m1: tuple[tuple[tuple[int, Mat], ...], Mat] = ((), I3)
                step_k = k_amalg if m1 >= 0 else k_amalg_inv
                for _ in range(abs(m1)):
                    k_m1 = amalg_mul(k_m1, step_k)
                conj_X2 = amalg_mul(amalg_mul(k_m1, ((), X2)), amalg_inv(k_m1))
                require(len(conj_X2[0]) == 0 and in_N(conj_X2[1]), "k^{m1} X2 k^{-m1} must lie in N")
                prod_N = mm(X1, conj_X2[1])
                lhs = iota_mat(prod_N, m1 + m2)
                i1, i2 = iota_mat(X1, m1), iota_mat(X2, m2)
                rhs = (mm(i1[0], i2[0]), i1[1] + i2[1])
                require(lhs == rhs, "GL_3(Z) matrix-amalgam folding embedding failed homomorphism law")

    # Negative control B: substituting g_wrong = g1 != g_fold breaks iota against k_amalg conjugation
    g_wrong = g1
    g_wrong_inv = heis_mat_inv(g_wrong)
    broken = 0
    for X1 in N_mats[:4]:
        for X2 in N_mats[:4]:
            conj_X2 = amalg_mul(amalg_mul(k_amalg, ((), X2)), k_amalg_inv)[1]
            lhs_bad = mm(mm(X1, conj_X2), mpow(g_wrong, 2, g_wrong_inv))
            rhs_bad = mm(mm(X1, g_wrong), mm(X2, g_wrong))
            if lhs_bad != rhs_bad:
                broken += 1
    require(broken > 0, "negative control: wrong folding matrix g1 != fold(k) must break homomorphism")

    # 2b. Theorem 4(2): Two-sided matrix-valued twisted infinite-orbit isomorphism Theta/Xi
    #     on the non-normal, non-almost-malnormal retract pair (Heis_3(Z), <t_h>) <= GL_3(Z).
    t_h = heis_mat(0, 1, 0)
    t_h_inv = heis_mat_inv(t_h)
    e1_h = heis_mat(0, 0, 1)  # central, commutes with t_h
    e2_h = heis_mat(1, 0, 0)  # e2_h * t_h * e2_h^-1 = heis(0, 1, 1) has (0,2)-entry = 1 != 0 => not in <t_h>
    require(mm(e1_h, t_h) == mm(t_h, e1_h), "e1 must commute with t_h (non-almost-malnormal)")
    conj_t = mm(mm(e2_h, t_h), heis_mat_inv(e2_h))
    require(conj_t[0][2] != 0, "e2_h t_h e2_h^-1 must have nonzero z-entry, proving <t_h> is not normal")

    # K = {heis(x, 0, z)} <= GL_3(Z) (represented directly as 3x3 matrices), u = (t_h, 1) acting by
    # alpha(K_n) = (t_h K t_h^-1)_{n+1}.
    def fpK_mat_reduce(syls: list[tuple[int, Mat]]) -> tuple[tuple[int, Mat], ...]:
        out: list[tuple[int, Mat]] = []
        for n, M in syls:
            if M == I3:
                continue
            if out and out[-1][0] == n:
                nm = mm(out[-1][1], M)
                if nm == I3:
                    out.pop()
                else:
                    out[-1] = (n, nm)
            else:
                out.append((n, M))
        return tuple(out)

    def W_mat_mul(a: tuple[tuple[tuple[int, Mat], ...], int], b: tuple[tuple[tuple[int, Mat], ...], int]):
        ka, ua = a
        kb, ub = b
        tu = mpow(t_h, ua, t_h_inv)
        tui = mpow(t_h, -ua, t_h_inv)
        kb_act = [(n + ua, mm(mm(tu, M), tui)) for n, M in kb]
        return (fpK_mat_reduce(list(ka) + kb_act), ua + ub)

    def KU_mat_reduce(syls: list[tuple[str, object]]) -> tuple[tuple[str, object], ...]:
        out: list[tuple[str, object]] = []
        for tag, val in syls:
            if tag == "K":
                if val == I3:
                    continue
                if out and out[-1][0] == "K":
                    nm = mm(out[-1][1], val)  # type: ignore[arg-type]
                    if nm == I3:
                        out.pop()
                    else:
                        out[-1] = ("K", nm)
                else:
                    out.append(("K", val))
            else:
                if val == 0:
                    continue
                if out and out[-1][0] == "u":
                    ne = out[-1][1] + val  # type: ignore[operator]
                    if ne == 0:
                        out.pop()
                    else:
                        out[-1] = ("u", ne)
                else:
                    out.append(("u", val))
        return tuple(out)

    def KU_mat_mul(a, b):
        return KU_mat_reduce(list(a) + list(b))

    def Theta_mat(w_el):
        kw, uw = w_el
        syls: list[tuple[str, object]] = []
        for n, M in kw:
            if n != 0:
                syls.append(("u", n))
            tn_inv = mpow(t_h, -n, t_h_inv)
            tn = mpow(t_h, n, t_h_inv)
            syls.append(("K", mm(mm(tn_inv, M), tn)))
            if n != 0:
                syls.append(("u", -n))
        if uw != 0:
            syls.append(("u", uw))
        return KU_mat_reduce(syls)

    def Xi_mat(ku_el):
        res: tuple[tuple[tuple[int, Mat], ...], int] = ((), 0)
        for tag, val in ku_el:
            if tag == "K":
                res = W_mat_mul(res, (((0, val),), 0))  # type: ignore[arg-type]
            else:
                res = W_mat_mul(res, ((), val))  # type: ignore[arg-type]
        return res

    # Test W-side composite words: Xi(Theta(x)) == x and Theta homomorphism
    K_gens = [heis_mat(1, 0, 0), heis_mat(0, 0, 1), heis_mat(2, 0, -1)]
    w_gens = [(((n, M),), u) for n in (-2, -1, 0, 1, 2) for M in K_gens for u in (-1, 0, 1)]
    sample_W = [W_mat_mul(w_gens[i], w_gens[(i * 7 + 3) % len(w_gens)]) for i in range(0, len(w_gens), 3)]
    for x, y in zip(sample_W, sample_W[1:] + sample_W[:1]):
        tx, ty = Theta_mat(x), Theta_mat(y)
        require(Xi_mat(tx) == x, "GL_3(Z) Xi_mat(Theta_mat(x)) != x")
        require(Theta_mat(W_mat_mul(x, y)) == KU_mat_mul(tx, ty), "GL_3(Z) Theta_mat failed homomorphism")

    # Test INDEPENDENT K * <u>-side composite words: Theta(Xi(z)) == z and Xi homomorphism
    ku_gens = [KU_mat_reduce([("K", M), ("u", u)]) for M in K_gens for u in (-2, -1, 1, 2)]
    sample_KU = [KU_mat_mul(ku_gens[i], ku_gens[(i * 5 + 2) % len(ku_gens)]) for i in range(len(ku_gens))]
    for z1, z2 in zip(sample_KU, sample_KU[1:] + sample_KU[:1]):
        w1, w2 = Xi_mat(z1), Xi_mat(z2)
        require(Theta_mat(w1) == z1, "GL_3(Z) reverse Theta_mat(Xi_mat(z)) != z")
        require(Xi_mat(KU_mat_mul(z1, z2)) == W_mat_mul(w1, w2), "GL_3(Z) Xi_mat failed homomorphism")

    # Negative control: untwisted matrix map k_n |-> u^n k_0 u^-n fails equivariance on e2_h.
    def Theta_mat_naive(w_el):
        kw, uw = w_el
        syls: list[tuple[str, object]] = []
        for n, M in kw:
            if n != 0:
                syls.append(("u", n))
            syls.append(("K", M))
            if n != 0:
                syls.append(("u", -n))
        if uw != 0:
            syls.append(("u", uw))
        return KU_mat_reduce(syls)

    u_one: tuple[tuple[tuple[int, Mat], ...], int] = ((), 1)
    k_e2: tuple[tuple[tuple[int, Mat], ...], int] = (((0, e2_h),), 0)
    require(
        Theta_mat_naive(W_mat_mul(u_one, k_e2)) != KU_mat_mul(Theta_mat_naive(u_one), Theta_mat_naive(k_e2)),
        "negative control: untwisted Theta_mat_naive must fail equivariance in GL_3(Z)",
    )
    print("  PASS: Exact GL_3(Z) matrix amalgam folding & two-sided twisted free-wreath iso (+ negative controls) verified.")


# =============================================================================
# 3. Exact rational linear algebra on H_1(Z_Gamma(Cone(E), E); Q) for Lemma 5.1
# =============================================================================

def exact_rank_fraction(mat: list[list[Fraction]]) -> int:
    if not mat or not mat[0]:
        return 0
    rows = [list(r) for r in mat]
    m, n = len(rows), len(rows[0])
    r = 0
    for c in range(n):
        cands = [i for i in range(r, m) if rows[i][c] != 0]
        if not cands:
            continue
        piv = min(cands, key=lambda i: sum(1 for x in rows[i] if x != 0))
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        if pv != 1:
            rows[r] = [x / pv if x else Fraction(0) for x in rows[r]]
        nz_cols = [j for j in range(c, n) if rows[r][j] != 0]
        for i in range(r + 1, m):
            if rows[i][c] != 0:
                f = rows[i][c]
                row_i = rows[i]
                row_r = rows[r]
                for j in nz_cols:
                    row_i[j] -= f * row_r[j]
        r += 1
        if r == m:
            break
    return r


def exact_nullspace_basis(mat: list[list[Fraction]], n_cols: int) -> list[list[Fraction]]:
    rows = [list(r) for r in mat]
    m = len(rows)
    piv_cols = []
    r = 0
    for c in range(n_cols):
        cands = [i for i in range(r, m) if rows[i][c] != 0]
        if not cands:
            continue
        piv = min(cands, key=lambda i: sum(1 for x in rows[i] if x != 0))
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        if pv != 1:
            rows[r] = [x / pv if x else Fraction(0) for x in rows[r]]
        nz_cols = [j for j in range(c, n_cols) if rows[r][j] != 0]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                row_i = rows[i]
                row_r = rows[r]
                for j in nz_cols:
                    row_i[j] -= f * row_r[j]
        piv_cols.append(c)
        r += 1
        if r == m:
            break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_cols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -rows[row_idx][fc]
        basis.append(vec)
    return basis


def check_conical_retraction_homology() -> None:
    print("[Independent 3] Exact Q-homology split injectivity r_* o iota_* = I on Z_Gamma(Cone(E), E)...")
    configs = [
        ("P_3", {0: {1}, 1: {0, 2}, 2: {1}}, [2, 2, 2], [3, 2, 3], 1, 4),
        ("C_4", {0: {1, 3}, 1: {0, 2}, 2: {1, 3}, 3: {2, 0}}, [2, 2, 2, 2], [3, 2, 2, 2], 2, 3),
    ]

    for gname, adj, E_small, E_big, exp_b1_s, exp_b1_b in configs:
        def build_cubical(E_sizes: list[int]):
            cells: dict[int, list[tuple]] = {0: [], 1: [], 2: []}
            per_coord = []
            for sz in E_sizes:
                opts = [(-1, 0)] + [(e, 0) for e in range(sz)] + [(("e", e), 1) for e in range(sz)]
                per_coord.append(opts)
            for combo in itertools.product(*per_coord):
                dim = sum(d for _, d in combo)
                if dim > 2:
                    continue
                tup = tuple(c for c, _ in combo)
                active = [i for i, c in enumerate(tup) if c == -1 or isinstance(c, tuple)]
                if len(active) <= 1 or (len(active) == 2 and active[1] in adj[active[0]]):
                    cells[dim].append(tup)
            idx = {d: {c: i for i, c in enumerate(cells[d])} for d in (0, 1, 2)}
            d1 = [[Fraction(0)] * len(cells[1]) for _ in range(len(cells[0]))]
            for j, cell in enumerate(cells[1]):
                pos = [i for i, c in enumerate(cell) if isinstance(c, tuple)][0]
                e = cell[pos][1]
                v_end = cell[:pos] + (e,) + cell[pos + 1 :]
                v_start = cell[:pos] + (-1,) + cell[pos + 1 :]
                d1[idx[0][v_end]][j] += 1
                d1[idx[0][v_start]][j] -= 1
            d2 = [[Fraction(0)] * len(cells[2]) for _ in range(len(cells[1]))]
            for j, cell in enumerate(cells[2]):
                e_pos = [i for i, c in enumerate(cell) if isinstance(c, tuple)]
                for k, pos in enumerate(e_pos):
                    sgn = Fraction(1 if k % 2 == 0 else -1)
                    e = cell[pos][1]
                    f_plus = cell[:pos] + (e,) + cell[pos + 1 :]
                    f_minus = cell[:pos] + (-1,) + cell[pos + 1 :]
                    d2[idx[1][f_plus]][j] += sgn
                    d2[idx[1][f_minus]][j] -= sgn
            for i in range(len(cells[0])):
                for j in range(len(cells[2])):
                    s = sum(d1[i][k] * d2[k][j] for k in range(len(cells[1])))
                    require(s == 0, f"{gname}: cubical boundary d1 o d2 != 0")
            return cells, idx, d1, d2

        cells_s, idx_s, d1_s, d2_s = build_cubical(E_small)
        cells_b, idx_b, d1_b, d2_b = build_cubical(E_big)

        ker_d1_s = exact_nullspace_basis(d1_s, len(cells_s[1]))
        rk_d2_s = exact_rank_fraction(d2_s)
        b1_s = len(ker_d1_s) - rk_d2_s

        ker_d1_b = exact_nullspace_basis(d1_b, len(cells_b[1]))
        rk_d2_b = exact_rank_fraction(d2_b)
        b1_b = len(ker_d1_b) - rk_d2_b
        require(b1_s == exp_b1_s and b1_b == exp_b1_b, f"{gname}: expected b_1={exp_b1_s}->{exp_b1_b}, got {b1_s}->{b1_b}")

        def retract_cell(c: tuple) -> tuple:
            out = []
            for x in c:
                if x == 2:
                    out.append(0)
                elif isinstance(x, tuple) and x[1] == 2:
                    out.append(("e", 0))
                else:
                    out.append(x)
            return tuple(out)

        n0_s, n1_s, n2_s = len(cells_s[0]), len(cells_s[1]), len(cells_s[2])
        n0_b, n1_b, n2_b = len(cells_b[0]), len(cells_b[1]), len(cells_b[2])

        # Explicitly verify ALL FOUR chain-map identities:
        #   d1_b o iota_1 == iota_0 o d1_s,  d2_b o iota_2 == iota_1 o d2_s,
        #   d1_s o r_1    == r_0    o d1_b,  d2_s o r_2    == r_1    o d2_b.
        for j in range(n1_s):
            ij = idx_b[1][cells_s[1][j]]
            rhs = [Fraction(0)] * n0_b
            for i in range(n0_s):
                if d1_s[i][j] != 0:
                    rhs[idx_b[0][cells_s[0][i]]] += d1_s[i][j]
            lhs = [d1_b[i][ij] for i in range(n0_b)]
            require(lhs == rhs, f"{gname}: chain map d1_b o iota_1 != iota_0 o d1_s at edge {j}")

        for j in range(n2_s):
            ij = idx_b[2][cells_s[2][j]]
            rhs = [Fraction(0)] * n1_b
            for i in range(n1_s):
                if d2_s[i][j] != 0:
                    rhs[idx_b[1][cells_s[1][i]]] += d2_s[i][j]
            lhs = [d2_b[i][ij] for i in range(n1_b)]
            require(lhs == rhs, f"{gname}: chain map d2_b o iota_2 != iota_1 o d2_s at 2-cell {j}")

        for j in range(n1_b):
            rj = idx_s[1][retract_cell(cells_b[1][j])]
            rhs = [Fraction(0)] * n0_s
            for i in range(n0_b):
                if d1_b[i][j] != 0:
                    rhs[idx_s[0][retract_cell(cells_b[0][i])]] += d1_b[i][j]
            lhs = [d1_s[i][rj] for i in range(n0_s)]
            require(lhs == rhs, f"{gname}: chain map d1_s o r_1 != r_0 o d1_b at edge {j}")

        for j in range(n2_b):
            rj = idx_s[2][retract_cell(cells_b[2][j])]
            rhs = [Fraction(0)] * n1_s
            for i in range(n1_b):
                if d2_b[i][j] != 0:
                    rhs[idx_s[1][retract_cell(cells_b[1][i])]] += d2_b[i][j]
            lhs = [d2_s[i][rj] for i in range(n1_s)]
            require(lhs == rhs, f"{gname}: chain map d2_s o r_2 != r_1 o d2_b at 2-cell {j}")

        for z in ker_d1_s:
            z_big = [Fraction(0)] * n1_b
            for i, coeff in enumerate(z):
                if coeff != 0:
                    z_big[idx_b[1][cells_s[1][i]]] += coeff
            for row in d1_b:
                require(sum(row[k] * z_big[k] for k in range(n1_b)) == 0, f"{gname}: iota_1 must preserve cycles")
            z_back = [Fraction(0)] * n1_s
            for j, coeff in enumerate(z_big):
                if coeff != 0:
                    z_back[idx_s[1][retract_cell(cells_b[1][j])]] += coeff
            require(z_back == z, f"{gname}: r_1 o iota_1 != id on 1-cycle")

        # Negative control: constant-leaf projection r_bad mapping all leaves -> 0 breaks r_* o iota_* = I on H_1
        def collapse_cell(c: tuple) -> tuple:
            out = []
            for x in c:
                if isinstance(x, int) and x >= 0:
                    out.append(0)
                elif isinstance(x, tuple):
                    out.append(("e", 0))
                else:
                    out.append(x)
            return tuple(out)

        found_nontrivial_neg = False
        for z in ker_d1_s:
            aug_z = [list(row) + [z[i]] for i, row in enumerate(d2_s)]
            if exact_rank_fraction(aug_z) == rk_d2_s:
                continue
            z_bad = [Fraction(0)] * n1_s
            for i, coeff in enumerate(z):
                if coeff != 0:
                    z_bad[idx_s[1][collapse_cell(cells_s[1][i])]] += coeff
            diff = [z_bad[i] - z[i] for i in range(n1_s)]
            aug_diff = [list(row) + [diff[i]] for i, row in enumerate(d2_s)]
            if exact_rank_fraction(aug_diff) > rk_d2_s:
                found_nontrivial_neg = True
                break
        require(found_nontrivial_neg, f"{gname}: negative control non-retraction must fail r_* o iota_* = I on H_1")
        print(f"  PASS: {gname} exact Q-homology verified: b_1(X)={b1_s} -> b_1(X_tilde)={b1_b}, all 4 chain maps + r_* o iota_* = I (+ negative control).")


# =============================================================================
# 4a. Theorem 1 Case-2 cubical homology & BFS covering-graph lifting pullback
# =============================================================================

def check_theorem_1_cubical_pullback() -> None:
    print("[Independent 4a] Theorem 1: Case-2 exact Q-homology H_1(Y) ~= H_1(X_F) & BFS covering-graph lifting pullback...")

    # Build exact cubical 2-complexes Y = Z_L((tilde_A_i, tilde_B_i)) and X_F = Z_L((Cone(F_i), F_i))
    # for finite cyclic factors (Case 2 of Theorem 1 Step 3):
    #   C_1 = Z/3Z acting TRIVIALLY (non-faithfully) on F_1 = {F0, F1}:
    #     tilde_A_1 = Cone(C_1 bigsqcup F_1) has leaves C0..C2, F0..F1; tilde_B_1 = {F0, F1}.
    #   C_2 = Z/2Z acting NONTRIVIALLY (swapping F0 <-> F1) on F_2 = {F0, F1}:
    #     tilde_A_2 = Cone(C_2 bigsqcup F_2) has leaves C0..C1, F0..F1; tilde_B_2 = {F0, F1}.
    # Part (i): Verify via exact Fraction Gaussian elimination that the collapsing map
    # Phi : Y -> X_F induces an exact isomorphism Phi_* : H_1(Y; Q) -> H_1(X_F; Q) on
    # L = S^0 (factors C_1, C_2), L = P_3 (factors C_1, C_2, C_2), and L = C_4 (four C_2 factors).

    def build_star_polyhedral_chain(
        nv: int,
        edges_L: list[tuple[int, int]],
        leaves_per_v: list[list[str]],
        b_leaves_per_v: list[set[str]],
    ):
        # Vertices of Z_L: tuples (s_0, ..., s_{nv-1}) where s_i is "O" (cone center) or a leaf label;
        # {i : s_i not in B_i} must be a simplex of the 1-complex L (empty, singleton, or edge).
        valid_cliques = {frozenset()} | {frozenset([i]) for i in range(nv)} | {frozenset([u, v]) for u, v in edges_L}
        v_choices = [["O"] + leaves_per_v[i] for i in range(nv)]
        verts = []
        for tup in itertools.product(*v_choices):
            supp = frozenset(i for i in range(nv) if tup[i] not in b_leaves_per_v[i])
            if supp in valid_cliques:
                verts.append(tup)
        verts.sort()
        v_idx = {v: i for i, v in enumerate(verts)}

        # Directed 1-cells: change one coordinate from "O" to a leaf lf in leaves_per_v[i]
        e_list = []
        for tup in verts:
            for i in range(nv):
                if tup[i] == "O":
                    other_supp = {j for j in range(nv) if j != i and tup[j] not in b_leaves_per_v[j]}
                    if frozenset(other_supp | {i}) in valid_cliques:
                        for lf in leaves_per_v[i]:
                            t2 = list(tup)
                            t2[i] = lf
                            e_list.append((tup, tuple(t2), lf))
        e_list.sort()
        e_idx = {(e[0], e[1]): i for i, e in enumerate(e_list)}

        # Oriented 2-cells: two distinct coordinates i < j forming an edge of L, both changing "O" -> leaf
        sq_list = []
        for tup in verts:
            for i, j in edges_L:
                a, b = (i, j) if i < j else (j, i)
                if tup[a] == "O" and tup[b] == "O":
                    other_supp = {k for k in range(nv) if k not in (a, b) and tup[k] not in b_leaves_per_v[k]}
                    if frozenset(other_supp | {a, b}) in valid_cliques:
                        for la in leaves_per_v[a]:
                            for lb in leaves_per_v[b]:
                                sq_list.append((tup, a, b, la, lb))
        sq_list.sort()

        # Build exact rational boundary matrices d1 (|V| x |E|) and d2 (|E| x |Sq|)
        d1 = [[Fraction(0) for _ in range(len(e_list))] for _ in range(len(verts))]
        for col, (u, v, _lf) in enumerate(e_list):
            d1[v_idx[v]][col] += 1
            d1[v_idx[u]][col] -= 1
        d2 = [[Fraction(0) for _ in range(len(sq_list))] for _ in range(len(e_list))]
        for col, (base, a, b, la, lb) in enumerate(sq_list):
            v00 = base
            v10 = list(base); v10[a] = la; v10_t = tuple(v10)
            v01 = list(base); v01[b] = lb; v01_t = tuple(v01)
            v11 = list(base); v11[a] = la; v11[b] = lb; v11_t = tuple(v11)
            d2[e_idx[(v00, v10_t)]][col] += 1
            d2[e_idx[(v10_t, v11_t)]][col] += 1
            d2[e_idx[(v01_t, v11_t)]][col] -= 1
            d2[e_idx[(v00, v01_t)]][col] -= 1
        return verts, e_list, sq_list, d1, d2

    def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
        if not A or not B or not B[0]:
            return [[Fraction(0) for _ in range(len(B[0]) if B else 0)] for _ in range(len(A))]
        m, k, p = len(A), len(B), len(B[0])
        out = [[Fraction(0) for _ in range(p)] for _ in range(m)]
        b_nz = [[(c, B[t][c]) for c in range(p) if B[t][c] != 0] for t in range(k)]
        for r in range(m):
            row_a = A[r]
            row_o = out[r]
            for t in range(k):
                av = row_a[t]
                if av != 0:
                    for c, bv in b_nz[t]:
                        row_o[c] += av * bv
        return out

    s0_Y_data = None
    s0_X_data = None
    for name_L, nv, edges_L, expected_b1, leaves_Y in [
        ("S^0", 2, [], 1, [["C0", "C1", "C2", "F0", "F1"], ["C0", "C1", "F0", "F1"]]),
        ("P_3", 3, [(0, 1), (1, 2)], 1, [["C0", "C1", "C2", "F0", "F1"], ["C0", "C1", "F0", "F1"], ["C0", "C1", "F0", "F1"]]),
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2, [["C0", "C1", "F0", "F1"] for _ in range(4)]),
    ]:
        leaves_X = [["F0", "F1"] for _ in range(nv)]
        b_sets = [{"F0", "F1"} for _ in range(nv)]

        vY, eY, sqY, d1Y, d2Y = build_star_polyhedral_chain(nv, edges_L, leaves_Y, b_sets)
        vX, eX, sqX, d1X, d2X = build_star_polyhedral_chain(nv, edges_L, leaves_X, b_sets)
        viX = {v: i for i, v in enumerate(vX)}
        eiX = {(u, v): i for i, (u, v, _lf) in enumerate(eX)}
        sqiX = {sq: i for i, sq in enumerate(sqX)}
        if name_L == "S^0":
            s0_Y_data = (vY, eY)
            s0_X_data = (vX, eX)

        # Verify chain complex identity d1 o d2 == 0 on both Y and X_F
        prodY = mat_mul_q(d1Y, d2Y)
        require(all(val == 0 for row in prodY for val in row), f"{name_L}: d1Y o d2Y != 0")
        prodX = mat_mul_q(d1X, d2X)
        require(all(val == 0 for row in prodX for val in row), f"{name_L}: d1X o d2X != 0")

        # Compute exact Betti numbers b_1(Y) and b_1(X_F)
        ker_d1Y = exact_nullspace_basis(d1Y, len(eY))
        rank_d2Y = exact_rank_fraction(d2Y)
        b1_Y = len(ker_d1Y) - rank_d2Y
        ker_d1X = exact_nullspace_basis(d1X, len(eX))
        rank_d2X = exact_rank_fraction(d2X)
        b1_X = len(ker_d1X) - rank_d2X
        require(b1_Y == expected_b1 and b1_X == expected_b1, f"{name_L}: expected b1(Y)=b1(X)={expected_b1}, got {b1_Y}, {b1_X}")

        # Build the full collapsing chain map (phi0, phi1, phi2) : C_*(Y) -> C_*(X_F)
        # sending C*-leaves to "O" and degenerating any cell with a C*-leaf to 0.
        def collapse_v(tup: tuple[str, ...]) -> tuple[str, ...]:
            return tuple("O" if s.startswith("C") else s for s in tup)

        phi0 = [[Fraction(0) for _ in range(len(vY))] for _ in range(len(vX))]
        for col, tup in enumerate(vY):
            phi0[viX[collapse_v(tup)]][col] = Fraction(1)
        phi1 = [[Fraction(0) for _ in range(len(eY))] for _ in range(len(eX))]
        for col, (u, v, lf) in enumerate(eY):
            if lf.startswith("F"):
                phi1[eiX[(collapse_v(u), collapse_v(v))]][col] = Fraction(1)
        phi2 = [[Fraction(0) for _ in range(len(sqY))] for _ in range(len(sqX))]
        for col, (base, a, b, la, lb) in enumerate(sqY):
            if la.startswith("F") and lb.startswith("F"):
                phi2[sqiX[(collapse_v(base), a, b, la, lb)]][col] = Fraction(1)

        # Verify BOTH chain-map identities d1X o phi1 == phi0 o d1Y and d2X o phi2 == phi1 o d2Y
        # (ensuring Phi_* : H_1(Y; Q) -> H_1(X_F; Q) is well-defined on cycles mod boundaries)
        require(mat_mul_q(d1X, phi1) == mat_mul_q(phi0, d1Y), f"{name_L}: Phi failed chain-map identity d1X o phi1 == phi0 o d1Y")
        require(mat_mul_q(d2X, phi2) == mat_mul_q(phi1, d2Y), f"{name_L}: Phi failed chain-map identity d2X o phi2 == phi1 o d2Y")

        # Since dim H_1(Y; Q) == dim H_1(X_F; Q) == expected_b1 and Phi_* is well-defined,
        # surjectivity (rank([d2X | phi1(ker d1Y)]) == rank(d2X) + b1_X) certifies exact isomorphism.
        im_cols = []
        for cyc in ker_d1Y:
            img = [sum(phi1[r][c] * cyc[c] for c in range(len(eY))) for r in range(len(eX))]
            im_cols.append(img)
        combined_cols = [[d2X[r][c] for r in range(len(eX))] for c in range(len(sqX))] + im_cols
        combined_mat = [[combined_cols[c][r] for c in range(len(combined_cols))] for r in range(len(eX))]
        require(
            exact_rank_fraction(combined_mat) == rank_d2X + b1_X,
            f"{name_L}: Phi_* must induce an isomorphism on H_1(Y; Q) -> H_1(X_F; Q)",
        )

    # Part (ii): Genuine BFS covering-graph lifting pullback check (Theorem 1 Step 4 Claim 3)
    # on L = S^0 with real group action of C = C_1 x C_2 = Z/3Z x Z/2Z on the 18-vertex graph Y
    # and induced quotient action of Cbar = {0} x Z/2Z on the 8-vertex cycle X_F.
    require(s0_Y_data is not None and s0_X_data is not None, "S^0 graphs must be built")
    vY_s0, eY_s0 = s0_Y_data  # type: ignore[misc]
    vX_s0, eX_s0 = s0_X_data  # type: ignore[misc]
    require(len(vY_s0) == 18 and len(eY_s0) == 18, f"expected 18-vertex, 18-edge Y(S^0), got {len(vY_s0)}, {len(eY_s0)}")
    require(len(vX_s0) == 8 and len(eX_s0) == 8, f"expected 8-vertex, 8-edge X_F(S^0), got {len(vX_s0)}, {len(eX_s0)}")

    def collapse_s0(y: tuple[str, str]) -> tuple[str, str]:
        return ("O" if y[0].startswith("C") else y[0], "O" if y[1].startswith("C") else y[1])

    def act_C_on_Y(c: tuple[int, int], y: tuple[str, str]) -> tuple[str, str]:
        c1, c2 = c
        s0, s1 = y
        if s0.startswith("C"):
            ns0 = f"C{(int(s0[1:]) + c1) % 3}"
        else:
            ns0 = s0  # C_1 acts trivially (non-faithfully) on F_1 = {F0, F1}
        if s1.startswith("C"):
            ns1 = f"C{(int(s1[1:]) + c2) % 2}"
        elif s1.startswith("F"):
            ns1 = f"F{(int(s1[1:]) + c2) % 2}"  # C_2 swaps F0 <-> F1
        else:
            ns1 = s1
        return (ns0, ns1)

    def act_Cbar_on_X(c2: int, x: tuple[str, str]) -> tuple[str, str]:
        s0, s1 = x
        ns1 = f"F{(int(s1[1:]) + c2) % 2}" if s1.startswith("F") else s1
        return (s0, ns1)

    C_elems = [(c1, c2) for c1 in range(3) for c2 in range(2)]
    # Verify C acts faithfully on Y, Cbar = Z/2Z acts faithfully on X_F, and Phi is C-equivariant
    y_actions = {c: tuple(act_C_on_Y(c, y) for y in vY_s0) for c in C_elems}
    require(len(set(y_actions.values())) == 6, "C = Z/3Z x Z/2Z must act faithfully on Y")
    x_actions = {c2: tuple(act_Cbar_on_X(c2, x) for x in vX_s0) for c2 in (0, 1)}
    require(len(set(x_actions.values())) == 2, "Cbar = Z/2Z must act faithfully on X_F")
    for c in C_elems:
        for y in vY_s0:
            require(
                collapse_s0(act_C_on_Y(c, y)) == act_Cbar_on_X(c[1], collapse_s0(y)),
                "Phi : Y -> X_F must be C-equivariant",
            )

    # Construct the genuine 4-sheeted regular covering graph tilde_X_4 -> X_F (32 vertices, 32 edges)
    # by placing Z/4Z monodromy +1 on the single oriented edge (("O", "F0") -> ("F0", "F0")) of the 8-cycle X_F.
    tX_verts = sorted((x, s) for x in vX_s0 for s in range(4))
    tX_idx = {v: i for i, v in enumerate(tX_verts)}
    tX_adj: dict[tuple[tuple[str, str], int], list[tuple[tuple[str, str], int]]] = {v: [] for v in tX_verts}
    mono_edge = (("O", "F0"), ("F0", "F0"))
    for u, v, _lf in eX_s0:
        shift = 1 if (u, v) == mono_edge else 0
        for s in range(4):
            a_v = (u, s)
            b_v = (v, (s + shift) % 4)
            tX_adj[a_v].append(b_v)
            tX_adj[b_v].append(a_v)
    # Verify tilde_X_4 is connected (genuine 4-sheeted cover, not 4 disconnected copies)
    vis_tX = {tX_verts[0]}
    dq_tX = deque([tX_verts[0]])
    while dq_tX:
        cur = dq_tX.popleft()
        for nb in tX_adj[cur]:
            if nb not in vis_tX:
                vis_tX.add(nb)
                dq_tX.append(nb)
    require(len(vis_tX) == 32, f"tilde_X_4 must be connected with 32 vertices, reached {len(vis_tX)}")

    # Compute ALL 8 covering lifts in calG_4 <= Sym(V(tilde_X_4)) directly by BFS edge-lifting
    def lift_map_on_cover(
        verts: list,
        adj: dict,
        proj_fn,
        base_act,
        start_v,
        target_v,
    ) -> tuple[int, ...]:
        v_to_i = {v: i for i, v in enumerate(verts)}
        mapping = {start_v: target_v}
        dq = deque([start_v])
        while dq:
            u = dq.popleft()
            img_u = mapping[u]
            for nb in adj[u]:
                want_base = base_act(proj_fn(nb))
                cands = [w for w in adj[img_u] if proj_fn(w) == want_base]
                require(len(cands) == 1, f"unique path lifting failed at {u} -> {nb}: {len(cands)} candidates")
                img_nb = cands[0]
                if nb in mapping:
                    require(mapping[nb] == img_nb, "inconsistent covering lift around a cycle")
                else:
                    mapping[nb] = img_nb
                    dq.append(nb)
        require(len(mapping) == len(verts), "BFS lift must cover all vertices")
        perm = tuple(v_to_i[mapping[v]] for v in verts)
        require(len(set(perm)) == len(verts), "covering lift must be a vertex bijection")
        return perm

    x0_base = ("F0", "F0")
    calG_4_list: list[tuple[int, ...]] = []
    calG_4_to_cbar: dict[tuple[int, ...], int] = {}
    for c2 in (0, 1):
        img_x0 = act_Cbar_on_X(c2, x0_base)
        for s in range(4):
            perm_h = lift_map_on_cover(
                tX_verts,
                tX_adj,
                lambda tx: tx[0],
                lambda x, c2_val=c2: act_Cbar_on_X(c2_val, x),
                (x0_base, 0),
                (img_x0, s),
            )
            calG_4_list.append(perm_h)
            calG_4_to_cbar[perm_h] = c2
    calG_4_set = set(calG_4_list)
    require(len(calG_4_set) == 8, f"expected |calG_4| = 8 lifts on tilde_X_4, got {len(calG_4_set)}")

    # Construct the genuine pullback covering graph tilde_Y_4 = Phi^*(tilde_X_4) -> Y (72 vertices, 72 edges)
    tY_verts = sorted((y, tx) for y in vY_s0 for tx in tX_verts if collapse_s0(y) == tx[0])
    require(len(tY_verts) == 72, f"expected 72 vertices in pullback cover tilde_Y_4, got {len(tY_verts)}")
    tY_adj: dict[tuple[tuple[str, str], tuple[tuple[str, str], int]], list] = {v: [] for v in tY_verts}
    tX_edge_set = {(u, v) for u, nbrs in tX_adj.items() for v in nbrs}
    for y1, y2, _lf in eY_s0:
        x1, x2 = collapse_s0(y1), collapse_s0(y2)
        for s1 in range(4):
            u_ty = (y1, (x1, s1))
            if x1 == x2:
                # Collapsed C-whisker edge: lifts within the same sheet tx
                v_ty = (y2, (x2, s1))
                tY_adj[u_ty].append(v_ty)
                tY_adj[v_ty].append(u_ty)
            else:
                # Non-collapsed F-edge: lifts along the unique edge of tilde_X_4 above (x1, x2)
                for s2 in range(4):
                    if ((x1, s1), (x2, s2)) in tX_edge_set:
                        v_ty = (y2, (x2, s2))
                        tY_adj[u_ty].append(v_ty)
                        tY_adj[v_ty].append(u_ty)
    # Verify tilde_Y_4 is connected (72 vertices)
    vis_tY = {tY_verts[0]}
    dq_tY = deque([tY_verts[0]])
    while dq_tY:
        cur = dq_tY.popleft()
        for nb in tY_adj[cur]:
            if nb not in vis_tY:
                vis_tY.add(nb)
                dq_tY.append(nb)
    require(len(vis_tY) == 72, f"tilde_Y_4 must be connected with 72 vertices, reached {len(vis_tY)}")

    # Compute ALL 24 covering lifts in tilde_calG_4 <= Sym(V(tilde_Y_4)) directly by BFS edge-lifting
    y0_base = ("F0", "F0")
    tilde_calG_4: list[tuple[int, ...]] = []
    for c in C_elems:
        img_y0 = act_C_on_Y(c, y0_base)
        img_x0 = collapse_s0(img_y0)
        for s in range(4):
            perm_g = lift_map_on_cover(
                tY_verts,
                tY_adj,
                lambda ty: ty[0],
                lambda y, c_val=c: act_C_on_Y(c_val, y),
                (y0_base, (x0_base, 0)),
                (img_y0, (img_x0, s)),
            )
            tilde_calG_4.append(perm_g)
    require(len(set(tilde_calG_4)) == 24, f"expected |tilde_calG_4| = 24 lifts on tilde_Y_4, got {len(set(tilde_calG_4))}")

    def compose_perm(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(p[q[i]] for i in range(len(p)))

    # Derive q(tilde_g) in C and Phi_bar(tilde_g) in calG_4 DIRECTLY from the graph projections p_Y and tilde_Phi
    # (zero hardcoded group formulas: every value is solved from the actual 72-vertex permutation).
    tPhi_idx = [tX_idx[tx] for (_y, tx) in tY_verts]

    def derive_q_and_Phibar(perm_g: tuple[int, ...]) -> tuple[tuple[int, int], tuple[int, ...]]:
        # Recover unique c in C satisfying p_Y(perm_g(ty)) == c . p_Y(ty) on all 72 vertices
        matched_c = [
            c
            for c in C_elems
            if all(tY_verts[perm_g[i]][0] == act_C_on_Y(c, tY_verts[i][0]) for i in range(72))
        ]
        require(len(matched_c) == 1, f"lift must induce a unique c in C on Y, got {len(matched_c)}")
        c_found = matched_c[0]
        # Recover unique h in calG_4 satisfying tilde_Phi(perm_g(ty)) == h(tilde_Phi(ty)) on all 72 vertices
        matched_h = [
            h
            for h in calG_4_list
            if all(tPhi_idx[perm_g[i]] == h[tPhi_idx[i]] for i in range(72))
        ]
        require(len(matched_h) == 1, f"lift must descend to a unique h in calG_4 on tilde_X_4, got {len(matched_h)}")
        h_found = matched_h[0]
        require(calG_4_to_cbar[h_found] == c_found[1], "q(g) and Phi_bar(g) must agree in Cbar")
        return (c_found, h_found)

    theta_map = {g: derive_q_and_Phibar(g) for g in tilde_calG_4}
    pullback_P = {(c, h) for c in C_elems for h in calG_4_list if c[1] == calG_4_to_cbar[h]}
    require(len(pullback_P) == 24, "fiber product C x_{Cbar} calG_4 must have order 24")
    require(set(theta_map.values()) == pullback_P, "Theta = (q, Phi_bar) must be a bijection onto C x_{Cbar} calG_4")

    # Verify homomorphism law across ALL 24 x 24 = 576 pairs under actual vertex-permutation composition
    for g1 in tilde_calG_4:
        c1, h1 = theta_map[g1]
        for g2 in tilde_calG_4:
            c2, h2 = theta_map[g2]
            g12 = compose_perm(g1, g2)
            require(g12 in theta_map, "tilde_calG_4 must be closed under permutation composition")
            c12 = ((c1[0] + c2[0]) % 3, (c1[1] + c2[1]) % 2)
            h12 = compose_perm(h1, h2)
            require(theta_map[g12] == (c12, h12), "Theta = (q, Phi_bar) failed homomorphism under permutation composition")

    # Negative controls: neither projection Phi_bar nor q is individually injective
    id_tX = tuple(range(32))
    ker_Phibar = [g for g, (_c, h) in theta_map.items() if h == id_tX]
    ker_q = [g for g, (c, _h) in theta_map.items() if c == (0, 0)]
    require(len(ker_Phibar) == 3, f"negative control: |ker(Phi_bar)| must equal |ker(C -> Cbar)| = 3, got {len(ker_Phibar)}")
    require(len(ker_q) == 4, f"negative control: |ker(q)| must equal |Deck(tilde_X_4/X_F)| = 4, got {len(ker_q)}")
    print(
        "  PASS: Theorem 1 Case-2 exact Q-homology isomorphism Phi_*: H_1(Y) ~= H_1(X_F) (S^0, P_3, C_4) "
        "& BFS-lifted 72-vertex covering pullback isomorphism (576 pairs + kernel controls) verified."
    )


# =============================================================================
# 4b. Permutation quotient, Bass-Serre subtree disjointness, & coset equivariance
# =============================================================================

def check_finite_coset_transitivization() -> None:
    print("[Independent 4b] Permutation quotient, Bass-Serre tree disjointness, & D_6 x (Z/5)^3 equivariance (Thm 5)...")

    # 4b(i). Theorem 5(1): Permutation quotient pi_9: S_4 *_{V_4} (V_4 x F_2) ->> (S_4/V_4) * F_2 -> S_9
    #     certifying exact stabilizer recovery (i) and double-coset disjointness (ii)
    #     (both are logically exact since the quotient upper bound matches the subgroup lower bound).
    def perm_mul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(p[q[i]] for i in range(len(p)))

    def perm_inv(p: tuple[int, ...]) -> tuple[int, ...]:
        inv = [0] * len(p)
        for i, v in enumerate(p):
            inv[v] = i
        return tuple(inv)

    def gen_subgroup(gens: list[tuple[int, ...]], n: int) -> set[tuple[int, ...]]:
        ident = tuple(range(n))
        all_g = list(gens) + [perm_inv(g) for g in gens]
        seen = {ident}
        q = deque([ident])
        while q:
            cur = q.popleft()
            for g in all_g:
                nxt = perm_mul(cur, g)
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return seen

    pairings = [
        frozenset({frozenset({0, 1}), frozenset({2, 3})}),
        frozenset({frozenset({0, 2}), frozenset({1, 3})}),
        frozenset({frozenset({0, 3}), frozenset({1, 2})}),
    ]

    def s4_to_s9(p4: tuple[int, ...]) -> tuple[int, ...]:
        img_s3 = []
        for pr in pairings:
            mapped = frozenset(frozenset(p4[x] for x in pair) for pair in pr)
            img_s3.append(pairings.index(mapped))
        return tuple(img_s3) + (3, 4, 5, 6, 7, 8)

    id9 = tuple(range(9))
    S4_4 = list(itertools.permutations(range(4)))
    V4_4 = {(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}
    D8_4 = gen_subgroup([(1, 2, 3, 0), (1, 0, 3, 2)], 4)
    A4_4 = gen_subgroup([(1, 2, 0, 3), (0, 2, 3, 1)], 4)
    require({p for p in S4_4 if s4_to_s9(p) == id9} == V4_4, "ker(S_4 -> S_9) must equal V_4 exactly")

    S3_9 = {s4_to_s9(p) for p in S4_4}
    D8_9 = {s4_to_s9(p) for p in D8_4}
    A4_9 = {s4_to_s9(p) for p in A4_4}
    require(len(S3_9) == 6 and len(D8_9) == 2 and len(A4_9) == 3, "S_3, D_8/V_4, A_4/V_4 image sizes")

    t1 = (3, 4, 5, 0, 1, 2, 6, 7, 8)
    t2 = (6, 7, 8, 3, 4, 5, 0, 1, 2)
    t1_inv, t2_inv = perm_inv(t1), perm_inv(t2)

    H_gens = [perm_mul(perm_mul(t1_inv, h), t1) for h in D8_9] + [perm_mul(perm_mul(t2_inv, h), t2) for h in A4_9]
    H_img = gen_subgroup(H_gens, 9)
    require(len(H_img) == 6, f"Expected |H_img| = |C_2 x C_3| = 6, got {len(H_img)}")

    # Exact stabilizer recovery & double-coset disjointness
    stab1_s4 = {g for g in S4_4 if perm_mul(perm_mul(t1_inv, s4_to_s9(g)), t1) in H_img}
    stab2_s4 = {g for g in S4_4 if perm_mul(perm_mul(t2_inv, s4_to_s9(g)), t2) in H_img}
    require(stab1_s4 == D8_4 and stab2_s4 == A4_4, "S_9 quotient exact stabilizer recovery failed")
    for q in S3_9:
        require(perm_mul(perm_mul(t2_inv, q), t1) not in H_img, "Double cosets must be disjoint")

    # Independent Bass-Serre subtree disjointness check in T(S_3 * F(t_1, t_2)) for Core(tilde_H) == V_4:
    # A vertex x * S_3 of the Bass-Serre tree T is canonically represented by the reduced word x in
    # S_3 * F(t_1, t_2) with any trailing S_3 letter stripped.
    # Build all vertices of Y = {w * v_0, w * t_alpha^-1 * v_0} for w in tilde_H/V_4 up to 6 blocks,
    # and all vertices of t_1^2 * Y, and verify Y cap t_1^2 Y == empty.
    S3_list = sorted(S3_9)
    S3_idx = {p: i for i, p in enumerate(S3_list)}
    id3 = S3_idx[id9]
    s3_mul = {(S3_idx[p], S3_idx[q]): S3_idx[perm_mul(p, q)] for p in S3_list for q in S3_list}
    Hbar_idx = {1: {S3_idx[p] for p in D8_9 if p != id9}, 2: {S3_idx[p] for p in A4_9 if p != id9}}

    def bs_reduce(seq: list[tuple[str, int]]) -> tuple[tuple[str, int], ...]:
        out: list[tuple[str, int]] = []
        for tag, val in seq:
            if tag == "S":
                if val == id3:
                    continue
                if out and out[-1][0] == "S":
                    nv = s3_mul[(out[-1][1], val)]
                    if nv == id3:
                        out.pop()
                    else:
                        out[-1] = ("S", nv)
                else:
                    out.append(("S", val))
            else:
                if out and out[-1][0] == "T" and out[-1][1] == -val:
                    out.pop()
                else:
                    out.append(("T", val))
        return tuple(out)

    def vertex_rep(word: tuple[tuple[str, int], ...]) -> tuple[tuple[str, int], ...]:
        # Canonical coset representative of word * S_3: strip trailing ("S", _) letter
        return word[:-1] if (word and word[-1][0] == "S") else word

    blocks: list[tuple[int, list[tuple[str, int]]]] = []
    for alpha in (1, 2):
        for h in Hbar_idx[alpha]:
            blocks.append((alpha, [("T", -alpha), ("S", h), ("T", alpha)]))
    # Enumerate all alternating block words in tilde_H/V_4 up to 6 blocks (50 words in C_2 * C_3)
    H_words: list[tuple[tuple[str, int], ...]] = [()]
    frontier: list[tuple[int, tuple[tuple[str, int], ...]]] = [(0, ())]
    for _depth in range(6):
        nxt_frontier: list[tuple[int, tuple[tuple[str, int], ...]]] = []
        for last_a, w in frontier:
            for a, b in blocks:
                if a != last_a:
                    nw = bs_reduce(list(w) + b)
                    H_words.append(nw)
                    nxt_frontier.append((a, nw))
        frontier = nxt_frontier
    require(len(H_words) == 50, f"expected 50 alternating words up to 6 blocks in C_2 * C_3, got {len(H_words)}")

    Y_verts: set[tuple[tuple[str, int], ...]] = set()
    t1_Y_verts: set[tuple[tuple[str, int], ...]] = set()
    t1sq_Y_verts: set[tuple[tuple[str, int], ...]] = set()
    for w in H_words:
        Y_verts.add(vertex_rep(w))
        t1_Y_verts.add(vertex_rep(bs_reduce([("T", 1)] + list(w))))
        t1sq_Y_verts.add(vertex_rep(bs_reduce([("T", 1), ("T", 1)] + list(w))))
        for alpha in (1, 2):
            Y_verts.add(vertex_rep(bs_reduce(list(w) + [("T", -alpha)])))
            t1_Y_verts.add(vertex_rep(bs_reduce([("T", 1)] + list(w) + [("T", -alpha)])))
            t1sq_Y_verts.add(vertex_rep(bs_reduce([("T", 1), ("T", 1)] + list(w) + [("T", -alpha)])))
    require(len(Y_verts) >= 100, f"expected >= 100 Bass-Serre vertices in Y, got {len(Y_verts)}")
    require(Y_verts.isdisjoint(t1sq_Y_verts), "Bass-Serre subtrees Y and t_1^2 Y must be disjoint")
    # Negative control: single power t_1 does NOT separate Y from t_1 Y (v_0 = t_1 * t_1^-1 v_0 lies in both)
    require(() in (Y_verts & t1_Y_verts), "negative control: t_1 Y must still meet Y at v_0")

    # 4b(ii). Theorem 5(2): Full D_6-equivariance and retraction check on Q = D_6 x (Z/5)^3
    D6 = [(a, b) for a in range(3) for b in range(2)]

    def d6_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        a1, b1 = x
        a2, b2 = y
        return ((a1 + ((-1) ** b1) * a2) % 3, (b1 + b2) % 2)

    def d6_inv(x: tuple[int, int]) -> tuple[int, int]:
        a, b = x
        return (((-1) ** (b + 1) * a) % 3, b)

    def q_mul(x: tuple[tuple[int, int], tuple[int, int, int]], y: tuple[tuple[int, int], tuple[int, int, int]]):
        return (d6_mul(x[0], y[0]), ((x[1][0] + y[1][0]) % 5, (x[1][1] + y[1][1]) % 5, (x[1][2] + y[1][2]) % 5))

    H1 = {(0, 0), (0, 1)}  # order 2 retract subgroup
    core = set(H1)
    for g in D6:
        core &= {d6_mul(d6_mul(g, h), d6_inv(g)) for h in H1}
    require(core == {(0, 0)}, "Core_{D6}(H1) must be trivial")

    # Left cosets in E = bigsqcup_{alpha=0..2} D_6 / H1 mapped via iota(g H1, alpha) = (g, e_alpha) (H1 x {0})
    t_vecs = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    e_elems = [(frozenset(d6_mul(g, h) for h in H1), alpha) for alpha in range(3) for g in D6]
    e_unique = sorted(set(e_elems), key=lambda p: (p[1], sorted(p[0])))
    require(len(e_unique) == 9, "E must have 3 * 3 = 9 elements")

    def iota_d2(elem: tuple[frozenset[tuple[int, int]], int]):
        coset, alpha = elem
        rep = min(coset)
        return frozenset(q_mul((rep, t_vecs[alpha]), (h, (0, 0, 0))) for h in H1)

    # Verify iota_d2 is well-defined, injective, and D_6-equivariant on all (g, elem)
    imgs = {e: iota_d2(e) for e in e_unique}
    require(len(set(imgs.values())) == 9, "iota_d2 must be injective across all 9 elements of E")
    for g in D6:
        for coset, alpha in e_unique:
            g_coset = frozenset(d6_mul(g, x) for x in coset)
            lhs = iota_d2((g_coset, alpha))
            rhs = frozenset(q_mul((g, (0, 0, 0)), q_el) for q_el in imgs[(coset, alpha)])
            require(lhs == rhs, "iota_d2 failed D_6-equivariance")

    # Verify full retraction r: D_6 x (Z/5)^3 -> H1 x {0}, ((a, b), v) |-> ((0, b), (0, 0, 0))
    # across ALL 6 elements of D_6 and multiple (Z/5)^3 vectors.
    def retract_q(el: tuple[tuple[int, int], tuple[int, int, int]]):
        return ((0, el[0][1]), (0, 0, 0))

    sample_q = [(g, v) for g in D6 for v in [(0, 0, 0), (1, 2, 3), (4, 0, 2)]]
    for x1 in sample_q:
        for x2 in sample_q:
            require(retract_q(q_mul(x1, x2)) == q_mul(retract_q(x1), retract_q(x2)), "Q retraction homomorphism failed")
    for h in H1:
        require(retract_q((h, (0, 0, 0))) == (h, (0, 0, 0)), "Q retraction must fix H1 x {0} pointwise")

    # Exhaustive negative control for Theorem 5(2): for non-constant stabilizers H1 = <(0,1)> (order 2)
    # and H2 = <(1,0)> (order 3), iterate over ALL 3 x 125 = 375 cosets (g_0, v)(H1 x {0}) in Q / (H1 x {0})
    # (every g_0 in D_6/H_1 and every v in (Z/5)^3) and verify that ZERO cosets are fixed by H2.
    H2 = {(0, 0), (1, 0), (2, 0)}
    coset_reps_D6 = [(0, 0), (1, 0), (2, 0)]  # full transversal for D_6 / H1
    all_cosets_Q = [
        frozenset(q_mul((g0, v), (h, (0, 0, 0))) for h in H1)
        for g0 in coset_reps_D6
        for v in itertools.product(range(5), repeat=3)
    ]
    require(len(set(all_cosets_Q)) == 375, "Q / (H1 x {0}) must have exactly 3 * 125 = 375 distinct cosets")
    fixed_by_H2 = 0
    for coset_q in all_cosets_Q:
        if all(frozenset(q_mul((h2, (0, 0, 0)), el) for el in coset_q) == coset_q for h2 in H2):
            fixed_by_H2 += 1
    require(fixed_by_H2 == 0, "negative control: zero cosets of Q/(H1 x {0}) may be fixed by order-3 subgroup H2")
    print("  PASS: S_9 quotient + Bass-Serre Y cap t_1^2 Y = empty + D_6 x (Z/5)^3 equivariance (all 375 cosets) verified.")


def main() -> int:
    check_stallings_malnormality()
    check_matrix_realizations()
    check_conical_retraction_homology()
    check_theorem_1_cubical_pullback()
    check_finite_coset_transitivization()
    print("ALL INDEPENDENT CHECKS PASSED (0 bare asserts, all negative controls verified).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
