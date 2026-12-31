/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find
public import TruthMines.Core.Combinatorics.MaxFlowMinCut.Network
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds–Karp Termination, Real-Valued Max-Flow Min-Cut, and the Integrality Theorem

This module proves the **Ford–Fulkerson Max-Flow Min-Cut Theorem** for arbitrary finite
real-capacitated networks, together with the **Ford–Fulkerson Integrality Theorem** and the
**Edmonds–Karp shortest-augmenting-path termination theorem** (avoiding irrational-capacity
non-termination).

## Proof Strategy

Given a flow `f` on `N`, let `resDist N f v : ℕ∞` denote the shortest directed distance
from `N.source` to `v` in the residual network `resEdge N f`, and let `shortestPathArcs N f`
be the finite set of residual arcs lying on at least one shortest `s`-`t` residual walk.

When `f` is augmented along a shortest augmenting path `P` by its bottleneck capacity:
1. Every residual arc `(x, y)` of the updated flow `f'` satisfies
   `resDist N f y ≤ resDist N f x + 1`, so `resDist N f w ≤ resDist N f' w` for all `w`
   (`edmondsKarp_resDist_mono`).
2. Whenever `resDist N f' N.sink = resDist N f N.sink`, every shortest `s`-`t` walk in `f'`
   uses only arcs of `resEdge N f` (`edmondsKarp_reachIn_of_tight`), while at least one critical
   arc of `P` is saturated and disappears from `resEdge N f'`. Hence
   `shortestPathArcs N f' ⊂ shortestPathArcs N f` (`edmondsKarp_shortestPathArcs_ssubset`).
3. Consequently, the natural-number potential
   `(Fintype.card V - 1 - dist(s, t)) * |V|² + |shortestPathArcs|` strictly decreases at every
   augmentation, proving termination in at most `(|V| - 1) * |V|²` shortest-path augmentations
   for arbitrary nonnegative real capacities — and preserving integrality whenever capacities and
   the initial flow are integral.

## Main theorems

* `edmonds_karp_termination`: starting from any feasible flow `f₀`, at most
  `(Fintype.card V - 1) * (Fintype.card V)^2` shortest-path augmentations reach a maximum flow
  (preserving integrality when `N` and `f₀` are integral).
* `maxFlow_minCut`: **Ford–Fulkerson Max-Flow Min-Cut Theorem** for arbitrary nonnegative real
  capacities: `∃ (f : Flow N) (C : STCut N), f.value = C.capacity`.
* `maxFlow_minCut_integral`: **Integrality Theorem**: when `N.IsIntegral`, there exist an
  integral flow `f` and an `s`-`t` cut `C` with `f.value = C.capacity`.
* `sSup_flowValue_eq_sInf_cutCapacity`: `sSup (Set.range Flow.value) = sInf (Set.range STCut.capacity)`.

## References

* L. R. Ford, Jr. and D. R. Fulkerson, *Maximal flow through a network*, Canad. J. Math. 8
  (1956), 399–404.
* J. Edmonds and R. M. Karp, *Theoretical improvements in algorithmic efficiency for network flow
  problems*, J. Assoc. Comput. Mach. 19 (1972), 248–264.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapter 10 (§10.1–§10.4).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.MaxFlowMinCut

open scoped Classical

section ResidualDistance

variable {V : Type*} [Fintype V] {N : FlowNetwork V}

/-- Shortest directed distance from `N.source` to `v` in the residual network of `f`,
taking value `⊤` when `v` is unreachable. -/
noncomputable def resDist (N : FlowNetwork V) (f : Flow N) (v : V) : ℕ∞ :=
  if h : Relation.ReflTransGen (resEdge N f) N.source v then
    (Nat.find (ReachIn.exists_iff_reflTransGen.mpr h) : ℕ∞)
  else ⊤

theorem resDist_eq_of_reachable {f : Flow N} {v : V}
    (h : Relation.ReflTransGen (resEdge N f) N.source v) :
    resDist N f v = (Nat.find (ReachIn.exists_iff_reflTransGen.mpr h) : ℕ∞) := by
  simp [resDist, h]

theorem resDist_eq_top_iff {f : Flow N} {v : V} :
    resDist N f v = ⊤ ↔ ¬ Relation.ReflTransGen (resEdge N f) N.source v := by
  unfold resDist
  split_ifs with h
  · simp [h]
  · simp [h]

theorem resDist_source (f : Flow N) : resDist N f N.source = 0 := by
  have h : Relation.ReflTransGen (resEdge N f) N.source N.source := Relation.ReflTransGen.refl
  rw [resDist_eq_of_reachable h]
  have h0 : Nat.find (ReachIn.exists_iff_reflTransGen.mpr h) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (ReachIn.exists_iff_reflTransGen.mpr h) (ReachIn.refl N.source))
  simp [h0]

theorem resDist_le_of_reachIn {f : Flow N} {k : ℕ} {v : V}
    (h : ReachIn (resEdge N f) k N.source v) :
    resDist N f v ≤ (k : ℕ∞) := by
  have hr : Relation.ReflTransGen (resEdge N f) N.source v :=
    ReachIn.exists_iff_reflTransGen.mp ⟨k, h⟩
  rw [resDist_eq_of_reachable hr]
  exact Nat.cast_le.mpr (Nat.find_min' (ReachIn.exists_iff_reflTransGen.mpr hr) h)

theorem reachIn_of_resDist_eq {f : Flow N} {k : ℕ} {v : V}
    (h : resDist N f v = (k : ℕ∞)) :
    ReachIn (resEdge N f) k N.source v := by
  have hr : Relation.ReflTransGen (resEdge N f) N.source v := by
    by_contra hnr
    rw [resDist_eq_top_iff.mpr hnr] at h
    exact ENat.top_ne_natCast k h
  rw [resDist_eq_of_reachable hr] at h
  have hk : Nat.find (ReachIn.exists_iff_reflTransGen.mpr hr) = k := Nat.cast_inj.mp h
  exact hk ▸ Nat.find_spec (ReachIn.exists_iff_reflTransGen.mpr hr)

theorem resDist_triangle {f : Flow N} {u v : V} (huv : resEdge N f u v) :
    resDist N f v ≤ resDist N f u + 1 := by
  by_cases hr : Relation.ReflTransGen (resEdge N f) N.source u
  · have hu : resDist N f u = (Nat.find (ReachIn.exists_iff_reflTransGen.mpr hr) : ℕ∞) :=
      resDist_eq_of_reachable hr
    have hreach : ReachIn (resEdge N f) (Nat.find (ReachIn.exists_iff_reflTransGen.mpr hr)) N.source u :=
      Nat.find_spec (ReachIn.exists_iff_reflTransGen.mpr hr)
    have hnext : ReachIn (resEdge N f) (Nat.find (ReachIn.exists_iff_reflTransGen.mpr hr) + 1) N.source v :=
      ReachIn.tail hreach huv
    rw [hu]
    simpa [Nat.cast_add] using resDist_le_of_reachIn hnext
  · rw [resDist_eq_top_iff.mpr hr]
    simp

theorem resDist_le_add_of_reachIn {f : Flow N} {k : ℕ} {u v : V}
    (h : ReachIn (resEdge N f) k u v) :
    resDist N f v ≤ resDist N f u + (k : ℕ∞) := by
  induction h with
  | refl u =>
    simp
  | @tail n u x y _ hxy ih =>
    calc resDist N f y ≤ resDist N f x + 1 := resDist_triangle hxy
      _ ≤ (resDist N f u + (n : ℕ∞)) + 1 := by gcongr
      _ = resDist N f u + ((n + 1 : ℕ) : ℕ∞) := by
        rw [add_assoc, Nat.cast_add, Nat.cast_one]

theorem card_ge_two (N : FlowNetwork V) : 2 ≤ Fintype.card V := by
  have hsub : ({N.source, N.sink} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({N.source, N.sink} : Finset V).card = 2 :=
    Finset.card_pair N.source_ne_sink
  calc 2 = ({N.source, N.sink} : Finset V).card := hcard.symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card hsub
    _ = Fintype.card V := rfl

theorem augmentingPath_len_lt_card {f : Flow N} (P : AugmentingPath N f) :
    P.len < Fintype.card V := by
  have hle : Fintype.card (Fin (P.len + 1)) ≤ Fintype.card V :=
    Fintype.card_le_of_injective P.verts P.injective
  simp only [Fintype.card_fin] at hle
  omega

theorem resDist_sink_lt_card {f : Flow N} {d : ℕ}
    (hd : resDist N f N.sink = (d : ℕ∞)) :
    d < Fintype.card V := by
  have haug : HasAugmentingPath N f := ReachIn.exists_iff_reflTransGen.mp ⟨d, reachIn_of_resDist_eq hd⟩
  obtain ⟨P, hP⟩ := exists_shortest_augmentingPath haug
  have hle1 : P.len ≤ d := hP d (reachIn_of_resDist_eq hd)
  have hle2 : d ≤ P.len := by
    have hreach : ReachIn (resEdge N f) P.len N.source N.sink := by
      simpa [P.start_eq, P.end_eq] using
        ReachIn.of_walk P.edge_res (i := 0) (j := Fin.last P.len) (Nat.zero_le _)
    have h := resDist_le_of_reachIn hreach
    rw [hd] at h
    exact Nat.cast_le.mp h
  have heq : P.len = d := le_antisymm hle1 hle2
  rw [← heq]
  exact augmentingPath_len_lt_card P

theorem resDist_sink_pos {f : Flow N} {d : ℕ}
    (hd : resDist N f N.sink = (d : ℕ∞)) :
    0 < d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  rw [hd0] at hd
  exact N.source_ne_sink (reachIn_of_resDist_eq hd).eq_of_zero

/-- Extract a shortest simple augmenting path whose length equals `resDist N f N.sink`. -/
theorem exists_shortest_augmentingPath_resDist {f : Flow N} (h : HasAugmentingPath N f) :
    ∃ P : AugmentingPath N f, resDist N f N.sink = (P.len : ℕ∞) := by
  obtain ⟨P, hP⟩ := exists_shortest_augmentingPath h
  refine ⟨P, ?_⟩
  rw [resDist_eq_of_reachable h]
  congr 1
  have hreachP : ReachIn (resEdge N f) P.len N.source N.sink := by
    simpa [P.start_eq, P.end_eq] using
      ReachIn.of_walk P.edge_res (i := 0) (j := Fin.last P.len) (Nat.zero_le _)
  exact le_antisymm (Nat.find_min' (ReachIn.exists_iff_reflTransGen.mpr h) hreachP) (hP _ (Nat.find_spec (ReachIn.exists_iff_reflTransGen.mpr h)))

end ResidualDistance

/-! ### Edmonds–Karp Shortest-Path Augmentation Step -/

section EdmondsKarp

variable {V : Type*} [Fintype V] {N : FlowNetwork V}

/-- Along a shortest augmenting path `P`, the `i`-th vertex sits at exact residual distance `i`
from `N.source`. -/
theorem shortest_resDist_verts {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞)) (i : Fin (P.len + 1)) :
    resDist N f (P.verts i) = (i.val : ℕ∞) := by
  have hpref : ReachIn (resEdge N f) i.val N.source (P.verts i) := by
    simpa [P.start_eq] using ReachIn.of_walk P.edge_res (i := 0) (j := i) (Nat.zero_le _)
  have hsuff : ReachIn (resEdge N f) (P.len - i.val) (P.verts i) N.sink := by
    simpa [P.end_eq] using
      ReachIn.of_walk P.edge_res (i := i) (j := Fin.last P.len) (Nat.lt_succ_iff.mp i.isLt)
  have hle : resDist N f (P.verts i) ≤ (i.val : ℕ∞) := resDist_le_of_reachIn hpref
  have hge : (i.val : ℕ∞) ≤ resDist N f (P.verts i) := by
    have htri := resDist_le_add_of_reachIn hsuff
    rw [hP] at htri
    by_cases hr : Relation.ReflTransGen (resEdge N f) N.source (P.verts i)
    · have hd := resDist_eq_of_reachable hr
      rw [hd] at htri ⊢
      rw [← Nat.cast_add] at htri
      have hb : P.len ≤ Nat.find (ReachIn.exists_iff_reflTransGen.mpr hr) + (P.len - i.val) :=
        Nat.cast_le.mp htri
      have hi_le : i.val ≤ P.len := Nat.lt_succ_iff.mp i.isLt
      exact Nat.cast_le.mpr (by omega)
    · rw [resDist_eq_top_iff.mpr hr]
      exact le_top
  exact le_antisymm hle hge

theorem shortest_isEdge_resDist {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞)) {u v : V} (h : P.isEdge u v) :
    ∃ k : ℕ, resDist N f u = (k : ℕ∞) ∧ resDist N f v = ((k + 1 : ℕ) : ℕ∞) := by
  rcases h with ⟨i, rfl, rfl⟩
  refine ⟨i.val, shortest_resDist_verts P hP i.castSucc, ?_⟩
  simpa using shortest_resDist_verts P hP i.succ

/-- Every residual arc of the flow obtained by augmenting along a shortest path `P` increases
the old `resDist N f` by at most `1`. -/
theorem edmondsKarp_resEdge_dist_le {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {u v : V}
    (huv : resEdge N (P.augment δ hδ0 hδ) u v) :
    resDist N f v ≤ resDist N f u + 1 := by
  rcases P.augment_resEdge_imp δ hδ0 hδ huv with hold | hrev
  · exact resDist_triangle hold
  · rcases shortest_isEdge_resDist P hP hrev with ⟨k, hv, hu⟩
    rw [hv, hu]
    norm_cast
    omega

theorem edmondsKarp_resDist_le_add_of_reachIn {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {k : ℕ} {u v : V}
    (h : ReachIn (resEdge N (P.augment δ hδ0 hδ)) k u v) :
    resDist N f v ≤ resDist N f u + (k : ℕ∞) := by
  induction h with
  | refl u => simp
  | @tail n u x y _ hxy ih =>
    calc resDist N f y ≤ resDist N f x + 1 := edmondsKarp_resEdge_dist_le P hP δ hδ0 hδ hxy
      _ ≤ (resDist N f u + (n : ℕ∞)) + 1 := by gcongr
      _ = resDist N f u + ((n + 1 : ℕ) : ℕ∞) := by
        rw [add_assoc, Nat.cast_add, Nat.cast_one]

/-- **Edmonds–Karp Distance Monotonicity** (Edmonds–Karp 1972; Schrijver 2003, Chapter 10, §10.5):
augmenting along a shortest augmenting path never decreases the residual distance from `source`
to any vertex `w`. -/
theorem edmondsKarp_resDist_mono {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) (w : V) :
    resDist N f w ≤ resDist N (P.augment δ hδ0 hδ) w := by
  by_cases hr : Relation.ReflTransGen (resEdge N (P.augment δ hδ0 hδ)) N.source w
  · rw [resDist_eq_of_reachable hr]
    have h := edmondsKarp_resDist_le_add_of_reachIn P hP δ hδ0 hδ
      (Nat.find_spec (ReachIn.exists_iff_reflTransGen.mpr hr))
    rwa [resDist_source, zero_add] at h
  · rw [resDist_eq_top_iff.mpr hr]
    exact le_top

/-- Any walk in the augmented residual network whose endpoints achieve the tightest possible
old-distance increase `resDist N f v = resDist N f u + k` uses only arcs already present in
the old residual network `resEdge N f`. -/
theorem edmondsKarp_reachIn_of_tight {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ P.bottleneck) {k a : ℕ} {u v : V}
    (h : ReachIn (resEdge N (P.augment δ hδ0 hδ)) k u v)
    (hu : resDist N f u = (a : ℕ∞))
    (hv : resDist N f v = ((a + k : ℕ) : ℕ∞)) :
    ReachIn (resEdge N f) k u v := by
  induction h with
  | refl u => exact ReachIn.refl u
  | @tail n u x y hux hxy ih =>
    have hx_le : resDist N f x ≤ ((a + n : ℕ) : ℕ∞) := by
      have h1 := edmondsKarp_resDist_le_add_of_reachIn P hP δ hδ0 hδ hux
      rw [hu, ← Nat.cast_add] at h1
      exact h1
    have hrx : Relation.ReflTransGen (resEdge N f) N.source x := by
      by_contra hnr
      rw [resDist_eq_top_iff.mpr hnr] at hx_le
      exact absurd hx_le (by simp)
    set b := Nat.find (ReachIn.exists_iff_reflTransGen.mpr hrx)
    have hx : resDist N f x = (b : ℕ∞) := resDist_eq_of_reachable hrx
    rw [hx] at hx_le
    have hb_le : b ≤ a + n := Nat.cast_le.mp hx_le
    rcases P.augment_resEdge_imp δ hδ0 hδ hxy with hold | hrev
    · have hy_le : resDist N f y ≤ ((b + 1 : ℕ) : ℕ∞) := by
        have ht := resDist_triangle hold
        rw [hx, ← Nat.cast_one, ← Nat.cast_add] at ht
        exact ht
      rw [hv] at hy_le
      have hle2 : a + (n + 1) ≤ b + 1 := Nat.cast_le.mp hy_le
      have hb_eq : b = a + n := by omega
      exact ReachIn.tail (ih hu (by rw [hx, hb_eq])) hold
    · rcases shortest_isEdge_resDist P hP hrev with ⟨c, hy_c, hx_c⟩
      rw [hv] at hy_c
      rw [hx] at hx_c
      have hc1 : a + (n + 1) = c := Nat.cast_inj.mp hy_c
      have hc2 : b = c + 1 := Nat.cast_inj.mp hx_c
      omega

/-- The finite set of residual arcs of `f` lying on at least one shortest `s`-`t` residual walk. -/
noncomputable def shortestPathArcs (N : FlowNetwork V) (f : Flow N) : Finset (V × V) :=
  Finset.univ.filter fun e =>
    ∃ d : ℕ, resDist N f N.sink = (d : ℕ∞) ∧
      ∃ i : ℕ, i < d ∧
        ReachIn (resEdge N f) i N.source e.1 ∧
        resEdge N f e.1 e.2 ∧
        ReachIn (resEdge N f) (d - 1 - i) e.2 N.sink

theorem mem_shortestPathArcs {f : Flow N} {e : V × V} :
    e ∈ shortestPathArcs N f ↔
      ∃ d : ℕ, resDist N f N.sink = (d : ℕ∞) ∧
        ∃ i : ℕ, i < d ∧
          ReachIn (resEdge N f) i N.source e.1 ∧
          resEdge N f e.1 e.2 ∧
          ReachIn (resEdge N f) (d - 1 - i) e.2 N.sink := by
  simp [shortestPathArcs]

theorem shortestPathArcs_card_le (N : FlowNetwork V) (f : Flow N) :
    (shortestPathArcs N f).card ≤ Fintype.card V * Fintype.card V := by
  calc (shortestPathArcs N f).card ≤ (Finset.univ : Finset (V × V)).card := by
        unfold shortestPathArcs
        exact Finset.card_filter_le _ _
    _ = Fintype.card V * Fintype.card V := by simp [Fintype.card_prod]

theorem shortestPathArcs_nonempty_of_shortest {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞)) :
    (shortestPathArcs N f).Nonempty := by
  let i0 : Fin P.len := ⟨0, P.len_pos⟩
  refine ⟨(P.verts i0.castSucc, P.verts i0.succ), mem_shortestPathArcs.mpr ?_⟩
  refine ⟨P.len, hP, 0, P.len_pos, ?_, P.edge_res i0, ?_⟩
  · simpa [i0, P.start_eq] using ReachIn.refl N.source
  · simpa [i0, P.end_eq] using
      ReachIn.of_walk P.edge_res (i := i0.succ) (j := Fin.last P.len)
        (Nat.succ_le_of_lt P.len_pos)

/-- When saturating a shortest augmenting path `P` leaves `resDist` to `sink` unchanged, the set
`shortestPathArcs` shrinks strictly: no new arc enters, and every critical arc of `P` leaves. -/
theorem edmondsKarp_shortestPathArcs_ssubset {f : Flow N} (P : AugmentingPath N f)
    (hP : resDist N f N.sink = (P.len : ℕ∞))
    (hsame : resDist N (P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl) N.sink =
      (P.len : ℕ∞)) :
    shortestPathArcs N (P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl) ⊂
      shortestPathArcs N f := by
  set f' := P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro e he
    rcases mem_shortestPathArcs.mp he with ⟨d, hd', i, hi, hpref, hedge, hsuff⟩
    have hd_eq : d = P.len := by
      rw [hsame] at hd'
      exact (Nat.cast_inj.mp hd').symm
    subst hd_eq
    have hx_le : resDist N f e.1 ≤ (i : ℕ∞) := by
      have h := edmondsKarp_resDist_le_add_of_reachIn P hP _ _ _ hpref
      rwa [resDist_source, zero_add] at h
    have hy_le : resDist N f e.2 ≤ ((i + 1 : ℕ) : ℕ∞) := by
      calc resDist N f e.2 ≤ resDist N f e.1 + 1 :=
            edmondsKarp_resEdge_dist_le P hP _ _ _ hedge
        _ ≤ (i : ℕ∞) + 1 := by gcongr
        _ = ((i + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
    have ht_le : (P.len : ℕ∞) ≤ resDist N f e.2 + ((P.len - 1 - i : ℕ) : ℕ∞) := by
      have h := edmondsKarp_resDist_le_add_of_reachIn P hP _ _ _ hsuff
      rwa [hP] at h
    have hrx : Relation.ReflTransGen (resEdge N f) N.source e.1 := by
      by_contra hnr
      rw [resDist_eq_top_iff.mpr hnr] at hx_le
      exact absurd hx_le (by simp)
    have hry : Relation.ReflTransGen (resEdge N f) N.source e.2 := by
      by_contra hnr
      rw [resDist_eq_top_iff.mpr hnr] at hy_le
      exact absurd hy_le (by simp)
    set a := Nat.find (ReachIn.exists_iff_reflTransGen.mpr hrx)
    set b := Nat.find (ReachIn.exists_iff_reflTransGen.mpr hry)
    have hx : resDist N f e.1 = (a : ℕ∞) := resDist_eq_of_reachable hrx
    have hy : resDist N f e.2 = (b : ℕ∞) := resDist_eq_of_reachable hry
    rw [hx] at hx_le
    rw [hy] at hy_le ht_le
    rw [← Nat.cast_add] at ht_le
    have ha_le : a ≤ i := Nat.cast_le.mp hx_le
    have hb_le : b ≤ i + 1 := Nat.cast_le.mp hy_le
    have ht_le' : P.len ≤ b + (P.len - 1 - i) := Nat.cast_le.mp ht_le
    have hb_eq : b = i + 1 := by omega
    have hold : resEdge N f e.1 e.2 := by
      rcases P.augment_resEdge_imp _ _ _ hedge with hold | hrev
      · exact hold
      · rcases shortest_isEdge_resDist P hP hrev with ⟨c, hyc, hxc⟩
        rw [hy] at hyc
        rw [hx] at hxc
        have h1 : b = c := Nat.cast_inj.mp hyc
        have h2 : a = c + 1 := Nat.cast_inj.mp hxc
        omega
    have ha_eq : a = i := by
      have htri := resDist_triangle hold
      rw [hx, hy, ← Nat.cast_one, ← Nat.cast_add] at htri
      have hba : b ≤ a + 1 := Nat.cast_le.mp htri
      omega
    have hpref_old : ReachIn (resEdge N f) i N.source e.1 :=
      edmondsKarp_reachIn_of_tight P hP _ _ _ (a := 0) hpref
        (by simpa using resDist_source f)
        (by rw [hx, ha_eq, Nat.zero_add])
    have hsuff_old : ReachIn (resEdge N f) (P.len - 1 - i) e.2 N.sink :=
      edmondsKarp_reachIn_of_tight P hP _ _ _ (a := i + 1) hsuff
        (by rw [hy, hb_eq])
        (by rw [hP]; congr 1; omega)
    exact mem_shortestPathArcs.mpr ⟨P.len, hP, i, hi, hpref_old, hold, hsuff_old⟩
  · intro heq
    obtain ⟨ic, hic⟩ := P.exists_critical_edge
    let ec : V × V := (P.verts ic.castSucc, P.verts ic.succ)
    have hmem_old : ec ∈ shortestPathArcs N f := by
      refine mem_shortestPathArcs.mpr ⟨P.len, hP, ic.val, ic.isLt, ?_, P.edge_res ic, ?_⟩
      · simpa [ec, P.start_eq] using
          ReachIn.of_walk P.edge_res (i := 0) (j := ic.castSucc) (Nat.zero_le _)
      · have hsub : P.len - (ic.val + 1) = P.len - 1 - ic.val := by omega
        rw [← hsub]
        simpa [ec, P.end_eq] using
          ReachIn.of_walk P.edge_res (i := ic.succ) (j := Fin.last P.len)
            (Nat.succ_le_of_lt ic.isLt)
    have hmem_new : ec ∈ shortestPathArcs N f' := heq ▸ hmem_old
    rcases mem_shortestPathArcs.mp hmem_new with ⟨_, _, _, _, _, hedge', _⟩
    have his : P.isEdge ec.1 ec.2 := ⟨ic, rfl, rfl⟩
    have hzero : resCap N f' ec.1 ec.2 = 0 := by
      dsimp only [f']
      rw [P.augment_resCap_edge P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl his]
      dsimp only [ec]
      linarith
    rw [resEdge, hzero] at hedge'
    exact lt_irrefl 0 hedge'

/-- One Edmonds–Karp step: augment along a shortest augmenting path by its full bottleneck. -/
def EdmondsKarpStep (N : FlowNetwork V) (f f' : Flow N) : Prop :=
  ∃ (P : AugmentingPath N f),
    resDist N f N.sink = (P.len : ℕ∞) ∧
    f' = P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl

/-- Reachability by `k` Edmonds–Karp steps. -/
inductive EdmondsKarpSteps (N : FlowNetwork V) : ℕ → Flow N → Flow N → Prop
  | refl (f : Flow N) : EdmondsKarpSteps N 0 f f
  | step {k : ℕ} {f f' f'' : Flow N} :
      EdmondsKarpStep N f f' → EdmondsKarpSteps N k f' f'' → EdmondsKarpSteps N (k + 1) f f''

/-- Termination measure for Edmonds–Karp: strictly decreases in `ℕ` at every shortest-path
augmentation and is bounded above by `(|V| - 1) * |V|²`. -/
noncomputable def ekMeasure (N : FlowNetwork V) (f : Flow N) : ℕ :=
  if h : HasAugmentingPath N f then
    (Fintype.card V - 1 - Nat.find (ReachIn.exists_iff_reflTransGen.mpr h)) *
        (Fintype.card V * Fintype.card V) +
      (shortestPathArcs N f).card
  else
    0

theorem ekMeasure_le (N : FlowNetwork V) (f : Flow N) :
    ekMeasure N f ≤ (Fintype.card V - 1) * (Fintype.card V * Fintype.card V) := by
  unfold ekMeasure
  split_ifs with h
  · have hd_pos : 0 < Nat.find (ReachIn.exists_iff_reflTransGen.mpr h) :=
      resDist_sink_pos (resDist_eq_of_reachable h)
    have hcard2 := card_ge_two N
    have hsub : Fintype.card V - 1 - Nat.find (ReachIn.exists_iff_reflTransGen.mpr h) + 1 ≤
        Fintype.card V - 1 := by omega
    have harcs := shortestPathArcs_card_le N f
    calc (Fintype.card V - 1 - Nat.find (ReachIn.exists_iff_reflTransGen.mpr h)) *
            (Fintype.card V * Fintype.card V) +
          (shortestPathArcs N f).card
        ≤ (Fintype.card V - 1 - Nat.find (ReachIn.exists_iff_reflTransGen.mpr h)) *
            (Fintype.card V * Fintype.card V) +
          (Fintype.card V * Fintype.card V) := Nat.add_le_add_left harcs _
      _ = (Fintype.card V - 1 - Nat.find (ReachIn.exists_iff_reflTransGen.mpr h) + 1) *
            (Fintype.card V * Fintype.card V) := by ring
      _ ≤ (Fintype.card V - 1) * (Fintype.card V * Fintype.card V) :=
          Nat.mul_le_mul_right _ hsub
  · exact Nat.zero_le _

theorem ekMeasure_lt_of_step {f f' : Flow N} (hstep : EdmondsKarpStep N f f') :
    ekMeasure N f' < ekMeasure N f := by
  rcases hstep with ⟨P, hP, rfl⟩
  have haug : HasAugmentingPath N f :=
    ReachIn.exists_iff_reflTransGen.mp ⟨P.len, reachIn_of_resDist_eq hP⟩
  have hfind : Nat.find (ReachIn.exists_iff_reflTransGen.mpr haug) = P.len := by
    have h := resDist_eq_of_reachable haug
    rw [hP] at h
    exact (Nat.cast_inj.mp h).symm
  have hnonempty : 0 < (shortestPathArcs N f).card :=
    Finset.card_pos.mpr (shortestPathArcs_nonempty_of_shortest P hP)
  have hf_meas : ekMeasure N f =
      (Fintype.card V - 1 - P.len) * (Fintype.card V * Fintype.card V) +
        (shortestPathArcs N f).card := by
    simp [ekMeasure, haug, hfind]
  rw [hf_meas]
  unfold ekMeasure
  split_ifs with haug'
  · set d' := Nat.find (ReachIn.exists_iff_reflTransGen.mpr haug')
    have hd'_eq : resDist N (P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl) N.sink =
        (d' : ℕ∞) := resDist_eq_of_reachable haug'
    have hmono : P.len ≤ d' := by
      have hm := edmondsKarp_resDist_mono P hP P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl N.sink
      rw [hP, hd'_eq] at hm
      exact Nat.cast_le.mp hm
    have hd'_lt : d' < Fintype.card V := resDist_sink_lt_card hd'_eq
    rcases eq_or_lt_of_le hmono with heq | hlt
    · have hsame : resDist N (P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl) N.sink =
          (P.len : ℕ∞) := by rw [hd'_eq, ← heq]
      have hss := edmondsKarp_shortestPathArcs_ssubset P hP hsame
      have hcard_lt := Finset.card_lt_card hss
      rw [← heq]
      exact Nat.add_lt_add_left hcard_lt _
    · have harcs' := shortestPathArcs_card_le N
        (P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl)
      have hsub : Fintype.card V - 1 - d' + 1 ≤ Fintype.card V - 1 - P.len := by omega
      calc (Fintype.card V - 1 - d') * (Fintype.card V * Fintype.card V) +
            (shortestPathArcs N (P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl)).card
          ≤ (Fintype.card V - 1 - d') * (Fintype.card V * Fintype.card V) +
            (Fintype.card V * Fintype.card V) := Nat.add_le_add_left harcs' _
        _ = (Fintype.card V - 1 - d' + 1) * (Fintype.card V * Fintype.card V) := by ring
        _ ≤ (Fintype.card V - 1 - P.len) * (Fintype.card V * Fintype.card V) :=
            Nat.mul_le_mul_right _ hsub
        _ < (Fintype.card V - 1 - P.len) * (Fintype.card V * Fintype.card V) +
            (shortestPathArcs N f).card := Nat.lt_add_of_pos_right hnonempty
  · exact Nat.lt_of_lt_of_le hnonempty (Nat.le_add_left _ _)

private theorem edmonds_karp_aux (N : FlowNetwork V) :
    ∀ m : ℕ, ∀ f₀ : Flow N, ekMeasure N f₀ ≤ m →
      ∃ (k : ℕ) (f : Flow N),
        k ≤ m ∧
        EdmondsKarpSteps N k f₀ f ∧
        f₀.value ≤ f.value ∧
        ¬ HasAugmentingPath N f ∧
        (N.IsIntegral → f₀.IsIntegral → f.IsIntegral) := by
  intro m
  induction m with
  | zero =>
    intro f₀ hm
    have hno : ¬ HasAugmentingPath N f₀ := by
      intro haug
      obtain ⟨P, hP⟩ := exists_shortest_augmentingPath_resDist haug
      have hpos : 0 < (shortestPathArcs N f₀).card :=
        Finset.card_pos.mpr (shortestPathArcs_nonempty_of_shortest P hP)
      have hmeas : 0 < ekMeasure N f₀ := by
        simp only [ekMeasure, haug, ↓reduceDIte]
        exact Nat.lt_of_lt_of_le hpos (Nat.le_add_left _ _)
      omega
    exact ⟨0, f₀, le_rfl, EdmondsKarpSteps.refl f₀, le_rfl, hno, fun _ hf => hf⟩
  | succ m ih =>
    intro f₀ hm
    by_cases haug : HasAugmentingPath N f₀
    · obtain ⟨P, hP⟩ := exists_shortest_augmentingPath_resDist haug
      let f₁ := P.augment P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl
      have hstep : EdmondsKarpStep N f₀ f₁ := ⟨P, hP, rfl⟩
      have hlt : ekMeasure N f₁ < ekMeasure N f₀ := ekMeasure_lt_of_step hstep
      have hm₁ : ekMeasure N f₁ ≤ m := by omega
      obtain ⟨k, f, hk, hsteps, hval, hno, hint⟩ := ih f₁ hm₁
      refine ⟨k + 1, f, Nat.succ_le_succ hk, EdmondsKarpSteps.step hstep hsteps, ?_, hno, ?_⟩
      · have hval1 : f₀.value ≤ f₁.value := by
          dsimp only [f₁]
          rw [P.augment_value]
          linarith [P.bottleneck_pos]
        exact hval1.trans hval
      · intro hN hf₀
        apply hint hN
        obtain ⟨n, _, hn⟩ := P.bottleneck_isNat hN hf₀
        exact P.augment_isIntegral P.bottleneck (le_of_lt P.bottleneck_pos) le_rfl hf₀ ⟨n, hn⟩
    · exact ⟨0, f₀, Nat.zero_le _, EdmondsKarpSteps.refl f₀, le_rfl, haug, fun _ hf => hf⟩

/-- Every sequence of `k` Edmonds–Karp shortest-path augmentations satisfies
`k ≤ (|V| - 1) * |V|²` (a polynomial bound slightly coarser than Edmonds–Karp Theorem 1's
`|V| * |E| / 2` bound). -/
theorem edmondsKarpSteps_le {N : FlowNetwork V} {k : ℕ} {f₀ f : Flow N}
    (hsteps : EdmondsKarpSteps N k f₀ f) :
    k ≤ (Fintype.card V - 1) * (Fintype.card V * Fintype.card V) := by
  have hdrop : ∀ {m : ℕ} {g₀ g : Flow N},
      EdmondsKarpSteps N m g₀ g → m + ekMeasure N g ≤ ekMeasure N g₀ := by
    intro m g₀ g h
    induction h with
    | refl _ => simp
    | step hstep _ ih =>
      have hlt := ekMeasure_lt_of_step hstep
      omega
  have h1 := hdrop hsteps
  have h2 := ekMeasure_le N f₀
  omega

/-- **Edmonds–Karp Termination Theorem** (Edmonds–Karp 1972; Schrijver 2003, Chapter 10, §10.5):
starting from any feasible flow `f₀` on any finite real-capacitated network `N`, at most
`(Fintype.card V - 1) * (Fintype.card V)^2` shortest-path augmentations reach a flow `f` with no
augmenting path (hence a maximum flow; this polynomial bound is slightly coarser than the sharp
`|V| * |E| / 2` bound of Edmonds–Karp Theorem 1). When `N` and `f₀` are integral, `f` is integral. -/
theorem edmonds_karp_termination (N : FlowNetwork V) (f₀ : Flow N) :
    ∃ (k : ℕ) (f : Flow N),
      k ≤ (Fintype.card V - 1) * (Fintype.card V * Fintype.card V) ∧
      EdmondsKarpSteps N k f₀ f ∧
      f₀.value ≤ f.value ∧
      ¬ HasAugmentingPath N f ∧
      (N.IsIntegral → f₀.IsIntegral → f.IsIntegral) :=
  edmonds_karp_aux N _ f₀ (ekMeasure_le N f₀)

end EdmondsKarp

/-! ### Ford–Fulkerson Max-Flow Min-Cut and Integrality Theorems -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ford–Fulkerson Max-Flow Min-Cut Theorem** for arbitrary nonnegative real capacities
(Ford–Fulkerson 1956; Edmonds–Karp 1972; Schrijver 2003, Chapter 10, §10.2):
every finite capacitated network admits a feasible flow `f` and an `s`-`t` cut `C` with
`f.value = C.capacity`. In particular, `f` is a maximum flow and `C` is a minimum cut. -/
theorem maxFlow_minCut (N : FlowNetwork V) :
    ∃ (f : Flow N) (C : STCut N), f.value = C.capacity := by
  obtain ⟨_, f, _, _, _, hno, _⟩ := edmonds_karp_termination N (Flow.zero N)
  obtain ⟨C, hC⟩ := exists_cut_eq_of_not_hasAugmentingPath hno
  exact ⟨f, C, hC⟩

/-- **Ford–Fulkerson Integrality Theorem** (Ford–Fulkerson 1956; Schrijver 2003, Chapter 10, §10.2):
if every arc capacity of `N` is a nonnegative integer, then there exist an integral maximum
flow `f` and a minimum `s`-`t` cut `C` with `f.value = C.capacity`. -/
theorem maxFlow_minCut_integral (N : FlowNetwork V) (hN : N.IsIntegral) :
    ∃ (f : Flow N) (C : STCut N), f.IsIntegral ∧ f.value = C.capacity := by
  obtain ⟨_, f, _, _, _, hno, hint⟩ := edmonds_karp_termination N (Flow.zero N)
  obtain ⟨C, hC⟩ := exists_cut_eq_of_not_hasAugmentingPath hno
  exact ⟨f, C, hint hN (Flow.zero_isIntegral N), hC⟩

/-- Every finite capacitated network has a maximum flow. -/
theorem exists_maximumFlow (N : FlowNetwork V) : ∃ f : Flow N, f.IsMaximum := by
  obtain ⟨f, _, h⟩ := maxFlow_minCut N
  exact ⟨f, isMaximum_of_eq_cutCapacity h⟩

/-- Every finite capacitated network has a minimum `s`-`t` cut. -/
theorem exists_minimumCut (N : FlowNetwork V) : ∃ C : STCut N, C.IsMinimum := by
  obtain ⟨_, C, h⟩ := maxFlow_minCut N
  exact ⟨C, isMinimum_of_eq_flowValue h⟩

/-- Strong duality stated as equality of supremum of flow values and infimum of cut capacities
in `ℝ`. -/
theorem sSup_flowValue_eq_sInf_cutCapacity (N : FlowNetwork V) :
    sSup (Set.range (Flow.value (N := N))) = sInf (Set.range (STCut.capacity (N := N))) := by
  obtain ⟨f, C, hEq⟩ := maxFlow_minCut N
  have hmax : f.IsMaximum := isMaximum_of_eq_cutCapacity hEq
  have hmin : C.IsMinimum := isMinimum_of_eq_flowValue hEq
  have hSup : sSup (Set.range (Flow.value (N := N))) = f.value := by
    apply le_antisymm
    · exact csSup_le ⟨f.value, f, rfl⟩ (by rintro _ ⟨g, rfl⟩; exact hmax g)
    · exact le_csSup ⟨f.value, by rintro _ ⟨g, rfl⟩; exact hmax g⟩ ⟨f, rfl⟩
  have hInf : sInf (Set.range (STCut.capacity (N := N))) = C.capacity := by
    apply le_antisymm
    · exact csInf_le ⟨C.capacity, by rintro _ ⟨C', rfl⟩; exact hmin C'⟩ ⟨C, rfl⟩
    · exact le_csInf ⟨C.capacity, C, rfl⟩ (by rintro _ ⟨C', rfl⟩; exact hmin C')
  rw [hSup, hInf, hEq]

end MainTheorems

end TruthMines.Core.Combinatorics.MaxFlowMinCut
