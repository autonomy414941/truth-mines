import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric TSP and Subtour-Elimination LP Foundations

Standard symmetric Metric TSP and Held–Karp / Dantzig–Fulkerson–Johnson subtour-elimination
linear program (`subtourLP n`, `IsMetric`, `lpCost`, `tourCost`, matching the Mathlib
`SimpleGraph.Walk.IsHamiltonianCycle` and Palomar `PALOMAR-2026-09-26-000005` interface),
together with:
1. Subtour-LP dual optimality certificates from node and cut potentials (`lpCost_ge_of_dualPotentials`);
2. Primal Hamiltonian-tour convex-combination upper bounds (`exists_tour_le_of_weighted_family`);
3. Permutation-to-Hamiltonian-cycle construction (`tourOfEquiv`, `isHamiltonianCycle_tourOfEquiv`,
   `tourCost_tourOfEquiv`) and Hamiltonian-cycle edge/degree structure.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

/-- Unordered off-diagonal edges of the complete graph on `Fin n`. -/
def edgeFinset (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬e.IsDiag

/-- Unordered edges crossing the vertex cut `S ⊆ Fin n`. -/
def cutEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v)

/-- Total edge weight crossing the cut `S`. -/
noncomputable def cutSum {n : ℕ} (x : Sym2 (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ cutEdges S, x e

/-- The subtour-elimination polytope (Held–Karp LP feasible region) on `Fin n`:
nonnegative edge weights, degree `2` at every vertex, and capacity at least `2` across every
nonempty proper cut. -/
def subtourLP (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ v : Fin n, cutSum x {v} = 2) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutSum x S}

/-- Nonnegative symmetric edge costs satisfying the triangle inequality. -/
def IsMetric {n : ℕ} (c : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ e, 0 ≤ c e) ∧ ∀ u v w : Fin n, c s(u, w) ≤ c s(u, v) + c s(v, w)

/-- Subtour-LP objective `c · x`, counting each off-diagonal unordered edge once. -/
noncomputable def lpCost {n : ℕ} (c x : Sym2 (Fin n) → ℝ) : ℝ :=
  ∑ e ∈ edgeFinset n, c e * x e

/-- Total cost of the edges traversed by a closed walk in `(⊤ : SimpleGraph (Fin n))`. -/
noncomputable def tourCost {n : ℕ} (c : Sym2 (Fin n) → ℝ) {v : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk v v) : ℝ :=
  (w.edges.map c).sum

/-! ### Section 1: Cut-Edge Incidence and Subtour-LP Dual Optimality Certificates -/

lemma mem_edgeFinset_iff {n : ℕ} {u v : Fin n} :
    s(u, v) ∈ edgeFinset n ↔ u ≠ v := by
  simp [edgeFinset, Sym2.mk_isDiag_iff]

lemma mem_cutEdges_iff {n : ℕ} (S : Finset (Fin n)) {u v : Fin n} :
    s(u, v) ∈ cutEdges S ↔ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [cutEdges, mem_filter, mem_univ, true_and, mem_compl, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

lemma cutEdges_subset_edgeFinset {n : ℕ} (S : Finset (Fin n)) :
    cutEdges S ⊆ edgeFinset n := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cutEdges_iff] at he
    rw [mem_edgeFinset_iff]
    intro h
    subst h
    rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact hv hu

lemma mem_cutEdges_singleton_iff {n : ℕ} (w : Fin n) {u v : Fin n} (huv : u ≠ v) :
    s(u, v) ∈ cutEdges ({w} : Finset (Fin n)) ↔ (w = u ∨ w = v) := by
  rw [mem_cutEdges_iff]
  simp only [mem_singleton]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, huv.symm⟩
    · exact Or.inr ⟨rfl, huv⟩

lemma sum_singleton_cut_potentials {n : ℕ} (π : Fin n → ℝ) {e : Sym2 (Fin n)}
    (he : e ∈ edgeFinset n) :
    (∑ w : Fin n, if e ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) =
      Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mem_edgeFinset_iff.mp he
    have hcongr :
        (∑ w : Fin n, if s(u, v) ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) =
          ∑ w : Fin n, if (w = u ∨ w = v) then π w else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [mem_cutEdges_singleton_iff w huv]
    rw [hcongr]
    have hpair : (Finset.univ.filter fun w : Fin n => w = u ∨ w = v) = {u, v} := by
      ext w; simp
    rw [← Finset.sum_filter, hpair, Finset.sum_pair huv]
    rfl

/-- Subtour-LP dual lower-bound certificate:
if node potentials `π : Fin n → ℝ` and nonnegative proper-cut potentials `(S i, Y i)` (`i ∈ s`)
satisfy `π u + π v + ∑_{i ∈ s : s(u,v) ∈ δ(S_i)} Y_i ≤ c(u, v)` on every off-diagonal edge,
then every feasible subtour-LP point `y ∈ subtourLP n` has objective at least
`2 * ∑_u π_u + 2 * ∑_{i ∈ s} Y_i`. -/
theorem lpCost_ge_of_dualPotentials {n : ℕ} {ι : Type*} (c : Sym2 (Fin n) → ℝ)
    (π : Fin n → ℝ) (s : Finset ι) (S : ι → Finset (Fin n)) (Y : ι → ℝ)
    (hY_nonneg : ∀ i ∈ s, 0 ≤ Y i)
    (hS_nonempty : ∀ i ∈ s, (S i).Nonempty)
    (hS_ne_univ : ∀ i ∈ s, S i ≠ Finset.univ)
    (hDual : ∀ u v : Fin n, u ≠ v →
      π u + π v + (∑ i ∈ s, if s(u, v) ∈ cutEdges (S i) then Y i else 0) ≤ c s(u, v))
    {y : Sym2 (Fin n) → ℝ} (hy : y ∈ subtourLP n) :
    2 * (∑ u : Fin n, π u) + 2 * (∑ i ∈ s, Y i) ≤ lpCost c y := by
  rcases hy with ⟨hy_nonneg, hy_deg, hy_cut⟩
  let dualEdge : Sym2 (Fin n) → ℝ := fun e =>
    (∑ w : Fin n, if e ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) +
      (∑ i ∈ s, if e ∈ cutEdges (S i) then Y i else 0)
  have hEdgeLe : ∀ e ∈ edgeFinset n, dualEdge e * y e ≤ c e * y e := by
    intro e he
    have h1 : dualEdge e ≤ c e := by
      dsimp only [dualEdge]
      rw [sum_singleton_cut_potentials π he]
      induction e using Sym2.ind with
      | _ u v =>
        exact hDual u v (mem_edgeFinset_iff.mp he)
    exact mul_le_mul_of_nonneg_right h1 (hy_nonneg e)
  have hSumLe : ∑ e ∈ edgeFinset n, dualEdge e * y e ≤ lpCost c y :=
    Finset.sum_le_sum hEdgeLe
  have hNodeFubini :
      (∑ e ∈ edgeFinset n,
          (∑ w : Fin n, if e ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) * y e) =
        2 * (∑ w : Fin n, π w) := by
    calc
      (∑ e ∈ edgeFinset n,
          (∑ w : Fin n, if e ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) * y e)
          = ∑ e ∈ edgeFinset n, ∑ w : Fin n,
              (if e ∈ cutEdges ({w} : Finset (Fin n)) then π w * y e else 0) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs <;> ring
      _ = ∑ w : Fin n, ∑ e ∈ edgeFinset n,
            (if e ∈ cutEdges ({w} : Finset (Fin n)) then π w * y e else 0) :=
          Finset.sum_comm
      _ = ∑ w : Fin n, π w * cutSum y {w} := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter]
          have hsub : (edgeFinset n).filter (fun e => e ∈ cutEdges ({w} : Finset (Fin n))) =
              cutEdges ({w} : Finset (Fin n)) := by
            ext e
            simp only [mem_filter, and_iff_right_iff_imp]
            exact fun h => cutEdges_subset_edgeFinset _ h
          rw [hsub, cutSum, Finset.mul_sum]
      _ = 2 * (∑ w : Fin n, π w) := by
          simp only [hy_deg, mul_comm _ (2 : ℝ), ← Finset.mul_sum]
  have hCutFubini :
      2 * (∑ i ∈ s, Y i) ≤
        ∑ e ∈ edgeFinset n, (∑ i ∈ s, if e ∈ cutEdges (S i) then Y i else 0) * y e := by
    have hEq :
        (∑ e ∈ edgeFinset n, (∑ i ∈ s, if e ∈ cutEdges (S i) then Y i else 0) * y e) =
          ∑ i ∈ s, Y i * cutSum y (S i) := by
      calc
        (∑ e ∈ edgeFinset n, (∑ i ∈ s, if e ∈ cutEdges (S i) then Y i else 0) * y e)
            = ∑ e ∈ edgeFinset n, ∑ i ∈ s,
                (if e ∈ cutEdges (S i) then Y i * y e else 0) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
        _ = ∑ i ∈ s, ∑ e ∈ edgeFinset n,
              (if e ∈ cutEdges (S i) then Y i * y e else 0) :=
            Finset.sum_comm
        _ = ∑ i ∈ s, Y i * cutSum y (S i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter]
            have hsub : (edgeFinset n).filter (fun e => e ∈ cutEdges (S i)) = cutEdges (S i) := by
              ext e
              simp only [mem_filter, and_iff_right_iff_imp]
              exact fun h => cutEdges_subset_edgeFinset _ h
            rw [hsub, cutSum, Finset.mul_sum]
    rw [hEq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hc2 : 2 ≤ cutSum y (S i) := hy_cut (S i) (hS_nonempty i hi) (hS_ne_univ i hi)
    have hYi : 0 ≤ Y i := hY_nonneg i hi
    nlinarith
  have hSplit :
      (∑ e ∈ edgeFinset n, dualEdge e * y e) =
        (∑ e ∈ edgeFinset n,
            (∑ w : Fin n, if e ∈ cutEdges ({w} : Finset (Fin n)) then π w else 0) * y e) +
          (∑ e ∈ edgeFinset n, (∑ i ∈ s, if e ∈ cutEdges (S i) then Y i else 0) * y e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [dualEdge]
    ring
  linarith

/-! ### Section 2: Walk Edge Multiplicities and Primal Tour-Distribution Upper Bounds -/

/-- Number of times a closed walk `w` traverses an unordered edge `e`. -/
def walkEdgeCount {n : ℕ} {v : Fin n} (w : (⊤ : SimpleGraph (Fin n)).Walk v v)
    (e : Sym2 (Fin n)) : ℕ :=
  w.edges.count e

lemma walk_edges_subset_edgeFinset {n : ℕ} {u v : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    ∀ e ∈ w.edges, e ∈ edgeFinset n := by
  induction w with
  | nil => simp
  | @cons a b c hab rest ih =>
    intro e he
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact mem_edgeFinset_iff.mpr ((SimpleGraph.top_adj a b).mp hab)
    · exact ih e hrest

lemma list_map_sum_eq_finset_count {α : Type*} [DecidableEq α] (f : α → ℝ)
    (S : Finset α) (L : List α) (hL : ∀ a ∈ L, a ∈ S) :
    (L.map f).sum = ∑ e ∈ S, f e * (L.count e : ℝ) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : a ∈ S := hL a List.mem_cons_self
    have htl : ∀ b ∈ tl, b ∈ S := fun b hb => hL b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons, ih htl]
    have hsplit :
        (∑ e ∈ S, f e * ((a :: tl).count e : ℝ)) =
          f a + ∑ e ∈ S, f e * (tl.count e : ℝ) := by
      have hterm :
          (∑ e ∈ S, f e * ((a :: tl).count e : ℝ)) =
            ∑ e ∈ S, (f e * (tl.count e : ℝ) + if e = a then f a else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hea : e = a
        · subst hea
          simp [List.count_cons_self]
          ring
        · have hne : a ≠ e := Ne.symm hea
          simp [List.count_cons_of_ne hne, hea]
      rw [hterm, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', ha, add_comm]
    linarith

lemma tourCost_eq_sum_walkEdgeCount {n : ℕ} (c : Sym2 (Fin n) → ℝ) {v : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk v v) :
    tourCost c w = ∑ e ∈ edgeFinset n, c e * (walkEdgeCount w e : ℝ) :=
  list_map_sum_eq_finset_count c (edgeFinset n) w.edges (walk_edges_subset_edgeFinset w)

/-- Primal tour convex-combination upper bound:
if a nonempty weighted family of Hamiltonian cycles `(w i)` (`i ∈ s`, weights `α i ≥ 0` with
`∑_{i ∈ s} α i > 0`) has total weighted edge load at most `γ * (∑ α_i) * x e` on every
off-diagonal edge `e ∈ edgeFinset n`, then for every cost function `c` that is nonnegative on
off-diagonal edges (in particular every metric `IsMetric c`), at least one cycle `w i` (`i ∈ s`)
satisfies `tourCost c (w i) ≤ γ * lpCost c x`. -/
theorem exists_tour_le_of_weighted_family {n : ℕ} {ι : Type*}
    {s : Finset ι}
    (α : ι → ℝ) (hα_nonneg : ∀ i ∈ s, 0 ≤ α i) (hα_pos : 0 < ∑ i ∈ s, α i)
    (v : ι → Fin n) (w : (i : ι) → (⊤ : SimpleGraph (Fin n)).Walk (v i) (v i))
    (hw : ∀ i ∈ s, (w i).IsHamiltonianCycle)
    (x : Sym2 (Fin n) → ℝ) (γ : ℝ)
    (hLoad : ∀ e ∈ edgeFinset n,
      (∑ i ∈ s, α i * (walkEdgeCount (w i) e : ℝ)) ≤ γ * (∑ i ∈ s, α i) * x e)
    (c : Sym2 (Fin n) → ℝ) (hc : ∀ e ∈ edgeFinset n, 0 ≤ c e) :
    ∃ i ∈ s, (w i).IsHamiltonianCycle ∧ tourCost c (w i) ≤ γ * lpCost c x := by
  set W : ℝ := ∑ i ∈ s, α i
  have hAvg : (∑ i ∈ s, α i * tourCost c (w i)) ≤ W * (γ * lpCost c x) := by
    calc
      (∑ i ∈ s, α i * tourCost c (w i))
          = ∑ i ∈ s, ∑ e ∈ edgeFinset n, α i * (c e * (walkEdgeCount (w i) e : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [tourCost_eq_sum_walkEdgeCount, Finset.mul_sum]
      _ = ∑ e ∈ edgeFinset n, c e * (∑ i ∈ s, α i * (walkEdgeCount (w i) e : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ e ∈ edgeFinset n, c e * (γ * W * x e) := by
            refine Finset.sum_le_sum fun e he => ?_
            exact mul_le_mul_of_nonneg_left (hLoad e he) (hc e he)
      _ = W * (γ * lpCost c x) := by
            rw [lpCost]
            have hpull :
                ∑ e ∈ edgeFinset n, c e * (γ * W * x e) =
                  (W * γ) * ∑ e ∈ edgeFinset n, c e * x e := by
              trans (∑ e ∈ edgeFinset n, (W * γ) * (c e * x e))
              · exact Finset.sum_congr rfl fun e _ => by ring
              · exact (Finset.mul_sum _ _ _).symm
            linarith
  by_contra hNo
  have hNo' : ∀ i ∈ s, γ * lpCost c x < tourCost c (w i) := by
    intro i hi
    by_contra hle
    exact hNo ⟨i, hi, hw i hi, not_lt.mp hle⟩
  have hStrict : W * (γ * lpCost c x) < ∑ i ∈ s, α i * tourCost c (w i) := by
    have hLhs : W * (γ * lpCost c x) = ∑ i ∈ s, α i * (γ * lpCost c x) := by
      rw [← Finset.sum_mul]
    rw [hLhs]
    have hExPos : ∃ i ∈ s, 0 < α i := by
      by_contra hAllZero
      have hZero : W ≤ 0 :=
        Finset.sum_nonpos fun i hi => not_lt.mp fun hpos => hAllZero ⟨i, hi, hpos⟩
      linarith
    rcases hExPos with ⟨i₀, hi₀, hα₀⟩
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hNo' i hi)) (hα_nonneg i hi)
    · exact mul_lt_mul_of_pos_left (hNo' i₀ hi₀) hα₀
  linarith

end TruthMines.MetricTSPFourThirds
