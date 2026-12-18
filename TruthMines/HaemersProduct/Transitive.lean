module

public import TruthMines.HaemersProduct.Fibres
import Mathlib.Tactic.Linarith

/-! Hedetniemi's identity for the complementary fractional Haemers
bound over any field, on all pairs of vertex-transitive graphs. -/

@[expose] public noncomputable section

open scoped Classical
open Module Submodule Finset
namespace TruthMines.HaemersProduct
open MycielskiHaemers

variable {V W D N : Type} {K : Type*} [Field K]
  {G : SimpleGraph V} {H : SimpleGraph W}
  [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]

omit [Nonempty V] in
theorem closure_lower : bound G K ≤ bound G (AlgebraicClosure K) := by
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨A, B, _, _, _, ha, ⟨R⟩, rfl⟩
  exact bound_le_closure R ha

omit [Nonempty V] in
theorem has_edge (h : 1 < bound G K) : ∃ u v, G.Adj u v := by
  by_contra! hne
  let R : Rep G K Unit Unit := {
    X := fun _ => 1
    Y := fun _ => 1
    self := fun _ => Matrix.one_mul _
    edge := fun e => (hne _ _ e).elim }
  exact h.not_ge (by simpa using R.bound_le Fintype.card_pos)

variable [Fintype D] [Fintype N] [DecidableEq D] [DecidableEq N]

omit [Fintype V] [Nonempty V] in
theorem edge_cost (P : Rep G K D N) {u v : V} (h : G.Adj u v) :
    2 * Fintype.card D ≤ Fintype.card N := by
  have he := finrank_mono (edge_le P h)
  rw [(diagonal P v).1] at he
  have := (diagonal P u).2.1
  omega

theorem transitive_estimate [Infinite K] (hG : TransitiveOnVertices G)
    (hH : TransitiveOnVertices H) {t : ℝ} (ht : 2 ≤ t)
    (hg : t ≤ bound G K) (hh : t ≤ bound H K) (P : Rep (categorical G H) K D N) :
    t * Fintype.card D ≤ Fintype.card N := by
  let : Finite (G ≃g G) := DFunLike.finite _
  let : Finite (H ≃g H) := DFunLike.finite _
  let := Fintype.ofFinite (G ≃g G)
  let := Fintype.ofFinite (H ≃g H)
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  let A (i : V) (j : W) := excess t (columns P (i,j)) (middle P i j)
  let B (i : V) (j : W) := excess t (middle P i j) (nullspace P (i,j))
  have ha (j : W) : ∑ σ : G ≃g G, A (σ u) j ≤ 0 :=
    expansion hG hg (fun i => columns P (i,j)) (fun i => middle P i j)
      (fun e => first_edge P e j) u
  have hb (i : V) : ∑ τ : H ≃g H, B i (τ w) ≤ 0 :=
    expansion hH hh (middle P i) (fun j => nullspace P (i,j))
      (fun e => second_edge P i e) w
  have nonpos : ∑ σ : G ≃g G, ∑ τ : H ≃g H, (A (σ u) (τ w) + B (σ u) (τ w)) ≤ 0 := by
    simp only [sum_add_distrib]
    apply add_nonpos
    · rw [sum_comm]
      exact sum_nonpos fun τ _ => ha (τ w)
    · exact sum_nonpos fun σ _ => hb (σ u)
  by_contra! hlt
  apply nonpos.not_gt
  refine sum_pos (fun σ _ => sum_pos (fun τ _ => ?_) univ_nonempty) univ_nonempty
  exact (sub_pos.mpr hlt).trans_le (cell P (σ u,τ w) _ ht)

/-- Both factors are vertex-transitive. There is no restriction on
the field or on the clique numbers. -/
theorem transitive_product (G : SimpleGraph V) (H : SimpleGraph W) (K : Type*) [Field K]
    (hG : TransitiveOnVertices G) (hH : TransitiveOnVertices H) :
    bound (categorical G H) K = min (bound G K) (bound H K) := by
  refine le_antisymm (le_min (mono K Prod.fst fun e => e.1) (mono K Prod.snd fun e => e.2)) ?_
  let t := min (bound G K) (bound H K)
  by_cases h : t ≤ 1
  · exact h.trans (one_le_bound _ _)
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨D, N, _, _, _, hd, ⟨P⟩, rfl⟩
  change t ≤ _
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < Fintype.card D)).mpr
  rcases le_total 2 t with ht | ht
  · exact transitive_estimate hG hH ht ((min_le_left _ _).trans closure_lower)
      ((min_le_right _ _).trans closure_lower) (P.map (algebraMap K (AlgebraicClosure K)))
  obtain ⟨u, v, e⟩ := has_edge ((lt_of_not_ge h).trans_le (min_le_left _ _))
  obtain ⟨w, z, f⟩ := has_edge ((lt_of_not_ge h).trans_le (min_le_right _ _))
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (Fintype.card D : ℝ))).trans ?_
  exact_mod_cast edge_cost P (u := (u,w)) (v := (v,z)) ⟨e, f⟩

end TruthMines.HaemersProduct
