module

public import TruthMines.Results.Cobham.Thresholds
public import TruthMines.Results.Cobham.RelativeRank
import TruthMines.Core.NumberTheory.Transcendence.Shared.Rank
import TruthMines.Core.LinearAlgebra.GreedyBasis

/-!
# Selecting rows at different scales

Retain some coordinate forms and some auxiliary rows. At threshold r,
discard the coordinates of weight at most r, and test the active
auxiliary rows for independence over the smaller field on the remaining
coordinates. A single basis works at every threshold.
-/

public section
noncomputable section

namespace TruthMines.Cobham

open Module Finset Function
open scoped Classical

variable {K L I J : Type} [Field K] [Field L] [Algebra K L]
  [Fintype I] [Fintype J]

/-- The coordinate rows together with the proposed additional rows. -/
@[expose] def rows (M : I → J → L) : J ⊕ I → J → L :=
  Sum.elim (Pi.basisFun L J) M

/-- Auxiliary rows can become active at distinct thresholds. The coefficient
space controls the maximum rank loss on extending scalars. -/
theorem row_selection (U : Submodule K L) [Module.Finite K U] (M : I → J → L)
    (hU : ∀ i j, M i j ∈ U) (e : J → ℝ) (u : I → ℝ) (a c : ℝ)
    (hi : ∀ r, LinearIndependent K
      (fun i : {i // u i - a ≤ r ∧ r < u i - c} =>
        fun j : {j // r < e j} => M i j)) :
    ∃ f : J → J ⊕ I, LinearIndependent L (rows M ∘ f) ∧
      Fintype.card I * (a-c) ≤ finrank K U *
        ((∑ j, e j) - ∑ j, Sum.elim e (fun i => u i - a) (f j)) := by
  let w := Sum.elim e (fun i => u i - a)
  have htop : Submodule.span L (Set.range (rows M)) = ⊤ := by
    refine top_unique ?_
    rw [← (Pi.basisFun L J).span_eq]
    exact Submodule.span_mono fun _ ⟨j,hj⟩ => ⟨.inl j,hj⟩
  obtain ⟨f,hf,hspan⟩ := Core.greedy_basis (rows M) w (K := L) (J := J)
    (by rw [htop,finrank_top,finrank_pi])
  refine ⟨f,hf,total_gain (finrank K U) (w ∘ f) e u a c fun r => ?_⟩
  let X := {i // u i - a ≤ r ∧ r < u i - c}
  let Y := {j // r < e j}
  let Z := {j // e j ≤ r}
  let B := {j // w (f j) ≤ r}
  let g := LinearMap.funLeft L L (Subtype.val : Y → J)
  let W := Submodule.span L (Set.range fun j : B => rows M (f j))
  let N : Matrix X Y L := Matrix.of fun i j => M i j
  have hmap : Submodule.span L (Set.range N.row) ≤ W.map g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨M i, hspan r (.inr i) i.property.1, rfl⟩
  have hk : Submodule.span L (Set.range ((Pi.basisFun L J) ∘ (Subtype.val : Z → J))) ≤
      W ⊓ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨hspan r (.inl j) j.property, LinearMap.mem_ker.mpr ?_⟩
    funext k
    change Pi.basisFun L J j.val k.val = 0
    rw [Pi.basisFun_apply, Pi.single_eq_of_ne]
    exact fun h => (j.property.trans_lt k.property).ne (congrArg e h.symm)
  have h1 := (relative_rank U N (fun i j => hU i j) (hi r)).trans
    (Nat.mul_le_mul_left _ (Submodule.finrank_mono hmap))
  have h2 := Submodule.finrank_mono hk
  rw [finrank_span_eq_card ((Pi.basisFun L J).linearIndependent.comp _ Subtype.val_injective)] at h2
  have h3 : finrank L W ≤ Fintype.card B := finrank_range_le_card _
  have ht := (g.finrank_map_add_finrank_inf_ker W).le.trans h3
  have h4 : finrank K U * Fintype.card Z + Fintype.card X ≤ finrank K U * Fintype.card B := by
    rw [add_comm]
    apply (Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)).trans
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ ht
  simp only [X, Z, B, Fintype.card_subtype] at h4
  exact h4

end TruthMines.Cobham
