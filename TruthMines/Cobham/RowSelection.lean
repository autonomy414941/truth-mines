module

public import TruthMines.Cobham.Thresholds
public import TruthMines.Cobham.RelativeRank
import TruthMines.Core.NumberTheory.Transcendence.Shared.Rank
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy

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
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K L I J R : Type} [Field K] [Field L] [Algebra K L]
  [Fintype I] [Fintype J] [Nonempty J] [Fintype R]

private theorem select_rows (v : R → J → L) (w : R → ℝ)
    (h : ∃ f : J → R, LinearIndependent L (v ∘ f)) :
    ∃ f : J → R, LinearIndependent L (v ∘ f) ∧
      ∀ r i, w i ≤ r → v i ∈ Submodule.span L
        (Set.range fun j : { j // w (f j) ≤ r } => v (f j)) := by
  let s := univ.filter (fun f : J → R => LinearIndependent L (v ∘ f))
  have hs : s.Nonempty := by
    obtain ⟨f,hf⟩ := h
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,hmin⟩ := s.exists_min_image (fun f => ∑ j : J, w (f j)) hs
  have hi := (mem_filter.mp hf).2
  let B := basisOfLinearIndependentOfCardEqFinrank hi (finrank_pi L).symm
  have he : ⇑B = v ∘ f := by simp [B]
  refine ⟨f,hi,fun r i hw => ?_⟩
  rw [← B.sum_repr (v i)]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hc : B.repr (v i) j = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  have hx : update f j i ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [comp_update, ← he]
    exact Tests.update_li B hc
  have hle := hmin _ hx
  rw [Tests.sum_apply_update, le_add_iff_nonneg_left] at hle
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨j, (sub_nonneg.mp hle).trans hw⟩, rfl⟩)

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
  obtain ⟨f,hf,hspan⟩ := select_rows (rows M) w
    ⟨Sum.inl,(Pi.basisFun L J).linearIndependent⟩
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
