module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Scalar parts of the universal and diagonal direction bounds -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The two universal witnesses jointly give the normalized lower
envelope one half, including when either witness changes sign. -/
theorem half_le_of_direction_witnesses {n s z u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hw₁ : s-z ≤ n) (hw₂ : 1+(z-s)*u ≤ n) :
    1/2 ≤ n := by
  by_cases h : z ≤ s
  · have hp := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu')
    nlinarith [hp]
  · have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hu
    nlinarith only [hw₂,hp]

/-- The two nonprincipal base evaluations of the second universal
witness are bounded by the opposite apex evaluation. -/
theorem base_pair_eval_le_apex_eval {β li lj lk q r u : ℝ}
    (hmin : 0 < min lj lk)
    (hβ : β ≤ li + min lj lk)
    (hβj : lj ≤ β)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : u ≤ 1)
    (hpos : 0 ≤ β) (hbalance : β*u = li+lj*q+lk*r) :
    q+r ≤ 1 ∧ q+r ≤ u := by
  have hmj := mul_le_mul_of_nonneg_right (min_le_left lj lk) hq
  have hmk := mul_le_mul_of_nonneg_right (min_le_right lj lk) hr
  have hβu : β*u ≤ β := by simpa using mul_le_mul_of_nonneg_left hu hpos
  have hsum : q+r ≤ 1 := by
    by_contra! h
    have hprod := mul_pos hmin (sub_pos.mpr h)
    nlinarith only [hprod,hmj,hmk,hβu,hbalance,hβ]
  have hβ₀ : 0 < β := hmin.trans_le ((min_le_left lj lk).trans hβj)
  have hd₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left lj lk) β) hq
  have hd₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right lj lk) β) hr
  have hd₃ := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr ((min_le_left lj lk).trans hβj))
  have hlast : β*(q+r) ≤ β*u := by nlinarith only [hd₁,hd₂,hd₃,hβ,hbalance]
  exact ⟨hsum, le_of_mul_le_mul_left hlast hβ₀⟩

/-- At least one of the two diagonal witnesses has total loss no greater
than epsilon divided by the sum of the larger base weights. -/
theorem diagonal_loss_alternative {α β l L eps fh fv gh gv : ℝ}
    (hl : 0 < l) (hL : 0 < L)
    (hla : l ≤ α) (hLb : L ≤ β)
    (ha : α+β = 1) (he : eps+l+L = 1)
    (hf : 0 ≤ fv) (hg : 0 ≤ gv)
    (hf' : l*fh + α*fv ≤ α-L) (hg' : L*gh+β*gv ≤ β-l) :
    fh+fv ≤ eps/(1-eps) ∨ gh+gv ≤ eps/(1-eps) := by
  by_contra! h
  obtain ⟨hleft,hright⟩ := h
  have hden : 0 < 1-eps := by linarith
  have hf'' := mul_le_mul_of_nonneg_right hla hf
  have hg'' := mul_le_mul_of_nonneg_right hLb hg
  have hsum : l*(fh+fv)+L*(gh+gv) ≤ eps := by nlinarith only [hf',hg',hf'',hg'',ha,he]
  have hlw := mul_lt_mul_of_pos_left hleft hl
  have hLw := mul_lt_mul_of_pos_left hright hL
  have hsum' : eps < l*(fh+fv)+L*(gh+gv) := by
    have he' : l+L = 1-eps := by linarith
    calc
      eps = (l+L)*(eps/(1-eps)) := by rw [he', mul_comm, div_mul_cancel₀ _ hden.ne']
      _ < _ := by rw [add_mul]; exact add_lt_add hlw hLw
  exact (not_lt_of_ge hsum) hsum'

end TruthMines.FewDistances.ThreeDistance64
