/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpCalabiProfile.Window
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpCalabiProfile
noncomputable section

/-- The affine tangent to a positive concave function is positive throughout
the domain. The proof uses no boundary values at the two missing ends. -/
private theorem tangent {r : ℝ} (hr : 0 ≤ r) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (ray r)) (hpos : ∀ x ∈ ray r, 0 < y x)
    (hneg : ∀ x ∈ ray r, deriv (deriv y) x ≤ 0)
    {c x : ℝ} (hc : c ∈ ray r) (hx : x ∈ ray r) :
    0 < y x - (x - c) * deriv y x := by
  let g (t : ℝ) := y t - (t - c) * deriv y t
  let d (t : ℝ) := -(t - c) * deriv (deriv y) t
  have hd (t : ℝ) (ht : t ∈ ray r) : HasDerivAt g (d t) t := by
    have ht' := hy.contDiffAt ((ray_open r).mem_nhds ht)
    have h₁ : ContDiffAt ℝ 1 (deriv y) t := ht'.derivWithin (by norm_num)
    convert (ht'.differentiableAt (by norm_num)).hasDerivAt.sub
      (((hasDerivAt_id' t).sub_const c).mul (h₁.differentiableAt one_ne_zero).hasDerivAt)
      using 1
    unfold d; ring
  have hm : g c ≤ g x := by
    rcases le_total c x with h | h
    · have hs := ray_between hr hc hx
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f := g) (f' := d) (convex_Icc c x)
        (fun _ ht => (hd _ (hs ht)).continuousAt.continuousWithinAt)
        (fun _ ht => (hd _ (hs (interior_subset ht))).hasDerivWithinAt)
        _ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
      intro t ht
      have ht' : t ∈ Icc c x := interior_subset ht
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.2 ht'.1)) (hneg t (hs ht'))
    · have hs := ray_between hr hx hc
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f := g) (f' := d) (convex_Icc x c)
        (fun _ ht => (hd _ (hs ht)).continuousAt.continuousWithinAt)
        (fun _ ht => (hd _ (hs (interior_subset ht))).hasDerivWithinAt)
        _ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
      intro t ht
      have ht' : t ∈ Icc x c := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (sub_nonpos.2 ht'.2)) (hneg t (hs ht'))
  exact lt_of_lt_of_le (show 0 < g c by simpa [g] using hpos c hc) hm

/-- A regular scalar expansion and its two endpoint comparisons. -/
structure Expansion (r : ℝ) (K : ℝ → ℝ) where
  z : ℝ → ℝ
  regular : ContDiffOn ℝ 1 z (ray r)
  focus : ∀ x ∈ ray r, deriv z x + z x ^ 2 + K x ≤ 0
  left : ∀ x ∈ ray r, x * z x ≤ 1
  right : ∀ x ∈ ray r, -r ≤ (1 - r * x) * z x

theorem expansion_exists {r : ℝ} (hr : 0 ≤ r) {K : ℝ → ℝ} (hK : Admissible r K) :
    Nonempty (Expansion r K) := by
  obtain ⟨_,hn,y,hy,h⟩ := hK
  have hp (x : ℝ) (hx : x ∈ ray r) := (h x hx).1
  have h₂ (x : ℝ) (hx : x ∈ ray r) : deriv (deriv y) x ≤ 0 := by
    linarith [(h x hx).2, mul_nonneg (hn x hx) (hp x hx).le]
  let z (t : ℝ) := deriv y t / y t
  have hz (x c : ℝ) (hx : x ∈ ray r) (hc : c ∈ ray r) : (x - c) * z x < 1 := by
    unfold z
    rw [← mul_div_assoc, div_lt_iff₀ (hp x hx)]
    linarith [tangent hr hy hp h₂ hc hx]
  have dy : ContDiffOn ℝ 1 (deriv y) (ray r) :=
    hy.deriv_of_isOpen (ray_open r) (by norm_num)
  refine ⟨⟨z, dy.div (hy.of_le (by norm_num)) (fun x hx => (hp x hx).ne'), ?_, ?_, ?_⟩⟩
  · intro x hx
    have u := (ray_open r).mem_nhds hx
    have h₀ := (hy.contDiffAt u).differentiableAt (by norm_num)
    have h₁ := (dy.contDiffAt u).differentiableAt one_ne_zero
    have hxp := hp x hx
    have hd := (h₁.hasDerivAt.div h₀.hasDerivAt hxp.ne').deriv
    change deriv (deriv y / y) x + (deriv y x / y x) ^ 2 + K x ≤ 0
    rw [hd]
    field_simp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (h x hx).2 hxp.le]
  · intro x hx
    by_contra! he
    have hz' : 0 < z x := pos_of_mul_pos_right (zero_lt_one.trans he) hx.1.le
    have hc : x - 1 / z x ∈ ray r := by
      refine ⟨sub_pos.2 ((div_lt_iff₀ hz').2 he), ?_⟩
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hr).trans_lt hx.2
    have hi := hz x _ hx hc
    rw [sub_sub_cancel, div_mul_cancel₀ _ hz'.ne'] at hi
    exact lt_irrefl _ hi
  · intro x hx
    by_contra! he
    have hz' : z x < 0 := neg_of_mul_neg_right
      (he.trans_le (neg_nonpos.2 hr)) (sub_pos.mpr hx.2).le
    have hc : x - 1 / z x ∈ ray r := by
      refine ⟨sub_pos.2 ((div_neg_of_pos_of_neg one_pos hz').trans hx.1), ?_⟩
      rw [mul_sub, ← mul_div_assoc, mul_one, sub_lt_comm, lt_div_iff_of_neg hz']
      linarith
    have hi := hz x _ hx hc
    rw [sub_sub_cancel, div_mul_cancel₀ _ hz'.ne] at hi
    exact lt_irrefl _ hi

end
end TruthMines.Results.SharpCalabiProfile
