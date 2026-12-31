/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-!
# Rectangular contour integration and Laurent line shifts

The common finite rectangular boundary integral and Laurent line-shift proof
used by the existing smoothed Perron and Newman contour arguments. Mathlib's
Cauchy rectangle theorem proves the holomorphic part; explicit primitives
cancel higher poles, and the actual inverse integral along a vertical
segment and its arctangent limits treat the simple pole.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Analysis.ContourShift.Rectangle

open Filter Finset Function MeasureTheory intervalIntegral Set Topology
open scoped Classical Real Interval BigOperators

/-- Oriented boundary integral along the four sides (counterclockwise when
`a ≤ b` and `0 ≤ T`). -/
def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I))

/-- The unoriented border of the rectangle with real sides a,b and imaginary sides -T,T. -/
def rectBorder (a b T : ℝ) : Set ℂ :=
  {z : ℂ | (z.re ∈ uIcc a b ∧ (z.im = -T ∨ z.im = T)) ∨
    ((z.re = a ∨ z.re = b) ∧ z.im ∈ uIcc (-T) T)}

lemma rectBorder_subset_uIcc {a b T : ℝ} :
    rectBorder a b T ⊆ Set.uIcc a b ×ℂ Set.uIcc (-T) T := by
  intro z hz
  rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
  · exact ⟨hre, him ▸ Set.left_mem_uIcc⟩
  · exact ⟨hre, him ▸ Set.right_mem_uIcc⟩
  · exact ⟨hre ▸ Set.left_mem_uIcc, him⟩
  · exact ⟨hre ▸ Set.right_mem_uIcc, him⟩

lemma not_mem_rectBorder_of_real {a b c T : ℝ}
    (hac : a < c) (hcb : c < b) (hT : 0 < T) :
    (c : ℂ) ∉ rectBorder a b T := by
  intro hmem
  rcases hmem with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
  · simp at him; linarith
  · simp at him; linarith
  · simp at hre; linarith
  · simp at hre; linarith

lemma rectBoundary_eq_zero_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    {a b T : ℝ}
    (hsub : uIcc a b ×ℂ uIcc (-T) T ⊆ U) (hf : DifferentiableOn ℂ f U) :
    rectBoundary f a b T = 0 := by
  let z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hrect : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    rw [hz_re, hw_re, hz_im, hw_im]
    exact hf.mono hsub
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hrect
  simpa only [rectBoundary, hz_re, hz_im, hw_re, hw_im] using h0

private lemma continuousOn_horiz_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) (uIcc a b) ∧
      ContinuousOn (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * Complex.I)) (uIcc a b) := by
  have h1 : Continuous (fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have h2 : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine ⟨hf.comp h1.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩),
    hf.comp h2.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)⟩

private lemma continuousOn_vert_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) ∧
      ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) := by
  have h1 : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h2 : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ⟨hf.comp h1.continuousOn (fun y hy => Or.inr ⟨Or.inl (by simp), by simpa using hy⟩),
    hf.comp h2.continuousOn (fun y hy => Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)⟩

lemma rectBoundary_congr {f g : ℂ → ℂ} {a b T : ℝ}
    (heq : ∀ z ∈ rectBorder a b T, f z = g z) :
    rectBoundary f a b T = rectBoundary g a b T := by
  unfold rectBoundary
  have hb1 : ∀ x ∈ uIcc a b,
      f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) = g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have hb2 : ∀ x ∈ uIcc a b,
      f ((x : ℂ) + (T : ℂ) * Complex.I) = g ((x : ℂ) + (T : ℂ) * Complex.I) :=
    fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hv1 : ∀ y ∈ uIcc (-T) T,
      f ((b : ℂ) + (y : ℂ) * Complex.I) = g ((b : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => heq _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
  have hv2 : ∀ y ∈ uIcc (-T) T,
      f ((a : ℂ) + (y : ℂ) * Complex.I) = g ((a : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => heq _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
  rw [intervalIntegral.integral_congr hb1, intervalIntegral.integral_congr hb2,
    intervalIntegral.integral_congr hv1, intervalIntegral.integral_congr hv2]

lemma rectBoundary_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) (hg : ContinuousOn g (rectBorder a b T)) :
    rectBoundary (fun z => f z + g z) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  obtain ⟨hfh1, hfh2⟩ := continuousOn_horiz_of_rectBorder hf
  obtain ⟨hgh1, hgh2⟩ := continuousOn_horiz_of_rectBorder hg
  obtain ⟨hfv1, hfv2⟩ := continuousOn_vert_of_rectBorder hf
  obtain ⟨hgv1, hgv2⟩ := continuousOn_vert_of_rectBorder hg
  unfold rectBoundary
  rw [intervalIntegral.integral_add hfh1.intervalIntegrable hgh1.intervalIntegrable,
    intervalIntegral.integral_add hfh2.intervalIntegrable hgh2.intervalIntegrable,
    intervalIntegral.integral_add hfv2.intervalIntegrable hgv2.intervalIntegrable,
    intervalIntegral.integral_add hfv1.intervalIntegrable hgv1.intervalIntegrable]
  simp only [smul_eq_mul]
  ring

lemma rectBoundary_const_mul (d : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary (fun z => d * f z) a b T = d * rectBoundary f a b T := by
  unfold rectBoundary
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private lemma rectBoundary_finset_sum {α : Type*} (S_idx : Finset α) (g : α → ℂ → ℂ)
    {a b T : ℝ} (hg : ∀ i ∈ S_idx, ContinuousOn (g i) (rectBorder a b T)) :
    rectBoundary (fun z => ∑ i ∈ S_idx, g i z) a b T =
      ∑ i ∈ S_idx, rectBoundary (g i) a b T := by
  induction S_idx using Finset.induction_on with
  | empty =>
    simp [rectBoundary]
  | insert i₀ S₀ hi₀ ih =>
    have hgi₀ : ContinuousOn (g i₀) (rectBorder a b T) :=
      hg i₀ (Finset.mem_insert_self i₀ S₀)
    have hsum : ContinuousOn (fun z => ∑ i ∈ S₀, g i z) (rectBorder a b T) :=
      continuousOn_finsetSum S₀ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfn : (fun z => ∑ i ∈ insert i₀ S₀, g i z) =
        fun z => g i₀ z + ∑ i ∈ S₀, g i z := by
      funext z; exact Finset.sum_insert hi₀
    rw [hfn, rectBoundary_add hgi₀ hsum, Finset.sum_insert hi₀,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

private lemma hasDerivAt_neg_inv_sub_pow {c : ℂ} {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hzc : z ≠ c) :
    HasDerivAt
      (fun w : ℂ => -((((k - 1 : ℕ) : ℂ))⁻¹ * ((w - c) ^ (k - 1))⁻¹))
      (((z - c) ^ k)⁻¹) z := by
  set m : ℕ := k - 1
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hu_ne : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have hpow_ne : (z - c) ^ m ≠ 0 := pow_ne_zero m hu_ne
  have h1 : HasDerivAt (fun w : ℂ => (w - c) ^ m) ((m : ℂ) * (z - c) ^ (m - 1)) z := by
    have hp : HasDerivAt (fun w : ℂ => (w - c) ^ m) ((m : ℂ) * (z - c) ^ (m - 1) * 1) z :=
      ((hasDerivAt_id' z).sub_const c).pow m
    rwa [mul_one] at hp
  have h2 : HasDerivAt (fun w : ℂ => -(((m : ℂ))⁻¹ * ((w - c) ^ m)⁻¹))
      (-((m : ℂ)⁻¹) * (-((m : ℂ) * (z - c) ^ (m - 1)) / ((z - c) ^ m) ^ 2)) z := by
    have hinv : HasDerivAt (fun w : ℂ => ((w - c) ^ m)⁻¹)
        (-((m : ℂ) * (z - c) ^ (m - 1)) / ((z - c) ^ m) ^ 2) z := h1.inv hpow_ne
    have hcm := hinv.const_mul (-((m : ℂ)⁻¹))
    have hfn : (fun w : ℂ => -((m : ℂ)⁻¹) * ((w - c) ^ m)⁻¹) =
        (fun w : ℂ => -(((m : ℂ))⁻¹ * ((w - c) ^ m)⁻¹)) := by
      funext w; ring
    rwa [hfn] at hcm
  refine h2.congr_deriv ?_
  have hpow_eq : (z - c) ^ (m - 1) * (z - c) ^ k = ((z - c) ^ m) ^ 2 := by
    rw [← pow_add, ← pow_mul, show m - 1 + k = m * 2 by omega]
  have hpowk_ne : (z - c) ^ k ≠ 0 := pow_ne_zero k hu_ne
  have hsq_ne : ((z - c) ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hpow_ne
  rw [← mul_div_assoc, inv_eq_one_div ((z - c) ^ k), div_eq_div_iff hsq_ne hpowk_ne]
  calc
    (-((m : ℂ)⁻¹) * -((m : ℂ) * (z - c) ^ (m - 1))) * (z - c) ^ k
      = ((m : ℂ)⁻¹ * (m : ℂ)) * ((z - c) ^ (m - 1) * (z - c) ^ k) := by ring
    _ = 1 * ((z - c) ^ m) ^ 2 := by rw [inv_mul_cancel₀ hm_ne, hpow_eq]

private lemma rectBoundary_sub_pow_inv_eq_zero {a b c T : ℝ}
    (hac : a < c) (hcb : c < b) (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    rectBoundary (fun z : ℂ => ((z - (c : ℂ)) ^ k)⁻¹) a b T = 0 := by
  let F (w : ℂ) : ℂ := -((((k - 1 : ℕ) : ℂ))⁻¹ * ((w - (c : ℂ)) ^ (k - 1))⁻¹)
  have hnot := not_mem_rectBorder_of_real hac hcb hT
  have hcont_f : ContinuousOn (fun z : ℂ => ((z - (c : ℂ)) ^ k)⁻¹) (rectBorder a b T) := by
    refine (((continuous_id'.sub continuous_const).pow k).continuousOn).inv₀ fun z hz => ?_
    refine pow_ne_zero k (sub_ne_zero.mpr fun hEq => hnot ?_)
    change z = (c : ℂ) at hEq
    rwa [← hEq]
  obtain ⟨hch1, hch2⟩ := continuousOn_horiz_of_rectBorder hcont_f
  obtain ⟨hcv1, hcv2⟩ := continuousOn_vert_of_rectBorder hcont_f
  have hbot :
      (∫ x : ℝ in a..b, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      (fun x hx => ?_) hch1.intervalIntegrable
    have hne : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
    have hc_raw :=
      (hasDerivAt_neg_inv_sub_pow hk hne).comp (x : ℂ)
        ((hasDerivAt_id' (x : ℂ)).add_const (((-T : ℝ) : ℂ) * Complex.I))
    rw [mul_one] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have htop :
      (∫ x : ℝ in a..b, (((x : ℂ) + (T : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + (T : ℂ) * Complex.I) - F ((a : ℂ) + (T : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * Complex.I))
      (fun x hx => ?_) hch2.intervalIntegrable
    have hne : (x : ℂ) + (T : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
    have hc_raw :=
      (hasDerivAt_neg_inv_sub_pow hk hne).comp (x : ℂ)
        ((hasDerivAt_id' (x : ℂ)).add_const ((T : ℂ) * Complex.I))
    rw [mul_one] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have hright :
      Complex.I • (∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + (T : ℂ) * Complex.I) - F ((b : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I))
      (fun y hy => ?_) (hcv2.intervalIntegrable.const_mul Complex.I)
    have hne : (b : ℂ) + (y : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
    have hlin : HasDerivAt (fun w : ℂ => (b : ℂ) + w * Complex.I) (1 * Complex.I) (y : ℂ) :=
      ((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (b : ℂ)
    rw [one_mul] at hlin
    have hc_raw := (hasDerivAt_neg_inv_sub_pow hk hne).comp (y : ℂ) hlin
    rw [mul_comm _ Complex.I] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have hleft :
      Complex.I • (∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ)) ^ k)⁻¹) =
        F ((a : ℂ) + (T : ℂ) * Complex.I) - F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I))
      (fun y hy => ?_) (hcv1.intervalIntegrable.const_mul Complex.I)
    have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ (c : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
    have hlin : HasDerivAt (fun w : ℂ => (a : ℂ) + w * Complex.I) (1 * Complex.I) (y : ℂ) :=
      ((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (a : ℂ)
    rw [one_mul] at hlin
    have hc_raw := (hasDerivAt_neg_inv_sub_pow hk hne).comp (y : ℂ) hlin
    rw [mul_comm _ Complex.I] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  unfold rectBoundary
  rw [hbot, htop, hright, hleft]
  ring

/-- The exact integral of the inverse along a symmetric vertical segment avoiding zero. -/
lemma vertical_inv_integral {δ : ℝ} (hδ : δ ≠ 0) (T : ℝ) :
    (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
  have hden_pos : ∀ y : ℝ, 0 < δ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (sq_nonneg y)
  have hinv_eq : ∀ y : ℝ,
      ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro y
    have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
    have hden_ne_c : ((δ ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    have hmul :
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
          (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
            Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 1 := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
            ((δ : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) -
              Complex.I * ((y : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ))))
          = ((δ : ℂ) ^ 2 - (y : ℂ) ^ 2 * (Complex.I * Complex.I)) /
              ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) := by ring
        _ = ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
            rw [hI2]; ring
        _ = 1 := div_self (by simpa using hden_ne_c)
    have hne_z : (δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    apply mul_left_cancel₀ hne_z
    rw [mul_inv_cancel₀ hne_z, hmul]
  simp_rw [hinv_eq]
  have hc1 : Continuous (fun y : ℝ => ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne')
  have hc2 : Continuous (fun y : ℝ => Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_id.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne'))
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hint_re :
      (∫ y : ℝ in (-T)..T, ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
    have hreal :
        (∫ y : ℝ in (-T)..T, δ / (δ ^ 2 + y ^ 2)) = 2 * Real.arctan (T / δ) := by
      have hInt : IntervalIntegrable (fun y : ℝ => δ / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_const.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Real.arctan (y / δ))
        (f' := fun y : ℝ => δ / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hd := ((hasDerivAt_id' y).div_const δ).arctan
          refine hd.congr_deriv ?_
          have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
          field_simp [hδ, hden_ne])
        hInt
      rw [hftc, neg_div, Real.arctan_neg]
      ring
    rw [intervalIntegral.integral_ofReal, hreal]
  have hint_im :
      (∫ y : ℝ in (-T)..T, ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 0 := by
    have hreal : (∫ y : ℝ in (-T)..T, y / (δ ^ 2 + y ^ 2)) = 0 := by
      have hInt : IntervalIntegrable (fun y : ℝ => y / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_id.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (1 / 2 : ℝ) * Real.log (δ ^ 2 + y ^ 2))
        (f' := fun y : ℝ => y / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hpoly : HasDerivAt (fun u : ℝ => δ ^ 2 + u ^ 2) (2 * y) y := by
            simpa using ((hasDerivAt_pow 2 y).const_add (δ ^ 2))
          have hd := (hpoly.log (hden_pos y).ne').const_mul (1 / 2 : ℝ)
          refine hd.congr_deriv ?_
          have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
          field_simp [hden_ne])
        hInt
      rw [hftc, neg_sq, sub_self]
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  rw [hint_re, hint_im, mul_zero, sub_zero]

private lemma tendsto_rectBoundary_sub_inv {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    Tendsto (fun T : ℝ => rectBoundary (fun z : ℂ => (z - (c : ℂ))⁻¹) a b T)
      atTop (𝓝 ((2 * Real.pi : ℂ) * Complex.I)) := by
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto
        (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ))⁻¹))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun T : ℝ => T⁻¹ * |b - a|) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const |b - a|
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_norm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [norm_inv]
    have him : |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)).im)| = T := by
      simp [abs_mul, hsgn, abs_of_pos hT]
    have hle : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)‖ := by
      calc
        T = |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)).im)| := him.symm
        _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c : ℂ)‖ :=
          Complex.abs_im_le_norm _
    exact inv_anti₀ hT hle
  have hbot : Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 0) := by
    simpa using hhoriz (-1) (by norm_num)
  have htop : Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + (T : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 0) := by
    simpa using hhoriz 1 (by norm_num)
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hδR_pos : 0 < b - c := sub_pos.mpr hcb
  have hδL_pos : 0 < c - a := sub_pos.mpr hac
  have hright : Tendsto
      (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 (Complex.I * (Real.pi : ℂ))) := by
    have heq : ∀ T : ℝ,
        Complex.I • (∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹)) =
          Complex.I * ((2 * Real.arctan (T / (b - c)) : ℝ) : ℂ) := by
      intro T
      rw [smul_eq_mul]
      congr 1
      have hcongr : ∀ y : ℝ,
          ((b : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹ =
            (((b - c : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
        intro y; push_cast; ring_nf
      simp_rw [hcongr]
      exact vertical_inv_integral hδR_pos.ne' T
    simp_rw [heq]
    have ht1 : Tendsto (fun T : ℝ => T / (b - c)) atTop atTop :=
      tendsto_id.atTop_div_const hδR_pos
    have ht2 : Tendsto (fun T : ℝ => 2 * Real.arctan (T / (b - c))) atTop (𝓝 Real.pi) := by
      have h := (harc_top.comp ht1).const_mul (2 : ℝ)
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h
    exact ((Complex.continuous_ofReal.tendsto Real.pi).comp ht2).const_mul Complex.I
  have hleft : Tendsto
      (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹))
      atTop (𝓝 (Complex.I * ((-Real.pi : ℝ) : ℂ))) := by
    have heq : ∀ T : ℝ,
        Complex.I • (∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹)) =
          Complex.I * ((-2 * Real.arctan (T / (c - a)) : ℝ) : ℂ) := by
      intro T
      rw [smul_eq_mul]
      congr 1
      have hcongr : ∀ y : ℝ,
          ((a : ℂ) + (y : ℂ) * Complex.I - (c : ℂ))⁻¹ =
            (((a - c : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
        intro y; push_cast; ring_nf
      simp_rw [hcongr]
      rw [vertical_inv_integral (sub_ne_zero.mpr hac.ne) T]
      have hneg : T / (a - c) = -(T / (c - a)) := by
        rw [← div_neg, neg_sub]
      rw [hneg, Real.arctan_neg]
      push_cast; ring
    simp_rw [heq]
    have ht1 : Tendsto (fun T : ℝ => T / (c - a)) atTop atTop :=
      tendsto_id.atTop_div_const hδL_pos
    have ht2 : Tendsto (fun T : ℝ => -2 * Real.arctan (T / (c - a))) atTop (𝓝 (-Real.pi)) := by
      have h := (harc_top.comp ht1).const_mul (-2 : ℝ)
      have hpi : (-2 : ℝ) * (Real.pi / 2) = -Real.pi := by ring
      rwa [hpi] at h
    exact ((Complex.continuous_ofReal.tendsto (-Real.pi)).comp ht2).const_mul Complex.I
  have hcomb := ((hbot.sub htop).add hright).sub hleft
  have hlim : (0 : ℂ) - 0 + Complex.I * (Real.pi : ℂ) -
      Complex.I * ((-Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hlim] at hcomb
  exact hcomb

/-- Shift between two integrable vertical lines across a finite Laurent principal part at a real
pole. Independently vanishing horizontal ends give the (2π)-multiple of the simple-pole
coefficient. No order bound on the principal part is imposed. -/
theorem shifted_line_laurent_integral
    {U : Set ℂ} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hsub : ∀ T : ℝ, 0 ≤ T → uIcc a b ×ℂ uIcc (-T) T ⊆ U)
    {M R_hol : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℂ)
    (hR : DifferentiableOn ℂ R_hol U)
    (hM_eq : ∀ {z : ℂ}, z ∈ U → z ≠ (c : ℂ) →
      M z = (∑ k ∈ range n, d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) + R_hol z)
    (hint_a : Integrable (fun t : ℝ => M ((a : ℂ) + (t : ℂ) * Complex.I)) volume)
    (hint_b : Integrable (fun t : ℝ => M ((b : ℂ) + (t : ℂ) * Complex.I)) volume)
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, M ((x : ℂ) + (T : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, M ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * d (n - 1) := by
  have hrect_T : ∀ {T : ℝ}, 0 < T →
      rectBoundary M a b T =
        d (n - 1) * rectBoundary (fun z : ℂ => (z - (c : ℂ))⁻¹) a b T := by
    intro T hT
    have hnot := not_mem_rectBorder_of_real hac hcb hT
    have hsub_border : rectBorder a b T ⊆ U :=
      rectBorder_subset_uIcc.trans (hsub T hT.le)
    have hcongr_M : rectBoundary M a b T =
        rectBoundary
          (fun z : ℂ => (∑ k ∈ range n, d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) + R_hol z)
          a b T :=
      rectBoundary_congr fun z hz => hM_eq (hsub_border hz) (fun hEq => hnot (hEq ▸ hz))
    have hcont_term : ∀ k ∈ range n,
        ContinuousOn (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) (rectBorder a b T) := by
      intro k _
      refine continuousOn_const.mul ?_
      refine (((continuous_id'.sub continuous_const).pow (n - k)).continuousOn).inv₀ fun z hz => ?_
      refine pow_ne_zero _ (sub_ne_zero.mpr fun hEq => hnot ?_)
      change z = (c : ℂ) at hEq
      rwa [← hEq]
    have hcont_sum : ContinuousOn
        (fun z : ℂ => ∑ k ∈ range n, d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) (rectBorder a b T) :=
      continuousOn_finsetSum (range n) fun k hk => hcont_term k hk
    have hcont_R : ContinuousOn R_hol (rectBorder a b T) :=
      hR.continuousOn.mono hsub_border
    rw [hcongr_M, rectBoundary_add hcont_sum hcont_R,
      rectBoundary_eq_zero_of_differentiableOn (hsub T hT.le) hR, add_zero,
      rectBoundary_finset_sum (range n) _ hcont_term]
    have hsplit_sum :
        (∑ k ∈ range n, rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T) =
          (∑ k ∈ range (n - 1),
            rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T) +
            rectBoundary (fun z : ℂ => d (n - 1) * ((z - (c : ℂ)) ^ (n - (n - 1)))⁻¹) a b T := by
      have h := Finset.sum_range_succ
        (fun k => rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T) (n - 1)
      rwa [Nat.sub_add_cancel hn] at h
    rw [hsplit_sum]
    have hlow : ∑ k ∈ range (n - 1),
        rectBoundary (fun z : ℂ => d k * ((z - (c : ℂ)) ^ (n - k))⁻¹) a b T = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : 2 ≤ n - k := by
        have hlt : k < n - 1 := mem_range.mp hk
        omega
      rw [rectBoundary_const_mul, rectBoundary_sub_pow_inv_eq_zero hac hcb hT hk2, mul_zero]
    rw [hlow, zero_add, Nat.sub_sub_self hn, rectBoundary_const_mul]
    simp only [pow_one]
  have htend_rhs : Tendsto (fun T : ℝ => rectBoundary M a b T)
      atTop (𝓝 (d (n - 1) * ((2 * Real.pi : ℂ) * Complex.I))) := by
    refine ((tendsto_rectBoundary_sub_inv hac hcb).const_mul (d (n - 1))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hrect_T hT).symm
  have htend_vert_b :
      Tendsto (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, M ((b : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I • ∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have htend_vert_a :
      Tendsto (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, M ((a : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I • ∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have htend_lhs : Tendsto (fun T : ℝ => rectBoundary M a b T) atTop
      (𝓝 ((0 : ℂ) - 0 +
        Complex.I • (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)))) :=
    ((hbot.sub htop).add htend_vert_b).sub htend_vert_a
  have heq_lim := tendsto_nhds_unique htend_lhs htend_rhs
  simp only [smul_eq_mul, sub_zero, zero_add] at heq_lim
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc
    Complex.I * ((∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)))
      = Complex.I * (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)) := by ring
    _ = d (n - 1) * ((2 * Real.pi : ℂ) * Complex.I) := heq_lim
    _ = Complex.I * ((2 * Real.pi : ℂ) * d (n - 1)) := by ring

end TruthMines.Core.Analysis.ContourShift.Rectangle

end
