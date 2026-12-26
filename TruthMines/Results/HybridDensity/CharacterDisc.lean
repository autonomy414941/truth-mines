module

public import TruthMines.Results.HybridDensity.LogDisc
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.PSeries

/-! # Uniform growth of the character factors in the correlation matrix -/

@[expose] public section

namespace TruthMines.Results.HybridDensity

open Complex Metric Set Topology Filter
open TruthMines.Core.NumberTheory.Analytic DirichletCharacter
open scoped Classical

private theorem uniformLSeries :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 1) →
      ∀ s : ℂ, 3 / 2 ≤ s.re → ‖LSeries a s‖ ≤ B := by
  have h := Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
  refine ⟨max 1 (∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)), le_max_left _ _, ?_⟩
  intro a ha s hs
  refine le_trans ?_ (le_max_right _ _)
  refine tsum_of_norm_bounded h.hasSum (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.norm_term_eq, ite_eq_right hn]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  gcongr
  exact ha n

private theorem uniformL :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
      (s : ℂ), 3 / 2 ≤ s.re → ‖LFunction χ s‖ ≤ B ∧ 1 ≤ ‖LFunction χ s‖ * B := by
  obtain ⟨B, hB, hb⟩ := uniformLSeries
  refine ⟨B, hB, ?_⟩
  intro N _ χ s hs
  have hs1 : 1 < s.re := by linarith
  rw [LFunction_eq_LSeries χ hs1]
  refine ⟨hb _ (fun n => χ.norm_le_one n) _ hs, ?_⟩
  have h := congrArg norm (LSeries.mul_mu_eq_one χ hs1)
  rw [norm_mul, norm_one] at h
  refine h.ge.trans (mul_le_mul_of_nonneg_left (hb _ (fun n => ?_) _ hs) (norm_nonneg _))
  rw [Pi.mul_apply, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private noncomputable def poleScale {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℝ :=
  if χ = 1 then ‖s - 1‖ else 1

private theorem scaledNorm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ≠ 1) : ‖poleFreeLFunction χ s‖ = poleScale χ s * ‖LFunction χ s‖ := by
  unfold poleScale poleFreeLFunction
  split_ifs with h
  · subst χ
    rw [LFunctionTrivChar₁, Function.update_of_ne hs, norm_mul]
  · rw [one_mul]

private theorem innerCharacterBound :
    ∃ A : ℝ, 1 < A ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
      (c : ℂ), c.re = 2 → ∀ w ∈ ball c (1 / 2),
        ‖poleFreeLFunction χ w‖ ≤ ‖poleFreeLFunction χ c‖ * A := by
  obtain ⟨B, hB, hb⟩ := uniformL
  refine ⟨2 * B * B, by nlinarith, ?_⟩
  intro N _ χ c hc w hw
  rw [mem_ball_iff_norm] at hw
  have hw' := (abs_re_le_norm (w - c)).trans_lt hw
  rw [sub_re, hc, abs_lt] at hw'
  have hw1 : 3 / 2 ≤ w.re := by linarith
  have hc1 : 1 ≤ ‖c - 1‖ := by
    have ht := Complex.re_le_norm (c - 1)
    rw [sub_re, hc, one_re] at ht
    linarith
  have hwne : w ≠ 1 := by rintro rfl; norm_num at hw1
  have hcne : c ≠ 1 := by rintro rfl; norm_num at hc
  rw [scaledNorm χ hwne, scaledNorm χ hcne]
  have hsc : poleScale χ w ≤ 2 * poleScale χ c := by
    unfold poleScale
    split
    · linarith [norm_sub_le_norm_sub_add_norm_sub w c 1]
    · norm_num
  have hcs : 0 ≤ poleScale χ c := by unfold poleScale; split <;> positivity
  have hbc := (hb _ χ c (by linarith)).2
  calc
    _ ≤ (2 * poleScale χ c) * B :=
      mul_le_mul hsc (hb _ χ w hw1).1 (norm_nonneg _) (by positivity)
    _ ≤ (2 * poleScale χ c) * B * (‖LFunction χ c‖ * B) :=
      le_mul_of_one_le_right (by positivity) hbc
    _ = _ := by ring

private theorem outerCharacterBound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {c : ℂ} (hc : c.re = 2) {U : ℝ} (hU : 2 ≤ U) (hN : (N : ℝ) ≤ U ^ 2)
    (ht : ‖c‖ ≤ 4 * U) (w : ℂ) (hw : w ∈ ball c (3 / 2)) :
    ‖poleFreeLFunction χ w‖ ≤ ‖poleFreeLFunction χ c‖ * (10 * U) ^ 4 := by
  rw [mem_ball_iff_norm] at hw
  have hw' := (abs_re_le_norm (w - c)).trans_lt hw
  rw [sub_re, hc, abs_lt] at hw'
  have hwre : 1 / 2 ≤ w.re := by linarith
  have hA : (1 : ℝ) ≤ 6 * U ^ 2 := by nlinarith
  have hB : 2 * (N : ℝ) + 1 ≤ 6 * U ^ 2 * w.re := by
    nlinarith [mul_nonneg (sq_nonneg U) (sub_nonneg.mpr hwre)]
  have hwn : ‖w‖ + 1 ≤ 6 * U := by linarith [norm_le_norm_add_norm_sub' w c]
  have hh := half_le_norm_poleFreeLFunction χ hc
  calc
    _ ≤ 6 * U ^ 2 * (‖w‖ + 1) ^ 2 := norm_poleFreeLFunction_le_of_re χ (by linarith) hA hB
    _ ≤ 6 * U ^ 2 * (6 * U) ^ 2 := by gcongr
    _ ≤ 1 / 2 * (10 * U) ^ 4 := by nlinarith [show 0 ≤ U ^ 4 by positivity]
    _ ≤ _ := by gcongr

private theorem poleScale_bound {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hs : s.re ≤ 1 - δ) (hc : ‖s - c‖ ≤ 3 / 2) :
    0 < poleScale χ s ∧ poleScale χ c ≤ poleScale χ s * (1 + 2 / δ) := by
  unfold poleScale
  split
  · have hmin : δ ≤ ‖s - 1‖ := by
      have ht := Complex.abs_re_le_norm (s - 1)
      rw [sub_re, one_re, abs_le] at ht
      linarith
    have hh : 2 ≤ ‖s - 1‖ * (2 / δ) := by
      rw [← mul_div_assoc, le_div_iff₀ hδ]; linarith
    rw [← norm_neg, neg_sub] at hc
    exact ⟨hδ.trans_le hmin, by linarith [norm_sub_le_norm_sub_add_norm_sub c s 1]⟩
  · exact ⟨one_pos, by simpa using (show (0:ℝ) ≤ 2 / δ by positivity)⟩

/-- The conclusion is uniform in the possibly imprimitive character. Both the
modulus and the height can vary, with independent control of the shift factor. -/
theorem smallPower_from_zeroFree {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      (∀ w : ℂ, 1 / 2 < w.re → poleFreeLFunction χ w ≠ 0) →
      ∀ (T V : ℝ), 2 ≤ T → 1 ≤ V → (N : ℝ) ≤ T ^ 2 →
      ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 1 - δ → |s.im| ≤ 3 * T * V →
        ‖LFunction χ s‖ ≤ K * T ^ ε * V := by
  obtain ⟨A, hA, hi⟩ := innerCharacterBound
  obtain ⟨B, hB, hl⟩ := uniformL
  obtain ⟨D, hD, hpow⟩ := subpower_of_disc (r := 3 / 2 - δ) (by linarith)
    (by linarith) hA (show 0 < ε / 4 by positivity)
  refine ⟨(1 + 2 / δ) * B * D * 10 ^ ε, by positivity, ?_⟩
  intro N _ χ hne T V hT hV hN s hs hs' ht
  let c : ℂ := 2 + (s.im : ℂ) * I
  have hc : c.re = 2 := by simp [c]
  have hU : 2 ≤ T * V := hT.trans (le_mul_of_one_le_right (by linarith) hV)
  have hNU : (N : ℝ) ≤ (T * V) ^ 2 := hN.trans (by
    gcongr; exact le_mul_of_one_le_right (by linarith) hV)
  have hcn : ‖c‖ ≤ 4 * (T * V) := by
    have h : ‖c‖ ≤ 2 + |s.im| := (norm_add_le _ _).trans (by simp)
    linarith
  have hz : ‖s - c‖ ≤ 3 / 2 - δ := by
    have he : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzo : 1 < (10 * (T * V)) ^ 4 := one_lt_pow₀ (by linarith) (by decide)
  have hfree (w : ℂ) (hw : w ∈ ball c (3 / 2)) : poleFreeLFunction χ w ≠ 0 := by
    have h := (abs_re_le_norm (w - c)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [sub_re, hc, abs_lt] at h
    exact hne w (by linarith)
  have hg := hpow (poleFreeLFunction χ) c _ hzo
    (differentiable_poleFreeLFunction χ).differentiableOn hfree (hi _ χ c hc)
    (outerCharacterBound χ hc hU hNU hcn) s hz
  have hcne : c ≠ 1 := by intro h; rw [h, one_re] at hc; norm_num at hc
  have hsne : s ≠ 1 := by intro h; rw [h, one_re] at hs'; linarith
  have he : ((10 * (T * V)) ^ (4 : ℕ)) ^ (ε / 4) = (10 : ℝ) ^ ε * (T ^ ε * V ^ ε) := by
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(4:ℕ) : ℝ) * (ε / 4) = ε by push_cast; ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  rw [scaledNorm χ hsne, scaledNorm χ hcne, he] at hg
  obtain ⟨hp, hp'⟩ := poleScale_bound χ hδ hδ' hs' (c := c) (by linarith)
  have hvc : V ^ ε ≤ V := by simpa using Real.rpow_le_rpow_of_exponent_le hV hε'
  have hcl := (hl _ χ c (by linarith)).1
  apply le_of_mul_le_mul_left _ hp
  refine hg.trans ?_
  calc
    _ ≤ poleScale χ s * (1 + 2 / δ) * B * (D * (10 ^ ε * (T ^ ε * V))) := by
      have hc0 : 0 ≤ poleScale χ c := by unfold poleScale; split <;> positivity
      gcongr
    _ = _ := by ring

end TruthMines.Results.HybridDensity

