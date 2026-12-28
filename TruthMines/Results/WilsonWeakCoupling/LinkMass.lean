module

public import TruthMines.Results.WilsonWeakCoupling.Chain
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The natural-scale Haar ball captures the temporal mass
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

open Real

/-- One-link neighborhood, expressed in terms of the actual Wilson defect. -/
def cap (s : ℝ) : Set (SUN 2) := {U | s^2 * (1 - halfTrace U) ≤ 8}

def volume (s : ℝ) : ℝ := (sunHaar 2).real (cap s)

theorem cap_closed (s : ℝ) : IsClosed (cap s) :=
  isClosed_le (continuous_const.mul (continuous_const.sub continuous_halfTrace)) continuous_const

theorem defect_nonneg (U : SUN 2) : 0 ≤ 1 - halfTrace U := by
  have hu := (abs_le.mp (abs_re_trace_le_dim_of_mem_unitaryGroup U.2.1)).2
  norm_num at hu
  unfold halfTrace
  linarith

theorem plaquette_le_one {β : ℝ} (hβ : 0 ≤ β) (U : SUN 2) :
    wilsonPlaquetteKernel β U ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (defect_nonneg U))

theorem plaquette_cont (β : ℝ) : Continuous (wilsonPlaquetteKernel β) :=
  continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfTrace))

theorem integral_plaquette (β : ℝ) :
    (∫ U, wilsonPlaquetteKernel β U ∂sunHaar 2) = wilsonCharacterCoeff 0 β := by
  simp [wilsonCharacterCoeff]

/-- The continued fraction for I₂/I₁ controls the first defect moment
without an asymptotic expansion or a change of integration coordinates. -/
private theorem defect_average {β : ℝ} (hβ : 0 < β) :
    β * (wilsonCharacterCoeff 0 β - wilsonCharacterCoeff 1 β / 2) ≤
      4 * wilsonCharacterCoeff 0 β := by
  have h₁ : β * (1 - adjacentRatio 1 β) ≤ 4 := by
    have h := adjacentRatio_eq_cf 1 (β := β)
    have h₂ := adjacentRatio_lt_one 2 β
    have h₃ := adjacentRatio_pos 2 hβ
    have h₄ := adjacentRatio_lt_one 1 β
    have h₅ := adjacentRatio_pos 1 hβ
    norm_num at h
    have he := (eq_div_iff (by positivity : (4 + β * adjacentRatio 2 β) ≠ 0)).mp h
    have hi := mul_le_mul_of_nonneg_left h₂.le (mul_pos h₅ hβ).le
    linarith only [he, hi, h₄]
  have h₀ := wilsonCharacterCoeff_pos 0 hβ
  have h := wilsonNormalizedCoeff_eq_normalizedRatio 1 hβ.le
  norm_num [wilsonNormalizedCoeff, normalizedRatio] at h
  have e := (div_eq_iff (by positivity : (2 * wilsonCharacterCoeff 0 β) ≠ 0)).mp h
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right h₁ h₀.le]

/-- No logarithm per step: the single-link temporal integral is at most
twice the Haar mass of a fixed multiple of its natural-scale ball. -/
theorem temporal_integral_le {s : ℝ} (hs : 1 ≤ s) :
    wilsonCharacterCoeff 0 (s^2) ≤ 2 * volume s := by
  let β := s^2
  have hs' : 0 < s := by linarith
  have hβ : 0 < β := by unfold β; positivity
  let m := sunHaar 2
  let K := wilsonPlaquetteKernel β
  have hi : Integrable K m := intC m (plaquette_cont β)
  have hj : Integrable (fun U => K U * spinCharacter 1 U) m := by
    simp only [spinCharacter_one]
    have hc : Continuous (fun U : SUN 2 => U.1.trace.re) := by
      have h : Continuous (fun U => halfTrace U * 2) :=
        continuous_halfTrace.mul continuous_const
      simpa [halfTrace] using h
    exact intC m ((plaquette_cont β).mul hc)
  have hc := (cap_closed s).measurableSet
  have hh := ((integrable_const (μ := m) (8 : ℝ)).indicator hc)
  have h := integral_mono ((hi.const_mul (8-β)).add (hj.const_mul (β/2))) hh fun U => by
    change (8-β)*K U + β/2*(K U * spinCharacter 1 U) ≤ (cap s).indicator (fun _ => (8:ℝ)) U
    rw [spinCharacter_one]
    have he : (8-β)*K U + β/2*(K U * U.1.trace.re) =
        (8 - β * (1 - halfTrace U)) * K U := by unfold halfTrace; ring
    rw [he]
    by_cases h : U ∈ cap s
    · rw [Set.indicator_of_mem h]
      have hk : K U ≤ 1 := plaquette_le_one hβ.le U
      have h₁ : 0 ≤ K U := (exp_pos _).le
      have h₂ := mul_nonneg (mul_nonneg hβ.le (defect_nonneg U)) h₁
      linarith only [h₂, hk]
    · rw [Set.indicator_of_notMem h]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) (exp_pos _).le
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator hc, setIntegral_const, smul_eq_mul] at h
  change (8-β)*(∫ U, wilsonPlaquetteKernel β U ∂sunHaar 2) +
    β/2 * wilsonCharacterCoeff 1 β ≤ volume s * 8 at h
  rw [integral_plaquette] at h
  change wilsonCharacterCoeff 0 β ≤ _
  linarith only [h, defect_average hβ]

theorem volume_lower {s : ℝ} (hs : 1 ≤ s) : exp (-(20*s)) ≤ volume s := by
  have hs' : 0 < s := by linarith
  let r := 1 / (2*s)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1/2 := by unfold r; field_simp; linarith
  have h0 : 1 ≤ 16 / (3 * π) := by
    rw [le_div_iff₀ (by positivity : 0 < 3 * π)]
    linarith [Real.pi_lt_four]
  have h1 : 1/2 ≤ √(1-r^2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    nlinarith
  have h2 := (sunHaar_two_defectBall_bounds hr (by linarith)).1
  refine le_trans ?_ (h2.trans (measureReal_mono (s₂ := cap s) ?_))
  · have he : 16*s^3 ≤ exp (20*s) := by
      have h₁ : 16 ≤ exp (17*s) := by linarith [add_one_le_exp (17*s)]
      have h₂ : s ≤ exp s := by linarith [add_one_le_exp s]
      rw [show 20*s = 17*s + 3*s by ring, exp_add, show exp (3*s) = exp s ^ 3 by
        simpa using exp_nat_mul s 3]
      exact mul_le_mul h₁ (pow_le_pow_left₀ hs'.le h₂ 3) (by positivity) (exp_pos _).le
    calc
      _ ≤ 1 * (1/2) * r^3 := by
        rw [exp_neg, ← one_div]
        have h : 1 * (1/2) * r^3 = 1 / (16*s^3) := by unfold r; ring
        rw [h]
        exact one_div_le_one_div_of_le (by positivity) he
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul h0 h1 (by norm_num) (by positivity)) (by positivity)
  · intro U hu
    change 1 - halfTrace U ≤ 2 * r^2 at hu
    change s^2 * (1 - halfTrace U) ≤ 8
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
    unfold r
    field_simp
    norm_num

end TruthMines.WilsonWeakCoupling
