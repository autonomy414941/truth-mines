module

public import TruthMines.Results.TwistPatterns.Characters
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Archimedean growth using two steps of the gamma recurrence -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Growth

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rectangle

def scale (R : ℝ) := (1 + R) * Real.log (2 + R)

lemma scale_lower {R : ℝ} (hR : 0 ≤ R) : Real.log 2 ≤ scale R := by
  unfold scale
  have hl := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) (by linarith : 2 ≤ 2 + R)
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

lemma scale_pos {R : ℝ} (hR : 0 ≤ R) : 0 < scale R :=
  (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (scale_lower hR)

/-- Absorb a fixed real exponent, even after multiplication by 1+R. -/
def coeff (a : ℝ) := (|a| + 1) / Real.log 2

lemma coeff_pos (a : ℝ) : 0 < coeff a :=
  div_pos (by positivity) (Real.log_pos (by norm_num))

lemma affine_le (a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    a * (1 + R) ≤ coeff a * scale R := by
  have ha : |a| + 1 = coeff a * Real.log 2 := by
    rw [coeff, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) (by linarith : 2 ≤ 2 + R)
  have h' : a ≤ coeff a * Real.log (2 + R) :=
    le_trans (by linarith [le_abs_self a]) (mul_le_mul_of_nonneg_left h (coeff_pos a).le)
  exact (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1 + R)).trans_eq (by unfold scale; ring)

lemma const_le (a : ℝ) {R : ℝ} (hR : 0 ≤ R) : a ≤ coeff a * scale R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_lower hR) (coeff_pos a).le)
  rw [coeff, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  linarith [le_abs_self a]

lemma gamma_real {x U : ℝ} (hx : 2 ≤ x) (h : x ≤ U) :
    Real.Gamma x ≤ Real.exp (U * Real.log U) := by
  let N := ⌊U⌋₊
  have hN : (N : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hu : 1 ≤ U := by linarith
  have hxN : x ≤ N + (1 : ℝ) := h.trans (Nat.lt_floor_add_one U).le
  calc Real.Gamma x
      ≤ Real.Gamma (N + 1) := Real.Gamma_strictMonoOn_Ici.monotoneOn hx (hx.trans hxN) hxN
    _ = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
    _ ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ U ^ N := pow_le_pow_left₀ (by positivity) hN _
    _ ≤ U ^ U := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu hN
    _ = _ := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]

lemma gamma_line {w : ℂ} {U : ℝ} (hw : 1 ≤ w.re) (hu : w.re + 2 ≤ U) :
    ‖Gammaℂ w‖ ≤ Real.exp (Real.log 2 + U * Real.log U) * (1 + w.im ^ 2)⁻¹ := by
  have h := gamma_line_bound hw w.im
  rw [show xy w.re w.im = w by exact Complex.re_add_im _] at h
  have h₁ : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
    rw [show 2 * (Real.pi : ℂ) = (↑(2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  rw [Gammaℂ_def, norm_mul, norm_mul, norm_ofNat, Real.exp_add, Real.exp_log (by norm_num),
    mul_assoc 2 (Real.exp _)]
  exact mul_le_mul (by linarith)
    (h.trans (mul_le_mul_of_nonneg_right (gamma_real (by linarith) hu) (by positivity)))
    (norm_nonneg _) (by norm_num)

def gammaCost (V : ℝ) := coeff (Real.log 2) + V * (coeff (Real.log V) + 1)

lemma gamma_exp {V R : ℝ} (hV : 1 ≤ V) (hR : 0 ≤ R) :
    Real.log 2 + (V + R) * Real.log (V + R) ≤ gammaCost V * scale R := by
  have h : V + R ≤ V * (1 + R) := by nlinarith
  have h₀ : 0 ≤ Real.log (V + R) := Real.log_nonneg (by linarith)
  have hl : Real.log (V + R) ≤ (coeff (Real.log V) + 1) * Real.log (2 + R) := by
    have hl' := Real.log_le_log (by linarith : 0 < V + R)
      (by nlinarith : V + R ≤ V * (2 + R))
    rw [Real.log_mul (by linarith) (by positivity)] at hl'
    have hl₂ := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num : 0 < (2 : ℝ)) (by linarith : 2 ≤ 2 + R))
      (coeff_pos (Real.log V)).le
    have he : coeff (Real.log V) * Real.log 2 = |Real.log V| + 1 := by
      rw [coeff, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    linarith [le_abs_self (Real.log V)]
  rw [gammaCost, add_mul _ _ (scale R)]
  refine add_le_add (const_le _ hR) ((mul_le_mul h hl h₀ (by positivity)).trans_eq ?_)
  unfold scale
  ring

end TruthMines.Results.TwistPatterns.Growth
