module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform ratios of real Gamma factors

The denominator may have a pole. Moving it one place to the right
retains the exact exponent, including for negative archimedean shifts.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open Complex
open scoped ComplexConjugate
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

private theorem gamma_shift_inv (z : ℂ) : (Gamma z)⁻¹ = z / Gamma (z + 1) := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  rw [Gamma_add_one z h]
  field_simp

private theorem gamma_ratio_aux {K a : ℝ} (ha : 1 / 2 < a) (ha' : a ≤ 3 / 4) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z w : ℂ, -3 / 4 ≤ z.re → z.re ≤ K → (a - 1 / 2) / 2 ≤ w.re →
      w.re ≤ K → w.im = z.im → 0 ≤ w.re - z.re → w.re - z.re ≤ 2 →
      ‖Gamma w / Gamma z‖ ≤ C * (1 + |z.im|) ^ (w.re - z.re) := by
  obtain ⟨B, hB, hb⟩ := gamma_ratio_vertical_strip (a := (a - 1 / 2) / 2) (b := K + 1)
    (by linarith) (by linarith)
  refine ⟨max 1 ((K + 1) * Real.exp B), le_max_left _ _, ?_⟩
  intro z w hz hz' hw hw' hi hd hd'
  have h0 := hb (z.re + 1) w.re z.im 0 (by linarith) (by linarith) hw (by linarith)
  have he : line (z.re + 1) z.im = z + 1 := by apply Complex.ext <;> simp
  have he' : line w.re (z.im + 0) = w := by apply Complex.ext <;> simp [hi]
  change ‖Gamma (line w.re (z.im + 0)) / Gamma (line (z.re + 1) z.im)‖ ≤ _ at h0
  rw [he, he', abs_zero, add_zero] at h0
  have hn : ‖z‖ ≤ (K + 1) * (1 + |z.im|) := by
    have hm : |z.re| ≤ K := abs_le.mpr ⟨by linarith, hz'⟩
    nlinarith [norm_le_abs_re_add_abs_im z, abs_nonneg z.im]
  have h1 : Real.exp (B * |w.re - (z.re + 1)|) ≤ Real.exp B :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hB.le (abs_le.mpr ⟨by linarith, by linarith⟩))
  have ht : 0 < 1 + |z.im| := by positivity
  have hr : (1 + |z.im|) ^ (w.re - z.re) =
      (1 + |z.im|) * (1 + |z.im|) ^ (w.re - (z.re + 1)) := by
    rw [show w.re - z.re = 1 + (w.re - (z.re + 1)) by ring, Real.rpow_add ht, Real.rpow_one]
  rw [div_eq_mul_inv, gamma_shift_inv, show Gamma w * (z / Gamma (z + 1)) =
    z * (Gamma w / Gamma (z + 1)) by ring, norm_mul]
  refine (mul_le_mul hn h0 (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ ((K + 1) * (1 + |z.im|)) * (Real.exp B *
        (1 + |z.im|) ^ (w.re - (z.re + 1))) := by gcongr
    _ = ((K + 1) * Real.exp B) * (1 + |z.im|) ^ (w.re - z.re) := by rw [hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem realGamma_ratio {a b : ℂ} (hr : a.re ≤ b.re) :
    ‖Gammaℝ b / Gammaℝ a‖ ≤ ‖Gamma (b / 2) / Gamma (a / 2)‖ := by
  rw [Gammaℝ_def, Gammaℝ_def, mul_div_mul_comm, norm_mul, norm_div,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  apply mul_le_of_le_one_left (norm_nonneg _)
  refine (div_le_one (by positivity)).mpr ?_
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
  simp
  linarith

/-- A fixed lower bound for the numerator argument suffices all the
way up to the symmetry axis. -/
theorem archimedean_ratio_gap {K δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ s : ℂ, -1 / 2 < κ.re → ‖κ‖ ≤ K →
      -1 ≤ s.re → s.re ≤ 1 / 2 → δ ≤ 1 - s.re + κ.re →
      ‖Gammaℝ (1 - conj s + κ) / Gammaℝ (s + κ)‖ ≤ C * (1 + |s.im|) ^ (1 / 2 - s.re) := by
  obtain ⟨C, hC, hc⟩ := gamma_ratio_aux (a := δ+1/2) (K := K + 2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨C * (1 + K) ^ 2,
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith)), ?_⟩
  intro κ s hκ hκ' hs hs' hgap
  let z := (s + κ) / 2
  let w := (1 - conj s + κ) / 2
  have hz : z.re = (s.re + κ.re) / 2 := by simp [z]
  have hw : w.re = (1 - s.re + κ.re) / 2 := by simp [w]
  have hi : w.im = z.im := by simp [z, w]
  have hd : w.re - z.re = 1 / 2 - s.re := by rw [hw, hz]; ring
  have hd0 : 0 ≤ 1 / 2 - s.re := by linarith
  have hκre := (re_le_norm κ).trans hκ'
  have hr : (s + κ).re ≤ (1 - conj s + κ).re := by simp; linarith
  have hg := hc z w (by linarith) (by linarith) (by linarith) (by linarith)
    hi (by linarith) (by linarith)
  rw [hd] at hg
  refine (realGamma_ratio hr).trans (hg.trans ?_)
  have hu : 1 + |z.im| ≤ (1 + K) * (1 + |s.im|) := by
    have hzi : z.im = (s.im + κ.im) / 2 := by simp [z]
    rw [hzi, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [(abs_im_le_norm κ).trans hκ', abs_add_le s.im κ.im, abs_nonneg s.im,
      abs_nonneg κ.im]
  have h0 : 1 ≤ 1 + K := by linarith
  have hp := Real.rpow_le_rpow (by positivity) hu hd0
  rw [Real.mul_rpow (by positivity) (by positivity)] at hp
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hp.trans ?_) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.rpow_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le h0 (by linarith)

/-- One real factor on the left part of the strip, uniformly over the
archimedean parameters with bounded norm. -/
theorem archimedean_ratio {K a : ℝ} (ha : 1 / 2 < a) (ha' : a ≤ 3 / 4) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ s : ℂ, -1 / 2 < κ.re → ‖κ‖ ≤ K →
      -1 ≤ s.re → s.re ≤ 1 - a →
      ‖Gammaℝ (1 - conj s + κ) / Gammaℝ (s + κ)‖ ≤ C * (1 + |s.im|) ^ (1 / 2 - s.re) := by
  obtain ⟨C,hC,h⟩ := archimedean_ratio_gap (δ := a-1/2) (by linarith) (by linarith) hK
  exact ⟨C,hC,fun κ s hκ hk hs hs' => h κ s hκ hk hs (by linarith) (by linarith)⟩

end TruthMines.Results.HybridDensity
