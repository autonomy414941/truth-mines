module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re)

open Complex Finset MeasureTheory
open scoped Classical

/-! # Logarithmic averaging on the scale of the distance to the pole

On Re z = −α we average Y^z with log Y between ρ and ρ + 1/α.
This gains α/|z|, cancelling the loss as the contour approaches zero.
-/

open Filter

namespace Smooth

abbrev unit : Measure ℝ := volume.restrict (Set.Ioc 0 1)

def len (ρ α w : ℝ) := Real.exp (ρ+w/α)

def wave (ρ α : ℝ) (z : ℂ) (w : ℝ) : ℂ :=
  Complex.exp (↑(ρ+w/α) * z)

def avg (ρ α : ℝ) (z : ℂ) := ∫ w, wave ρ α z w ∂unit

variable {ρ α : ℝ}

theorem len_pos (ρ α w : ℝ) : 0 < len ρ α w := Real.exp_pos _

theorem len_bounds (hρ : 0 ≤ ρ) (ha : 0 < α) {w : ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1) :
    1 ≤ len ρ α w ∧ len ρ α w ≤ Real.exp (ρ+1/α) := by
  exact ⟨Real.one_le_exp_iff.mpr (add_nonneg hρ (div_nonneg hw.1.le ha.le)),
    Real.exp_le_exp.mpr (add_le_add le_rfl (div_le_div_of_nonneg_right hw.2 ha.le))⟩

theorem len_pow (ρ α : ℝ) (z : ℂ) (w : ℝ) :
    (len ρ α w : ℂ)^z = wave ρ α z w := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (len_pos _ _ _).ne'),
    ← ofReal_log (len_pos _ _ _).le,len,Real.log_exp,wave]

theorem avg_bound (ρ : ℝ) (ha : 0 < α) {z : ℂ} (hz : z.re = -α) :
    ‖avg ρ α z‖ ≤ Real.exp (-ρ*α) * (2*α/‖z‖) := by
  have hz' : z ≠ 0 := by intro h; simp [h] at hz; linarith
  have e (w : ℝ) : wave ρ α z w =
      Complex.exp (↑ρ * z) * Complex.exp (z/↑α * w) := by
    rw [wave,← Complex.exp_add,ofReal_add,ofReal_div]
    congr 1
    ring
  have hc := div_ne_zero hz' (ofReal_ne_zero.mpr ha.ne')
  unfold avg unit
  simp_rw [e]
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc,ofReal_one,ofReal_zero,mul_one,mul_zero,Complex.exp_zero,
    norm_mul,Complex.norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,hz,mul_neg,← neg_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_div_eq_mul_div]
  have h : ‖Complex.exp (z/↑α)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,div_ofReal_re,hz]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (by rw [norm_one];linarith)) ha.le) (norm_nonneg _)

theorem average_integral (hρ : 0 ≤ ρ) (ha : 0 < α) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun y => avg ρ α (line (-α) y) * f y) ∧
    (∫ w, ∫ y, wave ρ α (line (-α) y) w * f y ∂volume ∂unit) =
      ∫ y, avg ρ α (line (-α) y) * f y := by
  let g (w y : ℝ) := wave ρ α (line (-α) y) w * f y
  have hi : Integrable (Function.uncurry g) (unit.prod volume) := by
    have h := hf.comp_snd unit
    refine h.norm.mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable
        (show Continuous (fun p : ℝ × ℝ => wave ρ α (line (-α) p.2) p.1) by
          unfold wave line; fun_prop)).mul h.aestronglyMeasurable
    have hae : ∀ᵐ p ∂unit.prod (volume : Measure ℝ), p.1 ∈ Set.Ioc (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := unit) (ν := volume)).ae
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    change ‖wave ρ α (line (-α) p.2) p.1 * f p.2‖ ≤ ‖f p.2‖
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [wave,Complex.norm_exp,Real.exp_le_one_iff,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,line_re]
    exact mul_nonpos_of_nonneg_of_nonpos (add_nonneg hρ (div_nonneg hp.1.le ha.le)) (neg_nonpos.mpr ha.le)
  have he (y : ℝ) :
      (∫ w, g w y ∂unit) = avg ρ α (line (-α) y) * f y := integral_mul_const _ _
  constructor
  · simp_rw [← he]
    exact hi.integral_prod_right
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall he)

end Smooth

end TruthMines.Results.TwistClusters
