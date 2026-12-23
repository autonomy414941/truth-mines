module

public import TruthMines.ThermalPressure.Schwarz

/-!
# Prediction of a complex readout in commuting cells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable [CompleteSpace H] (R : Ensemble H I) (E : Measurement H X)
  (F : Measurement H Y) (hc : ∀ x y, Commute (E.op x) (F.op y))

/-- Best prediction of a readout from the earlier cells, set to zero on null events. -/
def predict (g : Y → ℂ) (x : X) : ℂ :=
  (∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) * g y) / (R.marginal E).w x

private theorem numerator_le (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ‖∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) * g y‖ ≤
      (R.marginal E).w x * 2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← R.marginal_joint E F hc x, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((R.marginal _).nonneg _)]
  exact mul_le_mul_of_nonneg_left (hg y) ((R.marginal _).nonneg _)

theorem predict_norm (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ‖R.predict E F hc g x‖ ≤ 2 := by
  rcases ((R.marginal E).nonneg x).eq_or_lt with hx|hx
  · simp [predict, ← hx]
  rw [predict, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_le_iff₀ hx,
    mul_comm]
  exact R.numerator_le E F hc g hg x

private theorem predict_eq (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) * g y =
      ((R.marginal E).w x : ℂ) * R.predict E F hc g x := by
  rcases ((R.marginal E).nonneg x).eq_or_lt with hx|hx
  · have h := R.numerator_le E F hc g hg x
    rw [← hx, zero_mul, norm_le_zero_iff] at h
    rw [← hx, Complex.ofReal_zero, zero_mul, h]
  rw [predict, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem predict_center (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) *
      (g y - R.predict E F hc g x) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
    R.marginal_joint E F hc, R.predict_eq E F hc g hg, sub_self]

private theorem predict_product (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2)
    (d : X → ℂ) :
    R.average (F.readout g * E.readout d) =
      ∑ x, ((R.marginal E).w x : ℂ) * R.predict E F hc g x * d x := by
  simp only [Measurement.readout, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
    mul_smul_comm, R.average_sum, R.average_smul, ← R.predict_eq E F hc g hg,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [R.marginal_cast, (hc x y).symm.eq]
  change d x * (g y * R.average (E.op x * F.op y)) = R.average (E.op x * F.op y) * g y * d x
  ring

/-- Predicting on the first copy costs at most the thermal mass of the
*adjoint*. This is essential for a one-way transition. -/
theorem predict_mass (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) :
    R.mass (E.readout (R.predict E F hc g)) ≤ R.mass (star (F.readout g)) := by
  refine (R.mass_readout_le E _).trans ?_
  have h := R.dual_mass E (F.readout g) (fun x => conj (R.predict E F hc g x))
  rw [R.predict_product E F hc g hg] at h
  simp only [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re, RCLike.norm_conj] at h
  linarith

end Ensemble

end TruthMines.ThermalPressure
