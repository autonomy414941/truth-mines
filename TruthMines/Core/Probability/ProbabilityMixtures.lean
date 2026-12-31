module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Equal mixtures of measures
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TruthMines.Core.Probability.ProbabilityMixtures

variable {A : Type*} [MeasurableSpace A]

def half (P Q : Measure A) := (2 : ℝ≥0∞)⁻¹ • (P + Q)

instance half_probability (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (half P Q) := by
  constructor
  simp [half]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]

lemma ae_half {P Q : Measure A} {p : A → Prop}
    (hp : ∀ᵐ x ∂P, p x) (hq : ∀ᵐ x ∂Q, p x) :
    ∀ᵐ x ∂half P Q, p x :=
  Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hp,hq⟩) _

lemma half_integral_of_integrable {P Q : Measure A} {f : A → ℝ}
    (hP : Integrable f P) (hQ : Integrable f Q) :
    (∫ x, f x ∂half P Q) = ((∫ x, f x ∂P) + (∫ x, f x ∂Q))/2 := by
  rw [half, integral_smul_measure, integral_add_measure hP hQ]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

end TruthMines.Core.Probability.ProbabilityMixtures
