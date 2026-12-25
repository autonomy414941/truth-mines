module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.WeylIntegration
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The unrestricted Weyl integral formula

The continuous orbital average of any function is a class function.
Normalized Haar integration preserves that average by Fubini and
bi-invariance. Thus the class formula gives the full orbital version
on the actual compact group, with no class-invariance hypothesis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

/-- The orbital average using normalized Haar on the actual SU(N). -/
def orbitalAverage (f : C(SUN N,ℂ)) : C(SUN N,ℂ) :=
  (⟨groupMean N,(groupMean N).continuous⟩ : C(C(SUN N,ℂ),ℂ)).comp
    (⟨fun p : SUN N × SUN N => f (p.2*p.1*p.2⁻¹),
      f.continuous.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)⟩ :
      C(SUN N × SUN N,ℂ)).curry

@[simp] theorem orbitalAverage_apply (f : C(SUN N,ℂ)) (g : SUN N) :
    orbitalAverage f g = ∫ v, f (v*g*v⁻¹) ∂sunHaar N := rfl

theorem orbitalAverage_isClass (f : C(SUN N,ℂ)) : CompactHarmonic.IsCentral (orbitalAverage f) := by
  rw [isCentral_iff_conj_apply]
  intro g u
  simp only [orbitalAverage_apply]
  calc
    _ = ∫ v, f ((v*u)*g*(v*u)⁻¹) ∂sunHaar N := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => congrArg f (by group))
    _ = _ := integral_mul_right_eq_self (μ := sunHaar N) (fun v => f (v*g*v⁻¹)) u

/-- Averaging over the conjugacy orbit preserves normalized Haar mean. -/
theorem groupMean_orbitalAverage (f : C(SUN N,ℂ)) :
    groupMean N (orbitalAverage f) = groupMean N f := by
  have hcont : Continuous (Function.uncurry fun g v : SUN N => f (v*g*v⁻¹)) :=
    f.continuous.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  simp only [groupMean_apply,orbitalAverage_apply]
  rw [integral_integral_swap_of_hasCompactSupport hcont (HasCompactSupport.of_compactSpace _)]
  have hinner (v : SUN N) : (∫ g, f (v*g*v⁻¹) ∂sunHaar N) = ∫ g, f g ∂sunHaar N := by
    calc
      _ = ∫ g, f (g*v⁻¹) ∂sunHaar N :=
        integral_mul_left_eq_self (μ := sunHaar N) (fun g => f (g*v⁻¹)) v
      _ = _ := integral_mul_right_eq_self (μ := sunHaar N) (fun g => f g) v⁻¹
  simp only [hinner,integral_const,probReal_univ,one_smul]

/-- **Weyl integration formula, orbital version.** Every continuous
function on the genuine special unitary group, not necessarily a
class function, integrates against the squared Weyl denominator after
orbital averaging. All Haar measures are probability measures. -/
theorem weyl_integration (hN : 0 < N) (f : C(SUN N,ℂ)) :
    (∫ g, f g ∂sunHaar N) =
      (N.factorial:ℂ)⁻¹ *
        ∫ t, weylWeight N t * (∫ v, f (v*t.val*v⁻¹) ∂sunHaar N) ∂torusHaar N := by
  rw [← groupMean_apply,← groupMean_orbitalAverage f]
  simpa only [torusMean_apply,orbitalAverage_apply] using
    class_means_eq hN (orbitalAverage f) (orbitalAverage_isClass f)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
