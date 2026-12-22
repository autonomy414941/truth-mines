module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StonePhase
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The integrated spectral Schrödinger equation

One resolvent factor makes the oscillatory phase continuous. A second allows the
scalar fundamental theorem of calculus to apply under every continuous evaluation.
This yields an identity in the Banach algebra of continuous functions itself.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

open MeasureTheory
open CyclicSpectrum (complexTime)

/-- The extra coordinate cancels the unbounded real frequency. -/
theorem derivative_doubly_regularized (p : unitInterval) (t : ℝ) :
    HasDerivAt (fun u : ℝ => phase u p * complexTime p)
      ((-Complex.I) * (phase t p * (1 - complexTime p))) t := by
  let a : ℂ := ((p : ℝ) : ℂ)
  have da := ((hasDerivAt_id t).mul_const (frequency p)).neg
  have db := da.ofReal_comp.mul_const Complex.I
  have d := db.cexp
  have hd := (d.const_mul a).mul_const a
  convert hd using 1
  · rfl
  · simp only [one_mul]
    let E : ℂ := Complex.exp (((-(t * frequency p)) : ℝ) * Complex.I)
    change -Complex.I * (a * E * (1-a)) = a * (E * ((↑(-frequency p) : ℂ) * Complex.I)) * a
    by_cases hz : (p : ℝ) = 0
    · simp [a,hz]
    · have hne : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
      have hf : a * (frequency p : ℂ) = 1-a := by
        dsimp only [a, frequency]
        push_cast
        field_simp [hne]
      rw [Complex.ofReal_neg, ← hf]
      ring

/-- Continuous-function-valued integrand, so the integral is a genuine Bochner integral. -/
def velocity (t : ℝ) : C(unitInterval, ℂ) := (-Complex.I) • (phase t * (1 - complexTime))

theorem continuous_velocity : Continuous velocity := by
  unfold velocity
  exact (phase.continuous.mul (continuous_const : Continuous (fun _ : ℝ => 1 - complexTime))).const_smul (-Complex.I)

/-- A uniform-algebra equality, not just one scalar moment. -/
theorem integrated_phase (t : ℝ) :
    phase t * complexTime - complexTime * complexTime = ∫ s in (0:ℝ)..t, velocity s := by
  ext p
  let L : C(unitInterval, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ p
  have hint : IntervalIntegrable velocity volume 0 t := continuous_velocity.intervalIntegrable _ _
  have ev := L.intervalIntegral_comp_comm hint
  simp only [L, ContinuousMap.evalCLM_apply] at ev
  rw [← ev]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => phase u p * complexTime p) (f' := fun s => L (velocity s))
    (fun s _ => derivative_doubly_regularized p s)
    ((L.continuous.comp continuous_velocity).intervalIntegrable 0 t)
  simpa [L, phase_zero] using e.symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
