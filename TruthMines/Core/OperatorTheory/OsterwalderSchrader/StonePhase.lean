module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicModel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

/-!
# Continuous resolvent-regularized real-time phases

The bare phase can oscillate arbitrarily near spectral coordinate zero. Multiplying by
the resolvent coordinate extends it jointly continuously in time and spectrum. No
spectral gap at zero, or differentiability in the uniform norm, is assumed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

open CyclicSpectrum (complexTime)

/-- The singular frequency is assigned an arbitrary value at zero: the regularized
phase vanishes there, independently of this value. -/
def frequency (s : unitInterval) : ℝ := (s : ℝ)⁻¹ - 1

def value (t : ℝ) (s : unitInterval) : ℂ :=
  ((s : ℝ) : ℂ) * Complex.exp (((-(t * frequency s)) : ℝ) * Complex.I)

theorem norm_value (t : ℝ) (s : unitInterval) : ‖value t s‖ = (s : ℝ) := by
  simp [value, Complex.norm_exp, abs_of_nonneg s.property.1]

theorem continuous_value : Continuous (fun p : ℝ × unitInterval => value p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,s⟩
  by_cases hs : (s : ℝ) = 0
  · have hz : value t s = 0 := by simp [value, hs]
    change Filter.Tendsto (fun p : ℝ × unitInterval => value p.1 p.2) _ (nhds (value t s))
    rw [hz, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_value]
    have h : Continuous (fun p : ℝ × unitInterval => (p.2 : ℝ)) := by fun_prop
    rw [← hs]
    exact h.continuousAt
  · unfold value frequency
    fun_prop (disch := assumption)

/-- The resolvent-regularized phase, continuous in the uniform norm with respect to time. -/
def phase : C(ℝ, C(unitInterval, ℂ)) := (⟨_, continuous_value⟩ :
  C(ℝ × unitInterval, ℂ)).curry

@[simp] theorem phase_apply (t : ℝ) (s : unitInterval) :
    phase t s = ((s : ℝ) : ℂ) * Complex.exp (((-(t * ((s : ℝ)⁻¹-1))) : ℝ) * Complex.I) := rfl

@[simp] theorem phase_zero : phase 0 = complexTime := by ext s; simp [complexTime]

theorem phase_add (t u : ℝ) : phase t * phase u = complexTime * phase (t+u) := by
  ext s
  simp only [ContinuousMap.mul_apply, phase_apply, complexTime, ContinuousMap.coe_mk]
  rw [add_mul, neg_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem star_phase (t : ℝ) : star (phase t) = phase (-t) := by
  ext s
  simp [phase_apply, ← Complex.exp_conj]

theorem phase_square (t : ℝ) : star (phase t) * phase t = complexTime * complexTime := by
  rw [star_phase, phase_add, neg_add_cancel, phase_zero]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
