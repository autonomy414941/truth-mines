module

public import DirectSCC.Blueshift.Development
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Azimuthal Komar term on the extremal Kerr cut -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Extremal

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow

/-- Azimuthal component of the generator one-form divided by M, as a function of
    cos θ and r/M. -/
def axial (x r : ℝ) := (1 - x^2) * ((r^2 + 1)/2 - r*(1+x^2)/(r^2+x^2))

def rotation (x : ℝ) := -deriv (axial x) 1 / (1+x^2)

theorem axial_deriv (x : ℝ) : HasDerivAt (axial x) (2*(1-x^2)/(1+x^2)) 1 := by
  have h := hasDerivAt_id' (1:ℝ)
  have b : (1:ℝ)^2 + x^2 ≠ 0 := by positivity
  have hq := (h.mul_const (1+x^2)).div ((h.pow 2).add_const (x^2)) b
  convert ((((h.pow 2).add_const 1).div_const 2).sub hq).const_mul (1-x^2) using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem rotation_eq (x : ℝ) : rotation x = -2 * (1-x^2) / (1+x^2)^2 := by
  unfold rotation
  rw [(axial_deriv x).deriv]
  field_simp

theorem total_rotation : (∫ x in (-1:ℝ)..1, rotation x) = -2 := by
  have der : ∀ x, HasDerivAt (fun y : ℝ => -2 * y / (1+y^2)) (rotation x) x := by
    intro x
    have h := hasDerivAt_id' x
    have b : 1 + x^2 ≠ 0 := by positivity
    convert (h.const_mul (-2)).div ((h.pow 2).const_add 1) b using 1
    rw [rotation_eq]
    norm_num [Pi.pow_apply]
    ring
  have c : Continuous rotation := by
    simp_rw [funext rotation_eq]
    fun_prop (disch := intros; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (c.intervalIntegrable _ _)]
  norm_num

theorem cut_flux (M : ℝ) (h : 0 < M) :
    4 * Real.pi * M^2 * (∫ x in (-1:ℝ)..1, rotation x) ≠ 0 := by
  rw [total_rotation]
  exact mul_ne_zero (by positivity) (by norm_num)

end TruthMines.Results.StrongCosmicCensorship.Direct.Extremal
