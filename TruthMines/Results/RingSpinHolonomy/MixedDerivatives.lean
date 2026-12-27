module

public import TruthMines.Results.RingSpinHolonomy.Corner
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differentiate the two radial coefficients transversally at the corner. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

namespace PS

namespace Ring

variable (q : Ring)

def hᵤ : ℝ := 2*(q.l^2*q.n + q.l*q.n^2 - 2*q.l*q.n - q.l + q.n^3 - q.n)
def hᵥ : ℝ := -2*q.n*(q.l+q.n-1)*q.P

lemma dhᵤ : HasDerivAt (fun u => q.H (1-u) (-1)) q.hᵤ 0 := by
  have h : DifferentiableAt ℝ (fun u => q.H (1-u) (-1)) 0 := by unfold H; fun_prop
  apply h.hasDerivAt.congr_deriv
  unfold H hᵤ
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]
  ring

lemma dhᵥ : HasDerivAt (fun v => q.H 1 (-1-v)) q.hᵥ 0 := by
  have h : DifferentiableAt ℝ (fun v => q.H 1 (-1-v)) 0 := by unfold H; fun_prop
  apply h.hasDerivAt.congr_deriv
  unfold H hᵥ P
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]
  ring

variable {q : Ring} (h : Regular q)
include h

lemma Regular.Av : deriv (q.A 0) 0 =
    (q.hᵥ - q.gap*q.P^2) / (q.gap^2*q.P) := by
  have hg := h.gap
  have hp := h.P
  have hv := (hasDerivAt_id' (0:ℝ)).const_add 2
  have hd := (((hv.pow 2).mul_const (q.gap^2)).mul_const 2).mul_const q.P
  have he := ((q.dhᵥ.const_mul 8).div hd (by dsimp; positivity)).deriv
  simp only [Pi.div_def, Pi.pow_apply, add_zero, sub_zero, H₀] at he
  change deriv (fun v => q.A 0 v) 0 = _
  simp only [A, sub_zero, D_one]
  rw [he]
  field_simp
  ring

lemma Regular.Bu : deriv (fun u => q.B u 0) 0 =
    (q.hᵤ + q.gap*q.P^2) / (q.gap^2*q.Q) := by
  have hg := h.gap
  have hq := h.Q
  have hu := (hasDerivAt_id' (0:ℝ)).const_sub 2
  have hd := (((hu.pow 2).mul_const (q.gap^2)).mul_const 2).mul_const q.Q
  have he := ((q.dhᵤ.const_mul 8).div hd (by dsimp; positivity)).deriv
  simp only [Pi.div_def, Pi.pow_apply, sub_zero, H₀] at he
  simp only [B, add_zero, sub_zero, D_neg_one]
  rw [he]
  field_simp
  ring

end Ring

end PS

end TruthMines.Results.RingSpinHolonomy
