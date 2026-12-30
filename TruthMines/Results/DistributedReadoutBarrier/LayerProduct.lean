module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Cross
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A quadratic product estimate for contractive flows. Both generators may be large. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open NormedSpace Set

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private theorem backward (X : R) (b s : ℝ) :
    HasDerivAt (fun t : ℝ => exp ((b-t) • X)) (-(exp ((b-s) • X) * X)) s := by
  have h : HasDerivAt (fun t => b-t) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub b
  simpa [Function.comp_def] using
    (hasDerivAt_exp_smul_const X (b-s)).scomp s h

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem sandwich {P Q : R} (Y : R) (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) :
    ‖P * Y * Q‖ ≤ ‖Y‖ := by
  calc
    _ ≤ ‖P * Y‖ * ‖Q‖ := norm_mul_le _ _
    _ ≤ (1 * ‖Y‖) * 1 := by
      gcongr
      exact (norm_mul_le P Y).trans (by gcongr)
    _ = _ := by ring

private theorem flow_comm {X : R} (Y : R)
    (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • X) * Y - Y * exp (s • X)‖ ≤ ‖X * Y - Y * X‖ * s := by
  let f := fun t : ℝ => exp ((s-t) • X) * Y * exp (t • X)
  let g := fun t : ℝ => exp ((s-t) • X) * (Y * X - X * Y) * exp (t • X)
  have hd : ∀ t, HasDerivAt f (g t) t := by
    intro t
    have h := ((backward X s t).mul_const Y).mul (hasDerivAt_exp_smul_const' X t)
    change HasDerivAt f _ t at h
    convert h using 1
    dsimp [g]
    noncomm_ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => sandwich (Y * X - X * Y) (hx (s-t)) (hx t)) s (right_mem_Icc.mpr hs)
  simp only [f, sub_self, zero_smul, exp_zero, one_mul, sub_zero, mul_one] at h
  rwa [norm_sub_rev, norm_sub_rev (X * Y)]

public theorem product_bound {X Y : R} (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1)
    (hy : ∀ t : ℝ, ‖exp (t • Y)‖ ≤ 1)
    (hz : ∀ t : ℝ, ‖exp (t • (X+Y))‖ ≤ 1) :
    ‖exp (X+Y) - exp X * exp Y‖ ≤ ‖X * Y - Y * X‖ / 2 := by
  let f := fun t : ℝ => exp ((1-t) • (X+Y)) * exp (t • X) * exp (t • Y) - exp (X+Y)
  let g := fun t : ℝ => exp ((1-t) • (X+Y)) *
    (exp (t • X) * Y - Y * exp (t • X)) * exp (t • Y)
  have hd : ∀ t, HasDerivAt f (g t) t := by
    intro t
    have h := (((backward (X+Y) 1 t).mul (hasDerivAt_exp_smul_const' X t)).mul
      (hasDerivAt_exp_smul_const' Y t)).sub_const (exp (X+Y))
    change HasDerivAt f _ t at h
    convert h using 1
    dsimp [g]
    noncomm_ring
  let c := ‖X * Y - Y * X‖
  have hB (t : ℝ) : HasDerivAt (fun x => c * x^2 / 2) (c*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul c).div_const 2 using 1
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (by simp [f]) hB
    (fun x h => (sandwich _ (hz (1-x)) (hy x)).trans (flow_comm Y hx h.1))
    (right_mem_Icc.mpr zero_le_one)
  rw [norm_sub_rev]
  simpa [f, c] using h

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
