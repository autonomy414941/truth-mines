module

public import TruthMines.Results.VacuumHarmonicContinuation.DoubleRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact flux identity on the double-radius balls -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

def rim (t : ℝ) (om : Sphere) : V := point t ((2*(-t)) • (om : Vec3))

def rimTerm (G : Idx → V → ℝ) (t : ℝ) (om : Sphere) :=
  G 0 (rim t om) + ∑ i : J, (om : Vec3) i * (1/2 * G i.succ (rim t om))

def boundary (G : Idx → V → ℝ) (t : ℝ) :=
  2 * (2*(-t))^2 * ∫ om, rimTerm G t om ∂sphereMeasure3

variable {t R : ℝ} {G : Idx → V → ℝ}

theorem rim_norm (ht : t < 0) (om : Sphere) : ‖space (rim t om)‖ = 2*(-t) := by
  have he : ‖(om : Vec3)‖ = 1 := by simp
  rw [rim,point_space,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]

theorem rim_mem (ht : t ∈ times R) (om : Sphere) : rim t om ∈ outer R :=
  ⟨ht.1,ht.2,(rim_norm ht.2 om).le⟩

theorem moving_cut (ht : t < 0) (hg : ∀ x ∈ ball t, Regular G (point t x)) :
    HasDerivAt (fun s => cut s (G 0)) (cut t (flatDiv G) - boundary G t) t := by
  have he : ∀ x ∈ ballAt (2*t), Regular G (compress (point (2*t) x)) := by
    intro x hx
    rw [compress_point]
    exact hg x (by simpa only [ball,ballAt,mul_neg] using hx)
  have hd := movingClosedBall_spacetimeDiv4_eq (regular_open (reduceCurrent G))
    (t := 2*t) (by linarith) (fun x hx => reduce_reg (he x hx))
    (fun i _ hp => (hp i).contDiffWithinAt)
  have hi : (∫ x in ballAt (2*t), flatDiv (reduceCurrent G) (point (2*t) x)) =
      1/2 * cut t (flatDiv G) := by
    have hball : ballAt (2*t) = ball t := by simp [ball,ballAt]
    rw [cut,← hball,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    simp only [flatDiv,reduce_partial (he _ hx),compress_point,Finset.mul_sum]
  have hd' : HasDerivAt (reducedCut G)
      (1/2 * cut t (flatDiv G) - (2*(-t))^2 * ∫ om, rimTerm G t om ∂sphereMeasure3) (2*t) := by
    rw [← hi]
    refine hd.congr_deriv ?_
    have heq (i : J) : spatialIdx4 i = i.succ := rfl
    simp only [reduceCurrent,rimTerm,rim,scaleDir,ite_true,one_mul,heq,Fin.succ_ne_zero,
      ite_false,mul_neg,compress_point,flatDiv,point,ballAt]
  have hd'' := hd'.comp t ((hasDerivAt_id' t).const_mul 2)
  simp only [Function.comp_def,reduced_cut,mul_one] at hd''
  refine hd''.congr_deriv ?_
  unfold boundary
  ring

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
