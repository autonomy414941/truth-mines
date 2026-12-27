module

public import TruthMines.Results.RingSpinMoments.RayCurvature
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Differentiating the action of an endomorphism on a section. -/
@[expose] public noncomputable section
open Matrix
open scoped ContDiff
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def action (M : MatFn) (ψ : Point → Vec) (p : Point) : Vec :=
  atPoint p M *ᵥ ψ p

lemma val_diff (f : FieldFn) (p : Point) :
    DifferentiableAt ℝ (fun q => value q f) p :=
  (smooth_val f).differentiable (by simp) _

lemma action_diff {p : Point} {ψ : Point → Vec} (h : DifferentiableAt ℝ ψ p)
    (M : MatFn) : DifferentiableAt ℝ (action M ψ) p := by
  apply differentiableAt_pi.mpr
  intro i
  exact DifferentiableAt.fun_sum (u := Finset.univ)
    (A := fun j q => value q (M i j) * ψ q j)
    (fun j _ => (val_diff (M i j) p).mul (differentiableAt_pi.mp h j))

lemma action_deriv {p : Point} {ψ : Point → Vec} (h : DifferentiableAt ℝ ψ p)
    (M : MatFn) (v : Point) :
    fderiv ℝ (action M ψ) p v =
      atPoint p ((pd v).toLinearMap.mapMatrix M) *ᵥ ψ p +
        atPoint p M *ᵥ fderiv ℝ ψ p v := by
  funext i
  have e := fderiv_apply (action_diff h M) i
  have es := DFunLike.congr_fun e v
  change fderiv ℝ (fun q => ∑ j, value q (M i j) * ψ q j) p v =
    fderiv ℝ (action M ψ) p v i at es
  rw [Pi.add_apply, ← es, fderiv_fun_sum
    (A := fun j q => value q (M i j) * ψ q j)
    (fun j _ => (val_diff (M i j) p).mul (differentiableAt_pi.mp h j)), _root_.sum_apply]
  rw [mulVec, mulVec, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (val_diff (M i j) p) (differentiableAt_pi.mp h j), fderiv_apply h j]
  change value p (M i j) * fderiv ℝ ψ p v j + ψ p j * fderiv ℝ (M i j).val p v =
    fderiv ℝ (M i j).val p v * ψ p j + value p (M i j) * fderiv ℝ ψ p v j
  rw [add_comm,mul_comm (ψ p j)]

end Kelvin

end TruthMines.Results.RingSpinMoments
