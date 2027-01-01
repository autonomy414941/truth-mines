module

public import TruthMines.Results.Zolotarev.Windows
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of a quadratic argument
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing
open Finset
open scoped ContDiff

variable {d n : ℕ} {R : ℝ} {x : Space d}

def quad (R : ℝ) (x : Space d) := (R^2)⁻¹ * ‖x‖^2

def gradient (d : ℕ) (R : ℝ) : Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  (2 / R^2) • (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap

lemma quad_deriv (R : ℝ) (x : Space d) : HasFDerivAt (quad R) (gradient d R x) x := by
  convert! ((hasFDerivAt_id x).norm_sq.const_mul ((R^2)⁻¹)) using 1
  ext y
  simp [gradient,two_smul,innerSL_apply_apply]
  ring

lemma grad_eval (hR : 0 < R) (x : Space d) :
    ‖gradient d R x‖ = 2 / R^2 * ‖x‖ := by
  rw [gradient,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact congrArg _ ((InnerProductSpace.toDual ℝ (Space d)).norm_map x)

lemma gradient_zero (d : ℕ) (hR : 0 < R) (x : Space d) (hx : ‖x‖ ≤ 2*R) :
    ‖iteratedFDeriv ℝ 0 (gradient d R) x‖ ≤ 4/R := by
  rw [norm_iteratedFDeriv_zero,grad_eval hR]
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 / R^2)).trans_eq ?_
  field_simp
  ring

lemma gradient_one (d : ℕ) (hR : 0 < R) (x : Space d) :
    ‖iteratedFDeriv ℝ 1 (gradient d R) x‖ ≤ 2/R^2 := by
  rw [norm_iteratedFDeriv_one,ContinuousLinearMap.fderiv]
  exact (gradient d R).opNorm_le_bound (by positivity) (fun y => (grad_eval hR y).le)

lemma gradient_high (d : ℕ) (R : ℝ) (x : Space d) (hn : 2 ≤ n) :
    ‖iteratedFDeriv ℝ n (gradient d R) x‖ = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (⇑(gradient d R)) = fun _ => gradient d R from
      funext (fun _ => (gradient d R).fderiv),iteratedFDeriv_const_of_ne (by omega)]
    simp

lemma quad_chain {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (R : ℝ) :
    fderiv ℝ (u ∘ (quad R : Space d → ℝ)) =
      fun x => (deriv u ∘ quad R) x • gradient d R x := by
  funext x
  exact (((hu.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt _ (quad_deriv R x)).fderiv

lemma quad_smooth (R : ℝ) : ContDiff ℝ ∞ (quad R : Space d → ℝ) :=
  contDiff_const.mul (contDiff_id.norm_sq ℝ)

lemma mul_gradient {v : Space d → ℝ} (hv : ContDiff ℝ ∞ v) (hR : 0 < R)
    (hx : ‖x‖ ≤ 2*R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => v y • gradient d R y) x‖ ≤
      n * ‖iteratedFDeriv ℝ (n-1) v x‖ * (2/R^2) +
      ‖iteratedFDeriv ℝ n v x‖ * (4/R) := by
  refine (norm_iteratedFDeriv_smul_le hv (gradient d R).contDiff x (by simp : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).trans ?_
  rw [sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,tsub_self]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (gradient_zero d hR _ hx) (norm_nonneg _))
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ,sum_eq_zero,zero_add,Nat.choose_succ_self_right,Nat.add_sub_cancel,
      Nat.add_sub_cancel_left]
    · apply mul_le_mul_of_nonneg_left (gradient_one d hR x) (by positivity)
    · intro i hi
      have he := mem_range.mp hi
      rw [gradient_high d R x (by omega),mul_zero]

end TruthMines.Zolotarev
