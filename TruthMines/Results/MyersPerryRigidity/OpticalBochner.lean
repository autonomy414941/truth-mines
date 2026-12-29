module
public import TruthMines.Results.MyersPerryRigidity.OpticalDivergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar vacuum Bochner identity in the five-dimensional calculus. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
namespace Optics

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {u : Scalar}

def shape (m : Sym2Field5) (u : Scalar) (x : Vec5) : Mat :=
  (m x)⁻¹ * of (Hess m u x)

theorem deriv_grad (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) :
    deriv m (grad m u) x = shape m u x := by
  ext i j
  rw [deriv,of_apply,pd_grad h hx hu,sub_add_cancel,shape,mul_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (hess_symm h hx hu _ _)

theorem divergence_grad (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) :
    divergence m (grad m u) x = scalarBox m u x := by
  simp only [divergence,deriv,of_apply,pd_grad h hx hu,sub_add_cancel,scalarBox,Hess]
  rw [Finset.sum_comm]

theorem acceleration_grad (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) (i : I) :
    acceleration m (grad m u) x i = (1/2 : ℝ) * grad m (pair m u u) x i := by
  simp only [acceleration,deriv_grad h hx hu,shape,mul_apply,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  change _ = (1/2 : ℝ) * ∑ j, (m x)⁻¹ i j * pderiv5 j (pair m u u) x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_pair h hx hu hu,← two_mul,← mul_assoc,← mul_assoc]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem divergence_scale {Y Z : Current} {c : ℝ} (h : Patch m U) (hx : x ∈ U)
    (hz : ∀ i, ContDiffOn ℝ ∞ (fun z => Z z i) U)
    (he : ∀ y ∈ U, ∀ i, Y y i = c * Z y i) :
    divergence m Y x = c * divergence m Z x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : EqOn (fun z => Y z i) (fun z => c * Z z i) U := fun _ hy => he _ hy i
  simp only [deriv,of_apply,pd_congr h.ho hx hs,pd_scale h hx (hz i),he x hx,
    mul_add,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => by ring)

/-- Vacuum suffices at the point. The scalar and the metric are smooth on the patch. -/
theorem bochner (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ∀ i j, ricci5 m x i j = 0) :
    (1/2 : ℝ) * scalarBox m (pair m u u) x =
      (shape m u x * shape m u x).trace + pair m u (scalarBox m u) x := by
  have he : EqOn (divergence m (grad m u)) (scalarBox m u) U :=
    fun _ hy => divergence_grad h hy hu
  have hr := acceleration_div h hx (cd_grad h hu) hv
  rw [divergence_scale h hx (cd_grad h (cd_pair h hu hu))
    (fun _ hy => acceleration_grad h hy hu),divergence_grad h hx (cd_pair h hu hu),
    deriv_grad h hx hu] at hr
  simp only [pd_congr h.ho hx he] at hr
  exact hr

end Optics

end TruthMines.Results.MyersPerryRigidity
