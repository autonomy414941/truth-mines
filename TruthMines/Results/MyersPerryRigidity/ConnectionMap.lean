module
public import TruthMines.Results.MyersPerryRigidity.FlowIsometry
public import TruthMines.Core.Geometry.Lorentzian.CoordinatePullback
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The five-dimensional Levi-Civita connection as a smooth bilinear map. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Rigid

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {F : VecField5}

abbrev Two := Vec5 →L[ℝ] Vec5 →L[ℝ] Vec5

def connection (m : Sym2Field5) (x : Vec5) : Two :=
  ∑ i, ∑ j, ∑ k, christoffel5 m x k i j •
    (proj5CLM i).smulRight ((proj5CLM j).smulRight (basisVec5 k))

private theorem scale {f : Scalar} (hf : ContDiffOn ℝ ∞ f U) (A : Two) :
    ContDiffOn ℝ ∞ (fun x => f x • A) U := by
  let L : ℝ →L[ℝ] Two := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  have hl : ContDiff ℝ ∞ L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := Two) L
  exact hl.comp_contDiffOn hf

theorem smooth_connection (h : Patch m U) :
    ContDiffOn ℝ ∞ (connection m) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    scale (contDiffOn_christoffel5 h.ho h.hg h.hd k i j) _

theorem apply (m : Sym2Field5) (x u v : Vec5) (k : I) :
    connection m x u v k = ∑ i, ∑ j, christoffel5 m x k i j * u i * v j := by
  simp [connection,_root_.sum_apply,_root_.smul_apply,proj5CLM,basisVec5,Pi.single_apply,
    mul_assoc]

theorem frame (m : Sym2Field5) (x : Vec5) (a b k : I) :
    connection m x (basisVec5 a) (basisVec5 b) k = christoffel5 m x k a b := by
  simp [apply,basisVec5]

abbrev jac := Coordinate.jacobian basisVec5 proj5CLM

theorem jac_eq (hf : DifferentiableAt ℝ F x) (i j : I) :
    jac F x i j = fderiv ℝ F x (basisVec5 j) i := by
  change fderiv ℝ (proj5CLM i ∘ F) x (basisVec5 j) = _
  rw [fderiv_comp x (proj5CLM i).differentiableAt hf,ContinuousLinearMap.fderiv]
  rfl

theorem jac_deriv (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ F U) (k a b : I) :
    pderiv5 a (fun y => jac F y k b) x =
    fderiv ℝ (fderiv ℝ F) x (basisVec5 a) (basisVec5 b) k := by
  have he : (fun y => jac F y k b) =ᶠ[𝓝 x]
      (proj5CLM k ∘ fun y => fderiv ℝ F y (basisVec5 b)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact jac_eq ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)) _ _
  have hd := ((hf.fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec5 b) x)
  unfold pderiv5 Coordinate.partialAlong
  rw [he.fderiv_eq,((proj5CLM k).hasFDerivAt.comp x hc).fderiv]
  simp [proj5CLM]

end Rigid

end TruthMines.Results.MyersPerryRigidity
