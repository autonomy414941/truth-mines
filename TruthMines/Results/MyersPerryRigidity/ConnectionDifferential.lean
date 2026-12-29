module
public import TruthMines.Results.MyersPerryRigidity.MetricDerivative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First and second directional derivatives of a field and its connection. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace LC
variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {V : VecField5}

theorem smooth_map (h : Patch m U) (hv : ContDiffOn ℝ ∞ V U) :
    ContDiffOn ℝ ∞ (nabla m V) U := by
  refine ((hv.fderiv_of_isOpen h.ho (by simp : ∞ + 1 ≤ ∞)).add
    ((Rigid.smooth_connection h).clm_apply hv)).congr ?_
  intro y hy
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fderiv ℝ V y u + ·) (symmetry h hy u (V y))

theorem apply_deriv {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {A : Vec5 → Vec5 →L[ℝ] B} (ha : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ V x)
    (u : Vec5) :
    fderiv ℝ (fun y => A y (V y)) x u =
      A x (fderiv ℝ V x u) + fderiv ℝ A x u (V x) := by
  rw [(ha.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv]
  rfl

theorem fixed_deriv {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {A : Vec5 → Vec5 →L[ℝ] B} (ha : DifferentiableAt ℝ A x) (u v : Vec5) :
    fderiv ℝ (fun y => A y v) x u = fderiv ℝ A x u v := by
  rw [apply_deriv ha (differentiableAt_const v),fderiv_const_apply,_root_.zero_apply,map_zero,zero_add]

theorem entry (m : Sym2Field5) (hv : DifferentiableAt ℝ V x) (i j : I) :
    nabla m V x (basisVec5 j) i = Optics.deriv m (coords ∘ V) x i j := by
  rw [along m hv]
  change (∑ k, basisVec5 j k * covDerivVec10_5 m V x k i) = _
  simp [basisVec5]
  rfl

/-- First evaluate the second derivative on constant coordinate fields. -/
theorem second_entry (h : Patch m U) (hx : x ∈ U) (hv : ContDiffOn ℝ ∞ V U) (i a b : I) :
    fderiv ℝ (nabla m V) x (basisVec5 a) (basisVec5 b) i =
      pderiv5 a (fun z => Optics.deriv m (coords ∘ V) z i b) x := by
  have hd := ((smooth_map h hv).contDiffAt (h.ho.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun y => nabla m V y (basisVec5 b) i) =ᶠ[𝓝 x]
      fun y => Optics.deriv m (coords ∘ V) y i b := by
    filter_upwards [h.ho.mem_nhds hx] with y hy
    exact entry m ((hv.contDiffAt (h.ho.mem_nhds hy)).differentiableAt (by simp)) i b
  have hf := hd.clm_apply (differentiableAt_const (basisVec5 b))
  have hp := ((proj5CLM i).hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq he.symm
  rw [← fixed_deriv hd,pderiv5,Coordinate.partialAlong,hp.fderiv]
  rfl

end LC

end TruthMines.Results.MyersPerryRigidity
