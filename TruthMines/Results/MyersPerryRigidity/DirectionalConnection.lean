module
public import TruthMines.Results.MyersPerryRigidity.CylinderIsometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Levi-Civita derivatives with ambient vector arguments. -/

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
variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {Y Z : VecField5} {a : Scalar}

/-- Covariant derivative with the directional slot displayed as a linear map. -/
def nabla (m : Sym2Field5) (Y : VecField5) (x : Vec5) : Vec5 →L[ℝ] Vec5 :=
  fderiv ℝ Y x + (Rigid.connection m x).flip (Y x)

theorem value (m : Sym2Field5) (Y : VecField5) (x u : Vec5) :
    nabla m Y x u = fderiv ℝ Y x u + Rigid.connection m x u (Y x) := rfl

theorem symmetry (h : Patch m U) (hx : x ∈ U) (u v : Vec5) :
    Rigid.connection m x u v = Rigid.connection m x v u := by
  ext k
  rw [Rigid.apply,Rigid.apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show christoffel5 m x k j i = christoffel5 m x k i j from
    Coordinate.christoffel_symm basisVec5 h.ho h.hs hx k j i]
  ring

theorem congr_tangent {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F H : Vec5 → B} (hx : x ∈ horizon) (hf : DifferentiableAt ℝ F x)
    (hh : DifferentiableAt ℝ H x) (he : EqOn F H horizon)
    {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    fderiv ℝ F x u = fderiv ℝ H x u := by
  have hp := Cylinder.sphere_mem hx
  have h : F ∘ project =ᶠ[𝓝 x] H ∘ project := by
    filter_upwards [Ref.open_ref.mem_nhds hp] with y hy
    exact he (project_mem hy)
  have hd := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ F (project x) by rwa [project_eq hx])
      (project_diff hp),
    fderiv_comp _ (show DifferentiableAt ℝ H (project x) by rwa [project_eq hx])
      (project_diff hp)] at hd
  simpa only [ContinuousLinearMap.comp_apply,project_deriv hp,hu,zero_smul,sub_zero,
    show radius x = 1 from hx,inv_one,one_smul,project_eq hx] using DFunLike.congr_fun hd u

theorem congr (m : Sym2Field5) (hx : x ∈ horizon) (hy : DifferentiableAt ℝ Y x)
    (hz : DifferentiableAt ℝ Z x) (he : EqOn Y Z horizon)
    {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    nabla m Y x u = nabla m Z x u := by
  rw [value,value,congr_tangent hx hy hz he hu,he hx]

theorem scale (m : Sym2Field5) (ha : DifferentiableAt ℝ a x)
    (hy : DifferentiableAt ℝ Y x) (u : Vec5) :
    nabla m (fun y => a y • Y y) x u =
      a x • nabla m Y x u + fderiv ℝ a x u • Y x := by
  rw [value,value,fderiv_fun_smul ha hy]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    map_smul,smul_add]
  rw [add_right_comm]

theorem sub (m : Sym2Field5) (hy : DifferentiableAt ℝ Y x)
    (hz : DifferentiableAt ℝ Z x) (u : Vec5) :
    nabla m (fun y => Y y - Z y) x u = nabla m Y x u - nabla m Z x u := by
  rw [value,value,value,fderiv_fun_sub hy hz]
  simp only [_root_.sub_apply,map_sub]
  abel

theorem along (m : Sym2Field5) (hy : DifferentiableAt ℝ Y x) (u : Vec5) :
    nabla m Y x u = covDerivAlongVec5 m u Y x := by
  ext k
  rw [value,PiLp.add_apply,Flow.component hy,Rigid.apply]
  change _ = ∑ i, u i * (pderiv5 i (fun z => Y z k) x + ∑ j, christoffel5 m x k i j * Y x j)
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem smooth (h : Patch m U) (hy : ContDiffOn ℝ ∞ Y U) (hz : ContDiffOn ℝ ∞ Z U) :
    ContDiffOn ℝ ∞ (fun y => nabla m Y y (Z y)) U :=
  ((hy.fderiv_of_isOpen h.ho (by simp)).clm_apply hz).add
    (((Rigid.smooth_connection h).clm_apply hz).clm_apply hy)

end LC

end TruthMines.Results.MyersPerryRigidity
