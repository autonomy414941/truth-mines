module
public import TruthMines.Results.MyersPerryRigidity.HorizonConnection
public import TruthMines.Results.MyersPerryRigidity.DirectionalCurvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tangential curvature of a recurrent null line. All derivatives use the ambient fields. -/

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
open Congruence
open LC
namespace Surface
variable {m : Sym2Field5} {U : Set Vec5} {V : VecField5} {x : Vec5}

def remainder (m : Sym2Field5) (V : VecField5) (y : Vec5) :=
  nabla m V y y - omega m V y y • V y

def curl (A : Vec5 → Vec5 →L[ℝ] ℝ) (x u v : Vec5) :=
  fderiv ℝ A x u v - fderiv ℝ A x v u

namespace Seed
variable (d : Seed m U V)
include d

theorem extension (v : Vec5) : EqOn (fun y => nabla m V y v)
    (fun y => omega m V y v • V y + fderiv ℝ radius y v • remainder m V y) horizon := by
  intro y hy
  have ha : fderiv ℝ radius y (v - fderiv ℝ radius y v • y) = 0 := by
    rw [map_sub,map_smul,euler hy,smul_eq_mul,mul_one,sub_self]
  have he := d.recurrent hy ha
  rw [map_sub,map_smul,map_sub,map_smul,sub_smul,smul_assoc,sub_eq_iff_eq_add] at he
  dsimp only
  rw [he,remainder,smul_sub]
  abel

theorem second (hx : x ∈ horizon) {u v : Vec5}
    (hu : fderiv ℝ radius x u = 0) (hv : fderiv ℝ radius x v = 0) :
    fderiv ℝ (nabla m V) x u v =
      omega m V x v • fderiv ℝ V x u + fderiv ℝ (omega m V) x u v • V x +
      fderiv ℝ (fderiv ℝ radius) x u v • remainder m V x := by
  have hb := ((smooth_map d.patch d.smooth).contDiffAt
    (d.patch.ho.mem_nhds (d.contains hx))).differentiableAt (by simp)
  have hn := ((smooth_radius.fderiv_of_isOpen Ref.open_ref (by simp : ∞ + 1 ≤ ∞)).contDiffAt
    (Ref.open_ref.mem_nhds (Cylinder.sphere_mem hx))).differentiableAt (by simp)
  have ho := d.form_diff hx
  have hd := d.at_face hx
  have hw : DifferentiableAt ℝ (remainder m V) x :=
    (hb.clm_apply differentiableAt_id).sub ((ho.clm_apply differentiableAt_id).smul hd)
  have hc := differentiableAt_const (𝕜 := ℝ) (x := x) v
  have h₁ : DifferentiableAt ℝ (fun y => omega m V y v • V y) x := (ho.clm_apply hc).smul hd
  have h₂ : DifferentiableAt ℝ (fun y => fderiv ℝ radius y v • remainder m V y) x := (hn.clm_apply hc).smul hw
  rw [← fixed_deriv hb,congr_tangent hx (hb.clm_apply hc) (h₁.fun_add h₂) (d.extension v) hu]
  rw [fderiv_fun_add h₁ h₂,fderiv_fun_smul (ho.clm_apply hc) hd,
    fderiv_fun_smul (hn.clm_apply hc) hw]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,hv,
    fixed_deriv ho,fixed_deriv hn,zero_smul,zero_add]

theorem curvature_restriction (hx : x ∈ horizon) {u v : Vec5}
    (hu : fderiv ℝ radius x u = 0) (hv : fderiv ℝ radius x v = 0) :
    curvatureMap m V x u v = curl (omega m V) x u v • V x := by
  have hs := (smooth_radius.contDiffAt
    (Ref.open_ref.mem_nhds (Cylinder.sphere_mem hx))).isSymmSndFDerivAt (by simp) u v
  have he (w : Vec5) (hw : fderiv ℝ radius x w = 0) :
      fderiv ℝ V x w = omega m V x w • V x - Rigid.connection m x w (V x) :=
    eq_sub_of_add_eq ((value m V x w).symm.trans (d.recurrent hx hw))
  change curvature m V x u v = _
  rw [curvature,d.second hx hu hv,d.second hx hv hu,hs,he u hu,he v hv,d.recurrent hx hu,
    d.recurrent hx hv,map_smul,map_smul,curl,sub_smul,smul_sub,smul_sub,smul_comm (omega m V x v)
      (omega m V x u)]
  abel

end Seed

end Surface

end TruthMines.Results.MyersPerryRigidity
