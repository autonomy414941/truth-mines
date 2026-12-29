module
public import TruthMines.Results.MyersPerryRigidity.HorizonSeed
public import TruthMines.Results.MyersPerryRigidity.ConnectionDifferential
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recurrence of the normalized horizon generator and its connection one-form. -/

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
variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {V : VecField5}

theorem separate (h : Patch m U) (hx : x ∈ U) {u v : Vec5}
    (he : ∀ w, bilinForm5 (m x) u w = bilinForm5 (m x) v w) : u = v := by
  have ha : (m x) *ᵥ coords u = (m x) *ᵥ coords v := by
    ext i
    have hi := he (basisVec5 i)
    rw [bilinForm5_symm (h.hs x hx) u,bilinForm5_symm (h.hs x hx) v,at_left,at_left] at hi
    exact hi
  have hb := congrArg (fun w => (m x)⁻¹ *ᵥ w) ha
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.hd _ hx)),
    one_mulVec,one_mulVec] at hb
  exact coords.injective hb

/-- On tangents, this coefficient specifies the entire derivative of V. -/
def omega (m : Sym2Field5) (V : VecField5) (x : Vec5) : Vec5 →L[ℝ] ℝ :=
  (V x 0)⁻¹ • ((proj5CLM 0).comp (nabla m V x))

theorem omega_apply (m : Sym2Field5) (V : VecField5) (y u : Vec5) :
    omega m V y u = (V y 0)⁻¹ * nabla m V y u 0 := rfl

namespace Seed
variable (d : Seed m U V)
include d

theorem at_face (hx : x ∈ horizon) : DifferentiableAt ℝ V x :=
  (d.smooth.contDiffAt (d.patch.ho.mem_nhds (d.contains hx))).differentiableAt (by simp)

theorem form_smooth : ContDiffOn ℝ ∞ (omega m V) horizon :=
  (((smoothComponent5 d.smooth 0).mono d.contains).inv (fun _ hy => (d.pos _ hy).ne')).smul
    (contDiffOn_const.clm_comp ((smooth_map d.patch d.smooth).mono d.contains))

theorem form_diff (hx : x ∈ horizon) : DifferentiableAt ℝ (omega m V) x := by
  have ha := ((smooth_map d.patch d.smooth).contDiffAt
    (d.patch.ho.mem_nhds (d.contains hx))).differentiableAt (by simp)
  have ht := Multiplier.diff d.patch (d.contains hx) (smoothComponent5 d.smooth 0)
  exact (ht.inv (d.pos _ hx).ne').smul ((differentiableAt_const _).clm_comp ha)

theorem unit_form (hx : x ∈ horizon) : omega m V x (V x) = 1 := by
  rw [omega_apply,d.gravity _ hx,inv_mul_cancel₀ (d.pos _ hx).ne']

theorem tangent_iff (hx : x ∈ horizon) (u : Vec5) :
    fderiv ℝ radius x u = 0 ↔ bilinForm5 (m x) (V x) u = 0 := by
  obtain ⟨b,hb,he⟩ := d.normal _ hx
  have h : bilinForm5 (m x) (MyersPerryRigidity.normal m x) u = fderiv ℝ radius x u :=
    recover d.patch (d.contains hx) radius u
  rw [he,bilinForm5_smul_left,h,mul_eq_zero,or_iff_right hb.ne']

theorem recurrent (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    nabla m V x u = omega m V x u • V x := by
  obtain ⟨b,hb,he⟩ := d.normal _ hx
  let c := bilinForm5 (m x) (nabla m V x u) x
  have hc : nabla m V x u = c • MyersPerryRigidity.normal m x := by
    apply separate d.patch (d.contains hx)
    intro w
    have ha : fderiv ℝ radius x (w - fderiv ℝ radius x w • x) = 0 := by
      rw [map_sub,map_smul,euler hx,smul_eq_mul,mul_one,sub_self]
    have hh := d.geodesic x hx u _ hu ha
    rw [bilinForm5_smul_left,show bilinForm5 (m x) (MyersPerryRigidity.normal m x) w =
      fderiv ℝ radius x w from recover d.patch (d.contains hx) radius w]
    rw [show w - fderiv ℝ radius x w • x = w + (-fderiv ℝ radius x w) • x by
      rw [neg_smul,sub_eq_add_neg],bilinForm5_add_right,bilinForm5_smul_right] at hh
    unfold c
    linarith only [hh]
  have ha : nabla m V x u = (c/b) • V x := by rw [hc,he,smul_smul,div_mul_cancel₀ _ hb.ne']
  rw [omega_apply,ha,PiLp.smul_apply,smul_eq_mul,← mul_assoc,mul_comm (V x 0)⁻¹,
    mul_assoc,inv_mul_cancel₀ (d.pos _ hx).ne',mul_one]

end Seed

end Surface

end TruthMines.Results.MyersPerryRigidity
