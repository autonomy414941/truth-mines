module
public import TruthMines.Results.MyersPerryRigidity.HorizonConnection
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The null transverse field determined by the horizon one-form. -/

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

def dual (m : Sym2Field5) (V : VecField5) :=
  fun y => coords.symm ((m y)⁻¹ *ᵥ fun i => omega m V y (basisVec5 i))

def transverse (m : Sym2Field5) (V : VecField5) (y : Vec5) :=
  dual m V y + (-(bilinForm5 (m y) (dual m V y) (dual m V y) / 2)) • V y

namespace Seed
variable (d : Seed m U V)
include d

theorem dual_pair (hx : x ∈ horizon) (u : Vec5) :
    bilinForm5 (m x) (dual m V x) u = omega m V x u := by
  rw [bilinForm5_symm (d.patch.hs _ (d.contains hx))]
  change form (m x) (coords u) (coords (dual m V x)) = _
  rw [Ref.form_dot]
  rw [dual,ContinuousLinearEquiv.apply_symm_apply,mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (d.patch.hd _ (d.contains hx))),one_mulVec]
  conv_rhs => rw [vec5_eq_sum_proj_basis u]
  simp only [map_sum,map_smul,smul_eq_mul,dotProduct]
  rfl

theorem null_slot (hx : x ∈ horizon) (u : Vec5) (hu : fderiv ℝ radius x u = 0) :
    bilinForm5 (m x) (transverse m V x) u = omega m V x u := by
  rw [transverse,bilinForm5_add_left,bilinForm5_smul_left,d.dual_pair hx,
    (d.tangent_iff hx u).mp hu,mul_zero,add_zero]

theorem cross_pair (hx : x ∈ horizon) :
    bilinForm5 (m x) (V x) (transverse m V x) = 1 := by
  rw [bilinForm5_symm (d.patch.hs _ (d.contains hx)),d.null_slot hx _ (d.tangent _ hx),
    d.unit_form hx]

theorem outward (hx : x ∈ horizon) : 0 < fderiv ℝ radius x (transverse m V x) := by
  have he := d.cross_pair hx
  obtain ⟨b,hb,hv⟩ := d.normal _ hx
  rw [hv,bilinForm5_smul_left,show bilinForm5 (m x) (MyersPerryRigidity.normal m x) _ =
    fderiv ℝ radius x (transverse m V x) from recover d.patch (d.contains hx) radius _] at he
  exact pos_of_mul_pos_right (zero_lt_one.trans_eq he.symm) hb.le

theorem transverse_null (hx : x ∈ horizon) : quadForm5 (m x) (transverse m V x) = 0 := by
  have he := d.cross_pair hx
  rw [quadForm5,transverse,bilinForm5_add_left,bilinForm5_smul_left,← transverse,he,mul_one]
  rw [transverse,bilinForm5_add_right,bilinForm5_smul_right,d.dual_pair hx (V x),d.unit_form hx]
  ring

theorem invariant_form (ht : TimeInvariant U m) : TimeInvariant U (omega m V) := by
  intro y hy s
  have he : (fun z => V (z + s • basisVec5 0)) =ᶠ[𝓝 y] V := by
    filter_upwards [d.patch.ho.mem_nhds hy] with z hz
    exact d.stat z hz s
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  have hc : Rigid.connection m (translate s y) = Rigid.connection m y := by
    simp only [Rigid.connection,ht.gamma d.patch.ho _ hy s]
  change fderiv ℝ V (translate s y) = _ at hd
  simp only [omega,nabla,d.stat _ hy s,hd,hc]

theorem transverse_stationary (ht : TimeInvariant U m) : stationaryOn (transverse m V) horizon := by
  intro y hy s
  have hm := d.contains hy
  simp only [transverse,dual,d.invariant_form ht _ hm s,d.stat _ hm s,ht _ hm s]

theorem dual_smooth : ContDiffOn ℝ ∞ (dual m V) horizon := by
  refine coords.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  change ContDiffOn ℝ ∞ (fun y => ∑ j, (m y)⁻¹ i j * omega m V y (basisVec5 j)) horizon
  exact ContDiffOn.sum fun j _ => ((Coordinate.smooth_inv d.patch.hg d.patch.hd i j).mono
    d.contains).mul (d.form_smooth.clm_apply contDiffOn_const)

theorem transverse_smooth : ContDiffOn ℝ ∞ (transverse m V) horizon := by
  have h (i) := smoothComponent5 d.dual_smooth i
  have hq : ContDiffOn ℝ ∞ (fun y => bilinForm5 (m y) (dual m V y) (dual m V y)) horizon :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((d.patch.hg i j).mono d.contains).mul (h i)).mul (h j)
  exact d.dual_smooth.add ((hq.div_const 2).neg.smul (d.smooth.mono d.contains))

end Seed

end Surface

end TruthMines.Results.MyersPerryRigidity
