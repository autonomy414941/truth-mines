module
public import TruthMines.Results.MyersPerryRigidity.JetGradient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trace of the shape operator is two on the normalized face. -/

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
open LC Surface
namespace Tube.Affine
namespace Adapted
variable {m : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5} {T : Affine m G N}

theorem normal_trace (d : T.Adapted Z) (hx : x ∈ horizon) :
    (∑ i, nabla m (vector m T.param) x (basisVec5 i) i) = 2 := by
  let F := nabla m (vector m T.param) x
  let n := fderiv ℝ T.param x
  let p := T.L x
  let B := (F - n.smulRight p).toLinearMap
  have hb (u : Vec5) : B u = F u - n u • p := rfl
  have hp : n p = 1 := T.ds (T.contains hx)
  have hz : n (Z x) = 0 := T.tangent_zero hx (d.seed.tangent _ hx)
  have hf : n (B p) = 0 := by
    have h : n (F p) = 1 := d.normal_deriv hx
    rw [hb,map_sub,map_smul,h,hp,smul_eq_mul,mul_one,sub_self]
  have ht (u : Vec5) (hu : n u = 0) : B u = omega m Z x u • Z x := by
    have h := (d.seed.tangent_iff hx u).mpr (by
      rw [← d.grad_face hx,recover d.seed.patch (T.contains hx)]
      exact hu)
    rw [hb,hu,zero_smul,sub_zero]
    exact d.recur hx h
  have he := trace_restriction B (omega m Z x).toLinearMap n p (Z x) hp hz hf ht
  have hs : (∑ i, n (basisVec5 i) * p i) = 1 := by
    rw [← hp]
    conv_rhs => rw [vec5_eq_sum_proj_basis p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  change (∑ i, B (basisVec5 i) i) = omega m Z x (Z x) at he
  simp only [hb,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,hs,
    d.seed.unit_form hx] at he
  change (∑ i, F (basisVec5 i) i) = 2
  linarith only [he]

end Adapted

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
