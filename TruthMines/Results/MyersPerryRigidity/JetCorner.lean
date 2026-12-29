module
public import TruthMines.Results.MyersPerryRigidity.JetContraction
public import TruthMines.Results.MyersPerryRigidity.SymbolTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The null Hessian kills the raised tensor on tangential restriction. -/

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
open Palatini
namespace Adapted
variable {m : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5} {T : Affine m G N}

theorem div_normal (d : T.Adapted Z) (hx : x ∈ horizon) : Palatini.expansion m T.param x = 2 := by
  have hn := regular T.open_region (T.contains hx) (smooth_vector d.seed.patch T.param_smooth)
  rw [← d.normal_trace hx]
  exact Finset.sum_congr rfl fun i _ => (LC.entry m hn i i).symm

end Adapted

namespace Factor
variable {m H : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5} {T : Affine m G N}
    {k : ℕ} (a : T.Factor Z (k+1) H) (d : T.Adapted Z)
    (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
include a d hv

theorem kill_corner (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    Kills u (corner m T.param H x) := by
  have hy := T.contains hx
  have M := d.seed.patch
  have he (b : I) : (∑ i, Hess m T.param x b i * u i) = omega m Z x u * pderiv5 b T.param x := by
    have hh := d.hess_face hx hu (basisVec5 b)
    rw [bilinForm5_symm (symm_Hess M hy T.param_smooth),LC.at_left] at hh
    exact hh
  intro j
  have hk := a.kernel_right d hv hx (basisVec5 j)
  rw [← d.grad_face hx,LC.at_left] at hk
  change (∑ b, H x j b * grad m T.param x b) = 0 at hk
  simp only [corner,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_right_comm _ (raised m H x _ j),← Finset.sum_mul,he]
  simp only [mul_assoc,← Finset.mul_sum,raise_pair M hy,hk,mul_zero]

theorem kill_sum (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    Kills u (fun i j => corner m T.param H x i j +
      pderiv5 i T.param x * raisedDiv m H x j + motion m H Z x i j) :=
  ((a.kill_corner d hv hx hu).add
    (Kills.normal (T.tangent_zero hx hu) (raisedDiv m H x))).add (a.kill_motion d hv hx hu)

theorem ric_face (hx : x ∈ horizon) {u v : Vec5} (hu : fderiv ℝ radius x u = 0)
    (hw : fderiv ℝ radius x v = 0) :
    test (ric m (symbol m T.param H)) u v x =
      -bilinForm5 (lie H Z x) u v - 2 * bilinForm5 (H x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  let R : Matrix I I ℝ := of fun i j => -lieDerivMetric5 Z H x i j - 2 * H x i j -
    Hess m T.param x i j * tr m H x
  have he : bilinForm5 R u v =
      -bilinForm5 (lie H Z x) u v - 2 * bilinForm5 (H x) u v := by
    have ht := d.hess_face hx hu v
    rw [T.tangent_zero hx hw,mul_zero] at ht
    have ha : bilinForm5 R u v =
        -bilinForm5 (lie H Z x) u v - 2 * bilinForm5 (H x) u v -
        tr m H x * bilinForm5 (of (Hess m T.param x)) u v := by
      simp only [R,lie,bilinForm5,of_apply,Finset.mul_sum,← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [ha,ht,mul_zero,sub_zero]
  rw [← he]
  apply Kills.split (a.kill_sum d hv hx hu) ((a.kill_sum d hv hx hw).sub
    (Kills.normal (T.tangent_zero hx hw) (fun i => pderiv5 i (tr m H) x)))
  intro i j
  rw [ric,of_apply,Finset.sum_sub_distrib,div_symbol M hy T.param_smooth a.smooth,
    trace_slot M hy T.param_smooth a.smooth (fun _ hy => a.symmetric M hy),
    d.div_normal hx]
  dsimp only [R,of_apply]
  rw [← lie_drift M hy (a.symmetric M hy) Z i j]
  simp only [Palatini.drift,d.grad_face hx]
  ring
/-- The indicial transport equation on arbitrary horizon tangents, with
no auxiliary angular coordinates. -/
theorem recursion (hx : x ∈ horizon) {u v : Vec5} (hu : fderiv ℝ radius x u = 0)
    (hw : fderiv ℝ radius x v = 0) :
    bilinForm5 (lie H Z x) u v = -((k:ℝ)+1) * bilinForm5 (H x) u v := by
  have he : test (middle m T.param H) u v x =
      test (contract T.param (changeConn m H)) u v x +
      test (ric m (symbol m T.param H)) u v x := by
    simp only [test,middle,bilinForm5,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  rw [a.middle_face d hv hx hu hw,a.contract_face d hv hx hu hw,a.ric_face d hv hx hu hw] at he
  linarith only [he]

end Factor

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
