module
public import TruthMines.Results.MyersPerryRigidity.JetRate
public import TruthMines.Results.MyersPerryRigidity.TangentialSlots
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The connection term after restriction to the null face. -/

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
namespace Factor
variable {m H : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5} {T : Affine m G N}
    {k : ℕ} (a : T.Factor Z (k+1) H) (d : T.Adapted Z)
    (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
include a d hv

theorem kernel_right (hx : x ∈ horizon) (w : Vec5) : bilinForm5 (H x) w (Z x) = 0 := by
  rw [bilinForm5_symm (a.symmetric d.seed.patch (T.contains hx)),a.kernel d hv hx]

theorem kill_motion (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    Kills u (motion m H Z x) := by
  intro j
  rw [motion_pair m H (d.seed.at_face hx),d.seed.recurrent hx hu,bilinForm5_smul_right,
    a.kernel_right d hv hx,mul_zero]

theorem kill_slot (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    Kills u (fun i j => Palatini.mixed m H Z x i j + motion m H Z x i j) := by
  have M := d.seed.patch
  have hy := T.contains hx
  have h : Smooth2 T.region H := a.smooth
  have h₀ (y : Vec5) (hp : y ∈ horizon) (j : I) : slot H Z y j = 0 :=
    (LC.at_left (H y) j (Z y)).symm.trans (a.kernel_right d hv hp _)
  intro j
  have hf : ContDiffOn ℝ ∞ (fun y => slot H Z y j) T.region :=
    ContDiffOn.sum (s := Finset.univ) fun i _ => (h j i).mul (smoothComponent5 d.seed.smooth i)
  have hh : EqOn (fun y => slot H Z y j) (fun _ => (0 : ℝ)) horizon := fun _ hp => h₀ _ hp j
  rw [mixed_pair M hy h d.seed.smooth (h₀ x hx),
    congr_tangent hx (diff M hy hf) (differentiableAt_const _) hh hu,
    fderiv_const_apply,_root_.zero_apply]

theorem contract_face (hx : x ∈ horizon) {u v : Vec5} (hu : fderiv ℝ radius x u = 0)
    (hw : fderiv ℝ radius x v = 0) :
    test (contract T.param (changeConn m H)) u v x = -bilinForm5 (lie H Z x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hi := (a.kill_slot d hv hx hu).sub
    (Kills.normal (T.tangent_zero hx hu) (fun j => ∑ b, changeConn m H x b b j))
  have hj := a.kill_slot d hv hx hw
  have he : bilinForm5 (-(lie H Z x)) u v = -bilinForm5 (lie H Z x) u v := by
    simp only [bilinForm5,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [← he]
  apply Kills.split hi hj
  intro i j
  rw [contracted M hy,Matrix.neg_apply,lie,of_apply,
    ← lie_drift M hy (a.symmetric M hy) Z i j]
  simp only [Palatini.mixed,Palatini.drift,d.grad_face hx]
  ring

end Factor

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
