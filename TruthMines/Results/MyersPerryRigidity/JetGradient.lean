module
public import TruthMines.Results.MyersPerryRigidity.JetData
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Null and first order data of the signed defining function. -/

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
  (d : T.Adapted Z)
include d

theorem grad_face (hx : x ∈ horizon) : vector m T.param x = Z x := by
  have hy := T.contains hx
  apply Surface.separate d.seed.patch hy
  intro w
  obtain ⟨a,Y,hY,hw⟩ := T.split hy w
  have h : bilinForm5 (m x) (Z x) (T.L x) = 1 := d.one hy
  rw [recover d.seed.patch hy,hw,map_add,map_smul,T.ds hy,T.tangent_zero hx (hY.tangent _ hx),
    bilinForm5_add_right,bilinForm5_smul_right,h,(d.seed.tangent_iff hx _).mp (hY.tangent _ hx)]
  rfl

theorem recur (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    nabla m (vector m T.param) x u = omega m Z x u • Z x := by
  rw [LC.congr m hx (regular T.open_region (T.contains hx)
    (smooth_vector d.seed.patch T.param_smooth)) (d.seed.at_face hx)
    (fun _ hp => d.grad_face hp) hu,d.seed.recurrent hx hu]

theorem hess_face (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) (v : Vec5) :
    bilinForm5 (of (Hess m T.param x)) u v = omega m Z x u * fderiv ℝ T.param x v := by
  have M := d.seed.patch
  rw [← LC.hessian M (T.contains hx) T.param_smooth,d.recur hx hu,bilinForm5_smul_left,
    ← recover M (T.contains hx) T.param, d.grad_face hx]

theorem normal_deriv (hx : x ∈ horizon) :
    fderiv ℝ T.param x (nabla m (vector m T.param) x (T.L x)) = 1 := by
  have M := d.seed.patch
  have hy := T.contains hx
  rw [← recover M hy T.param,d.grad_face hx,bilinForm5_symm (M.hs _ hy),
    LC.hessian M hy T.param_smooth,bilinForm5_symm (symm_Hess M hy T.param_smooth),
    d.hess_face hx (d.seed.tangent _ hx),d.seed.unit_form hx,T.ds hy,one_mul]

theorem norm_zero (hx : x ∈ horizon) : pair m T.param T.param x = 0 := by
  rw [← pair_vector,d.grad_face hx,T.tangent_zero hx (d.seed.tangent _ hx)]

theorem norm_rate (hx : x ∈ horizon) :
    fderiv ℝ (pair m T.param T.param) x (T.L x) = 2 := by
  have M := d.seed.patch
  have hy := T.contains hx
  have hv := smooth_vector M T.param_smooth
  have he : pair m T.param T.param =ᶠ[𝓝 x]
      LC.inner m (vector m T.param) (vector m T.param) := by
    filter_upwards [T.open_region.mem_nhds hy] with y h
    exact (square_vector M h T.param).symm
  rw [he.fderiv_eq,metric_deriv M hy hv hv,bilinForm5_symm (M.hs _ hy) _ (vector m T.param x),
    recover M hy T.param, d.normal_deriv hx]
  norm_num

end Adapted

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
