module
public import TruthMines.Results.MyersPerryRigidity.JetEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiate the smooth identity only after eliminating the mixed coefficient. -/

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

private theorem quadratic_rate {a b c d f e h : Scalar} {x w : Vec5}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (hf : DifferentiableAt ℝ f x) (he : DifferentiableAt ℝ e x)
    (hh : DifferentiableAt ℝ h x) (za : a x = 0) (zb : b x = 0)
    (zc : c x = 0) (zd : d x = 0) (zf : f x = 0) (df : fderiv ℝ f x w = 2) :
    fderiv ℝ (fun y => a y * b y + c y * d y - f y * e y - a y * (c y * h y)) x w =
      -2 * e x := by
  rw [fderiv_fun_sub (((ha.fun_mul hb).fun_add (hc.fun_mul hd)).fun_sub (hf.fun_mul he))
      (ha.fun_mul (hc.fun_mul hh)),fderiv_fun_sub ((ha.fun_mul hb).fun_add (hc.fun_mul hd))
      (hf.fun_mul he),fderiv_fun_add (ha.fun_mul hb) (hc.fun_mul hd),
    fderiv_fun_mul ha hb,fderiv_fun_mul hc hd,fderiv_fun_mul hf he,
    fderiv_fun_mul ha (hc.fun_mul hh)]
  simp only [_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,za,zb,zc,zd,zf,df]
  ring

private theorem first_rate {s A B C : Scalar} {x w : Vec5} (k : ℕ)
    (hs : DifferentiableAt ℝ s x) (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) (hc : DifferentiableAt ℝ C x)
    (h₀ : s x = 0) (h₁ : fderiv ℝ s x w = 1)
    (he : (fun y => s y^2 * A y + (k+1:ℝ) * s y * B y +
      (k:ℝ) * (k+1) * C y) =ᶠ[𝓝 x] fun _ => (0 : ℝ)) :
    B x = -(k:ℝ) * fderiv ℝ C x w := by
  let l := (k:ℝ) + 1
  have hd : DifferentiableAt ℝ (fun _ => l) x := differentiableAt_const l
  have hj : DifferentiableAt ℝ (fun _ => (k:ℝ)*l) x := differentiableAt_const _
  simp only [sq] at he
  have hi := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
  rw [fderiv_fun_add (((hs.fun_mul hs).fun_mul ha).fun_add ((hd.fun_mul hs).fun_mul hb))
      (hj.fun_mul hc),fderiv_fun_add ((hs.fun_mul hs).fun_mul ha) ((hd.fun_mul hs).fun_mul hb),
    fderiv_fun_mul hj hc,fderiv_fun_mul (hs.fun_mul hs) ha,fderiv_fun_mul (hd.fun_mul hs) hb,
    fderiv_fun_mul hd hs,fderiv_fun_mul hs hs] at hi
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,h₀,h₁,fderiv_const_apply,
    _root_.zero_apply,mul_zero,zero_mul,zero_add,add_zero,mul_one,l] at hi
  apply mul_left_cancel₀ (show (k:ℝ) + 1 ≠ 0 by positivity)
  linarith only [hi]

namespace Factor
variable {m H : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5} {T : Affine m G N}
    {k : ℕ} (a : T.Factor Z (k+1) H) (d : T.Adapted Z)
    (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
include a d hv

theorem lead_rate (hx : x ∈ horizon) {u v : Vec5} (hu : fderiv ℝ radius x u = 0)
    (hw : fderiv ℝ radius x v = 0) :
    fderiv ℝ (test (lead m T.param H) u v) x (T.L x) = -2 * bilinForm5 (H x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  have h : Smooth2 T.region H := a.smooth
  let N₁ := vector m T.param
  let P := fun w y => fderiv ℝ T.param y w
  let K := fun w => LC.inner H (fun _ => w) N₁
  have hp (w : Vec5) : DifferentiableAt ℝ (P w) x :=
    regular M.ho hy ((T.param_smooth.fderiv_of_isOpen M.ho (by simp)).clm_apply contDiffOn_const)
  have hk (w : Vec5) : DifferentiableAt ℝ (K w) x :=
    regular M.ho hy (smooth_inner h contDiffOn_const (smooth_vector M T.param_smooth))
  have hz (w : Vec5) : K w x = 0 := by
    rw [show K w x = bilinForm5 (H x) w (vector m T.param x) from rfl,d.grad_face hx,
      bilinForm5_symm (a.symmetric M hy),a.kernel d hv hx]
  have he : test (lead m T.param H) u v =ᶠ[𝓝 x] fun y =>
      P u y * K v y + P v y * K u y - pair m T.param T.param y * test H u v y -
      P u y * (P v y * tr m H y) := by
    filter_upwards [T.open_region.mem_nhds hy] with y hend
    exact top_pair M hend (a.symmetric M hend) T.param u v
  rw [he.fderiv_eq]
  exact quadratic_rate (hp u) (hk v) (hp v) (hk u)
    (diff M hy (cd_pair M T.param_smooth T.param_smooth))
    (diff M hy (smooth_test h u v)) (diff M hy (smooth_tr M h))
    (T.tangent_zero hx hu) (hz v) (T.tangent_zero hx hw) (hz u)
    (d.norm_zero hx) (d.norm_rate hx)

theorem middle_face (hx : x ∈ horizon) {u v : Vec5} (hu : fderiv ℝ radius x u = 0)
    (hw : fderiv ℝ radius x v = 0) :
    test (middle m T.param H) u v x = 2 * k * bilinForm5 (H x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hs := T.param_smooth
  have h : Smooth2 T.region H := a.smooth
  have he := first_rate k (diff M hy hs) (diff M hy (smooth_test (smooth_rest M h) u v))
    (diff M hy (smooth_test (smooth_middle M hs h) u v))
    (diff M hy (smooth_test (smooth_lead M hs h) u v))
    (T.param_zero hx) (T.ds hy)
    (by filter_upwards [M.ho.mem_nhds hy] with y h using a.identity d hv h u v)
  rw [he,a.lead_rate d hv hx hu hw]
  ring

end Factor

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
