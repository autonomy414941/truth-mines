module
public import TruthMines.Results.MyersPerryRigidity.JetTrace
public import TruthMines.Results.MyersPerryRigidity.PalatiniEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading mixed coefficient at every point of the signed face. -/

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

theorem identity (hx : x ∈ T.region) (u v : Vec5) :
    T.param x ^ 2 * test (rest m H) u v x +
      (k+1:ℝ) * T.param x * test (middle m T.param H) u v x +
      (k:ℝ) * (k+1) * test (lead m T.param H) u v x = 0 := by
  have M := d.seed.patch
  have hs := T.param_smooth
  have h : Smooth2 T.region H := a.smooth
  have hr := smooth_test (smooth_rest M h) u v
  have hm := smooth_test (smooth_middle M hs h) u v
  have hl := smooth_test (smooth_lead M hs h) u v
  let c := (k:ℝ) + 1
  have hf := (((hs.pow 2).mul hr).add (((contDiffOn_const (c := c)).mul hs).mul hm)).add
    ((contDiffOn_const (c := k*c)).mul hl)
  exact T.by_density hx (regular M.ho hx hf).continuousAt (continuousAt_const (y := (0:ℝ)))
    (fun _ hy hne => test_eq M hy hs h k (K := lie m Z) a.repr
      (vacuum M hv d.seed.smooth hy) hne u v)

theorem mixed (hx : x ∈ horizon) {v : Vec5} (ht : fderiv ℝ radius x v = 0) :
    bilinForm5 (H x) (Z x) v = 0 := by
  by_cases h : k = 0
  · subst k
    exact a.mixed_one d hx ht
  have hy := T.contains hx
  have M := d.seed.patch
  have he := a.identity d hv hy (T.L x) v
  have hs := a.symmetric M hy
  simp only [T.param_zero hx,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add,lead,test,
    top_pair M hy hs,T.ds hy,T.tangent_zero hx ht,d.norm_zero hx,one_mul,add_zero,sub_zero,
    d.grad_face hx] at he
  rw [bilinForm5_symm hs]
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr h) (by positivity))

theorem kernel (hx : x ∈ horizon) (u : Vec5) : bilinForm5 (H x) (Z x) u = 0 :=
  a.all_mixed d hx (fun _ ht => a.mixed d hv hx ht) u

end Factor

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
