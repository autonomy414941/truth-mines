module

public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Local differential Bianchi identity for a smooth connection form

The curvature is the actual derivative of the connection plus its commutator in
a normed algebra. Its covariant exterior derivative vanishes. Directions are
constant, not formal derivations: the proof uses symmetry of the second Fréchet
derivative. The physical matrix-valued chart application is in
`BlackHoleUniqueness.DifferentialBianchi4`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.ConnectionForm
variable {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]

def dir (v : E) (f : E → A) (x : E) : A := fderiv ℝ f x v
def curvature (v : ι → E) (Γ : ι → E → A) (i j : ι) (x : E) : A :=
  dir (v i) (Γ j) x - dir (v j) (Γ i) x + Γ i x * Γ j x - Γ j x * Γ i x
def exteriorTerm (v : ι → E) (Γ : ι → E → A) (i j k : ι) (x : E) : A :=
  dir (v i) (curvature v Γ j k) x + Γ i x * curvature v Γ j k x - curvature v Γ j k x * Γ i x

private theorem dir_add (v : E) {f h : E → A} {x : E} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    dir v (fun z => f z + h z) x = dir v f x + dir v h x := by
  simp only [dir,fderiv_fun_add hf hh,add_apply]

private theorem dir_sub (v : E) {f h : E → A} {x : E} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    dir v (fun z => f z - h z) x = dir v f x - dir v h x := by
  simp only [dir,fderiv_fun_sub hf hh,sub_apply]

private theorem dir_mul (v : E) {f h : E → A} {x : E} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    dir v (fun z => f z * h z) x = f x * dir v h x + dir v f x * h x := by
  rw [dir,fderiv_fun_mul' hf hh,add_apply]
  rfl

private theorem dir_twice (u v : E) {f : E → A} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    dir u (dir v f) x = dir v (dir u f) x := by
  have h := VectorField.fderiv_apply_lieBracket (V := Function.const E u) (W := Function.const E v)
    hf (by simp [minSmoothness_of_isRCLikeNormedField]) (differentiableAt_const v) (differentiableAt_const u)
  have hb : VectorField.lieBracket ℝ (Function.const E u) (Function.const E v) x = 0 := by
    change fderiv ℝ (fun _ : E => v) x u - fderiv ℝ (fun _ : E => u) x v = 0
    rw [fderiv_const_apply,fderiv_const_apply]
    change (0 : E) - 0 = 0
    exact sub_self _
  rw [hb,map_zero] at h
  exact sub_eq_zero.mp h.symm

theorem exterior_bianchi (v : ι → E) (Γ : ι → E → A) {x : E} (hΓ : ∀ i, ContDiffAt ℝ 2 (Γ i) x) (i j k : ι) :
    exteriorTerm v Γ i j k x + exteriorTerm v Γ j k i x + exteriorTerm v Γ k i j x = 0 := by
  have d (a : ι) : DifferentiableAt ℝ (Γ a) x := (hΓ a).differentiableAt (by norm_num)
  have dd (a b : ι) : DifferentiableAt ℝ (dir (v a) (Γ b)) x := by
    let ev := ContinuousLinearMap.apply ℝ A (v a)
    exact ev.differentiableAt.comp x (((hΓ b).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have expand (a b c : ι) : dir (v a) (curvature v Γ b c) x =
      dir (v a) (dir (v b) (Γ c)) x - dir (v a) (dir (v c) (Γ b)) x +
      (Γ b x * dir (v a) (Γ c) x + dir (v a) (Γ b) x * Γ c x) -
      (Γ c x * dir (v a) (Γ b) x + dir (v a) (Γ c) x * Γ b x) := by
    unfold curvature
    rw [dir_sub _ (((dd b c).fun_sub (dd c b)).fun_add ((d b).fun_mul (d c))) ((d c).fun_mul (d b)),
      dir_add _ ((dd b c).fun_sub (dd c b)) ((d b).fun_mul (d c)),
      dir_sub _ (dd b c) (dd c b),dir_mul _ (d b) (d c),dir_mul _ (d c) (d b)]
  unfold exteriorTerm
  rw [expand,expand,expand,dir_twice (v j) (v i) (hΓ k),dir_twice (v k) (v j) (hΓ i),dir_twice (v k) (v i) (hΓ j)]
  unfold curvature
  noncomm_ring
end TruthMines.Core.Geometry.Lorentzian.ConnectionForm
