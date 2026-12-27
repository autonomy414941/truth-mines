module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Spherical chart cost for Wilson words and the Gaussian split

Use orthogonal projection to the tangent hyperplane at the pole. The
chart velocity with the indicated projected difference and the tangent
part of the chord differ by a computable multiple of the half square
of the chord.
-/

@[expose] public section
namespace WilsonCore
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (x y : E) : ℝ := ‖x-y‖^2/2
def chord (x y : E) : E := (x-y)+energy x y • y
def velocity (p x y : E) : E := (x-y)+(energy x y / ⟪p,y⟫) • p

theorem tangent {x y : E} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ⟪chord x y,y⟫ = 0 := by
  rw [chord,inner_add_left, real_inner_smul_left,inner_sub_left,
    real_inner_self_eq_norm_sq,energy,norm_sub_sq_real,hx,hy]
  ring

theorem chart {x y p : E} (hx : ‖x‖=1) (hy : ‖y‖=1) (h : 0 < ⟪p,y⟫) :
    ⟪velocity p x y,y⟫ = 0 := by
  have hh := tangent hx hy
  rw [chord,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hy] at hh
  rw [velocity,inner_add_left,real_inner_smul_left,div_mul_cancel₀ _ h.ne']
  simpa using hh

theorem loss {x y p : E} {t : ℝ} (hp : ‖p‖=1) (hy : ‖y‖=1) (h : 0 < ⟪p,y⟫)
    (ht : 0 ≤ t) (hu : 1-⟪p,y⟫^2 ≤ (t*⟪p,y⟫)^2) :
    ‖chord x y - velocity p x y‖ ≤ energy x y*t := by
  set c := ⟪p,y⟫
  have hc : ‖y-c⁻¹ • p‖ ≤ t := by
    apply le_of_sq_le_sq _ ht
    rw [norm_sub_sq_real,norm_smul,hy,hp,real_inner_smul_right,
      real_inner_comm p y,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
    field_simp
    linarith
  rw [show chord x y - velocity p x y = energy x y • (y-c⁻¹ • p) by
    unfold chord velocity
    rw [smul_sub, smul_smul, ← div_eq_mul_inv]
    exact add_sub_add_left_eq_sub _ _ _]
  rw [norm_smul, Real.norm_of_nonneg (by unfold energy; positivity : 0 ≤ energy x y)]
  exact mul_le_mul_of_nonneg_left hc (by unfold energy; positivity)

def two (d t : ℝ) := d^2/2+t*d
def four (d t : ℝ) := d+two d t

theorem radial (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  linarith only [sq_nonneg (a-b)]

theorem numeric :
    0.18 ≤ 2*0.994-2*0.106^2-1.04/16-2*two 0.225 0.106-
      four 0.361 0.106-2*four 0.435 0.106 ∧
    0.11 ≤ 1.98-1.04/16-4*four 0.361 0.069 := by
  norm_num [two,four]

end
end WilsonCore

