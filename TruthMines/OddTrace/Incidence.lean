module

public import TruthMines.OddTrace.Planes
public import TruthMines.OddTrace.Cycles

/-!
# Elimination of the common-cover coordinate

The coefficient of a point in each rotated push-pull is the
indicator of two polynomial equations in the source and the target.
The inverse rotation exchanges the source and the target.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover

variable {k : Type*} [Field k] [CharZero k] {g σ τ ζ r : k}

/-- This is a linear form with constant coefficients in the two abscissas. -/
def root (r x y : k) := (y-r⁻¹*x)/(r-r⁻¹)

def Incident (r : k) (x : Surface g σ) (y : Surface g τ) : Prop :=
  let z := root r x.x y.x
  z^2+1 = x.x*z ∧ r^3*y.y*(z+σ) = x.y*(r*z+τ)

omit [CharZero k] in
theorem root_eq (hr : r ≠ 0) (hne : r ≠ r⁻¹) {z : k} (hz : z ≠ 0) :
    root r (coord z) (coord (r*z)) = z := by
  unfold root coord
  apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
  field_simp
  ring

theorem incident_turn (hs : σ^2 = 1) (ht : τ^2 = 1)
    (hr : r^5 = 1) (hne : r ≠ r⁻¹) (a : Cover g) :
    Incident r (project hs a) (project ht (turn hr a)) := by
  change let z := root r (coord a.z) (coord (r*a.z))
         z^2+1 = coord a.z*z ∧
           r^3*ordinate τ (r*a.z) a.w*(z+σ) = ordinate σ a.z a.w*(r*z+τ)
  rw [root_eq (fifth_ne hr) hne a.nz]
  dsimp only
  constructor
  · unfold coord
    field_simp [a.nz]
  · unfold ordinate
    field_simp [fifth_ne hr,a.nz]


theorem incident_iff (hs : σ^2 = 1) (ht : τ^2 = 1)
    (hr : r^5 = 1) (hne : r ≠ r⁻¹) (x : Surface g σ) (y : Surface g τ) :
    Incident r x y ↔ ∃ a : Cover g, x = project hs a ∧ y = project ht (turn hr a) := by
  constructor
  · let z := root r x.x y.x
    rintro ⟨hx,hy⟩
    have e : z^2+1 = x.x*z := hx
    have ez : z ≠ 0 := by
      intro hz
      rw [hz] at e
      norm_num at e
    have he : coord z = x.x := by
      unfold coord
      field_simp
      linear_combination e
    have hry : y.x = coord (r*z) := by
      have e' : y.x - r⁻¹*x.x = z*(r-r⁻¹) :=
        ((div_eq_iff (sub_ne_zero.mpr hne)).mp (show root r x.x y.x = z from rfl))
      rw [← he] at e'
      rw [show y.x = z*(r-r⁻¹)+r⁻¹*coord z by linear_combination e']
      unfold coord
      field_simp [fifth_ne hr]
      ring
    have hreg := x.regular
    rw [← he, dickson_coord ez, coord_regular (pow_ne_zero _ ez)] at hreg
    let w := x.y * z^3 / (z+σ)
    have hplus := plus_ne hreg hs
    have hn : w ≠ 0 := div_ne_zero (mul_ne_zero x.nz (pow_ne_zero _ ez)) hplus
    have hw : ordinate σ z w = x.y := by
      unfold ordinate w
      rw [div_mul_cancel₀ _ hplus, mul_div_cancel_right₀ _ (pow_ne_zero _ ez)]
    have hm : w^2 = (z^5)^2 + g*z^5 + 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hplus)
      apply (relation ez hs).mp
      rw [he, hw, x.eqn]
    refine ⟨⟨z,w,ez,hreg,hn,hm⟩,Surface.ext he.symm hw.symm,Surface.ext hry ?_⟩
    change y.y = ordinate τ (r*z) w
    change r^3*y.y*(z+σ) = x.y*(r*z+τ) at hy
    unfold ordinate w
    field_simp [fifth_ne hr]
    linear_combination hy
  · rintro ⟨a,rfl,rfl⟩
    exact incident_turn hs ht hr hne a

theorem turn_ne (hs : σ^2 = 1) (ht : τ^2 = 1)
    (hr : r^5 = 1) (hne : r ≠ r⁻¹) (a : Cover g) :
    project ht (turn hr a) ≠ project ht (turn hr (deck hs a)) := by
  intro e
  have he : coord (r*a.z) = coord (r*a.z⁻¹) := congrArg Surface.x e
  have e₁ := root_eq (fifth_ne hr) hne a.nz
  have e₂ := root_eq (fifth_ne hr) hne (inv_ne_zero a.nz)
  rw [he, show coord a.z = coord a.z⁻¹ by simp [coord,add_comm]] at e₁
  have hz : a.z = a.z⁻¹ := e₁.symm.trans e₂
  apply a.unramified
  rw [← pow_mul, mul_comm, pow_mul, show a.z^2 = 1 by
      rw [sq]; exact (congrArg (fun t => t*a.z) hz).trans (inv_mul_cancel₀ a.nz),one_pow]

end Twist

end

end TruthMines.OddTrace
