module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The two degree-two quotients on their common open

The parameter g can be any value of the quintic in the base variable.
We keep all geometric points for which the maps are unramified.
The sign is a square root of unity. In particular the negative sign
is used without first changing the x coordinate.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

variable {k : Type*} [Field k]

def dickson (x : k) := x^5 - 5*x^3 + 5*x

def coord (z : k) := z + z⁻¹

theorem dickson_coord {z : k} (hz : z ≠ 0) :
    dickson (coord z) = coord (z^5) := by
  unfold dickson coord
  field_simp
  ring

theorem coord_eq {z w : k} (hz : z ≠ 0) (hw : w ≠ 0) :
    coord z = coord w ↔ z = w ∨ z = w⁻¹ := by
  have he : (coord z - coord w) * z = (z-w)*(z-w⁻¹) := by
    unfold coord
    field_simp
    ring
  have h : (coord z - coord w) * z = 0 ↔ coord z = coord w := by
    rw [mul_eq_zero, or_iff_left hz, sub_eq_zero]
  rw [← h,he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem coord_regular {z : k} (hz : z ≠ 0) :
    coord z ^ 2 ≠ 4 ↔ z^2 ≠ 1 := by
  have h : (coord z ^ 2 - 4) * z^2 = (z^2 - 1)^2 := by
    unfold coord
    field_simp
    ring
  have he : (coord z ^ 2 - 4) * z^2 = 0 ↔ coord z ^ 2 = 4 := by
    rw [mul_eq_zero, or_iff_left (pow_ne_zero 2 hz), sub_eq_zero]
  rw [Ne, ← he, h, sq_eq_zero_iff, sub_eq_zero]

theorem coord_onto [CharZero k] [IsAlgClosed k] (x : k) :
    ∃ z : k, z ≠ 0 ∧ coord z = x := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (x^2 - 4) (by decide : 0 < 2)
  have hr : ((x+w)/2) * ((x-w)/2) = 1 := by linear_combination -hw / 4
  have hz := left_ne_zero_of_mul_eq_one hr
  exact ⟨_,hz,by unfold coord; rw [inv_eq_of_mul_eq_one_right hr]; ring⟩

/-- The affine equation for either quotient. -/
structure Surface (g σ : k) where
  x : k
  y : k
  regular : dickson x ^ 2 ≠ 4
  nz : y ≠ 0
  eqn : y^2 = (x + 2*σ) * (dickson x + g)

/-- The common cover off the branch fibers. -/
structure Cover (g : k) where
  z : k
  w : k
  nz : z ≠ 0
  unramified : (z^5)^2 ≠ 1
  nonzero : w ≠ 0
  eqn : w^2 = (z^5)^2 + g*z^5 + 1

variable {g σ : k}

@[ext] theorem Surface.ext {a b : Surface g σ} (hx : a.x = b.x) (hy : a.y = b.y) :
    a = b := by cases a; cases b; congr

@[ext] theorem Cover.ext {a b : Cover g} (hz : a.z = b.z) (hw : a.w = b.w) :
    a = b := by cases a; cases b; congr

theorem Cover.regular (a : Cover g) : dickson (coord a.z) ^ 2 ≠ 4 := by
  rw [dickson_coord a.nz,coord_regular (pow_ne_zero _ a.nz)]
  exact a.unramified

theorem plus_ne {z : k} (h : (z^5)^2 ≠ 1) (hs : σ^2 = 1) : z + σ ≠ 0 := by
  intro e
  apply h
  rw [← pow_mul, mul_comm, pow_mul, show z = -σ by linear_combination e, neg_sq,hs,one_pow]

def ordinate (σ z w : k) := w * (z+σ) / z^3

theorem relation {z w : k} (hz : z ≠ 0) (hs : σ^2 = 1) :
    ordinate σ z w ^ 2 = (coord z + 2*σ) * (dickson (coord z) + g) ↔
      w^2 * (z+σ)^2 = ((z^5)^2 + g*z^5 + 1) * (z+σ)^2 := by
  have he : coord z + 2*σ = (z+σ)^2/z := by
    unfold coord
    field_simp
    linear_combination -hs
  rw [dickson_coord hz,he]
  have hc : coord (z^5) + g = ((z^5)^2 + g*z^5 + 1) / z^5 := by
    unfold coord
    field_simp
    ring
  rw [hc, ordinate, div_pow, mul_pow, ← pow_mul, div_mul_div_comm,
    show z*z^5 = z^(3*2) by ring, mul_comm ((z+σ)^2)]
  exact div_left_inj' (pow_ne_zero _ hz)

def project (hs : σ^2 = 1) (a : Cover g) : Surface g σ where
  x := coord a.z
  y := ordinate σ a.z a.w
  regular := a.regular
  nz := div_ne_zero (mul_ne_zero a.nonzero (plus_ne a.unramified hs)) (pow_ne_zero _ a.nz)
  eqn := (relation a.nz hs).mpr (congrArg (· * (a.z+σ)^2) a.eqn)

theorem project_surjective [CharZero k] [IsAlgClosed k] (hs : σ^2 = 1) :
    Function.Surjective (project (g := g) hs) := by
  intro x
  obtain ⟨z,hz,he⟩ := coord_onto x.x
  have hreg := x.regular
  rw [← he, dickson_coord hz, coord_regular (pow_ne_zero _ hz)] at hreg
  let w := x.y * z^3 / (z+σ)
  have hplus := plus_ne hreg hs
  have hn : w ≠ 0 := div_ne_zero (mul_ne_zero x.nz (pow_ne_zero _ hz)) hplus
  have hw : ordinate σ z w = x.y := by
    unfold ordinate w
    rw [div_mul_cancel₀ _ hplus, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  have hm : w^2 = (z^5)^2 + g*z^5 + 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hplus)
    apply (relation hz hs).mp
    rw [he, hw, x.eqn]
  exact ⟨⟨z,w,hz,hreg,hn,hm⟩, Surface.ext he hw⟩

end Twist

end

end TruthMines.OddTrace
