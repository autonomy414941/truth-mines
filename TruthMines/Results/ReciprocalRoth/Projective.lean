module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Products of three shifted inversions

We use `Option F` for the projective line, with `none` at infinity. Passing
through homogeneous coordinates allows the product identity to include
all intermediate poles.
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

variable {F : Type*} [Field F] [DecidableEq F]

/-- The projective map u ↦ t + k/(u−v). -/
def mob (k t v : F) : Option F → Option F
  | none => some t
  | some u => if u = v then none else some (t + k / (u - v))

/-- The inversion with center x. -/
def invAt (c x : F) := mob c x x

theorem invAt_involutive {c : F} (hc : c ≠ 0) (x : F) :
    Function.Involutive (invAt c x) := by
  rintro (_ | u)
  · simp [invAt, mob]
  by_cases hu : u = x
  · simp [invAt, mob, hu]
  have hn := sub_ne_zero.mpr hu
  have h : x + c / (u - x) ≠ x := by
    simpa using div_ne_zero hc hn
  simp [invAt, mob, hu, h]
  field_simp
  ring

/-- A homogeneous representative, including the point at infinity. -/
private def pt (p q : F) : Option F := if q = 0 then none else some (p / q)

private theorem pt_scale {l : F} (hl : l ≠ 0) (p q : F) :
    pt (l * p) (l * q) = pt p q := by
  simp [pt, hl, mul_div_mul_left _ _ hl]

private theorem mob_pt (k t v p q : F) (hp : p ≠ 0 ∨ q ≠ 0) :
    mob k t v (pt p q) = pt (t * (p - v * q) + k * q) (p - v * q) := by
  by_cases hq : q = 0
  · have hn := hp.resolve_right (not_not.mpr hq)
    simp [pt, hq, hn, mob]
  by_cases he : p = v * q
  · simp [pt, hq, he, mob]
  have h := (div_eq_iff hq).not.mpr he
  have hd := sub_ne_zero.mpr he
  simp only [pt, ite_eq_right hq, mob, ite_eq_right h, ite_eq_right hd, Option.some.injEq]
  rw [div_sub' hq, mul_comm q v]
  field_simp

private theorem next_pair {c : F} (hc : c ≠ 0) (z p q : F) (hp : p ≠ 0 ∨ q ≠ 0) :
    z * (p - z * q) + c * q ≠ 0 ∨ p - z * q ≠ 0 := by
  by_cases h : p - z * q = 0
  · have hq : q ≠ 0 := fun hq => hp.resolve_right (not_not.mpr hq) (by simpa [hq] using h)
    exact Or.inl (by simpa [h] using mul_ne_zero hc hq)
  exact Or.inr h

/-- Lower left entry of the product with the standard choice of matrices. -/
def lower (c x y z : F) : F := c + (x - y) * (y - z)

/-- Normal form parameters, in the order (pole, translate, numerator). -/
def params (c x y z : F) : F × F × F :=
  let l := lower c x y z
  (z + c * (x - y) / l, x - c * (y - z) / l, c ^ 3 / l ^ 2)

def act (m : F × F × F) := mob m.2.2 m.2.1 m.1

theorem triple {c : F} (hc : c ≠ 0) (x y z : F) (hl : lower c x y z ≠ 0)
    (u : Option F) :
    invAt c x (invAt c y (invAt c z u)) = act (params c x y z) u := by
  obtain ⟨p, q, hp, rfl⟩ : ∃ p q : F, (p ≠ 0 ∨ q ≠ 0) ∧ u = pt p q := by
    cases u with
    | none => exact ⟨1, 0, Or.inl one_ne_zero, by simp [pt]⟩
    | some u => exact ⟨u, 1, Or.inr one_ne_zero, by simp [pt]⟩
  have h₁ := next_pair hc z p q hp
  have h₂ := next_pair hc y _ _ h₁
  simp only [invAt, act, params]
  rw [mob_pt _ _ _ _ _ hp, mob_pt _ _ _ _ _ h₁, mob_pt _ _ _ _ _ h₂, mob_pt _ _ _ _ _ hp]
  symm
  rw [← pt_scale hl]
  congr 1 <;> field_simp <;> unfold lower <;> ring

end TruthMines.Results.ReciprocalRoth
