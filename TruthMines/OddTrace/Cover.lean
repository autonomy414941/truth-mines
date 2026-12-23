module

public import TruthMines.OddTrace.Fiber
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The deck involutions and cyclic action

The two involutions differ by the hyperelliptic sign. Their fibers
are exactly the pairs lying over geometric points of the two surfaces.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

variable {k : Type*} [Field k] [CharZero k] {g σ r s : k}

theorem fifth_ne (h : r^5 = 1) : r ≠ 0 := by
  intro e
  rw [e] at h
  norm_num at h

namespace Surface

def reverse (x : Surface g σ) : Surface g σ :=
  ⟨x.x,-x.y,x.regular,neg_ne_zero.mpr x.nz,by rw [neg_sq, x.eqn]⟩

omit [CharZero k] in
@[simp] theorem reverse_twice (x : Surface g σ) : reverse (reverse x) = x := by
  exact Surface.ext rfl (neg_neg _)

theorem reverse_ne (x : Surface g σ) : x.reverse ≠ x := by
  intro e
  have h : -x.y = x.y := congrArg Surface.y e
  exact x.nz (by linear_combination -h / 2)

end Surface

namespace Cover

def reverse (a : Cover g) : Cover g :=
  ⟨a.z,-a.w,a.nz,a.unramified,neg_ne_zero.mpr a.nonzero,by rw [neg_sq, a.eqn]⟩

def turn (hr : r^5 = 1) (a : Cover g) : Cover g :=
  ⟨r*a.z, a.w, mul_ne_zero (fifth_ne hr) a.nz, by rw [mul_pow,hr,one_mul]; exact a.unramified,
    a.nonzero, by rw [mul_pow,hr,one_mul]; exact a.eqn⟩

def deck (hs : σ^2 = 1) (a : Cover g) : Cover g where
  z := a.z⁻¹
  w := σ*a.w/a.z^5
  nz := inv_ne_zero a.nz
  unramified := by rw [inv_pow,inv_pow, Ne, inv_eq_one]; exact a.unramified
  nonzero := by
    have h : σ ≠ 0 := fun e => by rw [e] at hs; norm_num at hs
    exact div_ne_zero (mul_ne_zero h a.nonzero) (pow_ne_zero _ a.nz)
  eqn := by
    rw [div_pow,mul_pow,hs,one_mul,a.eqn]
    have hz := a.nz
    field_simp
    ring

omit [CharZero k] in
@[simp] theorem reverse_twice (a : Cover g) : a.reverse.reverse = a :=
  Cover.ext rfl (neg_neg _)

theorem turn_turn (hr : r^5 = 1) (hs : s^5 = 1) (a : Cover g) :
    turn hr (turn hs a) = turn (show (r*s)^5 = 1 by rw [mul_pow,hr,hs,one_mul]) a :=
  Cover.ext (mul_assoc _ _ _).symm rfl

@[simp] theorem turn_one (a : Cover g) :
    turn (one_pow 5 : (1 : k)^5 = 1) a = a := Cover.ext (one_mul _) rfl

theorem turn_reverse (hr : r^5 = 1) (a : Cover g) :
    turn hr a.reverse = (turn hr a).reverse := rfl

theorem deck_reverse (hs : σ^2 = 1) (a : Cover g) :
    deck hs a.reverse = (deck hs a).reverse := by
  apply Cover.ext
  · rfl
  simp [deck,reverse,neg_div]

theorem deck_neg (hs : σ^2 = 1) (a : Cover g) :
    deck (show (-σ)^2 = 1 by rw [neg_sq,hs]) a = (deck hs a).reverse := by
  apply Cover.ext
  · rfl
  simp [deck,reverse,neg_div]

theorem deck_twice (hs : σ^2 = 1) (a : Cover g) : deck hs (deck hs a) = a := by
  have hz := a.nz
  apply Cover.ext (inv_inv _)
  change σ * (σ * a.w / a.z^5) / (a.z⁻¹)^5 = a.w
  rw [inv_pow, div_inv_eq_mul, ← mul_div_assoc, ← mul_assoc, ← sq, hs, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 5 hz)]

theorem deck_turn (hs : σ^2 = 1) (hr : r^5 = 1) (a : Cover g) :
    deck hs (turn hr a) =
      turn (show (r⁻¹)^5 = 1 by rw [inv_pow,hr,inv_one]) (deck hs a) := by
  apply Cover.ext
  · change (r*a.z)⁻¹ = r⁻¹ * a.z⁻¹
    rw [mul_inv_rev, mul_comm]
  · simp [turn,deck,mul_pow,hr]

end Cover

open Cover

omit [CharZero k] in
theorem project_reverse (hs : σ^2 = 1) (a : Cover g) :
    project hs a.reverse = (project hs a).reverse := by
  apply Surface.ext
  · rfl
  simp [project,Surface.reverse,Cover.reverse,ordinate,neg_div]

theorem project_deck (hs : σ^2 = 1) (a : Cover g) : project hs (deck hs a) = project hs a := by
  apply Surface.ext
  · simp [project,deck,coord,add_comm]
  · have hz := a.nz
    change ordinate σ (a.z⁻¹) (σ*a.w/a.z^5) = ordinate σ a.z a.w
    unfold ordinate
    field_simp
    grind

omit [CharZero k] in
theorem same_z (hs : σ^2 = 1) (a b : Cover g) (hz : a.z = b.z)
    (he : project hs a = project hs b) : a = b := by
  have h : ordinate σ a.z a.w = ordinate σ b.z b.w := congrArg Surface.y he
  rw [hz,ordinate,ordinate] at h
  exact Cover.ext hz (mul_right_cancel₀ (plus_ne b.unramified hs)
    ((div_left_inj' (pow_ne_zero 3 b.nz)).mp h))

theorem fiber (hs : σ^2 = 1) (a b : Cover g) :
    project hs a = project hs b ↔ a = b ∨ a = deck hs b := by
  constructor
  · intro h
    have he : coord a.z = coord b.z := congrArg Surface.x h
    rcases (coord_eq a.nz b.nz).mp he with e | e
    · exact Or.inl (same_z hs _ _ e h)
    · exact Or.inr (same_z hs a (deck hs b) e (by rw [project_deck, h]))
  · rintro (rfl | rfl)
    · rfl
    · exact project_deck hs b

end Twist

end

end TruthMines.OddTrace
