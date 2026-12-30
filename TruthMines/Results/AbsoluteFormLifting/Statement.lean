module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! Bigraded contraction and horizontal forms on a hypersurface.

The operators act on an additive group with distinguished homogeneous subgroups.
The model is polynomial exterior forms, D is wedging with the total differential,
and i is Euler contraction divided by the homogeneous degree. The assumptions
are independent of an exterior algebra implementation. No cohomological or
geometric assertion is part of the formal statement. -/

@[expose] public section

namespace TruthMines.Results.AbsoluteFormLifting

universe u

/-- The two gradings record exterior length and weight. -/
structure Operators (A : Type u) [AddCommGroup A] where
  d : ℤ
  piece : ℤ → ℤ → AddSubgroup A
  D : A →+ A
  i : A →+ A
  dd : ∀ x, D (D x) = 0
  ii : ∀ x, i (i x) = 0
  regular : Function.Injective (D.comp i + i.comp D)
  raise : ∀ {k w x}, x ∈ piece k w → D x ∈ piece (k + 1) (w + d)
  lower : ∀ {k w x}, x ∈ piece k w → i x ∈ piece (k - 1) w

namespace Operators

variable {A : Type u} [AddCommGroup A] (C : Operators A)

/-- The Cartan operator plays the role of multiplication by the equation. -/
def F : A →+ A := C.D.comp C.i + C.i.comp C.D

/-- Closed forms of length k+1. -/
def closed (k w : ℤ) : AddSubgroup A where
  carrier := {z | z ∈ C.piece (k + 1) w ∧ C.D z = 0}
  add_mem' := by
    intro x y hx hy
    exact ⟨(C.piece _ _).add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨(C.piece _ _).zero_mem, map_zero _⟩
  neg_mem' := by
    intro x hx
    exact ⟨(C.piece _ _).neg_mem hx.1, by rw [map_neg, hx.2, neg_zero]⟩

/-- Horizontal lifts of section cocycles, before quotienting by boundaries. -/
def horizontal (k w : ℤ) : AddSubgroup A where
  carrier := {x | x ∈ C.piece k w ∧ C.i x = 0 ∧
    ∃ z ∈ C.piece (k + 1) w, C.D x = C.F z}
  add_mem' := by
    rintro x y ⟨hx, hix, z, hz, he⟩ ⟨hy, hiy, t, ht, hf⟩
    exact ⟨(C.piece _ _).add_mem hx hy, by rw [map_add, hix, hiy, add_zero],
      z + t, (C.piece _ _).add_mem hz ht, by rw [map_add, he, hf, map_add]⟩
  zero_mem' :=
    ⟨(C.piece _ _).zero_mem, map_zero _, 0, (C.piece _ _).zero_mem, by rw [map_zero, map_zero]⟩
  neg_mem' := by
    rintro x ⟨hx, hix, z, hz, he⟩
    exact ⟨(C.piece _ _).neg_mem hx, by rw [map_neg, hix, neg_zero],
      -z, (C.piece _ _).neg_mem hz, by rw [map_neg, he, map_neg]⟩

/-- Koszul boundaries. -/
def exactForms (k w : ℤ) : AddSubgroup (C.closed k w) where
  carrier := {z | ∃ e ∈ C.piece k (w - C.d), z.val = C.D e}
  add_mem' := by
    rintro x y ⟨e, he, hx⟩ ⟨f, hf, hy⟩
    exact ⟨e + f, (C.piece _ _).add_mem he hf, by rw [AddSubgroup.coe_add, hx, hy, map_add]⟩
  zero_mem' := ⟨0, (C.piece _ _).zero_mem, (map_zero _).symm⟩
  neg_mem' := by
    rintro x ⟨e, he, hx⟩
    exact ⟨-e, (C.piece _ _).neg_mem he, by rw [AddSubgroup.coe_neg, hx, map_neg]⟩

/-- Lifted boundaries modulo the equation. The primitive is itself horizontal. -/
def boundaries (k w : ℤ) : AddSubgroup (C.horizontal k w) where
  carrier := {x | ∃ e ∈ C.piece k (w - C.d), ∃ y ∈ C.piece (k - 1) (w - C.d),
    C.i y = 0 ∧ x.val = C.F e + C.D y}
  add_mem' := by
    rintro x z ⟨e, he, y, hy, hi, hx⟩ ⟨f, hf, t, ht, hj, hz⟩
    exact ⟨e + f, (C.piece _ _).add_mem he hf, y + t, (C.piece _ _).add_mem hy ht,
      by rw [map_add, hi, hj, add_zero],
      by rw [AddSubgroup.coe_add, hx, hz, map_add, map_add]; abel⟩
  zero_mem' := ⟨0, (C.piece _ _).zero_mem, 0, (C.piece _ _).zero_mem,
    map_zero _, by rw [map_zero, map_zero, add_zero]; rfl⟩
  neg_mem' := by
    rintro x ⟨e, he, y, hy, hi, hx⟩
    exact ⟨-e, (C.piece _ _).neg_mem he, -y, (C.piece _ _).neg_mem hy,
      by rw [map_neg, hi, neg_zero], by rw [AddSubgroup.coe_neg, hx, map_neg, map_neg]; abel⟩

end Operators

/-- Exactness for a homogeneous component in the complementary Koszul complex. -/
def ExactAt {A : Type u} [AddCommGroup A] (C : Operators A) (k w : ℤ) : Prop :=
  ∀ z ∈ C.closed k w, ∃ e ∈ C.piece k (w - C.d), z = C.D e

/-- A cycle lift yields a unique closed form of one higher exterior degree. -/
def Claim.lifting : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (C : Operators A) (k w : ℤ),
    ∀ x ∈ C.horizontal k w, ∃! z, z ∈ C.closed k w ∧ C.i z = x

/-- Contraction identifies the cycle groups and the boundary subgroups. -/
def Claim.cycles : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (C : Operators A) (k w : ℤ),
    ∃ f : C.closed k w ≃+ C.horizontal k w,
      (∀ z, (f z).val = C.i z.val) ∧ (C.exactForms k w).map (f : _ →+ _) = C.boundaries k w

/-- Equivalence of the two quotients in this bidegree. -/
def Claim.quotient : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (C : Operators A) (k w : ℤ),
    Nonempty ((C.closed k w ⧸ C.exactForms k w) ≃+ (C.horizontal k w ⧸ C.boundaries k w))

/-- If the Koszul strand is exact, there is a specific horizontal primitive. -/
def Claim.descent : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (C : Operators A) (k w : ℤ), ExactAt C k w →
    ∀ x ∈ C.horizontal k w, ∃ e ∈ C.piece k (w - C.d), x = C.F e - C.D (C.i e)

/-- At the left end the lifted cocycle is already zero modulo the equation. -/
def Claim.initial : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (C : Operators A) (k : ℤ),
    (∀ e ∈ C.piece k 0, C.i e = 0) → ExactAt C k C.d →
    ∀ x ∈ C.horizontal k C.d, ∃ e ∈ C.piece k 0, x = C.F e

/-- Independence of the number of spatial symbols, and both opposite gradings. -/
def Claim.shifts : Prop :=
  ∀ v h d t P Q x : ℤ,
    let y := P + Q + 2 - x
    let j := v + h - x - y
    let g := v - t
    let b := (Q + 1) * d - x + (v - x) * (d - 1) + (h - y) * d
    let s := v * (d - 1) + h * d
    b = s - (P + 1) * d ∧ v + h - g - j = t + P + Q - (v - 2) ∧
      s - g - b = (P + 1) * d - v + t

/-- The cylinder test in terms of the codimension of the moving linear space. -/
def Claim.gap : Prop :=
  ∀ d N c e n t a : ℤ, N = d * c + e → n = a + c + 1 →
    (a + 1) * d - (n + 1) + t - d * (t + a - c) =
      N - n + d - 1 - e - (d - 1) * t

end TruthMines.Results.AbsoluteFormLifting
