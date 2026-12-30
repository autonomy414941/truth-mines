module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Primitive support and parity for a resolution square.

The middle degree is w + 2c. Z denotes the pure quotient in degree w,
T the intersection cohomology target after c hyperplanes, D its next
degree. The bilinear pairings incorporate the Weil operator on the first
slot. The signs in the primitive inequalities are kept explicit.

This is a real linear algebra theorem with self-intersection, adjunction,
Lefschetz and positivity as inputs. It assumes the exactness in pure
cohomology of the resolution square and does not construct those
cohomology groups or a geometric support. -/

@[expose] public section

namespace TruthMines.Results.SupportParity

open LinearMap Module

/-- Primitive Hodge–Riemann sign in degree i. -/
noncomputable def hr (i : ℕ) : ℝ := (-1 : ℝ) ^ i.choose 2

/-- A Gysin map and its restriction adjoint, with the c-fold Lefschetz map
on the pure quotient and primitive positivity on the two spaces. -/
structure Gysin (w c : ℕ) (X Z T D : Type*)
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D] where
  degree : ℝ
  positive : 0 < degree
  push : Z →ₗ[ℝ] X
  pull : X →ₗ[ℝ] T
  cup : Z →ₗ[ℝ] T
  up : T →ₗ[ℝ] D
  primitive : Submodule ℝ X
  lefschetz : Function.Injective cup
  preserve : ∀ x ∈ primitive, up (pull x) = 0
  self : ∀ z, pull (push z) = degree • cup z
  targetForm : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  sourceForm : Z →ₗ[ℝ] T →ₗ[ℝ] ℝ
  adjoint : ∀ z x, targetForm (push z) x = sourceForm z (pull x)
  hrX : ∀ x ∈ primitive, x ≠ 0 → 0 < hr (w + 2 * c) * targetForm x x
  hrZ : ∀ z, up (cup z) = 0 → z ≠ 0 → 0 < hr w * sourceForm z (cup z)

variable {w c : ℕ} {X Z T D : Type*}
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
variable [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]

/-- A projection whose complementary part is ambient. The image of
push contains that ambient subspace by the degree calculation. -/
structure Projection (G : Gysin w c X Z T D) where
  proj : X →ₗ[ℝ] X
  lands : ∀ x, proj x ∈ G.primitive
  fixes : ∀ x ∈ G.primitive, proj x = x
  ambient : ∀ x, x - proj x ∈ G.push.range

/-- Pure cohomology of a resolution Y with exceptional locus B above S.
The exactness hypothesis is at Y, after dividing out the image of S. -/
structure Square (G : Gysin w c X Z T D) (Y B S : Type*)
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup S] [Module ℝ S] where
  lift : Z →ₗ[ℝ] Y
  direct : Y →ₗ[ℝ] X
  restrict : Y →ₗ[ℝ] B
  base : S →ₗ[ℝ] B
  push_lift : ∀ z, direct (lift z) = G.push z
  descent : ∀ y, restrict y ∈ base.range ↔ y ∈ lift.range

variable {Y B S : Type*}
variable [AddCommGroup Y] [Module ℝ Y] [AddCommGroup B] [Module ℝ B]
variable [AddCommGroup S] [Module ℝ S]
variable {G : Gysin w c X Z T D}

/-- Exceptional restriction modulo classes coming from the singular locus. -/
noncomputable def Square.edge (E : Square G Y B S) : Y →ₗ[ℝ] B ⧸ E.base.range :=
  E.base.range.mkQ.comp E.restrict

/-- The primitive projection of pushforward from the resolution. -/
noncomputable def Square.imageMap (E : Square G Y B S) (P : Projection G) : Y →ₗ[ℝ] X :=
  P.proj.comp E.direct

/-- The signed ratio on the full source, before restricting to primitive vectors. -/
def Claim.form : Prop :=
  ∀ {w c : ℕ} {X Z T D : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    (G : Gysin w c X Z T D) (z z' : Z),
    hr (w + 2 * c) * G.targetForm (G.push z) (G.push z') =
      (-1 : ℝ) ^ c * G.degree * (hr w * G.sourceForm z (G.cup z'))

/-- Injection of the pure quotient in the ambient middle degree. -/
def Claim.injective : Prop :=
  ∀ {w c : ℕ} {X Z T D : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    (G : Gysin w c X Z T D), Function.Injective G.push

/-- Odd codimension excludes all nonzero primitive images on the pure quotient. -/
def Claim.primitive : Prop :=
  ∀ {w c : ℕ} {X Z T D : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    (G : Gysin w c X Z T D), Odd c → G.push.range ⊓ G.primitive = ⊥

/-- In odd codimension the pure quotient has exactly the ambient image. -/
def Claim.ambient : Prop :=
  ∀ {w c : ℕ} {X Z T D : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    (G : Gysin w c X Z T D) (P : Projection G), Odd c → G.push.range = P.proj.ker

/-- The map from the actual exceptional image onto the primitive contribution
is well-defined, unique and split over the reals. -/
def Claim.factor : Prop :=
  ∀ {w c : ℕ} {X Z T D Y B S : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup S] [Module ℝ S]
    (G : Gysin w c X Z T D) (P : Projection G) (E : Square G Y B S), Odd c →
    ∃! f : E.edge.range →ₗ[ℝ] (E.imageMap P).range,
      f.comp E.edge.rangeRestrict = (E.imageMap P).rangeRestrict ∧
      ∃ s : (E.imageMap P).range →ₗ[ℝ] E.edge.range, f.comp s = LinearMap.id

/-- The primitive contribution injects into the exceptional quotient by
restriction along any linear section of the image map. -/
def Claim.detect : Prop :=
  ∀ {w c : ℕ} {X Z T D Y B S : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup S] [Module ℝ S]
    (G : Gysin w c X Z T D) (P : Projection G) (E : Square G Y B S), Odd c →
    ∀ s : (E.imageMap P).range →ₗ[ℝ] Y,
      (E.imageMap P).rangeRestrict.comp s = LinearMap.id →
      Function.Injective (E.edge.comp s)

/-- Two independent upper bounds, using the resolution and the exceptional locus. -/
def Claim.bounds : Prop :=
  ∀ {w c : ℕ} {X Z T D Y B S : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup S] [Module ℝ S]
    (G : Gysin w c X Z T D) (P : Projection G) (E : Square G Y B S) [Module.Finite ℝ Y] [Module.Finite ℝ B],
    Odd c →
    finrank ℝ (E.imageMap P).range + finrank ℝ Z ≤ finrank ℝ Y ∧
    finrank ℝ (E.imageMap P).range + finrank ℝ E.base.range ≤ finrank ℝ B


end TruthMines.Results.SupportParity
