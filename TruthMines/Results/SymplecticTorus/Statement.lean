module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Degree two and degree three of flat symplectic torus quotients

We consider a finite affine action on a real torus with lattice Λ, preserving a flat
hyperkähler structure and acting irreducibly on the quaternionic vector space. We work
after dividing out the translation subgroup. It acts freely, so this gives another
torus with the same quotient orbifold and a faithful linear part.

The vector spaces use the global quotient formula of Fantechi and Göttsche,
*Orbifold cohomology for global quotients*, arXiv:math/0104207, Definitions 1.1,
1.2, 1.5, 1.7 and 1.28 and Remark 1.4. Take the invariant classes of the fixed
loci with degree shifted by twice the age. Symplecticity pairs eigenvalues with
their inverses. Thus the age is one quarter of the real codimension.

* The identity contributes invariant alternating forms. Rational two-forms
  are evaluated on the integral one-cycles Λ.
* Each age-one fixed locus contributes constants on components to degree two,
  and constant one-forms on those subtori to degree three. Conjugation carries
  components to components. The stabilizer of a component in the centralizer
  acts on tangent vectors by the derivative, also the action on covectors under
  metric duality. The relation `same` uses the formula for the connected subtorus
  from the fixed tangent space, with equality taken modulo Λ.
* Higher ages make no contribution in these degrees.

With nonzero degree three and an age-one sector, all elements with a nonempty
age-one fixed set are conjugate involutions with connected fixed sets. We prove
an integral scalar formula for transport from a normal line back to itself.
The second orbifold Betti number is seven and the untwisted classes killing
a common nonzero lattice vector form a subspace of codimension four for a
suitable vector on each normal line.
-/

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [Finite G]

/-- A finite group acts by `x ↦ ρ g x + b g` modulo Λ. The invariant orthogonal
complex structures anticommute. There is no proper nonzero common invariant
quaternionic subspace. A common fixed point is not required. -/
structure Action (G V : Type) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Λ : Submodule ℤ V) where
  ρ : G →* (V ≃ₗ[ℝ] V)
  faithful : Function.Injective ρ
  iso : ∀ (g : G) (v w : V), ⟪ρ g v, ρ g w⟫ = ⟪v, w⟫
  integral : ∀ (g : G) (v : V), v ∈ Λ → ρ g v ∈ Λ
  b : G → V
  cocycle : ∀ g h, ρ g (b h) + b g - b (g * h) ∈ Λ
  I : V ≃ₗᵢ[ℝ] V
  J : V ≃ₗᵢ[ℝ] V
  sqI : ∀ x, I (I x) = -x
  sqJ : ∀ x, J (J x) = -x
  anti : ∀ x, I (J x) = -(J (I x))
  commI : ∀ g x, I (ρ g x) = ρ g (I x)
  commJ : ∀ g x, J (ρ g x) = ρ g (J x)
  irreducible : ∀ U : Submodule ℝ V, (∀ x ∈ U, I x ∈ U) → (∀ x ∈ U, J x ∈ U) →
    (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

variable {Λ : Submodule ℤ V} (A : Action G V Λ)

namespace Action

/-- Linear displacement, with sign chosen so that the affine fixed equation reads
`move g x = b g` modulo Λ. -/
def move (g : G) : V →ₗ[ℝ] V := LinearMap.id - (A.ρ g).toLinearMap

/-- The normal space to a component of the fixed set when it is nonempty. -/
def normal (g : G) : Submodule ℝ V := LinearMap.range (A.move g)

/-- Affine action on representatives. -/
def act (g : G) (x : V) : V := A.ρ g x + A.b g

/-- An age-one element and a lift of a point of its fixed set. For a symplectic action
age is half the complex codimension, or a quarter of the real codimension. -/
def sector (g : G) (x : V) : Prop := finrank ℝ (A.normal g) = 4 ∧ A.act g x - x ∈ Λ

/-- Two fixed lifts are in the same component on the torus exactly when their difference
is a fixed tangent vector modulo the lattice. -/
def same (g : G) (x y : V) : Prop := ∃ l ∈ Λ, A.move g (x - y - l) = 0

/-- Nonzero third orbifold cohomology over ℝ. The first alternative is an invariant
alternating trilinear form, written in curried form. The second uses the metric to
identify a one-form on a fixed component with a tangent vector fixed by the stabilizer
of that component inside the centralizer. -/
def orbThird : Prop :=
  (∃ w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, w ≠ 0 ∧
    (∀ x y z, w x y z = - w y x z) ∧ (∀ x y z, w x y z = w y z x) ∧
    ∀ g x y z, w (A.ρ g x) (A.ρ g y) (A.ρ g z) = w x y z) ∨
  ∃ (g : G) (x v : V), A.sector g x ∧ v ≠ 0 ∧ A.ρ g v = v ∧
     ∀ h, Commute h g → A.same g (A.act h x) x → A.ρ h v = v

/-- The action on integral one-cycles. -/
def onLattice (g : G) (v : Λ) : Λ := ⟨A.ρ g v, A.integral g v v.property⟩

/-- Degree two over ℚ. A rational two-form is given on integral one-cycles.
The second coordinate descends to a function on the orbits of age-one components. -/
def orbSecond : Submodule ℚ ((Λ [⋀^Fin 2]→ₗ[ℤ] ℚ) × (G → V → ℚ)) where
  carrier := { w |
    (∀ g (x : Fin 2 → Λ), w.1 (fun i => A.onLattice g (x i)) = w.1 x) ∧
    (∀ g x, ¬ A.sector g x → w.2 g x = 0) ∧
    (∀ g x y, A.same g x y → w.2 g x = w.2 g y) ∧
    ∀ g h x, w.2 (h * g * h⁻¹) (A.act h x) = w.2 g x }
  zero_mem' := by exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    exact ⟨fun g x => congrArg₂ (· + ·) (a1 g x) (b1 g x),
      fun g x h => (congrArg₂ (· + ·) (a2 g x h) (b2 g x h)).trans (zero_add _),
      fun g x y h => congrArg₂ (· + ·) (a3 g x y h) (b3 g x y h),
      fun g h x => congrArg₂ (· + ·) (a4 g h x) (b4 g h x)⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, a3, a4⟩
    exact ⟨fun g x => congrArg (c * ·) (a1 g x),
      fun g x h => (congrArg (c * ·) (a2 g x h)).trans (mul_zero _),
      fun g x y h => congrArg (c * ·) (a3 g x y h),
      fun g h x => congrArg (c * ·) (a4 g h x)⟩

/-- Untwisted classes with a specified one-cycle in the radical. -/
def vanishing (v : Λ) : Submodule ℚ A.orbSecond where
  carrier := { w | (∀ g x, w.val.2 g x = 0) ∧ ∀ u, w.val.1 ![v, u] = 0 }
  zero_mem' := by exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨fun g x => (congrArg₂ (· + ·) (a1 g x) (b1 g x)).trans (zero_add _),
      fun u => (congrArg₂ (· + ·) (a2 u) (b2 u)).trans (zero_add _)⟩
  smul_mem' := by
    rintro c a ⟨a1, a2⟩
    exact ⟨fun g x => (congrArg (c * ·) (a1 g x)).trans (mul_zero _),
      fun u => (congrArg (c * ·) (a2 u)).trans (mul_zero _)⟩

end Action

/-- Reflection rigidity, scalar transport and the exact dimensions in degree two. -/
def Claim.lowDegrees : Prop :=
  ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [Finite G] {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (A : Action G V Λ), A.orbThird →
    ∀ (g : G) (x : V), A.sector g x →
      (g * g = 1 ∧ (∀ y, A.sector g y → A.same g y x) ∧
       ∀ h y, A.sector h y → ∃ a, a * g * a⁻¹ = h) ∧
      (∀ k : G, ∃ m : ℤ, -2 ≤ m ∧ m ≤ 2 ∧ ∀ u ∈ A.normal g, A.move g (A.ρ k u) = m • u) ∧
      FiniteDimensional ℚ A.orbSecond ∧ finrank ℚ A.orbSecond = 7 ∧
      ∃ v : Λ, v ≠ 0 ∧ (v : V) ∈ A.normal g ∧
        finrank ℚ (A.orbSecond ⧸ A.vanishing v) = 4

end TruthMines.Results.SymplecticTorus
