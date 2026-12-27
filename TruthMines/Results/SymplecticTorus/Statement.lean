module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Prod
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
suitable vector on each normal line. Degree three splits into two spaces of
dimension four. Without an age-one sector the second Betti number is at most six.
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

/-- Invariant real alternating three-forms in curried notation. -/
def cubics : Submodule ℝ (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  carrier := { w |
    (∀ x y z, w x y z = -w y x z) ∧ (∀ x y z, w x y z = w y z x) ∧
    ∀ g x y z, w (A.ρ g x) (A.ρ g y) (A.ρ g z) = w x y z }
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,ku,iu⟩ ⟨hv,kv,iv⟩
    refine ⟨?_,?_,?_⟩
    · intro x y z
      simp only [LinearMap.add_apply,hu x y z,hv x y z,neg_add]
    · exact fun x y z => congrArg₂ (· + ·) (ku x y z) (kv x y z)
    · exact fun g x y z => congrArg₂ (· + ·) (iu g x y z) (iv g x y z)
  smul_mem' := by
    rintro c u ⟨hu,ku,iu⟩
    refine ⟨?_,?_,?_⟩
    · intro x y z
      simp only [LinearMap.smul_apply,hu x y z,smul_neg]
    · exact fun x y z => congrArg (c * ·) (ku x y z)
    · exact fun g x y z => congrArg (c * ·) (iu g x y z)

/-- Invariant one-forms on age-one sectors, represented by metric duals.
The value is constant on a component and fixed by the derivative of its
stabilizer. In particular it lies in the fixed tangent space. -/
def sectorForms : Submodule ℝ (G → V → V) where
  carrier := { t |
    (∀ g x, ¬ A.sector g x → t g x = 0) ∧
    (∀ g x y, A.same g x y → t g x = t g y) ∧
    ∀ g h x, t (h * g * h⁻¹) (A.act h x) = A.ρ h (t g x) }
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨a₁,a₂,a₃⟩ ⟨b₁,b₂,b₃⟩
    exact ⟨fun g x h => (congrArg₂ (· + ·) (a₁ g x h) (b₁ g x h)).trans (zero_add _),
      fun g x y h => congrArg₂ (· + ·) (a₂ g x y h) (b₂ g x y h),
      fun g h x => (congrArg₂ (· + ·) (a₃ g h x) (b₃ g h x)).trans (map_add _ _ _).symm⟩
  smul_mem' := by
    rintro c a ⟨a₁,a₂,a₃⟩
    exact ⟨fun g x h => (congrArg (c • ·) (a₁ g x h)).trans (smul_zero _),
      fun g x y h => congrArg (c • ·) (a₂ g x y h),
      fun g h x => (congrArg (c • ·) (a₃ g h x)).trans (map_smul _ _ _).symm⟩

/-- Third orbifold cohomology over the reals. -/
abbrev orbThird := ↥(A.cubics) × ↥(A.sectorForms)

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

/-- Low-degree rigidity for finite flat hyperkähler quotients. -/
def Rigidity : Prop :=
  ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [Finite G] {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (A : Action G V Λ), Nontrivial A.orbThird →
      FiniteDimensional ℚ A.orbSecond ∧
      ((∀ g x, ¬ A.sector g x) → finrank ℚ A.orbSecond ≤ 6) ∧
      ∀ (g : G) (x : V), A.sector g x →
        (g * g = 1 ∧ (∀ y, A.sector g y → A.same g y x) ∧
         ∀ h y, A.sector h y → ∃ a, a * g * a⁻¹ = h) ∧
        (∀ k : G, ∃ m : ℤ, -2 ≤ m ∧ m ≤ 2 ∧ ∀ u ∈ A.normal g, A.move g (A.ρ k u) = m • u) ∧
        finrank ℚ A.orbSecond = 7 ∧
        Module.Finite ℝ A.orbThird ∧ finrank ℝ A.orbThird = 8 ∧
        finrank ℝ A.cubics = 4 ∧ finrank ℝ A.sectorForms = 4 ∧
        ∃ v : Λ, v ≠ 0 ∧ (v : V) ∈ A.normal g ∧
          finrank ℚ (A.orbSecond ⧸ A.vanishing v) = 4

/-- The reflective case already occurs in complex dimension four. -/
def Attained : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (Λ : Submodule ℤ V) (_ : DiscreteTopology Λ)
    (_ : IsZLattice ℝ Λ) (A : Action (Equiv.Perm (Fin 3)) V Λ),
    finrank ℝ V = 8 ∧ (∃ g x, A.sector g x) ∧
      finrank ℚ A.orbSecond = 7 ∧ finrank ℝ A.orbThird = 8

/-- The low-degree theorem, including attainment. -/
def Claim.lowDegrees : Prop := Rigidity ∧ Attained

end TruthMines.Results.SymplecticTorus
