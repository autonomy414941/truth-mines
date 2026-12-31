module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Fin.VecNotation

/-!
# A generalized Kummer criterion for flat symplectic torus quotients

An affine isometric action on a flat hyperkähler torus with quaternionically
irreducible linear part is considered after dividing out the translations.
They act freely, giving another torus with the same quotient orbifold and
faithful linear part. No common fixed point or generation by reflections
is assumed.

The question is a converse to the sum-zero model of the generalized Kummer
variety (Fantechi and Göttsche, *Orbifold cohomology for global quotients*,
arXiv:math/0104207, §4). Its familiar Betti numbers in degrees two and three
are seven and eight. Here positive third degree and a single age-one sector
force a decomposition into sum-zero blocks, including the permutation action,
the two lattice inclusions and the possible affine shifts. Conversely that
description forces positive third degree and an age-one sector. There is an
equivalent criterion using only the two Betti numbers.

## Geometric interpretation of the hypotheses

For an effective finite action by holomorphic automorphisms on a complex
torus, one first quotients by the translations as in Schwald, arXiv:2003.06004,
p. 4. This leaves the quotient orbifold unchanged. Indeed each stabilizer
on the new torus lifts uniquely to the stabilizer of a chosen point above it.
If a symplectic form spans the invariant holomorphic two-forms (Lemma 5
there), one can choose an invariant flat hyperkähler metric. With respect
to an averaged Hermitian metric the real part of the symplectic form gives
an invertible skew-adjoint operator anticommuting with the complex structure.
Its orthogonal polar factor supplies J. An invariant quaternionic splitting
would supply two independent invariant holomorphic two-forms, one on each
summand. The Lean statement starts with the metric action itself.

## Cohomology convention

The vector spaces below use the global quotient definition in the same
paper, Definitions 1.1, 1.2, 1.5, 1.7 and 1.28 and Remark 1.4. They are
explicit spaces of invariant forms and functions on fixed components. No
comparison to the cohomology of a resolution or terminalization is assumed
or asserted. Symplecticity pairs eigenvalues with their inverses. Thus the
age is one quarter of the real codimension.

* The identity contributes invariant alternating forms. Rational two-forms
  are evaluated on integral one-cycles Λ. Real three-forms are written on V.
  For the constant-form comparison over ℂ see `torusDeRhamEquiv` in
  `TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRham`. Affine pullbacks of
  constant forms act through the linear part, so taking representatives
  commutes with the action. Extension of scalars preserves dimensions
  and commutes with the finite group average.
* Each age-one fixed locus contributes constants on components to degree two,
  and constant one-forms on those subtori to degree three. Its tangent space
  is the kernel of a lattice endomorphism, hence rational. Two fixed lifts
  define the same component if their difference is a tangent vector modulo
  Λ. Conjugation carries components to components. The stabilizer of a
  component in the centralizer acts on tangent vectors by the derivative.
  This is also the action on covectors by metric duality.
* Higher ages make no contribution in these degrees.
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

/-- The full lattice on a normal space. -/
def slice (A : Action G V Λ) (g : G) : Submodule ℤ (A.normal g) :=
  Λ.comap ((A.normal g).subtype.restrictScalars ℤ)

def includeSlice (A : Action G V Λ) (g : G) : A.slice g →ₗ[ℤ] Λ where
  toFun u := ⟨u.val.val,u.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The twisted coordinate and restriction to the integral normal lattice. -/
def restriction (g : G) (x : V) :
    A.orbSecond →ₗ[ℚ] (ℚ × (A.slice g [⋀^Fin 2]→ₗ[ℤ] ℚ)) where
  toFun w := (w.val.2 g x,w.val.1.compLinearMap (A.includeSlice g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical

/-- A transitive permutation action preserving a partition into blocks
of size at least three. -/
structure Blocks (G P : Type) [Group G] where
  σ : G →* Equiv.Perm P
  block : P → Finset P
  self : ∀ i, i ∈ block i
  same : ∀ i j, j ∈ block i → block j = block i
  size : ∀ i, 2 < (block i).card
  transitive : ∀ i j, ∃ a, σ a i = j
  permutes : ∀ a i j, j ∈ block i → σ a j ∈ block (σ a i)

/-- Coordinates in one four-dimensional factor. They identify V with
the space of tuples of sum zero on each block, as a quaternionic
representation. The integral tuples of sum zero form a sublattice of
Λ. Every element of Λ has integral differences within each block. -/
structure KummerCoordinates {P : Type} (A : Action G V Λ) (D : Blocks G P) where
  L : Submodule ℝ V
  rank : finrank ℝ L = 4
  discrete : DiscreteTopology (Λ.comap (L.subtype.restrictScalars ℤ))
  lattice : letI := discrete
            IsZLattice ℝ (Λ.comap (L.subtype.restrictScalars ℤ))
  q : P → V →ₗ[ℝ] V
  target : ∀ i x, q i x ∈ L
  linearI : ∀ i x, q i (A.I x) = A.I (q i x)
  linearJ : ∀ i x, q i (A.J x) = A.J (q i x)
  equivariant : ∀ a i x, q (D.σ a i) (A.ρ a x) = q i x
  total : ∀ i x, ∑ j ∈ D.block i, q j x = 0
  injective : ∀ x, (∀ i, q i x = 0) → x = 0
  onto : ∀ f : P → V, (∀ i, f i ∈ L) → (∀ i, ∑ j ∈ D.block i, f j = 0) →
    ∃ x, ∀ i, q i x = f i
  lower : ∀ x, (∀ i, q i x ∈ Λ) → x ∈ Λ
  upper : ∀ x ∈ Λ, ∀ i j, j ∈ D.block i → q i x - q j x ∈ Λ

/-- Generalized Kummer form of the affine action. After choosing the
origin c, every transposition within a block lifts to a group element
fixing that origin on the torus. All affine shifts are blockwise
diagonal modulo the lattice of the four-dimensional factor. -/
def kummer (A : Action G V Λ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P) (D : Blocks G P)
      (Q : KummerCoordinates A D) (c : V),
    (∀ i j, j ∈ D.block i → ∃ a, D.σ a = Equiv.swap i j ∧ A.act a c - c ∈ Λ) ∧
    ∀ a i j, j ∈ D.block i → Q.q i (A.act a c - c) - Q.q j (A.act a c - c) ∈ Λ

/-- Betti numbers and the canonical splitting at each age-one sector.
Restriction also detects the radical on the entire normal lattice. -/
def profile : Prop :=
  finrank ℚ A.orbSecond = 7 ∧ finrank ℝ A.orbThird = 8 ∧
  finrank ℝ A.cubics = 4 ∧ finrank ℝ A.sectorForms = 4 ∧
  ∀ g x, A.sector g x →
    (g * g = 1 ∧ (∀ y, A.sector g y → A.same g y x) ∧
      ∀ h y, A.sector h y → ∃ a, a * g * a⁻¹ = h) ∧
    Function.Bijective (A.restriction g x) ∧
    ∀ (w : A.orbSecond) (u : A.slice g),
      (∀ v, (A.restriction g x w).2 ![u,v] = 0) ↔
      ∀ v : Λ, w.val.1 ![A.includeSlice g u,v] = 0

end Action

/-- Positive third degree forces generalized Kummer form as soon as one
age-one sector occurs, or equivalently as soon as degree two has rank
at least seven. Both criteria characterize the full affine model. -/
def Recognition : Prop :=
  ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [Finite G] {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (A : Action G V Λ),
    (A.kummer ↔ Nontrivial A.orbThird ∧ ∃ g x, A.sector g x) ∧
    (A.kummer ↔ Nontrivial A.orbThird ∧ 7 ≤ Module.rank ℚ A.orbSecond) ∧
    (A.kummer → A.profile)

/-- The recognized class includes actions with a fixed-point-free element.
The witness has four blocks of three vertices and real dimension 32. -/
def Attained : Prop :=
  ∃ (V G : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (_ : Group G) (_ : Finite G)
    (Λ : Submodule ℤ V) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
    (A : Action G V Λ), finrank ℝ V = 32 ∧ A.kummer ∧ ∃ g, ∀ x, A.act g x - x ∉ Λ

/-- Recognition with a genuinely affine witness. -/
def Claim.generalizedKummer : Prop := Recognition ∧ Attained

end TruthMines.Results.SymplecticTorus
