module

public import TruthMines.Core.NumberTheory.PadicHodge.AdicKummerComparison
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localizing continuous H¹

A continuous equivariant lattice embedding into a representation over
a fraction field induces localization on continuous H¹ as soon as
continuous cocycle images have uniform denominators and individual
coefficient vectors have denominators. Both conditions will be proved
for the actual rational Tate representation of a compact Galois group.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open scoped nonZeroDivisors TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {R F G : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [TopologicalSpace R] [TopologicalSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : TopRep R G} {Y : TopRep F G}

local instance : Module R Y := Module.restrictScalars R F Y
local instance : Module R (topologicalClasses Y) := Module.restrictScalars R F _
local instance : IsScalarTower R F (topologicalClasses Y) := IsScalarTower.restrictScalars R F _

variable (i : X →ₗ[R] Y) (hc : Continuous i)
  (he : ∀ g x, i (X.ρ g x) = Y.ρ g (i x))

/-- The induced linear map in continuous cohomology classes with
possibly different scalar rings. -/
def scalarClassMap : topologicalClasses X →ₗ[R] topologicalClasses Y where
  toAddHom := additiveClassMap i.toAddMonoidHom hc he
  map_smul' a x := by
    obtain ⟨z,rfl⟩ := topologicalClassMk_surjective X x
    change additiveClassMap i.toAddMonoidHom hc he (a • topologicalClassMk X z) =
      (algebraMap R F a) • additiveClassMap i.toAddMonoidHom hc he (topologicalClassMk X z)
    rw [← map_smul, additiveClassMap_classMk, additiveClassMap_classMk, ← map_smul]
    apply congrArg (topologicalClassMk Y)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact i.map_smul a (z.val g)

omit [IsDomain R] [IsFractionRing R F] [IsTopologicalGroup G] in
theorem scalarClassMap_classMk (z : topologicalCocycles X) :
    scalarClassMap i hc he (topologicalClassMk X z) =
      topologicalClassMk Y (additiveCocycleMap i.toAddMonoidHom hc he z) :=
  additiveClassMap_classMk i.toAddMonoidHom hc he z

variable (hi : Function.Injective i) (ht : Topology.IsInducing i)

/-- A uniformly integral multiple of a continuous cocycle lifts to a
continuous cocycle of the actual lattice. -/
def liftScaledCocycle (z : topologicalCocycles Y) (s : R)
    (hs : ∀ g, ∃ x, i x = (algebraMap R F s) • z.val g) : topologicalCocycles X := by
  let f := fun g => (hs g).choose
  have hf : ∀ g, i (f g) = (algebraMap R F s) • z.val g := fun g => (hs g).choose_spec
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rw [mem_cocycles₁_iff]
    intro g h
    apply hi
    change i (f (g*h)) = i (X.ρ g (f h) + f g)
    rw [map_add, he, hf, hf, hf]
    have hz := (mem_cocycles₁_iff _).1 z.val.prop g h
    change z.val (g*h) = Y.ρ g (z.val h) + z.val g at hz
    rw [hz, smul_add, map_smul]
  · apply ht.continuous_iff.2
    change Continuous (i ∘ f)
    have h : i ∘ f = fun g => (algebraMap R F s) • z.val g := funext hf
    rw [h]
    exact continuous_const.smul z.prop

theorem liftScaledCocycle_map (z : topologicalCocycles Y) (s : R)
    (hs : ∀ g, ∃ x, i x = (algebraMap R F s) • z.val g) :
    additiveCocycleMap i.toAddMonoidHom hc he (liftScaledCocycle i he hi ht z s hs) =
      (algebraMap R F s) • z := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact (hs g).choose_spec

include hi ht in
/-- Uniform denominator lifting for cocycles and pointwise denominator
lifting for coboundaries identify continuous H¹ with its localization. -/
theorem scalarClassMap_isLocalizedModule
    (hden : ∀ z : topologicalCocycles Y, ∃ s : R⁰, ∀ g, ∃ x,
      i x = (algebraMap R F (s : R)) • z.val g)
    (hpoint : ∀ y : Y, ∃ s : R⁰, ∃ x, i x = (algebraMap R F (s : R)) • y) :
    IsLocalizedModule R⁰ (scalarClassMap i hc he) := by
  constructor
  · intro s
    rw [← (Algebra.lsmul R (A := F) R (topologicalClasses Y)).commutes]
    exact (IsLocalization.map_units F s).map _
  · intro y
    obtain ⟨z,rfl⟩ := topologicalClassMk_surjective Y y
    obtain ⟨s,hs⟩ := hden z
    refine ⟨⟨topologicalClassMk X (liftScaledCocycle i he hi ht z s hs),s⟩, ?_⟩
    rw [scalarClassMap_classMk, liftScaledCocycle_map, map_smul]
    rfl
  · intro x y hxy
    obtain ⟨z,rfl⟩ := topologicalClassMk_surjective X x
    obtain ⟨w,rfl⟩ := topologicalClassMk_surjective X y
    rw [scalarClassMap_classMk, scalarClassMap_classMk] at hxy
    obtain ⟨b,hb⟩ := (topologicalClassMk_eq_iff _ _).1 hxy
    obtain ⟨s,a,ha⟩ := hpoint b
    refine ⟨s, ?_⟩
    change (s : R) • topologicalClassMk X z = (s : R) • topologicalClassMk X w
    rw [← map_smul, ← map_smul, topologicalClassMk_eq_iff]
    refine ⟨a,fun g => hi ?_⟩
    change i ((s : R) • z.val g - (s : R) • w.val g) = i (X.ρ g a - a)
    rw [map_sub, map_sub, he, ha, map_smul, map_smul]
    change (algebraMap R F (s : R)) • i (z.val g) -
      (algebraMap R F (s : R)) • i (w.val g) =
      Y.ρ g ((algebraMap R F (s : R)) • b) - (algebraMap R F (s : R)) • b
    have hbg := hb g
    change i (z.val g) - i (w.val g) = Y.ρ g b - b at hbg
    rw [map_smul, ← smul_sub, ← smul_sub, hbg]

/-- The localization equivalence is the genuine tensor product over
the base ring, not merely a comparison of vector-space dimensions. -/
def scalarClassLocalization
    (hden : ∀ z : topologicalCocycles Y, ∃ s : R⁰, ∀ g, ∃ x,
      i x = (algebraMap R F (s : R)) • z.val g)
    (hpoint : ∀ y : Y, ∃ s : R⁰, ∃ x, i x = (algebraMap R F (s : R)) • y) :
    F ⊗[R] topologicalClasses X ≃ₗ[F] topologicalClasses Y :=
  ((isLocalizedModule_iff_isBaseChange R⁰ F (scalarClassMap i hc he)).1
    (scalarClassMap_isLocalizedModule i hc he hi ht hden hpoint)).equiv

theorem scalarClassLocalization_tmul
    (hden : ∀ z : topologicalCocycles Y, ∃ s : R⁰, ∀ g, ∃ x,
      i x = (algebraMap R F (s : R)) • z.val g)
    (hpoint : ∀ y : Y, ∃ s : R⁰, ∃ x, i x = (algebraMap R F (s : R)) • y)
    (a : F) (x : topologicalClasses X) :
    scalarClassLocalization i hc he hi ht hden hpoint (a ⊗ₜ x) =
      a • scalarClassMap i hc he x :=
  IsBaseChange.equiv_tmul _ _ _

end General

end TruthMines.Core.NumberTheory.PadicHodge
