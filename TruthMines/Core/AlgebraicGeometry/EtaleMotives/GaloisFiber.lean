module

public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Galois fibres over an arbitrary field

The geometric points of a finite étale algebra are its actual homomorphisms into
a separable closure. Postcomposition equips these finite fibres with the
continuous action of the Krull Galois group. The finite field-product
decomposition also describes their orbits and separates the elements of the
original algebra.

Reference: Stacks Project, Lemma 58.2.2 (03QR).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

section Product

variable {K Ω I : Type u} [Field K] [Field Ω] [Algebra K Ω]
variable [Finite I] {L : I → Type u} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

/-- Every algebra homomorphism from a finite product of fields to a field
factors uniquely through one of the component fields. -/
theorem existsUnique_product_factor (f : (∀ i, L i) →ₐ[K] Ω) :
    ∃! p : Σ i, L i →ₐ[K] Ω, f = p.2.comp (Pi.evalAlgHom K L p.1) := by
  classical
  let p : PrimeSpectrum (∀ i, L i) := ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩
  obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq p
  let ev := Pi.evalAlgHom K L i
  have hker : RingHom.ker ev.toRingHom ≤ RingHom.ker f.toRingHom := by
    have hp := congrArg PrimeSpectrum.asIdeal hq
    change q.asIdeal.comap (Pi.evalRingHom L i) = RingHom.ker f.toRingHom at hp
    rw [← hp]
    exact Ideal.ker_le_comap (Pi.evalRingHom L i)
  let φ := ev.liftOfSurjective (Function.surjective_eval i) f hker
  have hf : f = φ.comp ev := (AlgHom.liftOfSurjective_comp ev _ f hker).symm
  refine ⟨⟨i, φ⟩, hf, ?_⟩
  rintro ⟨j, ψ⟩ hj
  have hpoint (a : ∀ i, L i) : ψ (a j) = φ (a i) :=
    DFunLike.congr_fun (hj.symm.trans hf) a
  have hij : j = i := by
    by_contra h
    have hh := hpoint (Pi.single i 1)
    rw [Pi.single_eq_of_ne h, Pi.single_eq_same, map_zero, map_one] at hh
    exact zero_ne_one hh
  subst j
  have heq : ψ = φ := by
    ext a
    simpa using hpoint (Pi.single i a)
  subst ψ
  rfl

/-- The homomorphism set of a product splits into the embedding sets of its
component fields; this includes the empty product. -/
noncomputable def productFiberEquiv :
    (Σ i, L i →ₐ[K] Ω) ≃ ((∀ i, L i) →ₐ[K] Ω) :=
  Equiv.ofBijective (fun p ↦ p.2.comp (Pi.evalAlgHom K L p.1)) (by
    constructor
    · intro p q hp
      obtain ⟨r, _, h⟩ := existsUnique_product_factor (p.2.comp (Pi.evalAlgHom K L p.1))
      exact (h p rfl).trans (h q hp).symm
    · intro f
      obtain ⟨p, h, _⟩ := existsUnique_product_factor f
      exact ⟨p, h.symm⟩)

@[simp] theorem productFiberEquiv_apply (p : Σ i, L i →ₐ[K] Ω) (a : ∀ i, L i) :
    productFiberEquiv p a = p.2 (a p.1) := rfl

end Product

section GeometricFiber

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- Postcomposition acting on actual algebra maps into a separable closure. -/
@[instance_reducible]
def algHomPostcompositionAction (A : Type u) [CommRing A] [Algebra K A] :
    MulAction (Ω ≃ₐ[K] Ω) (A →ₐ[K] Ω) where
  smul g f := g.toAlgHom.comp f
  one_smul f := by ext a; rfl
  mul_smul g h f := by ext a; rfl

attribute [local instance] algHomPostcompositionAction

@[simp] theorem algHomPostcompositionAction_apply {A : Type u} [CommRing A] [Algebra K A]
    (g : Ω ≃ₐ[K] Ω) (f : A →ₐ[K] Ω) (a : A) :
    (g • f) a = g (f a) := rfl

variable [IsSepClosure K Ω]

/-- An embedding of an intermediate field into the separable closure extends
to an automorphism of that closure. -/
theorem exists_automorphism_extending (E : IntermediateField K Ω) (f : E →ₐ[K] Ω) :
    ∃ g : Ω ≃ₐ[K] Ω, g.toAlgHom.comp E.val = f := by
  let φ := f.liftNormal Ω
  let g := AlgEquiv.ofBijective φ (AlgHom.normal_bijective K Ω Ω φ)
  refine ⟨g, ?_⟩
  ext a
  exact f.liftNormal_commutes Ω a

/-- All embeddings of a finite separable extension form one Galois orbit. -/
theorem exists_automorphism_between_embeddings {L : Type u} [Field L] [Algebra K L]
    (f h : L →ₐ[K] Ω) : ∃ g : Ω ≃ₐ[K] Ω, g • f = h := by
  let E := f.fieldRange
  let e := f.equivFieldRange
  obtain ⟨g, hg⟩ := exists_automorphism_extending E (h.comp e.symm.toAlgHom)
  refine ⟨g, ?_⟩
  ext a
  have hh := DFunLike.congr_fun hg (e a)
  simpa [e, E] using hh

omit [IsSepClosure K Ω] in
/-- The stabilizer of a field embedding is exactly the fixing subgroup of its
image. -/
theorem stabilizer_embedding_eq_fixingSubgroup {L : Type u} [Field L] [Algebra K L]
    (f : L →ₐ[K] Ω) :
    MulAction.stabilizer (Ω ≃ₐ[K] Ω) f = f.fieldRange.fixingSubgroup := by
  ext g
  rw [MulAction.mem_stabilizer_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg a ha
    obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.mp ha
    exact DFunLike.congr_fun hg b
  · intro hg
    ext b
    exact hg (f b) (AlgHom.mem_fieldRange.mpr ⟨b, rfl⟩)

omit [IsSepClosure K Ω] in
/-- Finite étale algebras have finite-dimensional field factors, so each
geometric point is fixed by an open subgroup. -/
theorem isOpen_algHom_stabilizer {A : Type u} [CommRing A] [Algebra K A]
    [Algebra.Etale K A] (f : A →ₐ[K] Ω) :
    IsOpen (MulAction.stabilizer (Ω ≃ₐ[K] Ω) f : Set (Ω ≃ₐ[K] Ω)) := by
  classical
  obtain ⟨I, _, L, _, _, e, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp inferInstance
  obtain ⟨⟨i, ψ⟩, hψ, _⟩ := existsUnique_product_factor (f.comp e.symm.toAlgHom)
  let := (hL i).1
  have : FiniteDimensional K ψ.fieldRange :=
    Module.Finite.of_surjective ψ.equivFieldRange.toLinearEquiv.toLinearMap
      ψ.equivFieldRange.surjective
  apply Subgroup.isOpen_mono (H₁ := ψ.fieldRange.fixingSubgroup) _ (IntermediateField.fixingSubgroup_isOpen _)
  intro g hg
  have hgψ : g ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) ψ := by
    rwa [stabilizer_embedding_eq_fixingSubgroup]
  have hg' := MulAction.mem_stabilizer_iff.mp hgψ
  rw [MulAction.mem_stabilizer_iff]
  ext a
  have hf : f a = ψ (e a i) := by
    have hh := DFunLike.congr_fun hψ (e a)
    simpa using hh
  rw [algHomPostcompositionAction_apply, hf]
  exact DFunLike.congr_fun hg' (e a i)

/-- Distinct elements of a finite étale algebra can be distinguished by a
geometric point. -/
theorem algHoms_separate {A : Type u} [CommRing A] [Algebra K A]
    [Algebra.Etale K A] {a b : A}
    (h : ∀ f : A →ₐ[K] Ω, f a = f b) : a = b := by
  classical
  obtain ⟨I, _, L, _, _, e, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp inferInstance
  apply e.injective
  ext i
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  let := (hL i).2
  let φ : L i →ₐ[K] Ω := IsSepClosed.lift
  exact φ.injective (h ((φ.comp (Pi.evalAlgHom K L i)).comp e.toAlgHom))

end GeometricFiber

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
