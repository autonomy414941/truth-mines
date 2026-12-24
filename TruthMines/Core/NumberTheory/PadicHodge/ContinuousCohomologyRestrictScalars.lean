module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCohomologyLocalization

/-!
# Restriction of scalars in native continuous cohomology

A scalar-compatible equivariant topological additive isomorphism of
coefficients identifies the actual continuous cohomology after scalar
restriction, in every degree. This uses the existing cross-ring
cochain map and the exact scalar-restriction functor; it is not a
comparison with a discretized coefficient model.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation HomologicalComplex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable {A : TopRep R G} {B : TopRep S G}
variable (i : (A : Type) →+ B) (hc : Continuous i) (hemb : Topology.IsEmbedding i)
  (hsurj : Function.Surjective i)

include hemb hsurj in
/-- A surjective embedding of coefficients gives surjective maps in
all the native resolution terms. -/
theorem resolutionScalarMap_surjective_of_surjective (n : ℕ) :
    Function.Surjective (resolutionScalarMap i hc n).val := by
  induction n with
  | zero => exact hsurj
  | succ n ih =>
      intro f
      let g : G → resolutionX A n := fun x => Classical.choose (ih (f x))
      have hg (x : G) : (resolutionScalarMap i hc n).val (g x) = f x :=
        Classical.choose_spec (ih (f x))
      have hgc : Continuous g := by
        apply (resolutionScalarMap_isEmbedding i hc hemb n).isInducing.continuous_iff.2
        rw [show (resolutionScalarMap i hc n).val ∘ g = (fun x => f x) from funext hg]
        exact f.continuous
      refine ⟨⟨g,hgc⟩,?_⟩
      apply ContinuousMap.ext
      intro x
      exact hg x

variable (he : ∀ g x, i (A.ρ g x) = B.ρ g (i x))

include hemb hsurj in
theorem homogeneousScalarMap_surjective_of_surjective (n : ℕ) :
    Function.Surjective (homogeneousScalarMap i hc he n) := by
  intro y
  obtain ⟨v,hv⟩ := resolutionScalarMap_surjective_of_surjective i hc hemb hsurj (n+1) y.val
  refine ⟨⟨v,?_⟩,Subtype.ext hv⟩
  intro g
  apply (resolutionScalarMap_isEmbedding i hc hemb (n+1)).injective
  rw [resolutionScalarMap_equivariant i hc he (n+1), hv, y.prop g]

variable (hs : ∀ (a : R) (x : A), i (a • x) = (algebraMap R S a) • i x)

/-- The actual scalar cochain map is an isomorphism of complexes
after forgetting topology and restricting scalars. -/
def continuousScalarRestrictionComplexIso :
    algebraicContinuousCochains A ≅ restrictedContinuousCochains (R := R) (B := B) :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    (LinearEquiv.ofBijective ((continuousCochainScalarMap i hc he hs).f n).hom
      ⟨fun _x _y h => Subtype.ext ((resolutionScalarMap_isEmbedding i hc hemb (n+1)).injective
        (congrArg Subtype.val h)),
        homogeneousScalarMap_surjective_of_surjective i hc hemb hsurj he n⟩).toModuleIso)
    (fun n m h => (continuousCochainScalarMap i hc he hs).comm' n m h)

/-- The native cohomology comparison with scalars restricted to
the source ring. Both underlying groups are the actual native
continuous homology objects. -/
def continuousCohomologyRestrictEquiv (n : ℕ) :
    (continuousCohomology n A : Type) ≃ₗ[R]
      ((ModuleCat.restrictScalars (algebraMap R S)).obj (continuousCohomology n B).toModuleCat : Type) :=
  (nativeAlgebraicContinuousHomologyEquiv A n).trans
    ((((homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n).mapIso
      (continuousScalarRestrictionComplexIso i hc hemb hsurj he hs)) ≪≫
      ((algebraicContinuousCochains B).sc n).mapHomologyIso
        (ModuleCat.restrictScalars (algebraMap R S)) ≪≫
      (ModuleCat.restrictScalars (algebraMap R S)).mapIso
        (nativeAlgebraicContinuousHomologyEquiv B n).symm.toModuleIso).toLinearEquiv)

end TruthMines.Core.NumberTheory.PadicHodge
