module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EnvelopeCoefficientDescent
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCoefficientAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # Comparing resolutions without assuming affine sections are exact

Restriction to the constant ground field carries both sorts of sheaf-injective
objects to injectives: the left adjoint is flat on every genuine stalk.
An arbitrary coefficient resolution can therefore be compared after taking
sections, without a quasi-coherence hypothesis on the coefficient.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HomologicalComplex DerivedCategory

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Comparison from any bounded-below resolution to an injective one.
The comparison is over the augmentation up to homotopy. -/
theorem existsInjectiveResolutionComparison {D : Type u} [Category.{v} D] [Abelian D]
    {B J T : CochainComplex D ℕ} [∀ n, Injective (J.X n)] (b : T ⟶ B) (j : T ⟶ J)
    [QuasiIso b] [QuasiIso j] :
    ∃ f : B ⟶ J, QuasiIso f ∧ Nonempty (Homotopy (b ≫ f) j) := by
  letI := HasDerivedCategory.standard D
  let E := ComplexShape.embeddingUpNat.extendFunctor D
  let H := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let I := quotientCompQhIso D
  have (K : CochainComplex D ℤ) : IsIso (I.hom.app K) := inferInstance
  have : QuasiIso (E.map b) := inferInstanceAs (QuasiIso (extendMap b ComplexShape.embeddingUpNat))
  have : QuasiIso (E.map j) := inferInstanceAs (QuasiIso (extendMap j ComplexShape.embeddingUpNat))
  let t := inv (Q.map (E.map b)) ≫ Q.map (E.map j)
  have : CochainComplex.IsKInjective (E.obj J) :=
    inferInstanceAs (CochainComplex.IsKInjective (J.extend ComplexShape.embeddingUpNat))
  obtain ⟨f', hf'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (H.obj (E.obj B)) (E.obj J)).surjective
    (I.hom.app _ ≫ t ≫ I.inv.app _)
  obtain ⟨f'', rfl⟩ := H.map_surjective f'
  obtain ⟨f, rfl⟩ := E.map_surjective f''
  have hq : Q.map (E.map f) = t := by
    rw [← cancel_epi (I.hom.app (E.obj B))]
    rw [← quotientCompQhIso_hom_naturality, hf']
    simp [I]
  refine ⟨f, (quasiIso_extendMap_iff f _).mp ((isIso_Q_map_iff_quasiIso D (E.map f)).mp ?_), ?_⟩
  · rw [hq]
    dsimp [t]
    infer_instance
  · have hq' : Q.map (E.map (b ≫ f)) = Q.map (E.map j) := by
      simp [Functor.map_comp, hq, t]
    have hh : H.map (E.map (b ≫ f)) = H.map (E.map j) := by
      apply (CochainComplex.IsKInjective.Qh_map_bijective _ (E.obj J)).injective
      rw [← cancel_mono (I.hom.app (E.obj J))]
      change Qh.map ((HomotopyCategory.quotient _ _).map (E.map (b ≫ f))) ≫
        (quotientCompQhIso D).hom.app _ = Qh.map ((HomotopyCategory.quotient _ _).map (E.map j)) ≫
        (quotientCompQhIso D).hom.app _
      rw [quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality, hq']
    exact ⟨Homotopy.ofExtend (HomotopyCategory.homotopyOfEq _ _ hh)⟩

abbrev scalarRestrictionOverId {X : TopCat.{u}} {R S : X.Sheaf CommRingCat.{u}} (g : R ⟶ S) :=
  coefficientPushforward (𝟙 X) (scalarMapOverId g)

instance scalarRestrictionOverId_additive {X : TopCat.{u}} {R S : X.Sheaf CommRingCat.{u}} (g : R ⟶ S) :
    (scalarRestrictionOverId g).Additive := { map_add := rfl }

instance scalarRestrictionOverId_exact {X : TopCat.{u}} {R S : X.Sheaf CommRingCat.{u}} (g : R ⟶ S) :
    (scalarRestrictionOverId g).PreservesHomology :=
  closedPushforward_preservesHomology (𝟙 X) Topology.IsClosedEmbedding.id
    (R := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj S)
    (S := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj R)
    (underlyingScalarMap (𝟙 X) (scalarMapOverId g))

private theorem flat_from_field {K A : Type u} [CommRing K] [CommRing A]
    (hk : IsField K) (φ : K →+* A) : φ.Flat := by
  letI := hk.toField
  letI := φ.toAlgebra
  have : Module.Free K A := Module.Free.of_divisionRing K A
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_free (R := K) (M := A))

/-- An injective sheaf of modules over any algebra sheaf on a scheme over
a constant field is injective as a sheaf of vector spaces on that scheme. -/
theorem restrictToConstantField_preservesInjectives {X : Scheme.{u}} (k : CommRingCat.{u})
    (hk : IsField k) {R : TopCat.Sheaf CommRingCat.{u} X}
    (g : (constantSheaf (Opens.grothendieckTopology X) CommRingCat).obj k ⟶ R) :
    (scalarRestrictionOverId g).PreservesInjectiveObjects := by
  let F := coefficientPullback (𝟙 (X : TopCat)) (scalarMapOverId g)
  have : F.Additive := rightExactFunctor_le_additiveFunctor _ _ F (by
    rw [rightExactFunctor_iff]; infer_instance)
  have : F.PreservesHomology := by
    apply flatModulePullback_preservesHomology
    intro x
    rw [coefficientStalkMap_id]
    exact flat_from_field
      ((constantRingStalkIso X x k).commRingCatIsoToRingEquiv.symm.toMulEquiv.isField hk) _
  have := F.preservesFiniteLimits_of_preservesHomology
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (show F ⊣ scalarRestrictionOverId g from SheafOfModules.pullbackPushforwardAdjunction _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
