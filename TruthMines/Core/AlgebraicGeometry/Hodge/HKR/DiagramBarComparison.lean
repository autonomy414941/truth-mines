module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramBarExact

/-! # Comparison with actual projective resolutions of diagram modules

Global terms of the two-sided bar need not be projective presheaves. A
genuinely projective presheaf resolution maps to the bar by a chain
comparison. On each chart the comparison is a homotopy equivalence, so
arbitrary (not necessarily flat) scalar changes preserve it there.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open DerivedCategory

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A genuine chain map represents the derived comparison between a
bounded-above projective resolution and any other resolution. Only the
source of the comparison is required to have projective terms. -/
theorem existsProjectiveResolutionComparison {D : Type u} [Category.{v} D] [Abelian D]
    {P B T : ChainComplex D ℕ} [∀ n, Projective (P.X n)] (p : P ⟶ T) (b : B ⟶ T)
    [QuasiIso p] [QuasiIso b] :
    ∃ f : P ⟶ B, QuasiIso f ∧ Nonempty (Homotopy (f ≫ b) p) := by
  letI := HasDerivedCategory.standard D
  let E := ComplexShape.embeddingDownNat.extendFunctor D
  let H := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let I := quotientCompQhIso D
  have (j : CochainComplex D ℤ) : IsIso (I.hom.app j) := inferInstance
  have : QuasiIso (E.map p) := inferInstanceAs (QuasiIso (extendMap p ComplexShape.embeddingDownNat))
  have : QuasiIso (E.map b) := inferInstanceAs (QuasiIso (extendMap b ComplexShape.embeddingDownNat))
  let t := Q.map (E.map p) ≫ inv (Q.map (E.map b))
  have : CochainComplex.IsKProjective (E.obj P) :=
    inferInstanceAs (CochainComplex.IsKProjective (P.extend ComplexShape.embeddingDownNat))
  obtain ⟨f', hf'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective (E.obj P) (H.obj (E.obj B))).surjective
    (I.hom.app _ ≫ t ≫ I.inv.app _)
  obtain ⟨f'', rfl⟩ := H.map_surjective f'
  obtain ⟨f, rfl⟩ := E.map_surjective f''
  have hq : Q.map (E.map f) = t := by
    rw [← cancel_epi (I.hom.app (E.obj P))]
    rw [← quotientCompQhIso_hom_naturality, hf']
    simp [I]
  refine ⟨f, (quasiIso_extendMap_iff f _).mp ((isIso_Q_map_iff_quasiIso D (E.map f)).mp ?_), ?_⟩
  · rw [hq]
    dsimp [t]
    infer_instance
  · have hq' : Q.map (E.map (f ≫ b)) = Q.map (E.map p) := by
      simp [Functor.map_comp, hq, t]
    have hh : H.map (E.map (f ≫ b)) = H.map (E.map p) := by
      apply (CochainComplex.IsKProjective.Qh_map_bijective (E.obj P) _).injective
      rw [← cancel_mono (I.hom.app (E.obj T))]
      change Qh.map ((HomotopyCategory.quotient _ _).map (E.map (f ≫ b))) ≫
        (quotientCompQhIso D).hom.app _ = Qh.map ((HomotopyCategory.quotient _ _).map (E.map p)) ≫
        (quotientCompQhIso D).hom.app _
      rw [quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality, hq']
    exact ⟨Homotopy.ofExtend (HomotopyCategory.homotopyOfEq _ _ hh)⟩

section Bar

open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

variable {C : Type u} [SmallCategory.{u} C] {K : Type u} [Field K]
  (A : Cᵒᵖ ⥤ CommAlgCat.{u} K)

/-- Every genuine presheaf-projective resolution maps to the geometric bar
so that the augmentations are homotopic and the comparison remains a
quasi-isomorphism under every chartwise scalar extension, flat or not. -/
theorem projectiveToDiagramBar (P : ProjectiveResolution (diagramBimoduleAugmented A).right) :
    ∃ f : P.complex ⟶ diagramBarComplex A, Nonempty (Homotopy (f ≫ diagramBarEpsilon A) P.π) ∧
      ∀ (U : Cᵒᵖ) (S : CommRingCat.{u}) (φ : SignedBar.envelopeRing (A.obj U) →+* S),
        QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (((PresheafOfModules.evaluation _ U).mapHomologicalComplex (ComplexShape.down ℕ)).map f)) := by
  have : QuasiIso (diagramBarEpsilon A) := diagramBarEpsilon_quasiIso A
  obtain ⟨f, hf, hh⟩ := existsProjectiveResolutionComparison P.π (diagramBarEpsilon A)
  refine ⟨f, hh, ?_⟩
  intro U S φ
  let E := PresheafOfModules.evaluation.{u}
    ((A ⋙ tensorEnvelopeFunctor ⋙ forget₂ _ CommRingCat.{u}) ⋙ forget₂ _ RingCat) U
  let E' := E.mapHomologicalComplex (ComplexShape.down ℕ)
  have (n : ℕ) : Projective ((E'.obj P.complex).X n) :=
    projectiveEvaluation _ U (P.complex.X n)
  have (n : ℕ) : Projective ((E'.obj (diagramBarComplex A)).X n) := diagramBarProjectiveAt A U n
  have hE : QuasiIso (E'.map f) := inferInstanceAs (QuasiIso ((E.mapHomologicalComplex _).map f))
  have h' := (ChainComplex.quasiIso_iff_of_projective (E'.map f)).mp hE
  exact homotopyEquivalences_le_quasiIso _ _ _
    ((ModuleCat.extendScalars φ).homotopyEquivalences_mapHomologicalComplex_map _ h')

end Bar

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
