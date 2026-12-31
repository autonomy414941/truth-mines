module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahOriginalCoefficientSquare
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahTransposeSingle

/-! # The two derived adjunctions agree on compatible original cocycles -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S)

set_option maxHeartbeats 1500000 in
/-- Equality of two raw representatives under the original adjunctions
suffices for equality under the resolved adjunctions with their independent
coefficient resolutions. Projectivity is needed only at the source in the
envelope diagram; no projectivity of its sheafification is presumed. -/
theorem resolvedComparisons_onCompatibleOriginals (hk : IsField (Γ(S, ⊤))) (M : X.Modules)
    (Z : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) ℤ) [Z.IsKProjective]
    (I : InjectiveResolution M) (J : InjectiveResolution ((envelopeRestriction f).obj M))
    [I.cochainComplex.IsKInjective] [J.cochainComplex.IsKInjective] {n : ℤ}
    (z : Cocycle (((geometricEnvelopeSheafification f).mapHomologicalComplex _).obj Z)
      ((CochainComplex.singleFunctor _ 0).obj ((envelopeRestriction f).obj M)) n)
    (w : Cocycle (((diagonalCoefficientExtension f).mapHomologicalComplex _).obj Z)
      ((CochainComplex.singleFunctor _ 0).obj M) n)
    (h : (transposedCoefficientCocycle (geometricEnvelopeSheafificationAdj f) z).postcomp
      (ordinaryCoefficientComplexIso f M).hom = transposedCoefficientCocycle (diagonalCoefficientAdj f) w) :
    resolvedAdjointHomEquiv (geometricEnvelopeSheafificationAdj f) Z J.cochainComplex n
        (ShiftedHom.map (Cocycle.equivHomShift.symm z) Q ≫ (Q.map J.ι')⟦n⟧') ≫
      (derivedCoefficientSectionIso f hk M I J).hom⟦n⟧' =
    resolvedAdjointHomEquiv (diagonalCoefficientAdj f) Z I.cochainComplex n
      (ShiftedHom.map (Cocycle.equivHomShift.symm w) Q ≫ (Q.map I.ι')⟦n⟧') := by
  let c := (ordinaryCoefficientComplexIso f M).hom
  let t := (derivedCoefficientSectionIso f hk M I J).hom
  let A := transposedCoefficientCocycle (geometricEnvelopeSheafificationAdj f) z
  let B := transposedCoefficientCocycle (diagonalCoefficientAdj f) w
  let j := ((geometricEnvelopeSections f).mapHomologicalComplex (.up ℤ)).map J.ι'
  let i := ((diagonalCoefficientSections f).mapHomologicalComplex (.up ℤ)).map I.ι'
  have ha : Q.map j ≫ t = Q.map c ≫ Q.map i := by
    exact (derivedCoefficientSectionIso_original f hk M I J).trans
      (congrArg (fun k => k ≫ Q.map i) (originalCoefficientChange_hom f M))
  have hb : ShiftedHom.map (Cocycle.equivHomShift.symm A) Q ≫ (Q.map c)⟦n⟧' =
      ShiftedHom.map (Cocycle.equivHomShift.symm B) Q := by
    rw [← rawPostcompose]
    exact congrArg (fun z => ShiftedHom.map (Cocycle.equivHomShift.symm z) Q) h
  rw [resolvedAdjunction_onOriginalCocycle, resolvedAdjunction_onOriginalCocycle]
  change (ShiftedHom.map (Cocycle.equivHomShift.symm A) Q ≫ (Q.map j)⟦n⟧') ≫ t⟦n⟧' = _
  rw [Category.assoc, ← (CategoryTheory.shiftFunctor _ n).map_comp, ha, (CategoryTheory.shiftFunctor _ n).map_comp,
    ← Category.assoc, hb]

/-- For two single-target representatives the comparison hypothesis is
entirely an identity of ordinary sheaf morphisms in one degree. -/
theorem transposedOriginals_of_singleSquare (M : X.Modules)
    (Z : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) ℤ)
    {p p' n : ℤ} (h : p+n=0) (hp : p'+1=p)
    (v : (geometricEnvelopeSheafification f).obj (Z.X p) ⟶ (envelopeRestriction f).obj M)
    (w : (diagonalCoefficientExtension f).obj (Z.X p) ⟶ M)
    (hv : (geometricEnvelopeSheafification f).map (Z.d p' p) ≫ v = 0)
    (hw : (diagonalCoefficientExtension f).map (Z.d p' p) ≫ w = 0)
    (s : (geometricEnvelopeSheafificationAdj f).homEquiv _ _ v ≫
      (geometricCoefficientSectionsIso f).hom.app M = (diagonalCoefficientAdj f).homEquiv _ _ w) :
    (transposedCoefficientCocycle (geometricEnvelopeSheafificationAdj f)
        (Cocycle.toSingleMk (K := ((geometricEnvelopeSheafification f).mapHomologicalComplex _).obj Z) v h p' hp hv)).postcomp
        (ordinaryCoefficientComplexIso f M).hom =
      transposedCoefficientCocycle (diagonalCoefficientAdj f)
        (Cocycle.toSingleMk (K := ((diagonalCoefficientExtension f).mapHomologicalComplex _).obj Z) w h p' hp hw) := by
  let a := geometricEnvelopeSheafificationAdj f
  let b := diagonalCoefficientAdj f
  let eG := (singleMapHomologicalComplex (geometricEnvelopeSections f) (.up ℤ) 0).app ((envelopeRestriction f).obj M)
  let eV := (singleMapHomologicalComplex (diagonalCoefficientSections f) (.up ℤ) 0).app M
  let k := (geometricCoefficientSectionsIso f).hom.app M
  let A := transposedCoefficientCocycle a
    (Cocycle.toSingleMk (K := ((geometricEnvelopeSheafification f).mapHomologicalComplex _).obj Z) v h p' hp hv)
  let B := transposedCoefficientCocycle b
    (Cocycle.toSingleMk (K := ((diagonalCoefficientExtension f).mapHomologicalComplex _).obj Z) w h p' hp hw)
  obtain ⟨hv', hA⟩ := transposeSingleCocycle a Z h hp v hv
  obtain ⟨hw', hB⟩ := transposeSingleCocycle b Z h hp w hw
  change A.postcomp eG.hom = _ at hA
  change B.postcomp eV.hom = _ at hB
  have hs : (A.postcomp eG.hom).postcomp ((CochainComplex.singleFunctor _ 0).map k) = B.postcomp eV.hom := by
    rw [hA, hB, ← Cocycle.toSingleMk_postcomp]
    apply Subtype.ext
    exact congrArg (fun m => Cochain.toSingleMk m h) s
  apply Cocycle.equivHomShift.symm.injective
  apply (cancel_mono ((CategoryTheory.shiftFunctor _ n).map eV.hom)).mp
  have hc : (ordinaryCoefficientComplexIso f M).hom ≫ eV.hom =
      eG.hom ≫ (CochainComplex.singleFunctor _ 0).map k := by
    change (eG.hom ≫ (CochainComplex.singleFunctor _ 0).map k ≫ eV.inv) ≫ eV.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have he := congrArg (fun z => Cocycle.equivHomShift.symm z) hs
  simp only [Cocycle.equivHomShift_symm_postcomp, Category.assoc, ← Functor.map_comp] at he ⊢
  rw [hc]
  change (Cocycle.equivHomShift.symm A ≫
    (CategoryTheory.shiftFunctor _ n).map (eG.hom ≫ (CochainComplex.singleFunctor _ 0).map k)) = _
  exact he

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
