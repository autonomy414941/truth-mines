module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramBarComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramScalarAdjunction
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiSignedComparison

/-! # Multiplication base change of the two-sided envelope bar

The comparison with signed classical Hochschild chains is a map of
presheaves. Its naturality is checked on the genuine bar words, not by
identifying the homology groups at isolated charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry HomologicalComplex
open scoped TensorProduct ChangeOfRings Simplicial

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

open SignedBar GlobalHKR GlobalHKR.DiagramExtension

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}

/-- An algebra restriction sends a two-sided word to the word of its
images, including both outermost factors. -/
theorem barSlot_word (g : A ⟶ B) (n : ℕ) (a : Fin (n + 2) → A) :
    ((barSlotFunctor (op ⦋n⦌)).map g).hom (barWord A n a) =
      barWord B n (fun j => g.hom (a j)) := by
  unfold barWord
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun l : A ⟶ (barAlgebra B).obj (op ⦋n⦌) => l.hom (a j))
    (barFactor_restrict g (op ⦋n⦌) ⟨j⟩)

/-- Inverse change of model on a pure classical chain. -/
theorem scalarBar_inv_word (A : CommAlgCat.{u} k) (n : ℕ) (a : Fin (n+1) → A) :
    (scalarBarLevelIso A n).inv (hochschildWord A n a) =
      (1 : A) ⊗ₜ[envelopeAlg A,envelopeMultiplication A]
        (show (barComplex A).X n from barWord A n (Fin.snoc a 1)) := by
  apply (scalarBarLevelIso A n).toLinearEquiv.injective
  exact ((scalarBarLevelIso A n).toLinearEquiv.apply_symm_apply _).trans
    ((scalarBarLevelIso_word A n (Fin.snoc a 1)).trans
      (congrArg (hochschildWord A n) (collapse_snoc A n a))).symm

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Chartwise native tensor envelopes of the scheme's section algebras. -/
abbrev siteTensorEnvelope := siteChartDiagram f ⋙ tensorEnvelopeFunctor ⋙ forget₂ _ CommRingCat.{u}

/-- The native multiplication map, now explicitly valued in the structure
presheaf of the affine Zariski site. -/
def siteFoldRings : siteTensorEnvelope f ⟶ siteRings X where
  app U := CommRingCat.ofHom (envelopeMultiplication (barChartAlgebra f U.unop))
  naturality U V g := by
    apply CommRingCat.hom_ext
    change (envelopeMultiplication (barChartAlgebra f V.unop)).comp ((siteTensorEnvelope f).map g).hom =
      ((siteRings X).map g).hom.comp (envelopeMultiplication (barChartAlgebra f U.unop))
    rw [show envelopeMultiplication (barChartAlgebra f V.unop) =
          ((forget₂ _ CommRingCat).map (diagonalMap (barChartAlgebra f V.unop))).hom from
        (diagonalMap_ringHom _).symm,
      show envelopeMultiplication (barChartAlgebra f U.unop) =
          ((forget₂ _ CommRingCat).map (diagonalMap (barChartAlgebra f U.unop))).hom from
        (diagonalMap_ringHom _).symm]
    exact congrArg (fun l => ((forget₂ _ CommRingCat).map l).hom)
      ((diagramMultiplication (siteChartDiagram f)).naturality g)

/-- Chain complex resulting from actual underived extension on the bar. -/
abbrev siteScalarBar :=
  ((diagramExtension (siteFoldRings f)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (diagramBarComplex (siteChartDiagram f))

/-- The tensor model and the signed Hochschild model agree on every
restriction, before taking homology or sheafification. -/
def siteScalarBarDegreeIso (n : ℕ) :
    (siteScalarBar f).X n ≅ (siteSignedBar f).X n :=
  PresheafOfModules.isoMk (fun U => scalarBarLevelIso (barChartAlgebra f U.unop) n) (by
    intro U V e
    let D := (diagramBarComplex (siteChartDiagram f)).X n
    let AU := barChartAlgebra f U.unop
    let AV := barChartAlgebra f V.unop
    let g := barChartHom f e.unop
    let E := scalarBarLevelIso AU n
    let E' := scalarBarLevelIso AV n
    rw [← cancel_epi E.inv]
    apply classicalHochschild_word_ext AU n
    intro a
    change E'.hom (transition (siteFoldRings f) D e (E.inv (hochschildWord AU n a))) =
      signedBarRestriction g n (E.hom (E.inv (hochschildWord AU n a)))
    rw [show E.hom (E.inv (hochschildWord AU n a)) = hochschildWord AU n a from
      E.toLinearEquiv.apply_symm_apply _, signedBarRestriction_word, scalarBar_inv_word]
    let a' : Fin (n + 2) → AU := Fin.snoc a 1
    let w := barWord AU n a'
    have h := transition_unit (siteFoldRings f) D e (show D.obj U from w)
    change E'.hom (transition (siteFoldRings f) D e (unitTensor (siteFoldRings f) D U _)) = _
    rw [h]
    have hw : D.map e (show D.obj U from w) =
        barWord AV n (fun j => g.hom (a' j)) := barSlot_word g n a'
    change E'.hom ((1 : AV) ⊗ₜ[envelopeAlg AV,envelopeMultiplication AV]
      (show (barComplex AV).X n from D.map e (show D.obj U from w))) = _
    rw [hw, scalarBarLevelIso_word]
    apply congrArg (hochschildWord AV n)
    have hs : (fun j => g.hom (a' j)) = (Fin.snoc (fun j => g.hom (a j)) 1 : Fin (n+2) → AV) := by
      funext j
      refine Fin.lastCases ?_ (fun b => ?_) j <;> simp [a']
    rw [hs, collapse_snoc])

/-- The true augmented-envelope resolution, after the diagonal scalar
extension, is the existing signed presheaf chain complex itself. -/
def siteScalarBarChainIso : siteScalarBar f ≅ siteSignedBar f :=
  HomologicalComplex.Hom.isoOfComponents (siteScalarBarDegreeIso f) (fun i j hij => by
    change j + 1 = i at hij
    subst i
    ext U : 1
    let A := barChartAlgebra f U.unop
    let D := diagramBarComplex (siteChartDiagram f)
    have hD : (D.d (j+1) j).app U = (barComplex A).d (j+1) j := by
      have h := (diagramBarEvaluation (siteChartDiagram f) U).hom.comm (j+1) j
      change 𝟙 _ ≫ (barComplex A).d (j+1) j = (D.d (j+1) j).app U ≫ 𝟙 _ at h
      simpa only [Category.id_comp, Category.comp_id] using h.symm
    change (scalarBarLevelIso A (j+1)).hom ≫ ((siteSignedBar f).d (j+1) j).app U =
      (SignedBar.envelopeExtension A).map ((D.d (j+1) j).app U) ≫ (scalarBarLevelIso A j).hom
    rw [hD, siteSignedBar_d]
    exact (scalarBarClassicalIso A).hom.comm (j+1) j)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
