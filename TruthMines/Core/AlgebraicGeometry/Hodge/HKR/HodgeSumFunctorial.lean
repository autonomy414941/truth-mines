module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SplitHorizontalTotal

/-! # Hodge Sum Functorial

Exact colimits of complexes preserve pointwise quasi-isomorphisms. Applied to the split horizontal rows, this controls unbounded totalization without a convergence assumption. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section ExactHodgeSums
open CategoryTheory.Functor
variable {C J ι : Type*} [Category* C] [Category* J] [Abelian C] {c : ComplexShape ι}

def transposeComplexDiagram (F : J ⥤ HomologicalComplex C c) : HomologicalComplex (J ⥤ C) c where
  X n := F ⋙ eval C c n
  d n m := { app := fun j => (F.obj j).d n m, naturality := fun _ _ g => (F.map g).comm n m }
  shape n m h := by ext j; exact (F.obj j).shape n m h
  d_comp_d' n m k _ _ := by ext j; exact (F.obj j).d_comp_d n m k

def transposeComplexMap {F G : J ⥤ HomologicalComplex C c} (t : F ⟶ G) :
    transposeComplexDiagram F ⟶ transposeComplexDiagram G where
  f n := whiskerRight t (eval C c n)
  comm' n m _ := by ext j; exact (t.app j).comm n m

theorem quasiIso_transpose {F G : J ⥤ HomologicalComplex C c} (t : F ⟶ G)
    (ht : ∀ j, QuasiIso (t.app j)) : QuasiIso (transposeComplexMap t) := by
  let P := transposeComplexDiagram F
  let R := transposeComplexDiagram G
  let g := transposeComplexMap t
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let m := homologyMap g n
  have hi (j : J) : IsIso (m.app j) := by
    let E := (evaluation J C).obj j
    let d := (E.mapHomologicalComplex c).map g
    have : QuasiIso d := ht j
    have : IsIso (homologyMap d n) := (quasiIsoAt_iff_isIso_homologyMap d n).mp inferInstance
    let a := (P.sc n).mapHomologyIso E
    let b := (R.sc n).mapHomologyIso E
    have hn : homologyMap d n ≫ b.hom = a.hom ≫ E.map m :=
      ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map g) E
    have : IsIso (a.hom ≫ E.map m) := hn ▸ inferInstance
    exact IsIso.of_isIso_comp_left a.hom (E.map m)
  exact NatIso.isIso_of_isIso_app m

variable [HasColimitsOfShape J C]

def transposeColimitIso (F : J ⥤ HomologicalComplex C c) :
    ((colim (J := J) (C := C)).mapHomologicalComplex c).obj (transposeComplexDiagram F) ≅ colimit F :=
  (isColimitCoconeOfHasColimitEval F).coconePointUniqueUpToIso (colimit.isColimit F)

theorem colimitTranspose_naturality (F G : J ⥤ HomologicalComplex C c) (t : F ⟶ G) :
    (transposeColimitIso F).hom ≫ colimMap t =
      ((colim (J := J) (C := C)).mapHomologicalComplex c).map (transposeComplexMap t) ≫ (transposeColimitIso G).hom := by
  apply (isColimitCoconeOfHasColimitEval F).hom_ext
  intro j
  change (coconeOfHasColimitEval F).ι.app j ≫ ((transposeColimitIso F).hom ≫ colimMap t) =
    (coconeOfHasColimitEval F).ι.app j ≫ _ ≫ _
  have hf (A : J ⥤ HomologicalComplex C c) (i : J) :
      (coconeOfHasColimitEval A).ι.app i ≫ (transposeColimitIso A).hom = colimit.ι A i :=
    (isColimitCoconeOfHasColimitEval A).comp_coconePointUniqueUpToIso_hom (colimit.isColimit A) i
  rw [← Category.assoc, hf, ι_colimMap]
  have hk : (coconeOfHasColimitEval F).ι.app j ≫ ((colim (J := J) (C := C)).mapHomologicalComplex c).map (transposeComplexMap t) =
      t.app j ≫ (coconeOfHasColimitEval G).ι.app j := by
    ext n
    exact ι_colimMap (whiskerRight t (eval C c n)) j
  rw [← Category.assoc, hk, Category.assoc, hf]

theorem quasiIso_exactColimit [HasExactColimitsOfShape J C]
    {F G : J ⥤ HomologicalComplex C c} (t : F ⟶ G) (ht : ∀ j, QuasiIso (t.app j)) :
    QuasiIso (colimMap t) := by
  have := quasiIso_transpose t ht
  let L := colim (J := J) (C := C)
  let : L.Additive := L.additive_of_preserves_binary_products
  let a := (L.mapHomologicalComplex c).map (transposeComplexMap t)
  have : QuasiIso a := HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  exact quasiIso_of_arrow_mk_iso a _ (Arrow.isoMk (transposeColimitIso F) (transposeColimitIso G)
    (colimitTranspose_naturality F G t))
end ExactHodgeSums

section HodgeSumFunctorial
variable {C D : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C]
variable {K L : HomologicalComplex₂ C upZ upZ}
variable (hK : ∀ a b, K.d a b = 0) (hL : ∀ a b, L.d a b = 0)

abbrev rowMap (t : K ⟶ L) (p : ℤ) : horizontalRow K p ⟶ horizontalRow L p :=
  (CochainComplex.shiftFunctor C (-p)).map (t.f p)

theorem rowToTotal_naturality (t : K ⟶ L) (p : ℤ) :
    rowToTotal K hK p ≫ HomologicalComplex₂.total.map t upZ =
      rowMap t p ≫ rowToTotal L hL p := by
  ext n : 1
  exact HomologicalComplex₂.ιTotal_map K L t upZ p (n + -p) n (rowIndex p n)

variable [Category* D] [Abelian D] [HasCoproducts.{0} D] [HasExactColimitsOfShape (Discrete ℤ) D]
variable (V : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [PreservesColimitsOfShape (Discrete ℤ) V]

def imageRowsIso (hK : ∀ a b, K.d a b = 0) :
    (∐ fun p => V.obj (horizontalRow K p)) ≅ V.obj (K.total upZ) :=
  asIso (sigmaComparison V (horizontalRow K)) ≪≫ V.mapIso (splitHorizontalTotalIso K hK)

omit [HasExactColimitsOfShape (Discrete ℤ) D] in
theorem ι_imageRowsIso (p : ℤ) :
    Sigma.ι (fun d => V.obj (horizontalRow K d)) p ≫ (imageRowsIso V hK).hom =
      V.map (rowToTotal K hK p) := by
  change _ ≫ sigmaComparison V (horizontalRow K) ≫ V.map (rowsToTotal K hK) = _
  rw [ι_comp_sigmaComparison_assoc, ← V.map_comp]
  exact congrArg (fun k => V.map k) (Sigma.ι_comp_desc (rowToTotal K hK) p)

include hK hL in
theorem quasiIso_imageOfSplitTotal (t : K ⟶ L) (hh : ∀ p, QuasiIso (V.map (rowMap t p))) :
    QuasiIso (V.map (HomologicalComplex₂.total.map t upZ)) := by
  let F := fun p => V.obj (horizontalRow K p)
  let G := fun p => V.obj (horizontalRow L p)
  let a : Discrete.functor F ⟶ Discrete.functor G := Discrete.natTrans fun j => V.map (rowMap t j.as)
  have : QuasiIso (colimMap a) := quasiIso_exactColimit a (fun j => hh j.as)
  apply quasiIso_of_arrow_mk_iso (colimMap a) _
  refine Arrow.isoMk' _ _ (imageRowsIso V hK) (imageRowsIso V hL) ?_
  apply Sigma.hom_ext
  intro p
  have ha : Sigma.ι F p ≫ colimMap a = V.map (rowMap t p) ≫ Sigma.ι G p := ι_colimMap a ⟨p⟩
  rw [← Category.assoc, ι_imageRowsIso, ← Category.assoc, ha, Category.assoc, ι_imageRowsIso,
    ← V.map_comp, ← V.map_comp, rowToTotal_naturality hK hL]
end HodgeSumFunctorial

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
