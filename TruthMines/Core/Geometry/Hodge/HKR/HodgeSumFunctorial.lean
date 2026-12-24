module

public import TruthMines.Core.Geometry.Hodge.HKR.SplitHorizontalTotal
public import TruthMines.Core.Geometry.Hodge.HKR.ExactHodgeSums

/-! # Functoriality of the split Hodge total, including after sheafification -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
variable {C D : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C]
variable {K L : HomologicalComplex₂ C upZ upZ}
variable (hK : ∀ a b, K.d a b = 0) (hL : ∀ a b, L.d a b = 0)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
