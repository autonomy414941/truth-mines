module

public import TruthMines.Core.Geometry.Hodge.HKR.ExteriorRowExact

/-! # Identification of the shifted summands in geometric HKR

The summand indexed by minus q is the actual exact tensor by the sheaf
of q-forms shifted by q, and all positive horizontal rows vanish. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry HomologicalComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

def genuineHodgeRowIso (M : CochainComplex X.Modules ℤ) (q : ℕ) :
    geometricHodgeRow f M (-(q : ℤ)) ≅
      (((ordinaryExteriorAction f q).mapHomologicalComplex upZ).obj M)⟦(q : ℤ)⟧ := by
  let N := complexChartCoefficient M
  let K := siteExteriorTensorDouble f N
  let L := ordinaryModuleSheafification X
  let V := L.mapHomologicalComplex upZ
  let I : ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat).X (-(q : ℤ)) ≅ siteFormsPresheaf f q :=
    (siteExteriorComplex f).extendXIso ComplexShape.embeddingDownNat (i := q) (i' := -(q : ℤ)) rfl
  let T := (NatIso.mapHomologicalComplex ((curriedTensor _).mapIso I) upZ).app N
  change V.obj ((CochainComplex.shiftFunctor _ (- -(q : ℤ))).obj (K.X (-(q : ℤ)))) ≅ _
  rw [neg_neg]
  exact (V.commShiftIso (q : ℤ)).app (K.X (-(q : ℤ))) ≪≫
    (shiftFunctor _ (q : ℤ)).mapIso (V.mapIso T)

omit [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] in
theorem geometricHodgeRow_isZero {p : ℤ} (hp : 0 < p) (M : CochainComplex X.Modules ℤ) :
    IsZero (geometricHodgeRow f M p) := by
  have h := (siteExteriorComplex f).isZero_extend_X ComplexShape.embeddingDownNat p (fun q he => by
    change -(q : ℤ) = p at he
    omega)
  apply (IsZero.iff_id_eq_zero _).mpr
  ext n : 1
  exact ((ordinaryModuleSheafification X).map_isZero
    ((tensorRight ((complexChartCoefficient M).X (n + -p))).map_isZero h)).eq_of_src _ _

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
