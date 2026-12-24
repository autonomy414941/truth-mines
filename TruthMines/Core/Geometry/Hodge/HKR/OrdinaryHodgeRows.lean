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
