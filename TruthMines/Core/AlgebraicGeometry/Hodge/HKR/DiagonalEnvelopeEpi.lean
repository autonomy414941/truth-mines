module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalExactBaseChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ModuleEmbeddedCounit
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Algebra.Epi

/-! # The diagonal envelope is a homological localization

On each stalk the ring comparison is not merely flat; it is an epimorphism
of commutative rings. The adjunction on *all* coefficient modules thus has
invertible counit. In particular it fixes the diagonal structure module,
without any finite presentation assumption on coefficients. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual change-of-scalars counit in modules over an epimorphism
of commutative rings is the tensor multiplication isomorphism. -/
theorem restrictScalars_full_of_epi {R S : CommRingCat.{u}} (φ : R ⟶ S) [Epi φ] :
    (ModuleCat.restrictScalars.{u} φ.hom).Full := by
  let : Algebra R S := φ.hom.toAlgebra
  let : Algebra.IsEpi R S := CommRingCat.epi_iff_epi.mp (inferInstanceAs (Epi φ))
  let A := ModuleCat.extendRestrictScalarsAdj.{u} φ.hom
  have each (M : ModuleCat.{u} S) : IsIso (A.counit.app M) := by
    let : Module R M := Module.compHom M φ.hom
    let : IsScalarTower R S M := ⟨fun r s m => mul_smul (φ r) s m⟩
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact (TensorProduct.lid' R S M).bijective
  have : IsIso A.counit := (NatTrans.isIso_iff_isIso_app A.counit).2 each
  exact A.fullyFaithfulROfIsIsoCounit.full

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
