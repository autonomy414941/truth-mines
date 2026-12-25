/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductCohomology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Actual tower inflation for the crossed-product factor representation

The native field-unit inflation is available for crossed products over
an arbitrary universe via their universe-lifted integer scalars. This
uses the ordinary group restriction, actual field-unit inclusion,
and the native group-cohomology map.
-/

@[expose] public noncomputable section

open CategoryTheory Rep groupCohomology

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L M : Type u} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [IsGalois K L]

/-- Coefficient inclusion for the existing universe-lifted field-unit
representation, equivariant for genuine Galois restriction. -/
def factorRepTowerCoefficient :
    res (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)) (factorRep K L) ⟶ factorRep K M := by
  let f : Additive Lˣ →+ Additive Mˣ := (Units.map (algebraMap L M).toMonoidHom).toAdditive
  let fL : Additive Lˣ →ₗ[ULift.{u} ℤ] Additive Mˣ := {
    toFun := f
    map_add' := map_add f
    map_smul' := by
      intro r a
      change f (r.down • a) = r.down • f a
      exact map_zsmul f r.down a }
  refine Rep.ofHom ⟨fL,?_⟩
  intro g
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  exact g.restrictNormal_commutes L a.toMul.val

/-- Actual inflation of a native factor set to the upper field. -/
def inflateFactorSet (z : FactorSet K L) : FactorSet K M :=
  mapCocycles₂ (AlgEquiv.restrictNormalHom L) factorRepTowerCoefficient z

@[simp] theorem inflateFactorSet_factor (z : FactorSet K L) (g h : Gal(M/K)) :
    factor (inflateFactorSet (M := M) z) g h =
      algebraMap L M (factor z (AlgEquiv.restrictNormalHom L g) (AlgEquiv.restrictNormalHom L h)) := rfl

/-- The actual ordinary cohomology inflation, using the same
representation as the crossed product. -/
abbrev factorRepH2Inflation :
    H2 (factorRep K L) ⟶ H2 (factorRep K M) :=
  groupCohomology.map (AlgEquiv.restrictNormalHom L) factorRepTowerCoefficient 2

theorem factorRepH2Inflation_π (z : FactorSet K L) :
    factorRepH2Inflation (K := K) (L := L) (M := M) (H2π (factorRep K L) z) =
      H2π (factorRep K M) (inflateFactorSet z) :=
  H2π_comp_map_apply _ _ z

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
