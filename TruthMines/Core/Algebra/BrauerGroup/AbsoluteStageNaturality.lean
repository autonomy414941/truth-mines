/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.AbsoluteUnitStages
public import TruthMines.Core.Algebra.BrauerGroup.RelativeInflation

/-!
# Compatibility with actual refinement of absolute Galois stages

Refining an open normal subgroup enlarges its actual fixed field.
The quotient-group transition is precisely restriction of Galois
automorphisms, and the invariant-unit transition is the actual
field-unit inclusion. These identities make the native ordinary
cohomology comparison commute with the crossed-product inflation.
-/

@[expose] public noncomputable section

open CategoryTheory Rep groupCohomology
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open IntermediateField

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K : Type u} [Field K]
variable {N M : OpenNormalSubgroup (SepGal K)}

theorem absoluteFixedField_le (h : M ≤ N) : absoluteFixedField N ≤ absoluteFixedField M :=
  IntermediateField.fixedField_le h

/-- The actual field inclusion associated to refinement. -/
abbrev absoluteFixedFieldInclusion (h : M ≤ N) : absoluteFixedField N →ₐ[K] absoluteFixedField M :=
  IntermediateField.inclusion (absoluteFixedField_le h)

/-- The actual Galois restriction between the enlarged fixed fields. -/
def absoluteFixedRestriction (h : M ≤ N) : Gal(absoluteFixedField M/K) →* Gal(absoluteFixedField N/K) := by
  let : Algebra (absoluteFixedField N) (absoluteFixedField M) := (absoluteFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (absoluteFixedField N) (absoluteFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact AlgEquiv.restrictNormalHom (absoluteFixedField N)

theorem absoluteQuotientTransition_commutes (h : M ≤ N) (q : SepGal K ⧸ M.toSubgroup) :
    absoluteQuotientEquiv N (openNormalTransition N M h q) =
      absoluteFixedRestriction h (absoluteQuotientEquiv M q) := by
  let : Algebra (absoluteFixedField N) (absoluteFixedField M) := (absoluteFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (absoluteFixedField N) (absoluteFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower (absoluteFixedField N) (absoluteFixedField M) (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction q using QuotientGroup.induction_on with
  | H g =>
    change absoluteQuotientEquiv N (openNormalTransition N M h (openNormalProjection M g)) =
      absoluteFixedRestriction h (absoluteQuotientEquiv M (openNormalProjection M g))
    rw [openNormalTransition_projection,absoluteQuotientEquiv_apply,absoluteQuotientEquiv_apply]
    exact IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply (absoluteFixedField N) (absoluteFixedField M) g

theorem absoluteQuotientTransition_inverse (h : M ≤ N) (g : Gal(absoluteFixedField M/K)) :
    openNormalTransition N M h ((absoluteQuotientEquiv M).symm g) =
      (absoluteQuotientEquiv N).symm (absoluteFixedRestriction h g) := by
  apply (absoluteQuotientEquiv N).injective
  rw [absoluteQuotientTransition_commutes,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

/-- Inflation of the native factor set to the enlarged fixed field. -/
def absoluteFixedFieldInflate (h : M ≤ N) (z : FactorSet K (absoluteFixedField N)) : FactorSet K (absoluteFixedField M) := by
  let : Algebra (absoluteFixedField N) (absoluteFixedField M) := (absoluteFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (absoluteFixedField N) (absoluteFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact inflateFactorSet z

theorem absoluteFixedFieldInflate_val (h : M ≤ N) (z : FactorSet K (absoluteFixedField N))
    (g k : Gal(absoluteFixedField M/K)) :
    (absoluteFixedFieldInflate h z (g,k)).toMul.val.val =
      (z (absoluteFixedRestriction h g,absoluteFixedRestriction h k)).toMul.val.val := rfl

/-- The actual native finite-field cohomology inflation. -/
abbrev absoluteFixedFieldH2Inflation (h : M ≤ N) :
    H2 (factorRep K (absoluteFixedField N)) ⟶ H2 (factorRep K (absoluteFixedField M)) := by
  let : Algebra (absoluteFixedField N) (absoluteFixedField M) := (absoluteFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (absoluteFixedField N) (absoluteFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact factorRepH2Inflation

theorem absoluteFixedFieldH2Inflation_π (h : M ≤ N) (z : FactorSet K (absoluteFixedField N)) :
    absoluteFixedFieldH2Inflation h (H2π (factorRep K (absoluteFixedField N)) z) =
      H2π (factorRep K (absoluteFixedField M)) (absoluteFixedFieldInflate h z) := by
  let : Algebra (absoluteFixedField N) (absoluteFixedField M) := (absoluteFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (absoluteFixedField N) (absoluteFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact factorRepH2Inflation_π z

theorem absoluteStageCocycle_naturality (h : M ≤ N) (z : cocycles₂ (absoluteStageRep N)) :
    absoluteStageToFieldCocycle M
        (mapCocycles₂ (openNormalTransition N M h : _ →* _) (finiteQuotientCoeffTransition
          (absoluteBrauerUnitRep K) N M h) z) =
      absoluteFixedFieldInflate h (absoluteStageToFieldCocycle N z) := by
  apply Subtype.ext
  funext p
  obtain ⟨g,k⟩ := p
  change absoluteStageToFieldCocycle M
        (mapCocycles₂ (openNormalTransition N M h : _ →* _) (finiteQuotientCoeffTransition
          (absoluteBrauerUnitRep K) N M h) z) (g,k) =
      absoluteFixedFieldInflate h (absoluteStageToFieldCocycle N z) (g,k)
  rw [absoluteStageToFieldCocycle_apply]
  apply congrArg Additive.ofMul
  apply Units.ext
  apply Subtype.ext
  let zM : cocycles₂ (absoluteStageRep M) :=
    mapCocycles₂ (openNormalTransition N M h : _ →* _) (finiteQuotientCoeffTransition
      (absoluteBrauerUnitRep K) N M h) z
  change ((fixedUnitLinearEquiv M).symm
    (zM ((absoluteQuotientEquiv M).symm g,(absoluteQuotientEquiv M).symm k))).toMul.val.val =
    (absoluteFixedFieldInflate h (absoluteStageToFieldCocycle N z) (g,k)).toMul.val.val
  rw [fixedUnitLinearEquiv_symm_val,absoluteFixedFieldInflate_val,absoluteStageToFieldCocycle_apply,
    fixedUnitLinearEquiv_symm_val]
  change (z (openNormalTransition N M h ((absoluteQuotientEquiv M).symm g),
    openNormalTransition N M h ((absoluteQuotientEquiv M).symm k))).val.toMul.val =
      (z ((absoluteQuotientEquiv N).symm (absoluteFixedRestriction h g),
        (absoluteQuotientEquiv N).symm (absoluteFixedRestriction h k))).val.toMul.val
  rw [absoluteQuotientTransition_inverse h g,absoluteQuotientTransition_inverse h k]

/-- The canonical ordinary cohomology comparison at a fixed field
commutes with the genuine quotient inflation, not an arbitrary choice
of abstract cohomology isomorphisms. -/
theorem absoluteStageH2Iso_naturality (h : M ≤ N) (x : H2 (absoluteStageRep N)) :
    (absoluteStageH2Iso M).hom (groupCohomology.map (openNormalTransition N M h : _ →* _)
      (finiteQuotientCoeffTransition (absoluteBrauerUnitRep K) N M h) 2 x) =
      absoluteFixedFieldH2Inflation h ((absoluteStageH2Iso N).hom x) := by
  induction x using H2_induction_on with
  | h z =>
    let f : (SepGal K ⧸ M.toSubgroup) →* (SepGal K ⧸ N.toSubgroup) :=
      (openNormalTransition N M h).toMonoidHom
    let φ : res f (absoluteStageRep N) ⟶ absoluteStageRep M :=
      finiteQuotientCoeffTransition (absoluteBrauerUnitRep K) N M h
    let y : cocycles₂ (absoluteStageRep M) := mapCocycles₂ f φ z
    calc
      _ = (absoluteStageH2Iso M).hom (H2π (absoluteStageRep M) y) :=
        congrArg ((absoluteStageH2Iso M).hom) (H2π_comp_map_apply f φ z)
      _ = H2π (factorRep K (absoluteFixedField M)) (absoluteStageToFieldCocycle M y) :=
        absoluteStageH2Iso_π M y
      _ = H2π (factorRep K (absoluteFixedField M))
          (absoluteFixedFieldInflate h (absoluteStageToFieldCocycle N z)) :=
        congrArg (H2π (factorRep K (absoluteFixedField M))) (absoluteStageCocycle_naturality h z)
      _ = absoluteFixedFieldH2Inflation h (H2π (factorRep K (absoluteFixedField N))
          (absoluteStageToFieldCocycle N z)) := (absoluteFixedFieldH2Inflation_π h _).symm
      _ = _ := congrArg (absoluteFixedFieldH2Inflation h) (absoluteStageH2Iso_π N z).symm

theorem absoluteFixedFieldBrauer_naturality (h : M ≤ N) (x : H2 (factorRep K (absoluteFixedField N))) :
    (relativeBrauerMap (absoluteFixedFieldH2Inflation h x)).val = (relativeBrauerMap x).val := by
  let : Algebra (absoluteFixedField N) (absoluteFixedField M) := (absoluteFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (absoluteFixedField N) (absoluteFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact relativeBrauerMap_inflation (M := absoluteFixedField M) x

end TruthMines.Core.Algebra.BrauerGroup
