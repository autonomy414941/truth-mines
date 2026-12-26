/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.GaloisUnitStages
public import TruthMines.Core.Algebra.BrauerGroup.RelativeInflation

/-!
# Compatibility with actual refinement of Galois stages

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
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable {N M : OpenNormalSubgroup (GaloisGroupOf K L)}

theorem galoisFixedField_le (h : M ≤ N) : galoisFixedField N ≤ galoisFixedField M :=
  IntermediateField.fixedField_le h

/-- The actual field inclusion associated to refinement. -/
abbrev galoisFixedFieldInclusion (h : M ≤ N) : galoisFixedField N →ₐ[K] galoisFixedField M :=
  IntermediateField.inclusion (galoisFixedField_le h)

/-- The actual Galois restriction between the enlarged fixed fields. -/
def galoisFixedRestriction (h : M ≤ N) : Gal(galoisFixedField M/K) →* Gal(galoisFixedField N/K) := by
  let : Algebra (galoisFixedField N) (galoisFixedField M) := (galoisFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (galoisFixedField N) (galoisFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact AlgEquiv.restrictNormalHom (galoisFixedField N)

theorem galoisQuotientTransition_commutes (h : M ≤ N) (q : GaloisGroupOf K L ⧸ M.toSubgroup) :
    galoisQuotientEquiv N (openNormalTransition N M h q) =
      galoisFixedRestriction h (galoisQuotientEquiv M q) := by
  let : Algebra (galoisFixedField N) (galoisFixedField M) := (galoisFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (galoisFixedField N) (galoisFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower (galoisFixedField N) (galoisFixedField M) (L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction q using QuotientGroup.induction_on with
  | H g =>
    change galoisQuotientEquiv N (openNormalTransition N M h (openNormalProjection M g)) =
      galoisFixedRestriction h (galoisQuotientEquiv M (openNormalProjection M g))
    rw [openNormalTransition_projection,galoisQuotientEquiv_apply,galoisQuotientEquiv_apply]
    exact IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply (galoisFixedField N) (galoisFixedField M) g

theorem galoisQuotientTransition_inverse (h : M ≤ N) (g : Gal(galoisFixedField M/K)) :
    openNormalTransition N M h ((galoisQuotientEquiv M).symm g) =
      (galoisQuotientEquiv N).symm (galoisFixedRestriction h g) := by
  apply (galoisQuotientEquiv N).injective
  rw [galoisQuotientTransition_commutes,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

/-- Inflation of the native factor set to the enlarged fixed field. -/
def galoisFixedFieldInflate (h : M ≤ N) (z : FactorSet K (galoisFixedField N)) : FactorSet K (galoisFixedField M) := by
  let : Algebra (galoisFixedField N) (galoisFixedField M) := (galoisFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (galoisFixedField N) (galoisFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact inflateFactorSet z

theorem galoisFixedFieldInflate_val (h : M ≤ N) (z : FactorSet K (galoisFixedField N))
    (g k : Gal(galoisFixedField M/K)) :
    (galoisFixedFieldInflate h z (g,k)).toMul.val.val =
      (z (galoisFixedRestriction h g,galoisFixedRestriction h k)).toMul.val.val := rfl

/-- The actual native finite-field cohomology inflation. -/
abbrev galoisFixedFieldH2Inflation (h : M ≤ N) :
    H2 (factorRep K (galoisFixedField N)) ⟶ H2 (factorRep K (galoisFixedField M)) := by
  let : Algebra (galoisFixedField N) (galoisFixedField M) := (galoisFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (galoisFixedField N) (galoisFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact factorRepH2Inflation

theorem galoisFixedFieldH2Inflation_π (h : M ≤ N) (z : FactorSet K (galoisFixedField N)) :
    galoisFixedFieldH2Inflation h (H2π (factorRep K (galoisFixedField N)) z) =
      H2π (factorRep K (galoisFixedField M)) (galoisFixedFieldInflate h z) := by
  let : Algebra (galoisFixedField N) (galoisFixedField M) := (galoisFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (galoisFixedField N) (galoisFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact factorRepH2Inflation_π z

theorem galoisStageCocycle_naturality (h : M ≤ N) (z : cocycles₂ (galoisStageRep N)) :
    galoisStageToFieldCocycle M
        (mapCocycles₂ (openNormalTransition N M h : _ →* _) (finiteQuotientCoeffTransition
          (galoisBrauerUnitRep K L) N M h) z) =
      galoisFixedFieldInflate h (galoisStageToFieldCocycle N z) := by
  apply Subtype.ext
  funext p
  obtain ⟨g,k⟩ := p
  change galoisStageToFieldCocycle M
        (mapCocycles₂ (openNormalTransition N M h : _ →* _) (finiteQuotientCoeffTransition
          (galoisBrauerUnitRep K L) N M h) z) (g,k) =
      galoisFixedFieldInflate h (galoisStageToFieldCocycle N z) (g,k)
  rw [galoisStageToFieldCocycle_apply]
  apply congrArg Additive.ofMul
  apply Units.ext
  apply Subtype.ext
  let zM : cocycles₂ (galoisStageRep M) :=
    mapCocycles₂ (openNormalTransition N M h : _ →* _) (finiteQuotientCoeffTransition
      (galoisBrauerUnitRep K L) N M h) z
  change ((galoisFixedUnitLinearEquiv M).symm
    (zM ((galoisQuotientEquiv M).symm g,(galoisQuotientEquiv M).symm k))).toMul.val.val =
    (galoisFixedFieldInflate h (galoisStageToFieldCocycle N z) (g,k)).toMul.val.val
  rw [galoisFixedUnitLinearEquiv_symm_val,galoisFixedFieldInflate_val,galoisStageToFieldCocycle_apply,
    galoisFixedUnitLinearEquiv_symm_val]
  change (z (openNormalTransition N M h ((galoisQuotientEquiv M).symm g),
    openNormalTransition N M h ((galoisQuotientEquiv M).symm k))).val.toMul.val =
      (z ((galoisQuotientEquiv N).symm (galoisFixedRestriction h g),
        (galoisQuotientEquiv N).symm (galoisFixedRestriction h k))).val.toMul.val
  rw [galoisQuotientTransition_inverse h g,galoisQuotientTransition_inverse h k]

/-- The canonical ordinary cohomology comparison at a fixed field
commutes with the genuine quotient inflation, not an arbitrary choice
of abstract cohomology isomorphisms. -/
theorem galoisStageH2Iso_naturality (h : M ≤ N) (x : H2 (galoisStageRep N)) :
    (galoisStageH2Iso M).hom (groupCohomology.map (openNormalTransition N M h : _ →* _)
      (finiteQuotientCoeffTransition (galoisBrauerUnitRep K L) N M h) 2 x) =
      galoisFixedFieldH2Inflation h ((galoisStageH2Iso N).hom x) := by
  induction x using H2_induction_on with
  | h z =>
    let f : (GaloisGroupOf K L ⧸ M.toSubgroup) →* (GaloisGroupOf K L ⧸ N.toSubgroup) :=
      (openNormalTransition N M h).toMonoidHom
    let φ : res f (galoisStageRep N) ⟶ galoisStageRep M :=
      finiteQuotientCoeffTransition (galoisBrauerUnitRep K L) N M h
    let y : cocycles₂ (galoisStageRep M) := mapCocycles₂ f φ z
    calc
      _ = (galoisStageH2Iso M).hom (H2π (galoisStageRep M) y) :=
        congrArg ((galoisStageH2Iso M).hom) (H2π_comp_map_apply f φ z)
      _ = H2π (factorRep K (galoisFixedField M)) (galoisStageToFieldCocycle M y) :=
        galoisStageH2Iso_π M y
      _ = H2π (factorRep K (galoisFixedField M))
          (galoisFixedFieldInflate h (galoisStageToFieldCocycle N z)) :=
        congrArg (H2π (factorRep K (galoisFixedField M))) (galoisStageCocycle_naturality h z)
      _ = galoisFixedFieldH2Inflation h (H2π (factorRep K (galoisFixedField N))
          (galoisStageToFieldCocycle N z)) := (galoisFixedFieldH2Inflation_π h _).symm
      _ = _ := congrArg (galoisFixedFieldH2Inflation h) (galoisStageH2Iso_π N z).symm

theorem galoisFixedFieldBrauer_naturality (h : M ≤ N) (x : H2 (factorRep K (galoisFixedField N))) :
    (relativeBrauerMap (galoisFixedFieldH2Inflation h x)).val = (relativeBrauerMap x).val := by
  let : Algebra (galoisFixedField N) (galoisFixedField M) := (galoisFixedFieldInclusion h).toAlgebra
  let : IsScalarTower K (galoisFixedField N) (galoisFixedField M) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact relativeBrauerMap_inflation (M := galoisFixedField M) x

end TruthMines.Core.Algebra.BrauerGroup
