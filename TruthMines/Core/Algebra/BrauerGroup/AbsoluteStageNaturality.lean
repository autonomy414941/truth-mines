/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.GaloisStageNaturality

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
  galoisFixedField_le h

/-- The actual field inclusion associated to refinement. -/
abbrev absoluteFixedFieldInclusion (h : M ≤ N) : absoluteFixedField N →ₐ[K] absoluteFixedField M :=
  galoisFixedFieldInclusion h

/-- The actual Galois restriction between the enlarged fixed fields. -/
abbrev absoluteFixedRestriction (h : M ≤ N) : Gal(absoluteFixedField M/K) →* Gal(absoluteFixedField N/K) :=
  galoisFixedRestriction h

theorem absoluteQuotientTransition_commutes (h : M ≤ N) (q : SepGal K ⧸ M.toSubgroup) :
    absoluteQuotientEquiv N (openNormalTransition N M h q) =
      absoluteFixedRestriction h (absoluteQuotientEquiv M q) :=
  galoisQuotientTransition_commutes h q

theorem absoluteQuotientTransition_inverse (h : M ≤ N) (g : Gal(absoluteFixedField M/K)) :
    openNormalTransition N M h ((absoluteQuotientEquiv M).symm g) =
      (absoluteQuotientEquiv N).symm (absoluteFixedRestriction h g) :=
  galoisQuotientTransition_inverse h g

/-- Inflation of the native factor set to the enlarged fixed field. -/
abbrev absoluteFixedFieldInflate (h : M ≤ N) (z : FactorSet K (absoluteFixedField N)) : FactorSet K (absoluteFixedField M) :=
  galoisFixedFieldInflate h z

theorem absoluteFixedFieldInflate_val (h : M ≤ N) (z : FactorSet K (absoluteFixedField N))
    (g k : Gal(absoluteFixedField M/K)) :
    (absoluteFixedFieldInflate h z (g,k)).toMul.val.val =
      (z (absoluteFixedRestriction h g,absoluteFixedRestriction h k)).toMul.val.val :=
  galoisFixedFieldInflate_val h z g k

/-- The actual native finite-field cohomology inflation. -/
abbrev absoluteFixedFieldH2Inflation (h : M ≤ N) :
    H2 (factorRep K (absoluteFixedField N)) ⟶ H2 (factorRep K (absoluteFixedField M)) :=
  galoisFixedFieldH2Inflation h

theorem absoluteFixedFieldH2Inflation_π (h : M ≤ N) (z : FactorSet K (absoluteFixedField N)) :
    absoluteFixedFieldH2Inflation h (H2π (factorRep K (absoluteFixedField N)) z) =
      H2π (factorRep K (absoluteFixedField M)) (absoluteFixedFieldInflate h z) :=
  galoisFixedFieldH2Inflation_π h z

theorem absoluteStageCocycle_naturality (h : M ≤ N) (z : cocycles₂ (absoluteStageRep N)) :
    absoluteStageToFieldCocycle M
        (mapCocycles₂ (openNormalTransition N M h : _ →* _) (finiteQuotientCoeffTransition
          (absoluteBrauerUnitRep K) N M h) z) =
      absoluteFixedFieldInflate h (absoluteStageToFieldCocycle N z) :=
  galoisStageCocycle_naturality h z

/-- The canonical ordinary cohomology comparison at a fixed field
commutes with the genuine quotient inflation, not an arbitrary choice
of abstract cohomology isomorphisms. -/
theorem absoluteStageH2Iso_naturality (h : M ≤ N) (x : H2 (absoluteStageRep N)) :
    (absoluteStageH2Iso M).hom (groupCohomology.map (openNormalTransition N M h : _ →* _)
      (finiteQuotientCoeffTransition (absoluteBrauerUnitRep K) N M h) 2 x) =
      absoluteFixedFieldH2Inflation h ((absoluteStageH2Iso N).hom x) :=
  galoisStageH2Iso_naturality h x

theorem absoluteFixedFieldBrauer_naturality (h : M ≤ N) (x : H2 (factorRep K (absoluteFixedField N))) :
    (relativeBrauerMap (absoluteFixedFieldH2Inflation h x)).val = (relativeBrauerMap x).val :=
  galoisFixedFieldBrauer_naturality h x

end TruthMines.Core.Algebra.BrauerGroup
