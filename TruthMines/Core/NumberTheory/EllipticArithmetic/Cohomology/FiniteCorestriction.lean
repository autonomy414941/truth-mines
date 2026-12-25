/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteGroupCohomology

/-!
# Ordinary finite-group corestriction

The established native continuous transfer for open subgroups
specializes through the canonical discrete comparison to ordinary
group cohomology with arbitrary coefficients, in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [Finite G]

local instance finiteTransferTopologyK : TopologicalSpace k := ⊥
local instance finiteTransferDiscreteK : DiscreteTopology k := ⟨rfl⟩
local instance finiteTransferTopologyG : TopologicalSpace G := ⊥
local instance finiteTransferDiscreteG : DiscreteTopology G := ⟨rfl⟩

variable (H : Subgroup G) (A : Rep.{u,u,u} k G)

/-- Regard the actual finite subgroup as open in the discrete topology. -/
def finiteTransferOpenSubgroup : OpenSubgroup G :=
  ⟨H,isOpen_discrete _⟩

/-- The ordinary restriction map in all degrees. -/
abbrev finiteSubgroupRestriction (n : ℕ) :
    groupCohomology A n ⟶ groupCohomology (Rep.res H.subtype A) n :=
  groupCohomology.map H.subtype (𝟙 _) n

/-- Corestriction on actual ordinary finite group cohomology, via the
canonical comparison with the existing continuous coefficient trace. -/
def finiteCorestriction (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n →ₗ[k] groupCohomology A n := by
  let S := finiteTransferOpenSubgroup H
  let e := discreteContinuousCohomologyEquiv (discreteTopRep A) n
  let eH := discreteContinuousCohomologyEquiv (discreteTopRep (openSubgroupRestricted S A)) n
  exact e.toLinearMap.comp ((continuousCorestriction S A n).comp eH.symm.toLinearMap)

/-- Restriction followed by corestriction multiplies by the subgroup
index, in the actual ordinary group cohomology. -/
theorem finiteCorestriction_restriction (n : ℕ) (x : groupCohomology A n) :
    finiteCorestriction H A n (finiteSubgroupRestriction H A n x) = H.index • x := by
  let S := finiteTransferOpenSubgroup H
  let e := discreteContinuousCohomologyEquiv (discreteTopRep A) n
  let eH := discreteContinuousCohomologyEquiv (discreteTopRep (openSubgroupRestricted S A)) n
  let y := e.symm x
  have h : eH (nativeOpenSubgroupRestriction S A n y) =
      finiteSubgroupRestriction H A n x := by
    have he := discreteContinuousCohomologyEquiv_natural (openSubgroupInclusion S)
      (discreteTopHom (𝟙 (openSubgroupRestricted S A))) n y
    change eH (nativeOpenSubgroupRestriction S A n y) =
      finiteSubgroupRestriction H A n (e y) at he
    rw [he]
    exact congrArg (fun a => finiteSubgroupRestriction H A n a) (e.apply_symm_apply x)
  change e (continuousCorestriction S A n (eH.symm (finiteSubgroupRestriction H A n x))) = _
  rw [← h,eH.symm_apply_apply,continuousCorestriction_restriction,map_nsmul]
  change H.index • e y = _
  exact congrArg (fun a : groupCohomology A n => H.index • a) (e.apply_symm_apply x)

/-- A class killed by restriction is annihilated by the index. -/
theorem index_nsmul_eq_zero_of_finiteRestriction (n : ℕ) (x : groupCohomology A n)
    (hx : finiteSubgroupRestriction H A n x = 0) : H.index • x = 0 := by
  rw [← finiteCorestriction_restriction H A n x,hx,map_zero]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
