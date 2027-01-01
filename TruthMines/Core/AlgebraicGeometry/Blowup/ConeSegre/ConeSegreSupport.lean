/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalPartFunctoriality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleColumns

/-! # Finite index set for the hyperplane moments of a completed cone

The allowable powers for a fixed output degree use actual component
dimensions, not equidimensionality or an external numerical cutoff. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]

/-- Actual degrees of irreducible components, independent of chosen bounds. -/
def componentDegrees : Finset ℤ := by
  classical
  letI := noetherianOverField s
  exact ((genericPoints.finite NoetherianSpace.finite_irreducibleComponents).toFinset).image
    (CycleDimensionFunction.ofField s).dim

theorem mem_componentDegrees (q : ℤ) :
    q ∈ componentDegrees s ↔ ∃ x ∈ genericPoints X, (CycleDimensionFunction.ofField s).dim x = q := by
  classical
  let := noetherianOverField s
  simp [componentDegrees]

theorem fundamentalFamily_zero_of_missing_degree (q : ℤ) (hq : q ∉ componentDegrees s) :
    fieldFundamentalFamily s q = 0 := by
  classical
  let := noetherianOverField s
  have h : cycleDimensionPart (.ofField s) q (fundamentalCycle X) = 0 := by
    apply Subtype.ext
    ext x
    rw [cycleDimensionPart_apply,fundamentalCycle_apply]
    by_cases hx : x ∈ genericPoints X
    · have hd : (CycleDimensionFunction.ofField s).dim x ≠ q :=
        fun he ↦ hq ((mem_componentDegrees s q).mpr ⟨x,hx,he⟩)
      simp [hd]
    · simp [hx]
  change QuotientAddGroup.mk _ = _
  rw [h]; rfl

variable [IsSeparated s]

/-- A geometric hyperplane moment can only receive the (p+i)th portion
of the fundamental cycle. The complement of the indicated finite index
set contributes identically zero, even on nonpure schemes. -/
theorem hyperplaneMoment_zero_of_missing_degree {M : X.Modules}
    (hM : IsRankOneSchemeModule M) (p : ℤ) (i : ℕ)
    (hm : p + i ∉ componentDegrees s) :
    letI := noetherianOverField s
    (ProjectiveSpace.Graded.cap s hM)^[i] (fieldFundamentalFamily s) p = 0 := by
  let := noetherianOverField s
  rw [←ProjectiveSpace.iteratedChernCap_family s hM i p (p+i) rfl,
    fundamentalFamily_zero_of_missing_degree s _ hm,map_zero]

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
