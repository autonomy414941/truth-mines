/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportChow

/-! # Normalization of supported principal Gysin on the fundamental cycle -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
attribute [local instance] topOpenNonempty
variable (t : Γ(X,⊤))
local notation "hO" => scalarLineRankOne (X := X)
local notation "v" => scalarLineSection t
local notation "D" => sectionZeroScheme hO v
local notation "j" => sectionZeroImmersion hO v

/-- The entire cut cycle on an integral scheme has the multiplicities of the
scheme-theoretic zero locus, including for powers of an equation. -/
theorem scalarCut_fundamental [IsIntegral X] (ht : t ≠ 0) :
    scalarCut t (fundamentalCycle X) = closedSubschemeCycle (sectionZeroIdeal hO v) := by
  rw [fundamentalCycle_eq_pointBasisOne X,scalarCut_point,principalSectionZeroIdeal,scalar_closedFundamental t ht]
  let W := IntegralSubscheme.whole X
  have h := scalarBranchCycle_eq_presentation W t
  change scalarBranchCycle t (genericPoint X) = _ at h
  rw [h]
  ext x
  exact cycleExtend_apply_image (X := X) (Y := X) ⟨𝟙 X,(Scheme.Hom.isClosedEmbedding (𝟙 X)).injective⟩
    (principalCycle (X.germToFunctionField ⊤ t)) x

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

/-- The result is the fundamental cycle **on the zero scheme**, with all its
intrinsic generic lengths and the positive divisor sign. -/
theorem principalSupportChowCap_fundamental_of_cut (hcut : scalarCut t (fundamentalCycle X) =
      closedSubschemeCycle (sectionZeroIdeal hO v)) (δ : CycleDimensionFunction X) (n : ℤ)
    (hx : fundamentalCycle X ∈ degreeCycles δ (n+1)) :
    ∃ hd : fundamentalCycle D ∈ degreeCycles (δ.onClosed j) n,
      principalSupportChowCap t s δ n (QuotientAddGroup.mk (⟨fundamentalCycle X,hx⟩ : degreeCycles δ (n+1))) =
        QuotientAddGroup.mk (⟨fundamentalCycle D,hd⟩ : degreeCycles (δ.onClosed j) n) := by
  let x : degreeCycles δ (n+1) := ⟨fundamentalCycle X,hx⟩
  let d := restrictGraded (δ.onClosed j) δ n ⟨j,(j).isClosedEmbedding.injective⟩ (fun _ ↦ rfl) (gradedScalarCut t δ n x)
  have hd : d.val = fundamentalCycle D := by
    change cycleRestrict ⟨j,(j).isClosedEmbedding.injective⟩ (scalarCut t (fundamentalCycle X)) = _
    rw [hcut]
    exact cycleRestrict_extend _ _
  refine ⟨hd ▸ d.prop,?_⟩
  rw [principalSupportChowCap_mk,scalarSupportCap_representation]
  apply congrArg (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) n))
  exact Subtype.ext hd

theorem principalSupportChowCap_fundamental [IsIntegral X] (ht : t ≠ 0) (δ : CycleDimensionFunction X) (n : ℤ)
    (hx : fundamentalCycle X ∈ degreeCycles δ (n+1)) :
    ∃ hd : fundamentalCycle D ∈ degreeCycles (δ.onClosed j) n,
      principalSupportChowCap t s δ n (QuotientAddGroup.mk (⟨fundamentalCycle X,hx⟩ : degreeCycles δ (n+1))) =
        QuotientAddGroup.mk (⟨fundamentalCycle D,hd⟩ : degreeCycles (δ.onClosed j) n) :=
  principalSupportChowCap_fundamental_of_cut t s (scalarCut_fundamental t ht) δ n hx

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
