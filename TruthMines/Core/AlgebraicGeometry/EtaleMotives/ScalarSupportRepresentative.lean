/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarSectionCycleModel

/-! # The supported scalar intersection is represented by the restricted principal cycle -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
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

theorem scalarSupport_degreeRepresentative (W : IntegralSubscheme X) (δ : CycleDimensionFunction X) (n : ℤ)
    (hd : δ.dim (W.inclusion (genericPoint W.carrier)) = n+1) :
    W.zeroSupportInDegree hO v δ n hd =
      (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) n))
        (restrictGraded (δ.onClosed j) δ n ⟨j,(j).isClosedEmbedding.injective⟩ (fun _ ↦ rfl)
          (W.divisorInDegree δ n hd (W.carrier.germToFunctionField ⊤ (W.inclusion.appTop t)))) := by
  let i := W.inclusion
  let dW := δ.onClosed i
  have eqn : n = dW.dim (genericPoint W.carrier)-1 := by change n = δ.dim (W.inclusion (genericPoint W.carrier))-1; omega
  subst n
  let hN := isRankOneSchemeModule_pullback i hO
  let vW := pullModuleSection i _ ⊤ v
  let E := sectionZeroScheme hN vW
  let ι := sectionZeroImmersion hN vW
  let F := W.carrier.germToFunctionField ⊤ (i.appTop t)
  let wD : E ⟶ D := zeroIntersectionToSupport hO v W
  let eDX : D ↪ X := ⟨j,(j).isClosedEmbedding.injective⟩
  let eWX : W.carrier ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let eEW : E ↪ W.carrier := ⟨ι,ι.isClosedEmbedding.injective⟩
  let eED : E ↪ D := ⟨wD,wD.isClosedEmbedding.injective⟩
  have h : eED.trans eDX = eEW.trans eWX := by
    ext x
    exact congrArg (fun a : E ⟶ X ↦ a x) (zeroIntersectionToSupport_fac hO v W)
  change zeroSupportComponent hO v W δ = _
  by_cases hv : vW = 0
  · rw [zeroSupportComponent_of_frame hO v W δ hv (schemeUnitPullback j).symm]
    have hF : F = 0 := by dsimp [F]; rw [(scalarPullSection_zero_iff i t).mp hv,map_zero]
    have hP : principalCycle F = 0 := by ext x; simp [hF]
    symm
    conv_rhs => rw [← map_zero (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) _))]
    apply congrArg (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) _))
    apply Subtype.ext
    change cycleRestrict eDX (cycleExtend eWX (principalCycle F)) = 0
    rw [hP,map_zero,map_zero]
  · have hFn : i.appTop t ≠ 0 := fun h' ↦ hv ((scalarPullSection_zero_iff i t).mpr h')
    have hf : closedSubschemeCycle (sectionZeroIdeal hN vW) = principalCycle F := by
      rw [pulled_scalar_ideal i t]
      exact scalar_closedFundamental _ hFn
    have : _root_.AlgebraicGeometry.IsNoetherian E := noetherian_of_immersion ι
    unfold zeroSupportComponent
    rw [dif_neg hv]
    apply congrArg (QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed j) _))
    apply Subtype.ext
    change cycleExtend eED (fundamentalCycle E) = cycleRestrict eDX (cycleExtend eWX (principalCycle F))
    rw [← hf]
    change cycleExtend eED (fundamentalCycle E) =
      cycleRestrict eDX (cycleExtend eWX (cycleExtend eEW (fundamentalCycle E)))
    rw [cycleExtend_comp,← h,← cycleExtend_comp,cycleRestrict_extend]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
