/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveLineParameterOrder
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowClass
/-! The first Chern class of the projective line ideal of a rational point is the negative of the marked class in the native integral Chow group, with no localization or characteristic restriction. -/

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Order
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K]

theorem paramFrame_value (b : Bool) {V : (lineScheme K).Opens} (h : V ≤ openOfChart K b)
    (a : Γ(lineScheme K,V)) :
    (openFrameEquiv (originParamFrame K b) h a).val =
      (lineScheme K).presheaf.map (homOfLE h).op (chartParam K b) * a := rfl

theorem complementFrame_value (b : Bool) {V : (lineScheme K).Opens} (h : V ≤ openOfChart K (!b))
    (a : Γ(lineScheme K,V)) :
    (openFrameEquiv (originComplementFrame K b) h a).val = a := by
  change (lineScheme K).presheaf.map (homOfLE h).op 1 * a = a
  simp

def paramRatFrame (b : Bool) : RationalFrame (originIdealModule K b) :=
  ⟨_,⟨⟨mark K b,mark_in_chart K b⟩⟩,originParamFrame K b⟩

def complementRatFrame (b : Bool) : RationalFrame (originIdealModule K b) :=
  ⟨_,⟨⟨mark K (!b),mark_in_chart K (!b)⟩⟩,originComplementFrame K b⟩

theorem complement_param_transition (b : Bool) {V : (lineScheme K).Opens}
    (hc : V ≤ openOfChart K (!b)) (hp : V ≤ openOfChart K b) :
    (openFrameTransition (originComplementFrame K b) (originParamFrame K b) hc hp : Γ(lineScheme K,V)) =
      (lineScheme K).presheaf.map (homOfLE hp).op (chartParam K b) := by
  have hh := basisTransitionUnit_spec (openFrameEquiv (originComplementFrame K b) hc)
    (openFrameEquiv (originParamFrame K b) hp)
  change openFrameEquiv (originComplementFrame K b) hc
    (openFrameTransition (originComplementFrame K b) (originParamFrame K b) hc hp) =
    openFrameEquiv (originParamFrame K b) hp 1 at hh
  have ht := congrArg Subtype.val hh
  simpa only [complementFrame_value,paramFrame_value,mul_one] using ht

theorem complement_param_ratio (b : Bool) :
    (rationalFrameRatio (complementRatFrame K b) (paramRatFrame K b) :
      (lineScheme K).functionField) = parameter K b := by
  let c := complementRatFrame K b
  let p := paramRatFrame K b
  let W := c.U ⊓ p.U
  have hn : Nonempty W := ⟨⟨genericPoint _,nonemptyPointGenericOpen c.U c.nonempty,
    nonemptyPointGenericOpen p.U p.nonempty⟩⟩
  rw [rationalFrameRatio_on c p W hn inf_le_left inf_le_right]
  change (lineScheme K).presheaf.germ W (genericPoint _) _
    (openFrameTransition (originComplementFrame K b) (originParamFrame K b)
      (show W ≤ openOfChart K (!b) from inf_le_left) (show W ≤ openOfChart K b from inf_le_right)).val = _
  rw [complement_param_transition]
  exact ((lineScheme K).presheaf.germ_res_apply (homOfLE (show W ≤ openOfChart K b from inf_le_right))
    (genericPoint _) (nonemptyPointGenericOpen W hn) (chartParam K b)).trans (chartParam_genericGerm K b)

private theorem rationalFrame_self {X : Scheme.{u}} [IsIntegral X] {M : X.Modules} (e : RationalFrame M) :
    rationalFrameRatio e e = 1 := by
  exact mul_left_cancel (a := rationalFrameRatio e e)
    ((rationalFrameRatio_mul e e e).trans (mul_one _).symm)

theorem param_complement_ratio (b : Bool) :
    rationalFrameRatio (paramRatFrame K b) (complementRatFrame K b) =
      (rationalFrameRatio (complementRatFrame K b) (paramRatFrame K b))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [rationalFrameRatio_mul,rationalFrame_self]

/-- The divisor of the dense frame with value one is minus the reduced
rational mark; this computes the sign for the ideal rather than its dual. -/
theorem originIdeal_denseFrame_cycle (b : Bool) :
    cartierWeilCycle (lineScheme K) (frameSectionCartier (originIdealModule_rankOne K b) (complementRatFrame K b)) =
      -pointBasisOne (lineScheme K) (mark K b) := by
  classical
  ext x
  by_cases h : x = mark K b
  · subst x
    change (cartierGermOrder (lineScheme K) (mark K b)
      ((frameSectionCartier (originIdealModule_rankOne K b) (complementRatFrame K b)).val _)).toAdd = -pointBasisOne _ _ _
    rw [frameSectionCartier_eval _ (paramRatFrame K b) _ (mark_in_chart K b),param_complement_ratio,map_inv,map_inv]
    change - (lineScheme K).ord (rationalFrameRatio (complementRatFrame K b) (paramRatFrame K b)).val (mark K b) = _
    rw [complement_param_ratio,show (lineScheme K).ord (parameter K b) (mark K b) = 1 from by simpa [mark] using order_own_chart K b (affineOrigin K),pointBasisOne_apply,ite_eq_left rfl]
  · have hc : x ∈ (complementRatFrame K b).U := by
      change x ∈ openOfChart K (!b)
      by_contra hh
      have hv : x ∈ Set.range (markSection K b) := by rw [markSection_range]; exact hh
      rw [markSection_range_singleton] at hv
      exact h hv
    change (cartierGermOrder (lineScheme K) x
      ((frameSectionCartier (originIdealModule_rankOne K b) (complementRatFrame K b)).val x)).toAdd = -pointBasisOne _ _ _
    rw [frameSectionCartier_eval _ (complementRatFrame K b) _ hc,rationalFrame_self,map_one,map_one,pointBasisOne_apply,ite_eq_right (Ne.symm h)]
    rfl

theorem mark_dim (δ : CycleDimensionFunction (lineScheme K)) (b : Bool) :
    δ.dim (mark K b) = δ.dim (genericPoint (lineScheme K)) - 1 := by
  have h := dimension_order_support δ (parameter K b) (x := mark K b)
    (by simp [mark,order_own_chart])
  omega

def gradedMark (δ : CycleDimensionFunction (lineScheme K)) (b : Bool) :
    degreeCycles δ (δ.dim (genericPoint (lineScheme K))-1) :=
  ⟨pointBasisOne (lineScheme K) (mark K b),pointBasisOne_mem_degree δ _ _ (mark_dim K δ b)⟩

theorem lineBundleChowClass_originIdeal (δ : CycleDimensionFunction (lineScheme K)) (b : Bool) :
    lineBundleChowClass δ (originIdealModule_rankOne K b) =
      -(QuotientAddGroup.mk' _ (gradedMark K δ b)) := by
  rw [lineBundleChowClass_eq_frame δ _ (complementRatFrame K b),← map_neg]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact originIdeal_denseFrame_cycle K b

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
