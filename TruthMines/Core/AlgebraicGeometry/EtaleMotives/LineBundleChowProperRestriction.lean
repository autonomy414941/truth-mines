/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackCoordinates
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackFrames

/-! # Proper Cartier restriction represents the actual pulled-back line bundle
Classical proper restriction can be used along closed immersions: it is not
a claim that all rational functions pull back along a nondominant morphism. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {M : Y.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem restrictRationalUnit_eq_dominant (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)
    (q : stalkRationalUnits Y (f (genericPoint X))) : restrictRationalUnit f q = rationalUnitPull f hf q.val := by
  obtain ⟨a,ha⟩ := q.prop
  have h : q = ⟨Units.map (algebraMap _ Y.functionField).toMonoidHom a,⟨a,rfl⟩⟩ := Subtype.ext ha.symm
  rw [h]
  refine (restrictRationalUnit_of_stalk f (genericPoint X) a).trans ?_
  apply Units.ext
  exact (functionFieldMapOfGeneric_algebraMap f hf (genericPoint X) a.val).symm

theorem dominantCartier_eq_properRestriction (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)
    (D : cartierDivisors Y) (hD : D.val (f (genericPoint X)) = 1) :
    pullCartierDivisor f hf D = cartierProperRestriction f D hD := by
  apply (existsUnique_cartierProperRestriction f D hD).unique
  · intro x q hq
    change cartierGermPull f hf x (D.val (f x)) = _
    rw [hq,cartierGermPull_principal,restrictRationalUnit_eq_dominant f hf]
  · exact fun x q hq ↦ cartierProperRestriction_eq f D hD x q hq

theorem frameSectionCartier_on_frame (hM : IsRankOneSchemeModule M) (e : RationalFrame M)
    {x : Y} (hx : x ∈ e.U) : (frameSectionCartier hM e).val x = 1 :=
  (frameSectionCartier_eval hM e e hx).trans (principalCartierGerm_frameRatio e e hx hx)

/-- Pullback of a generically defined frame divisor is the genuine
pulled-back bundle's frame divisor up to the indicated principal change. -/
theorem cartierProperRestriction_frame (f : X ⟶ Y) (hM : IsRankOneSchemeModule M)
    (e₀ : RationalFrame M) (hη₀ : f (genericPoint X) ∈ e₀.U)
    (b₀ : RationalFrame ((Scheme.Modules.pullback f).obj M)) :
    cartierProperRestriction f (frameSectionCartier hM e₀) (frameSectionCartier_on_frame hM e₀ hη₀) =
      frameSectionCartier (isRankOneSchemeModule_pullback f hM) b₀ *
        principalCartier X (rationalPullFrameUnit f b₀ e₀ hη₀) := by
  let hN := isRankOneSchemeModule_pullback f hM
  apply Subtype.ext
  funext x
  let e := pointFrame hM (f x)
  let b := pointFrame hN x
  have he : f x ∈ e.U := mem_pointFrame hM (f x)
  have hη : f (genericPoint X) ∈ e.U := (f.base.hom.map_specializes
    ((genericPoint_spec X).specializes (Set.mem_univ x))).mem_open e.U.isOpen he
  have hb : x ∈ b.U := mem_pointFrame hN x
  change (cartierProperRestriction f _ _).val x =
    (frameSectionCartier hN b₀).val x * principalCartierGerm X x _
  rw [cartierProperRestriction_eq f _ _ x (frameRatioRegularAt _ e e₀ hη hη₀)
      (frameSectionCartier_eval hM e e₀ he),frameSectionCartier_eval hN b b₀ hb]
  let g := principalCartierGerm X x
  have hl : g (rationalPullFrameUnit f b e hη) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (rationalPullFrameUnit_local f b e hη hb he)
  have h₁ := congrArg g (rationalPullFrameUnit_target_change f b e e₀ hη hη₀)
  have h₂ := congrArg g (rationalPullFrameUnit_source_change f b b₀ e₀ hη₀)
  simp only [map_mul,hl] at h₁ h₂
  exact (mul_one _).symm.trans (h₁.symm.trans h₂)

/-- Any proper Cartier representative of the actual line bundle restricts to
a representative of the pulled-back line bundle, regardless of whether the
chosen ambient frame itself meets the source. -/
theorem cartierProperRestriction_bundlePresentation (f : X ⟶ Y) (hM : IsRankOneSchemeModule M)
    (D : cartierDivisors Y) (hD : D.val (f (genericPoint X)) = 1)
    (e₁ : RationalFrame M) (r₁ : Y.functionFieldˣ)
    (hrepr : D = frameSectionCartier hM e₁ * principalCartier Y r₁)
    (b : RationalFrame ((Scheme.Modules.pullback f).obj M)) :
    ∃ r : X.functionFieldˣ, cartierProperRestriction f D hD =
      frameSectionCartier (isRankOneSchemeModule_pullback f hM) b * principalCartier X r := by
  let z := f (genericPoint X)
  let e := pointFrame hM z
  have he : z ∈ e.U := mem_pointFrame hM z
  let a := rationalFrameRatio e e₁ * r₁
  have hre : D = frameSectionCartier hM e * principalCartier Y a := by
    rw [hrepr,frameSectionCartier_change hM e e₁,mul_assoc,← map_mul]
  have htriv := frameSectionCartier_on_frame hM e he
  have ha : a ∈ stalkRationalUnits Y z := by
    apply (QuotientGroup.eq_one_iff _).mp
    have h := congrArg (fun H : cartierDivisors Y ↦ H.val z) hre
    change D.val z = (frameSectionCartier hM e).val z * principalCartierGerm Y z a at h
    rw [htriv,one_mul (principalCartierGerm Y z a)] at h
    exact h.symm.trans hD
  let q : stalkRationalUnits Y z := ⟨a,ha⟩
  refine ⟨rationalPullFrameUnit f b e he * restrictRationalUnit f q,?_⟩
  clear hrepr
  subst D
  have hh := cartierProperRestriction_mul f (frameSectionCartier hM e) (principalCartier Y a) htriv
    (show (principalCartier Y a).val z = 1 from (QuotientGroup.eq_one_iff _).mpr ha)
  rw [hh,cartierProperRestriction_frame f hM e he b,cartierProperRestriction_principal f q,mul_assoc,map_mul]

/-- Integral Chow class after proper Cartier restriction agrees with the
native first Chow class of the genuine scheme-module pullback. -/
theorem cartierChow_properRestriction_bundle [_root_.AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Y) (δ : CycleDimensionFunction X) (hM : IsRankOneSchemeModule M)
    (D : cartierDivisors Y) (hD : D.val (f (genericPoint X)) = 1)
    (e : RationalFrame M) (q : Y.functionFieldˣ) (hq : D = frameSectionCartier hM e * principalCartier Y q) :
    cartierChow X δ (.ofMul (cartierProperRestriction f D hD)) =
      lineBundleChowClass δ (isRankOneSchemeModule_pullback f hM) := by
  let b := pointFrame (isRankOneSchemeModule_pullback f hM) (genericPoint X)
  obtain ⟨r,hr⟩ := cartierProperRestriction_bundlePresentation f hM D hD e q hq b
  rw [hr,cartierChow_mul_principal,lineBundleChowClass_eq_frame _ _ b]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
