/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackGenerators
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierFlatPull
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierProperRestriction

/-! # Rational changes of frame for the pullback of an invertible sheaf -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} {M : Y.Modules} {U U' S : Y.Opens} {V V' W W' : X.Opens}

theorem restrictedPullGenerator_res (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (h : W' ≤ W) (hw : W ≤ f ⁻¹ᵁ U) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op (restrictedPullGenerator f e W hw) =
      restrictedPullGenerator f e W' (h.trans hw) := by
  unfold restrictedPullGenerator
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem pullFrameCoordinate_restrict (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (b : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V) (h : W' ≤ W) (hw : W ≤ f ⁻¹ᵁ U) (hv : W ≤ V) :
    X.presheaf.map (homOfLE h).op (pullFrameCoordinate f e b W hw hv) =
      pullFrameCoordinate f e b W' (h.trans hw) (h.trans hv) := by
  unfold pullFrameCoordinate
  rw [openFrameEquiv_inv_restrict,restrictedPullGenerator_res]

theorem restrictedPullGenerator_on (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (hs : S ≤ U) (hw : W ≤ f ⁻¹ᵁ S) :
    restrictedPullGenerator f e W (hw.trans ((Opens.map f.base).monotone hs)) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hw).op
        (pullModuleSection f M S (openFrameEquiv e hs (1 : Γ(Y,S)))) := by
  have ht : openFrameEquiv e hs (1 : Γ(Y,S)) = M.presheaf.map (homOfLE hs).op (openFrameEquiv e le_rfl (1 : Γ(Y,U))) := by
    rw [openFrameEquiv_restrict]
    rw [show Y.presheaf.map (homOfLE hs).op (1 : Γ(Y,U)) = 1 from map_one _]
  rw [ht,pullModuleSection_restrict]
  unfold restrictedPullGenerator
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem restrictedPullGenerator_convert (f : X ⟶ Y) (e : OpenModuleFrame M U) (c : OpenModuleFrame M U')
    (he : S ≤ U) (hc : S ≤ U') (hw : W ≤ f ⁻¹ᵁ S) :
    restrictedPullGenerator f c W (hw.trans ((Opens.map f.base).monotone hc)) =
      (f.appLE S W hw (openFrameTransition e c he hc : Γ(Y,S))) •
        restrictedPullGenerator f e W (hw.trans ((Opens.map f.base).monotone he)) := by
  have hg : openFrameEquiv c hc (1 : Γ(Y,S)) = (openFrameTransition e c he hc : Γ(Y,S)) • openFrameEquiv e he (1 : Γ(Y,S)) := by
    rw [← map_smul,smul_eq_mul,mul_one]
    exact (basisTransitionUnit_spec (openFrameEquiv e he) (openFrameEquiv c hc)).symm
  rw [restrictedPullGenerator_on f e he hw,restrictedPullGenerator_on f c hc hw,hg,pullModuleSection_smul,
    Scheme.Modules.map_smul]
  rfl

theorem pullFrameCoordinate_target_change (f : X ⟶ Y) (e : OpenModuleFrame M U) (c : OpenModuleFrame M U')
    (b : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V)
    (he : S ≤ U) (hc : S ≤ U') (hw : W ≤ f ⁻¹ᵁ S) (hv : W ≤ V) :
    pullFrameCoordinate f c b W (hw.trans ((Opens.map f.base).monotone hc)) hv =
      (f.appLE S W hw (openFrameTransition e c he hc : Γ(Y,S))) *
      pullFrameCoordinate f e b W (hw.trans ((Opens.map f.base).monotone he)) hv := by
  unfold pullFrameCoordinate
  rw [restrictedPullGenerator_convert f e c he hc hw,map_smul,smul_eq_mul]

theorem pullFrameCoordinate_source_change (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (b : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V)
    (c : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V')
    (h : W ≤ f ⁻¹ᵁ U) (hb : W ≤ V) (hc : W ≤ V') :
    pullFrameCoordinate f e b W h hb = (openFrameTransition b c hb hc : Γ(X,W)) * pullFrameCoordinate f e c W h hc := by
  let A := openFrameEquiv b hb
  let B := openFrameEquiv c hc
  let v := restrictedPullGenerator f e W h
  change A.symm v = (basisTransitionUnit A B : Γ(X,W)) * B.symm v
  apply A.injective
  rw [LinearEquiv.apply_symm_apply, mul_comm,← smul_eq_mul,map_smul,basisTransitionUnit_spec]
  calc v = B (B.symm v) := (B.apply_symm_apply v).symm
    _ = B ((B.symm v) • (1 : Γ(X,W))) := by rw [smul_eq_mul,mul_one]
    _ = _ := B.map_smul _ _

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {M : Y.Modules}
variable (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)

include hf in
theorem sourceGenericPreimage (U : Y.Opens) (hu : Nonempty U) : genericPoint X ∈ f ⁻¹ᵁ U := by
  change f (genericPoint X) ∈ U
  rw [hf]
  exact nonemptyPointGenericOpen U hu

theorem rationalUnitPull_section (U : Y.Opens) (V : X.Opens) (hu : Nonempty U) (hv : Nonempty V)
    (h : V ≤ f ⁻¹ᵁ U) (q : Γ(Y,U)ˣ) :
    rationalUnitPull f hf (sectionRationalUnit U hu q) =
      sectionRationalUnit V hv (Units.map (f.appLE U V h).hom.toMonoidHom q) := by
  let x : X := hv.some.val
  have hx : x ∈ V := hv.some.property
  have hy : f x ∈ U := h hx
  let : Nonempty U := hu
  let : Nonempty V := hv
  apply Units.ext
  change functionFieldMapOfGeneric f hf (Y.germToFunctionField U q.val) =
    X.germToFunctionField V (f.appLE U V h q.val)
  rw [← Y.algebraMap_germ_eq_germToFunctionField hy q.val,
    ← X.algebraMap_germ_eq_germToFunctionField hx (f.appLE U V h q.val),
    functionFieldMapOfGeneric_algebraMap,Scheme.Hom.germ_stalkMap_apply]
  have heq : X.presheaf.germ (f ⁻¹ᵁ U) x hy (f.app U q.val) =
      X.presheaf.germ V x hx (f.appLE U V h q.val) :=
    (X.presheaf.germ_res_apply (homOfLE h) x hx (f.app U q.val)).symm
  rw [heq]

/-- At the image of the source generic point a unit section specializes
to the ordinary pullback section, without dominance. -/
theorem restrictRationalUnit_section (U : Y.Opens) (V : X.Opens) (hu : Nonempty U) (hv : Nonempty V)
    (h : V ≤ f ⁻¹ᵁ U) (q : Γ(Y,U)ˣ) :
    restrictRationalUnit f ⟨sectionRationalUnit U hu q,
      sectionRationalUnit_local (U := U) hu q (h (nonemptyPointGenericOpen V hv))⟩ =
        sectionRationalUnit V hv (Units.map (f.appLE U V h).hom.toMonoidHom q) := by
  let η := genericPoint X
  have hη : η ∈ V := nonemptyPointGenericOpen V hv
  have hy : f η ∈ U := h hη
  let a := Units.map (Y.presheaf.germ U (f η) hy).hom.toMonoidHom q
  letI : Nonempty U := hu
  letI : Nonempty V := hv
  have he : stalkUnitRangeEquiv (f η) a = ⟨sectionRationalUnit U hu q,sectionRationalUnit_local (U := U) hu q hy⟩ := by
    apply Subtype.ext
    apply Units.ext
    exact Y.algebraMap_germ_eq_germToFunctionField hy q.val
  rw [← he]
  change Units.map _ ((stalkUnitRangeEquiv (f η)).symm ((stalkUnitRangeEquiv (f η)) a)) = _
  rw [MulEquiv.symm_apply_apply]
  apply Units.ext
  change f.stalkMap η (Y.presheaf.germ U (f η) hy q.val) = X.presheaf.germ V η hη (f.appLE U V h q.val)
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact (X.presheaf.germ_res_apply (homOfLE h) η hη (f.app U q.val)).symm

/-- The transition function of two frames defined at a specified point,
as a unit in the actual local ring inside the function field. -/
def frameRatioRegularAt (z : Y) (e c : RationalFrame M) (he : z ∈ e.U) (hc : z ∈ c.U) :
    stalkRationalUnits Y z := ⟨rationalFrameRatio e c,sectionRationalUnit_local _ _ ⟨he,hc⟩⟩

def rationalPullFrameUnit (b : RationalFrame ((Scheme.Modules.pullback f).obj M)) (e : RationalFrame M)
    (hη : f (genericPoint X) ∈ e.U) : X.functionFieldˣ :=
  sectionRationalUnit (b.U ⊓ f ⁻¹ᵁ e.U)
    ⟨⟨genericPoint X,nonemptyPointGenericOpen b.U b.nonempty, hη⟩⟩
    (pulledFrameUnit f e.frame b.frame _ inf_le_right inf_le_left)

theorem rationalPullFrameUnit_on (b : RationalFrame ((Scheme.Modules.pullback f).obj M)) (e : RationalFrame M)
    (hη : f (genericPoint X) ∈ e.U) (W : X.Opens) (hw : Nonempty W) (hb : W ≤ b.U) (he : W ≤ f ⁻¹ᵁ e.U) :
    rationalPullFrameUnit f b e hη = sectionRationalUnit W hw (pulledFrameUnit f e.frame b.frame W he hb) := by
  let V := b.U ⊓ f ⁻¹ᵁ e.U
  have hV : Nonempty V := ⟨⟨genericPoint X,nonemptyPointGenericOpen b.U b.nonempty, hη⟩⟩
  let h : W ≤ V := le_inf hb he
  unfold rationalPullFrameUnit
  rw [← sectionRationalUnit_res h hV hw]
  apply congrArg (sectionRationalUnit W hw)
  apply Units.ext
  change X.presheaf.map (homOfLE h).op (pulledFrameUnit f e.frame b.frame V inf_le_right inf_le_left).val = _
  simpa only [pulledFrameUnit_val] using
    pullFrameCoordinate_restrict f e.frame b.frame h (show V ≤ f ⁻¹ᵁ e.U from inf_le_right) (show V ≤ b.U from inf_le_left)

theorem rationalPullFrameUnit_local (b : RationalFrame ((Scheme.Modules.pullback f).obj M)) (e : RationalFrame M)
    (hη : f (genericPoint X) ∈ e.U) {x : X} (hb : x ∈ b.U) (he : f x ∈ e.U) : rationalPullFrameUnit f b e hη ∈ stalkRationalUnits X x :=
  sectionRationalUnit_local _ _ (show x ∈ b.U ⊓ f ⁻¹ᵁ e.U from ⟨hb,he⟩)

theorem rationalPullFrameUnit_target_change (b : RationalFrame ((Scheme.Modules.pullback f).obj M))
    (e c : RationalFrame M) (hη : f (genericPoint X) ∈ e.U) (hη' : f (genericPoint X) ∈ c.U) :
    rationalPullFrameUnit f b c hη' = restrictRationalUnit f (frameRatioRegularAt _ e c hη hη') *
      rationalPullFrameUnit f b e hη := by
  let S := e.U ⊓ c.U
  have hs : Nonempty S := ⟨⟨genericPoint Y,nonemptyPointGenericOpen e.U e.nonempty,nonemptyPointGenericOpen c.U c.nonempty⟩⟩
  let W := b.U ⊓ f ⁻¹ᵁ S
  have hw : Nonempty W := ⟨⟨genericPoint X,nonemptyPointGenericOpen b.U b.nonempty,⟨hη,hη'⟩⟩⟩
  have hW : W ≤ f ⁻¹ᵁ S := inf_le_right
  have he : S ≤ e.U := inf_le_left
  have hc : S ≤ c.U := inf_le_right
  have hb : W ≤ b.U := inf_le_left
  rw [rationalPullFrameUnit_on f b c hη' W hw hb (hW.trans ((Opens.map f.base).monotone hc)),
    rationalPullFrameUnit_on f b e hη W hw hb (hW.trans ((Opens.map f.base).monotone he)),
    show frameRatioRegularAt (f (genericPoint X)) e c hη hη' =
      ⟨sectionRationalUnit S hs (openFrameTransition e.frame c.frame he hc),
        sectionRationalUnit_local (U := S) hs _ (hW (nonemptyPointGenericOpen W hw))⟩ from rfl,
    restrictRationalUnit_section f S W hs hw hW,← map_mul]
  apply congrArg (sectionRationalUnit W hw)
  apply Units.ext
  exact pullFrameCoordinate_target_change f e.frame c.frame b.frame he hc hW hb

theorem rationalPullFrameUnit_source_change (b c : RationalFrame ((Scheme.Modules.pullback f).obj M))
    (e : RationalFrame M) (hη : f (genericPoint X) ∈ e.U) :
    rationalPullFrameUnit f b e hη = rationalFrameRatio b c * rationalPullFrameUnit f c e hη := by
  let S := b.U ⊓ c.U
  let W := S ⊓ f ⁻¹ᵁ e.U
  have hW : W ≤ f ⁻¹ᵁ e.U := inf_le_right
  have hb : W ≤ b.U := inf_le_left.trans inf_le_left
  have hc : W ≤ c.U := inf_le_left.trans inf_le_right
  have hw : Nonempty W := ⟨⟨genericPoint X,⟨nonemptyPointGenericOpen b.U b.nonempty,nonemptyPointGenericOpen c.U c.nonempty⟩,
    hη⟩⟩
  rw [rationalPullFrameUnit_on f b e hη W hw hb hW,rationalPullFrameUnit_on f c e hη W hw hc hW,
    rationalFrameRatio_on b c W hw hb hc,← map_mul]
  apply congrArg (sectionRationalUnit W hw)
  apply Units.ext
  exact pullFrameCoordinate_source_change f e.frame b.frame c.frame hW hb hc

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
