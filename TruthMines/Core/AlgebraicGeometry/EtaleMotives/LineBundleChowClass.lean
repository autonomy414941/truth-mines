/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleRationalDivisor

/-! # The codimension-one Chow class of an invertible sheaf
The Cartier divisor of a rational section of a rank-one locally free scheme module defines a class in the genuine integral Chow group. It is invariant under isomorphism, sends a globally trivialized module to zero, and is additive on the actual tensor sheaf.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules}

def RationalFrame.transport (i : M ≅ N) (e : RationalFrame M) : RationalFrame N :=
  ⟨e.U,e.nonempty,openFramePostcompose i e.frame⟩

theorem rationalFrameRatio_transport (i : M ≅ N) (e f : RationalFrame M) :
    rationalFrameRatio (e.transport i) (f.transport i) = rationalFrameRatio e f := by
  unfold rationalFrameRatio RationalFrame.transport
  simp only [openFrameTransition_postcompose]

theorem frameSectionCartier_eval (hM : IsRankOneSchemeModule M) (e b : RationalFrame M) {x : X}
    (hx : x ∈ e.U) :
    (frameSectionCartier hM b).val x = principalCartierGerm X x (rationalFrameRatio e b) :=
  rationalChartClass_eq hM e b hx

theorem frameSectionCartier_transport (i : M ≅ N) (hM : IsRankOneSchemeModule M) (b : RationalFrame M) :
    frameSectionCartier (isRankOneSchemeModule_iso i hM) (b.transport i) = frameSectionCartier hM b := by
  apply Subtype.ext
  funext x
  let e := pointFrame hM x
  rw [frameSectionCartier_eval _ (e.transport i) _ (mem_pointFrame hM x),
      frameSectionCartier_eval _ e _ (mem_pointFrame hM x),rationalFrameRatio_transport]

def RationalFrame.tensor (e : RationalFrame M) (f : RationalFrame N) :
    RationalFrame (sheafTensor X.sheaf M N) :=
  ⟨e.U ⊓ f.U,⟨⟨genericPoint X,
       nonemptyPointGenericOpen e.U e.nonempty,nonemptyPointGenericOpen f.U f.nonempty⟩⟩,
    tensorOpenFrame M N (restrictOpenModuleFrame e.frame inf_le_left)
      (restrictOpenModuleFrame f.frame inf_le_right)⟩

theorem rationalFrameRatio_tensor (e b : RationalFrame M) (f c : RationalFrame N) :
    rationalFrameRatio (e.tensor f) (b.tensor c) = rationalFrameRatio e b * rationalFrameRatio f c := by
  let V := (e.tensor f).U ⊓ (b.tensor c).U
  have h₁ : V ≤ (e.tensor f).U := inf_le_left
  have h₂ : V ≤ (b.tensor c).U := inf_le_right
  have hne : Nonempty V := ⟨⟨genericPoint X,nonemptyPointGenericOpen _ (e.tensor f).nonempty,
    nonemptyPointGenericOpen _ (b.tensor c).nonempty⟩⟩
  rw [rationalFrameRatio_on (e.tensor f) (b.tensor c) V hne h₁ h₂,
      rationalFrameRatio_on e b V hne (h₁.trans inf_le_left) (h₂.trans inf_le_left),
      rationalFrameRatio_on f c V hne (h₁.trans inf_le_right) (h₂.trans inf_le_right),← map_mul]
  apply congrArg (sectionRationalUnit V hne)
  change openFrameTransition (tensorOpenFrame _ _ _ _) (tensorOpenFrame _ _ _ _) h₁ h₂ = _
  dsimp only [RationalFrame.tensor] at h₁ h₂ ⊢
  rw [tensorOpenFrameTransition_mul (restrictOpenModuleFrame e.frame (V := e.U ⊓ f.U) inf_le_left)
    (restrictOpenModuleFrame f.frame inf_le_right) (restrictOpenModuleFrame b.frame (V := b.U ⊓ c.U) inf_le_left)
    (restrictOpenModuleFrame c.frame inf_le_right) h₁ h₂]
  simp only [openFrameTransition,openFrameEquiv_restrictFrame]

theorem frameSectionCartier_tensor (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N)
    (b : RationalFrame M) (c : RationalFrame N) :
    frameSectionCartier (isRankOneSchemeModule_tensor hM hN) (b.tensor c) =
      frameSectionCartier hM b * frameSectionCartier hN c := by
  apply Subtype.ext
  funext x
  let e := pointFrame hM x
  let f := pointFrame hN x
  have he : x ∈ e.U := mem_pointFrame hM x
  have hf : x ∈ f.U := mem_pointFrame hN x
  change _ = (frameSectionCartier hM b).val x * (frameSectionCartier hN c).val x
  rw [frameSectionCartier_eval _ (e.tensor f) _ (show x ∈ (e.tensor f).U from ⟨he,hf⟩),
      frameSectionCartier_eval _ e _ he,frameSectionCartier_eval _ f _ hf,
      rationalFrameRatio_tensor,map_mul]

variable [_root_.AlgebraicGeometry.IsNoetherian X]

/-- The native codimension-one Chow class of a genuine invertible scheme module. -/
def lineBundleChowClass (δ : CycleDimensionFunction X) (hM : IsRankOneSchemeModule M) :
    ChowGroup δ (δ.dim (genericPoint X)-1) :=
  cartierChow X δ (.ofMul (frameSectionCartier hM (pointFrame hM (genericPoint X))))

theorem lineBundleChowClass_eq_frame (δ : CycleDimensionFunction X) (hM : IsRankOneSchemeModule M)
    (f : RationalFrame M) :
    lineBundleChowClass δ hM = cartierChow X δ (.ofMul (frameSectionCartier hM f)) :=
  lineBundleDivisorClass_independence δ hM _ f

theorem lineBundleChowClass_iso (δ : CycleDimensionFunction X) (i : M ≅ N) (hM : IsRankOneSchemeModule M) :
    lineBundleChowClass δ (isRankOneSchemeModule_iso i hM) = lineBundleChowClass δ hM := by
  let f := pointFrame hM (genericPoint X)
  rw [lineBundleChowClass_eq_frame _ _ (f.transport i),lineBundleChowClass_eq_frame _ hM f,
      frameSectionCartier_transport]

private theorem cartierChow_mul_local (δ : CycleDimensionFunction X) (D E : cartierDivisors X) :
    cartierChow X δ (.ofMul (D*E)) = cartierChow X δ (.ofMul D) + cartierChow X δ (.ofMul E) := by
  change cartierChow X δ ((Additive.ofMul D) + (Additive.ofMul E)) = _
  rw [map_add]

theorem lineBundleChowClass_tensor (δ : CycleDimensionFunction X) (hM : IsRankOneSchemeModule M)
    (hN : IsRankOneSchemeModule N) :
    lineBundleChowClass δ (isRankOneSchemeModule_tensor hM hN) =
      lineBundleChowClass δ hM + lineBundleChowClass δ hN := by
  let b := pointFrame hM (genericPoint X)
  let c := pointFrame hN (genericPoint X)
  calc
    _ = cartierChow X δ (.ofMul (frameSectionCartier _ (b.tensor c))) :=
      lineBundleChowClass_eq_frame δ _ _
    _ = cartierChow X δ (.ofMul (frameSectionCartier hM b * frameSectionCartier hN c)) :=
      congrArg (fun D => cartierChow X δ (Additive.ofMul D)) (frameSectionCartier_tensor hM hN b c)
    _ = cartierChow X δ (.ofMul (frameSectionCartier hM b)) + cartierChow X δ (.ofMul (frameSectionCartier hN c)) :=
      cartierChow_mul_local δ _ _
    _ = _ := congrArg₂ (· + ·) (lineBundleChowClass_eq_frame δ hM b).symm (lineBundleChowClass_eq_frame δ hN c).symm

theorem lineBundleChowClass_of_globalFrame (δ : CycleDimensionFunction X)
    (i : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules X.ringCatSheaf)) :
    lineBundleChowClass δ (isRankOneSchemeModule_of_globalFrame i) = 0 := by
  let f : RationalFrame M := ⟨⊤,⟨⟨genericPoint X,trivial⟩⟩,restrictGlobalModuleFrame i ⊤⟩
  rw [lineBundleChowClass_eq_frame _ _ f]
  have hf : frameSectionCartier (isRankOneSchemeModule_of_globalFrame i) f = 1 := by
    apply Subtype.ext
    funext x
    rw [frameSectionCartier_eval _ f _ (show x ∈ f.U from trivial)]
    exact principalCartierGerm_frameRatio f f trivial trivial
  rw [hf]
  exact map_zero (cartierChow X δ)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
