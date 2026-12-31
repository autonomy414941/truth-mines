/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SupportedCartierCycles

/-! # Self-intersection for a trivial normal line, in the Chow group of the fibre -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}
variable (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
local notation "D" => sectionZeroScheme hM s
local notation "ιD" => sectionZeroImmersion hM s

theorem zeroSupportCycleCap_point (δ : CycleDimensionFunction X) (k : ℤ)
    (x : X) (hx : δ.dim x = k+1) :
    zeroSupportCycleCap hM s δ k ⟨pointBasisOne X x,pointBasisOne_mem_degree δ _ x hx⟩ =
      (pointClosure X x).zeroSupportInDegree hM s δ k (by simpa only [pointClosure_generic] using hx) := by
  simp [zeroSupportCycleCap,extendPointCycles,pointBasisOne,hx]

theorem zeroSupport_closed_point_pull (x : D) :
    pullModuleSection (pointClosure X (ιD x)).inclusion M ⊤ s = 0 := by
  let W := (pointClosure D x).compClosed ιD
  have g : W.inclusion (genericPoint W.carrier) = ιD x := congrArg ιD (pointClosure_generic x)
  have e := pointClosure_kernel W
  rw [g] at e
  apply (sectionZeroIdeal_le_ker _ hM s).mp
  calc
    sectionZeroIdeal hM s = (ιD).ker := (Scheme.IdealSheafData.ker_subschemeι _).symm
    _ ≤ W.inclusion.ker := (pointClosure D x).inclusion.le_ker_comp ιD
    _ = _ := e

theorem zeroSupportComponent_of_frame (W : IntegralSubscheme X) (δ : CycleDimensionFunction X)
    (hv : pullModuleSection W.inclusion M ⊤ s = 0)
    (t : SheafOfModules.unit (D).ringCatSheaf ≅
      ((Scheme.Modules.pullback ιD).obj M : SheafOfModules (D).ringCatSheaf)) :
    zeroSupportComponent hM s W δ = 0 := by
  let j := zeroComponentLift hM s W hv
  let e : SheafOfModules.unit W.carrier.ringCatSheaf ≅
      ((Scheme.Modules.pullback W.inclusion).obj M : SheafOfModules _) :=
    (schemeUnitPullback j).symm ≪≫ (Scheme.Modules.pullback j).mapIso t ≪≫
      (Scheme.Modules.pullbackComp j ιD).app M ≪≫
      (Scheme.Modules.pullbackCongr (zeroComponentLift_fac hM s W hv)).app M
  unfold zeroSupportComponent
  rw [dite_eq_left hv]
  have z : lineBundleChowClass (δ.onClosed W.inclusion) (isRankOneSchemeModule_pullback W.inclusion hM) = 0 :=
    lineBundleChowClass_of_globalFrame _ e
  rw [z,map_zero]

private theorem chowCastZero {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
    (d : CycleDimensionFunction T) {i j : ℤ} (e : i = j) :
    (e ▸ (0 : ChowGroup d i)) = (0 : ChowGroup d j) := by subst j; rfl

/-- If the restricted line is trivial, applying the section intersection to any cycle from
the zero scheme is zero *on the zero scheme*, not merely zero after pushforward. A global
principal equation is an important case. -/
theorem zeroSupportCycleCap_self_of_frame (δ : CycleDimensionFunction X) (k : ℤ)
    (t : SheafOfModules.unit (D).ringCatSheaf ≅
      ((Scheme.Modules.pullback ιD).obj M : SheafOfModules (D).ringCatSheaf)) :
    (zeroSupportCycleCap hM s δ k).comp (closedGradedPush ιD δ (k+1)) = 0 := by
  apply degreeHom_ext_on_points
  intro x hx
  have hy : δ.dim (ιD x) = k+1 := hx
  have hbc : closedGradedPush ιD δ (k+1)
      ⟨pointBasisOne D x,pointBasisOne_mem_degree _ _ x hx⟩ =
        ⟨pointBasisOne X (ιD x),pointBasisOne_mem_degree _ _ _ hy⟩ := by
    apply Subtype.ext
    apply (cycleFiniteEquiv X).injective
    simp [closedGradedPush,extendGraded,cycleExtend,pointBasisOne,Finsupp.mapDomain_single]
  rw [AddMonoidHom.comp_apply,hbc,zeroSupportCycleCap_point hM s δ k (ιD x) hy]
  let W := pointClosure X (ιD x)
  have z := zeroSupportComponent_of_frame hM s W δ (zeroSupport_closed_point_pull hM s x) t
  unfold IntegralSubscheme.zeroSupportInDegree
  simp [W] at z ⊢
  rw [z]
  apply chowCastZero

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
