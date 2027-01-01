/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatCartierComponents
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalChowCap

/-! # Intersecting the fundamental cycle after a flat pullback

The flat source may be reducible and nonreduced. A rational frame on the
integral target, not a generic nonvanishing global section, suffices.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {k : Type u} [Field k] {T X : Scheme.{u}} [IsIntegral X]
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
variable (j : T ⟶ X) [_root_.AlgebraicGeometry.Flat j]
local instance : Fintype (genericPoints T) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
private theorem componentCartierWeil_mem (δ : CycleDimensionFunction T) (p : ℤ) (η : genericPoints T)
    (hd : δ.dim η.val = p+1) (D : cartierDivisors X) :
    componentCartierWeil j η D ∈ degreeCycles δ p := by
  let W := pointClosure T η.val
  let δW := δ.onClosed W.inclusion
  have hdim : δW.dim (genericPoint W.carrier)-1 = p := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = p
    rw [pointClosure_generic,hd]; omega
  have hm := cartierWeilCycle_mem W.carrier δW
    (pullCartierDivisor (W.inclusion ≫ j) (flat_component_generic j η) D)
  rw [hdim] at hm
  exact (closedGradedPush W.inclusion δ p ⟨_,hm⟩).2

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
private theorem cap_componentCartierFrame (δ : CycleDimensionFunction T) (p : ℤ) (η : genericPoints T)
    (hd : δ.dim η.val = p+1) {M : X.Modules} (hM : IsRankOneSchemeModule M) (a : RationalFrame M) :
    (pointClosure T η.val).capLineBundle δ p (by simpa only [pointClosure_generic] using hd)
      (isRankOneSchemeModule_pullback j hM) =
    QuotientAddGroup.mk' (rationalEquivalences δ p)
      ⟨componentCartierWeil j η (frameSectionCartier hM a),
        componentCartierWeil_mem j δ p η hd _⟩ := by
  let W := pointClosure T η.val
  let i := W.inclusion
  let g := i ≫ j
  let δW := δ.onClosed i
  let hN := isRankOneSchemeModule_pullback j hM
  let hP := isRankOneSchemeModule_pullback i hN
  let hQ := isRankOneSchemeModule_pullback g hM
  let b := pointFrame hQ (genericPoint W.carrier)
  let D := frameSectionCartier hM a
  let E := pullCartierDivisor g (flat_component_generic j η) D
  have hp : p = δW.dim (genericPoint W.carrier)-1 := by
    change p = δ.dim (W.inclusion (genericPoint W.carrier))-1
    rw [pointClosure_generic,hd]; omega
  subst p
  have hclass : lineBundleChowClass δW hP = cartierChow W.carrier δW (.ofMul E) := by
    have e : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback j).obj M) ≅
        (Scheme.Modules.pullback g).obj M := (Scheme.Modules.pullbackComp i j).app M
    rw [← lineBundleChowClass_iso δW e hP,lineBundleChowClass_eq_frame δW hQ b]
    dsimp only [E,D]
    rw [pullCartierDivisor_frame g _ hM a b,cartierChow_mul_principal]
  change closedChowPush i δ _ (lineBundleChowClass δW hP) = _
  rw [hclass]
  rfl

variable [LocallyOfFiniteType j] [QuasiCompact j]

/-- A homogeneous representative of the pulled first class, valid without
irreducibility or reducedness on the source. -/
theorem flat_fundamental_lineBundleCap (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : j ≫ s = t)
    {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ)
    (hx : (CycleDimensionFunction.ofField s).dim (genericPoint X) = p+1)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    lineBundleCapCycles (.ofField t) (p+r) (isRankOneSchemeModule_pullback j hM)
      (fiberPullGradedCompatible j s t e hr (p+1) ((p+r)+1) (by omega)
        ⟨pointBasisOne X (genericPoint X),pointBasisOne_mem_degree _ _ _ hx⟩) =
      fieldFlatChowPull j s t e hr p (p+r) rfl
        ((show (CycleDimensionFunction.ofField s).dim (genericPoint X)-1 = p by omega) ▸
          lineBundleChowClass (.ofField s) hM) := by
  let δ := CycleDimensionFunction.ofField t
  let ε := CycleDimensionFunction.ofField s
  let f := pointFrame hM (genericPoint X)
  let D := frameSectionCartier hM f
  let q := QuotientAddGroup.mk' (rationalEquivalences δ (p+r))
  let hM' := isRankOneSchemeModule_pullback j hM
  have hp (η : genericPoints T) : δ.dim η.val = (p+r)+1 := by
    change (CycleDimensionFunction.ofField t).dim η.val = _
    rw [← ofField_congr e,pureFieldDimension_flat_integral j s hr η,Nat.cast_add]
    change (CycleDimensionFunction.ofField s).dim (genericPoint X) + _ = _
    rw [hx]; omega
  let u (η : genericPoints T) : degreeCycles δ ((p+r)+1) :=
    ⟨pointBasisOne T η.val,pointBasisOne_mem_degree δ _ _ (hp η)⟩
  let v (η : genericPoints T) : degreeCycles δ (p+r) :=
    ⟨componentCartierWeil j η D,componentCartierWeil_mem j δ _ η (hp η) D⟩
  let c : degreeCycles ε (p+1) :=
    ⟨pointBasisOne X (genericPoint X),pointBasisOne_mem_degree _ _ _ hx⟩
  have hy : fiberPullGradedCompatible j s t e hr (p+1) ((p+r)+1) (by omega) c =
      ∑ η : genericPoints T, (genericMultiplicity T η.val : ℤ) • u η := by
    apply Subtype.ext
    change fiberPullCycle j (pointBasisOne X (genericPoint X)) = (degreeCycles δ ((p+r)+1)).subtype _
    rw [← fundamentalCycle_eq_pointBasisOne X,fiberPullCycle_fundamental]
    simp only [map_sum,map_zsmul]; exact fundamentalCycle_eq_sum_pointBasisOne
  have hd : ε.dim (genericPoint X)-1 = p := by change ε.dim _ = p+1 at hx; omega
  let d : degreeCycles ε p := ⟨cartierWeilCycle X D, hd ▸ cartierWeilCycle_mem X ε D⟩
  have class_d : (hd ▸ lineBundleChowClass ε hM) = QuotientAddGroup.mk' _ d := by
    rw [lineBundleChowClass_eq_frame ε hM f]
    subst p
    rfl
  have hz : fiberPullGradedCompatible j s t e hr p (p+r) rfl d =
      ∑ η : genericPoints T, (genericMultiplicity T η.val : ℤ) • v η := by
    apply Subtype.ext
    change fiberPullCycle j (cartierWeilCycle X D) = (degreeCycles δ (p+r)).subtype _
    simp only [map_sum,map_zsmul]
    exact flat_cartierWeil_components j s hr D
  change lineBundleCapCycles δ (p+r) hM' (fiberPullGradedCompatible j s t e hr (p+1) ((p+r)+1) _ c) =
    fieldFlatChowPull j s t e hr p (p+r) rfl (hd ▸ _)
  rw [hy,class_d,fieldFlatChowPull_mk,hz,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro η _
  rw [map_zsmul,map_zsmul]
  apply congrArg (fun x : ChowGroup δ (p+r) ↦ (genericMultiplicity T η.val : ℤ) • x)
  exact (lineBundleCapCycles_point δ (p+r) η.val (hp η) hM').trans
    (cap_componentCartierFrame j δ (p+r) η (hp η) hM f)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
