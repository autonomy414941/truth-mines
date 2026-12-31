/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineVerticalCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatFundamentalCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCapProjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFlatChowSquare

/-! # The flat projection formula for capping with an invertible sheaf

For an arbitrary flat map of pure relative dimension, the first Chow cap
commutes with flat inverse image in every degree. Flat fibres may have
nilpotents, nontrivial generic multiplicities, and several components.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {k : Type u} [Field k] {X T : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The cycle cap depends only on the isomorphism class of the invertible sheaf. -/
theorem lineBundleCapCycles_iso (δ : CycleDimensionFunction X) (p : ℤ) {M N : X.Modules}
    (e : M ≅ N) (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    lineBundleCapCycles δ p hM = lineBundleCapCycles δ p hN := by
  apply degreeHom_ext_on_points
  intro x hx
  rw [lineBundleCapCycles_point δ p x hx,lineBundleCapCycles_point δ p x hx]
  let W := pointClosure X x
  let δW := δ.onClosed W.inclusion
  let i := (Scheme.Modules.pullback W.inclusion).mapIso e
  have h : δW.dim (genericPoint W.carrier)-1 = p := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = _
    rw [pointClosure_generic,hx]; omega
  change closedChowPush W.inclusion δ p (h ▸ lineBundleChowClass δW (isRankOneSchemeModule_pullback W.inclusion hM)) =
    closedChowPush W.inclusion δ p (h ▸ lineBundleChowClass δW (isRankOneSchemeModule_pullback W.inclusion hN))
  rw [← lineBundleChowClass_iso δW i (isRankOneSchemeModule_pullback W.inclusion hM)]

/-- Stacks Project, Lemma 42.26.2, over every field and for every cycle:
the first Chern cap of the actual pulled line bundle is the flat pullback
of the cap, with the usual relative-dimension shift on Chow groups. -/
theorem flat_lineBundleCapCycles (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j]
    [_root_.AlgebraicGeometry.Flat j] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    (lineBundleCapCycles (.ofField (j ≫ s)) (p+r) (isRankOneSchemeModule_pullback j hM)).comp
      (fiberPullGradedCompatible j s (j ≫ s) rfl hr (p+1) ((p+r)+1) (by omega)) =
      (fieldFlatChowPull j s (j ≫ s) rfl hr p (p+r) rfl).comp (lineBundleCapCycles (.ofField s) p hM) := by
  apply degreeHom_ext_on_points
  intro x hx
  let W := pointClosure X x
  let i := W.inclusion
  let l := pullback.fst j i
  let g := pullback.snd j i
  let sq := IsPullback.of_hasPullback j i
  let t := l ≫ j ≫ s
  let sW := i ≫ s
  let : _root_.AlgebraicGeometry.IsNoetherian (pullback j i) := noetherian_of_immersion l
  have eg : g ≫ sW = t := by rw [← Category.assoc,← pullback.condition]; rfl
  have hr' : FibersOfPureDimension g r := pureDimension_of_cartesian sq hr
  have hw : (CycleDimensionFunction.ofField sW).dim (genericPoint W.carrier) = p+1 := by
    change (CycleDimensionFunction.ofField (i ≫ s)).dim _ = _
    rw [← ofField_onClosed i s]
    change (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier)) = _
    rwa [pointClosure_generic]
  let hN := isRankOneSchemeModule_pullback j hM
  let hP := isRankOneSchemeModule_pullback i hM
  let a : degreeCycles (.ofField s) (p+1) := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩
  let b : degreeCycles (.ofField sW) (p+1) :=
    ⟨pointBasisOne W.carrier (genericPoint W.carrier),pointBasisOne_mem_degree _ _ _ hw⟩
  let v := fiberPullGradedCompatible g sW t eg hr' (p+1) ((p+r)+1) (by omega) b
  let c : ChowGroup (.ofField sW) p :=
    (show (CycleDimensionFunction.ofField sW).dim (genericPoint W.carrier)-1 = p by omega) ▸
      lineBundleChowClass (.ofField sW) hP
  have eb : nativePushHom i (CycleDimensionFunction.ofField sW).dim
      (CycleDimensionFunction.ofField s).dim b.val = a.val := by
    change AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim
      (CycleDimensionFunction.ofField s).dim (pointBasisOne W.carrier (genericPoint W.carrier)) = pointBasisOne X x
    rw [← ofField_onClosed i s]
    refine (closedCyclePush_eq_extend i (CycleDimensionFunction.ofField s).dim _).trans ?_
    rw [cycleExtend_pointBasisOne]
    exact congrArg (pointBasisOne X) (pointClosure_generic x)
  have ev : gradedPush l (.ofField t) (.ofField (j ≫ s)) ((p+r)+1) v =
      fiberPullGradedCompatible j s (j ≫ s) rfl hr (p+1) ((p+r)+1) (by omega) a := by
    apply Subtype.ext
    exact (properFlat_cycle_square sq s b.val).trans (congrArg (fiberPullCycle j) eb)
  let e : (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback j).obj M) ≅
          (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback i).obj M) :=
    (Scheme.Modules.pullbackComp l j).app M ≪≫ (Scheme.Modules.pullbackCongr sq.w).app M ≪≫
      ((Scheme.Modules.pullbackComp g i).app M).symm
  have ep := DFunLike.congr_fun (proper_lineBundleCapCycles l (j ≫ s) (p+r) hN) v
  have ef := flat_fundamental_lineBundleCap g sW t eg hr' p hw hP
  have es := DFunLike.congr_fun (properFlat_chow_square sq s hr p) c
  have ei := lineBundleCapCycles_iso (.ofField t) (p+r) e
    (isRankOneSchemeModule_pullback l hN) (isRankOneSchemeModule_pullback g hP)
  change lineBundleCapCycles (.ofField (j ≫ s)) (p+r) hN
      (fiberPullGradedCompatible j s (j ≫ s) rfl hr (p+1) ((p+r)+1) _ a) =
    fieldFlatChowPull j s (j ≫ s) rfl hr p (p+r) rfl (lineBundleCapCycles (.ofField s) p hM a)
  rw [← ev]
  change properChowPush l (j ≫ s) (p+r)
      (lineBundleCapCycles (.ofField t) (p+r) (isRankOneSchemeModule_pullback l hN) v) =
    lineBundleCapCycles (.ofField (j ≫ s)) (p+r) hN
      (gradedPush l (.ofField t) (.ofField (j ≫ s)) ((p+r)+1) v) at ep
  rw [← ep,ei,field_cap_point s p hM x hx]
  rw [show lineBundleCapCycles (.ofField t) (p+r) (isRankOneSchemeModule_pullback g hP) v =
    fieldFlatChowPull g sW t eg hr' p (p+r) rfl c from ef]
  exact es

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
