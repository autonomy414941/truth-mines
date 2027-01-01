/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedProjectiveCylinder

/-! # Capping an arbitrary projective cylinder cycle by the marked rational section -/

open _root_.AlgebraicGeometry CategoryTheory Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]

private theorem relative_ideal_compatible (b : Bool) {r : ℕ} (hX : PureFieldDimension s r)
    (δ : CycleDimensionFunction (overScheme K s)) (hδ : δ = .ofField (first K s ≫ toBase K))
    (k : ℤ) (hk : k = r) (a : degreeCycles δ (k+1))
    (ha : a.val = fundamentalCycle (overScheme K s)) (z : degreeCycles δ k)
    (hz : z.val = cycleExtend ⟨marked K s b,(marked K s b).isClosedEmbedding.injective⟩ (fundamentalCycle X)) :
    lineBundleCapCycles δ k (isRankOneSchemeModule_pullback (first K s) (originIdealModule_rankOne K b)) a =
      -(QuotientAddGroup.mk' _ z) := by
  subst δ
  exact relative_ideal_fundamental K s b hX k hk a ha z hz

private theorem normalize_closed (b : Bool) {Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Y]
    (i : Y ⟶ X) [IsClosedImmersion i] {r : ℕ} (hr : PureFieldDimension (i ≫ s) r)
    (k : ℤ) (hk : k = r) (a : degreeCycles (.ofField (projection K s ≫ s)) (k+1))
    (ha : a.val = cycleExtend ⟨overMap K s i,(overMap K s i).isClosedEmbedding.injective⟩
      (fundamentalCycle (overScheme K (i ≫ s))))
    (z : degreeCycles (.ofField (projection K s ≫ s)) k)
    (hz : z.val = cycleExtend ⟨overMap K s i,(overMap K s i).isClosedEmbedding.injective⟩
      (cycleExtend ⟨marked K (i ≫ s) b,(marked K (i ≫ s) b).isClosedEmbedding.injective⟩ (fundamentalCycle Y))) :
    lineBundleCapCycles (.ofField (projection K s ≫ s)) k
      (isRankOneSchemeModule_pullback (first K s) (originIdealModule_rankOne K b)) a =
      -(QuotientAddGroup.mk' _ z) := by
  let l := overMap K s i
  let e : overScheme K (i ≫ s) ↪ overScheme K s := ⟨l,l.isClosedEmbedding.injective⟩
  let m := marked K (i ≫ s) b
  let t := projection K s ≫ s
  let δ := CycleDimensionFunction.ofField t
  let ε := δ.onClosed l
  let A := restrictGraded ε δ (k+1) e (fun _ ↦ rfl) a
  let Z := restrictGraded ε δ k e (fun _ ↦ rfl) z
  have hA : A.val = fundamentalCycle (overScheme K (i ≫ s)) := by
    change cycleRestrict e a.val = _
    rw [ha,cycleRestrict_extend]
  have hZ : Z.val = cycleExtend (X := Y) (Y := overScheme K (i ≫ s)) ⟨m,m.isClosedEmbedding.injective⟩ (fundamentalCycle Y) := by
    change cycleRestrict e z.val = _
    rw [hz,cycleRestrict_extend]
  have ea : a = closedGradedPush l δ (k+1) A := Subtype.ext (ha.trans (congrArg (cycleExtend e) hA.symm))
  have ez : z = closedGradedPush l δ k Z := Subtype.ext (hz.trans (congrArg (cycleExtend e) hZ.symm))
  have hε : ε = .ofField (first K (i ≫ s) ≫ toBase K) := by
    change (CycleDimensionFunction.ofField t).onClosed l = _
    rw [ofField_onClosed]
    apply ofField_congr
    change overMap K s i ≫ projection K s ≫ s = first K (i ≫ s) ≫ toBase K
    rw [← Category.assoc,overMap_projection,Category.assoc]
    exact pullback.condition.symm
  let hM := originIdealModule_rankOne K b
  let hh := isRankOneSchemeModule_pullback (first K s) hM
  let I := (Scheme.Modules.pullbackComp l (first K s)).app (originIdealModule K b) ≪≫
    (Scheme.Modules.pullbackCongr (overMap_first K s i)).app (originIdealModule K b)
  have hclass := relative_ideal_compatible (i ≫ s) b hr ε hε k hk A hA Z hZ
  rw [ea,ez,lineBundleCapCycles_closedGradedPush]
  rw [lineBundleCapCycles_iso ε k I (isRankOneSchemeModule_pullback l hh)
    (isRankOneSchemeModule_pullback (first K (i ≫ s)) hM),hclass,map_neg]
  rfl

/-- Each cylinder over a point closure is cut by the marked ideal with
coefficient minus one. The ambient base need not be reduced or equidimensional. -/
theorem normalize_point (b : Bool) (k : ℤ) (x : X) (hx : (CycleDimensionFunction.ofField s).dim x = k)
    (a : degreeCycles (.ofField (projection K s ≫ s)) (k+1))
    (ha : a.val = fiberPullCycle (projection K s) (pointBasisOne X x))
    (z : degreeCycles (.ofField (projection K s ≫ s)) k)
    (hz : z.val = cycleExtend ⟨marked K s b,(marked K s b).isClosedEmbedding.injective⟩ (pointBasisOne X x)) :
    lineBundleCapCycles (.ofField (projection K s ≫ s)) k
      (isRankOneSchemeModule_pullback (first K s) (originIdealModule_rankOne K b)) a =
      -(QuotientAddGroup.mk' _ z) := by
  let W := pointClosure X x
  let i := W.inclusion
  let g := i ≫ s
  have hg : (CycleDimensionFunction.ofField g).dim (genericPoint W.carrier) = k := by
    change (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim _ = _
    rw [← ofField_onClosed W.inclusion s]
    change (CycleDimensionFunction.ofField s).dim ((pointClosure X x).inclusion (genericPoint _)) = _
    rwa [pointClosure_generic]
  have hk : k = (k.toNat : ℤ) := by
    change ((pointTranscendenceDegree s x).toNat : ℤ) = k at hx
    omega
  have hp : PureFieldDimension g k.toNat := by
    intro η
    have eη : η.val = genericPoint W.carrier := by simpa [genericPoints_eq_singleton] using η.prop
    rw [eη,hg,hk.symm]
  have hpt : cycleExtend (X := W.carrier) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle W.carrier) = pointBasisOne X x := by
    rw [fundamentalCycle_eq_pointBasisOne,cycleExtend_pointBasisOne]
    exact congrArg (pointBasisOne X) (pointClosure_generic x)
  apply normalize_closed s b i hp k hk a _ z _
  · rw [ha,← hpt,fiberPullCycle_closed_square (overMap_cartesian K s i),fiberPullCycle_fundamental]
  · rw [hz,← hpt,Closed.marked_cycleExtend K s i b]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
