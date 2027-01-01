/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveClosedBaseChange

/-! # Capping projective pullbacks of arbitrary cycles by O(1)

The support need not be equidimensional. Each generator is transported
through its integral point closure; its fibre and hyperplane cycles retain
all their scheme-theoretic lengths. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
section
variable {A T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian T]
  (l : A ⟶ T) [IsClosedImmersion l] (δ : CycleDimensionFunction T) (p : ℤ)
  {M : T.Modules} (hM : IsRankOneSchemeModule M) {N : A.Modules} (hN : IsRankOneSchemeModule N)
  (e : (Scheme.Modules.pullback l).obj M ≅ N)

include e in
/-- A cycle-cap identity on a closed subscheme pushes to the ambient
scheme whenever its two representatives are supported on that subscheme. -/
private theorem lift_closed_cap (c c' : AlgebraicCycle A ℤ)
    (H : ∀ (a : degreeCycles (δ.onClosed l) (p+1)), a.val = c →
       ∀ (b : degreeCycles (δ.onClosed l) p), b.val = c' →
       lineBundleCapCycles (δ.onClosed l) p hN a = QuotientAddGroup.mk' _ b)
    (a : degreeCycles δ (p+1)) (b : degreeCycles δ p)
    (ha : a.val = cycleExtend (X := A) (Y := T) ⟨l,l.isClosedEmbedding.injective⟩ c)
    (hb : b.val = cycleExtend (X := A) (Y := T) ⟨l,l.isClosedEmbedding.injective⟩ c') :
    lineBundleCapCycles δ p hM a = QuotientAddGroup.mk' _ b := by
  let g : A ↪ T := ⟨l,l.isClosedEmbedding.injective⟩
  let ε := δ.onClosed l
  let a' := restrictGraded ε δ (p+1) g (fun _ ↦ rfl) a
  let b' := restrictGraded ε δ p g (fun _ ↦ rfl) b
  have hA : a'.val = c := by change cycleRestrict g a.val = _; rw [ha,cycleRestrict_extend]
  have hB : b'.val = c' := by change cycleRestrict g b.val = _; rw [hb,cycleRestrict_extend]
  have ea : a = closedGradedPush l δ (p+1) a' := Subtype.ext (ha.trans (congrArg (cycleExtend g) hA.symm))
  have eb : b = closedGradedPush l δ p b' := Subtype.ext (hb.trans (congrArg (cycleExtend g) hB.symm))
  rw [ea,eb,lineBundleCapCycles_closedGradedPush,
    ChowPush.lineBundleCapCycles_iso ε p e (isRankOneSchemeModule_pullback l hM) hN,H a' hA b' hB]
  rfl
end

variable {X : Scheme.{u}} (ι k : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field k]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
local instance noethP (I : Type u) [Fintype I] : _root_.AlgebraicGeometry.IsNoetherian (over I k s) :=
  noetherianOverField (overProjection I k s ≫ s)

/-- Formula on each point generator of the group of cycles: cutting
its projective cylinder is pushing its hyperplane cylinder. -/
theorem hyperplane_cap_point (q : ℤ) (x : X) (hx : (CycleDimensionFunction.ofField s).dim x = q)
    (p : ℤ) (hp : p = q+((Fintype.card ι-1 : ℕ) : ℤ))
    (a : degreeCycles (.ofField (overProjection (Option ι) k s ≫ s)) (p+1))
    (ha : a.val = fiberPullCycle (overProjection (Option ι) k s) (pointBasisOne X x))
    (b : degreeCycles (.ofField (overProjection (Option ι) k s ≫ s)) p)
    (hb : b.val = cycleExtend ⟨overHyperplane ι k s,(overHyperplane ι k s).isClosedEmbedding.injective⟩
      (fiberPullCycle (overProjection ι k s) (pointBasisOne X x))) :
    lineBundleCapCycles (.ofField (overProjection (Option ι) k s ≫ s)) p
      (isRankOneSchemeModule_pullback (pullback.fst (projection (Option ι) k) s) (twistOne_rankOne (Option ι) k)) a =
      QuotientAddGroup.mk' _ b := by
  let W := pointClosure X x
  let i := W.inclusion
  let g := i ≫ s
  let l := productBaseChange (projection (Option ι) k) s i
  let m := overHyperplane ι k g
  let f := pullback.fst (projection (Option ι) k) s
  let f' := pullback.fst (projection (Option ι) k) g
  let δ := CycleDimensionFunction.ofField (overProjection (Option ι) k s ≫ s)
  let hM := twistOne_rankOne (Option ι) k
  have hpure : PureFieldDimension g q.toNat := by
    intro η
    have hη : η.val = genericPoint W.carrier := by simpa [genericPoints_eq_singleton] using η.prop
    rw [hη]
    change (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim _ = _
    rw [← ofField_onClosed]
    change (CycleDimensionFunction.ofField s).dim ((pointClosure X x).inclusion (genericPoint _)) = _
    rw [pointClosure_generic,hx]
    change ((pointTranscendenceDegree s x).toNat : ℤ) = q at hx
    omega
  have hq : ((q.toNat : ℕ) : ℤ) = q := by
    change ((pointTranscendenceDegree s x).toNat : ℤ) = q at hx
    omega
  have hpt : cycleExtend (X := W.carrier) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle W.carrier) =
      pointBasisOne X x := by
    rw [fundamentalCycle_eq_pointBasisOne,cycleExtend_pointBasisOne]
    exact congrArg (pointBasisOne X) (pointClosure_generic x)
  let L := twistOne (Option ι) k
  let I := (Scheme.Modules.pullbackComp l f).app L ≪≫
    (Scheme.Modules.pullbackCongr (productBaseChange_fst (projection (Option ι) k) s i)).app L
  have hε : δ.onClosed l = .ofField (f' ≫ projection (Option ι) k) := by
    rw [ofField_onClosed]
    apply ofField_congr
    change l ≫ overProjection (Option ι) k s ≫ s = f' ≫ projection (Option ι) k
    rw [← Category.assoc,productBaseChange_snd,Category.assoc]
    exact pullback.condition.symm
  refine lift_closed_cap l δ p (isRankOneSchemeModule_pullback f hM) (isRankOneSchemeModule_pullback f' hM)
    I (fundamentalCycle _) (cycleExtend ⟨m,m.isClosedEmbedding.injective⟩ (fundamentalCycle _)) ?_ a b ?_ ?_
  · rw [hε]
    exact relative_hyperplane_cap ι k g hpure p (by omega)
  · rw [ha,← hpt,fiberPullCycle_closed_square (productBaseChange_square (projection (Option ι) k) s i),
      fiberPullCycle_fundamental]
  · rw [hb,← hpt,fiberPullCycle_closed_square (productBaseChange_square (projection ι k) s i),
      fiberPullCycle_fundamental,overHyperplane_cycleExtend]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
