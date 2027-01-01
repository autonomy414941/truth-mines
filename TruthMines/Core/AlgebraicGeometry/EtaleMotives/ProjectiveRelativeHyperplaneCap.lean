/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneChern
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneLocalization

/-! # Chern normalization on the relative projective hyperplane

Both sides carry the actual generic multiplicities. In particular the finite
type base need not be reduced or geometrically integral. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable (ι k : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field k]



theorem hyperplane_ambient_dimension (η : genericPoints (scheme (Option ι) k)) :
    (CycleDimensionFunction.ofField (projection (Option ι) k)).dim η.val = ((Fintype.card ι-1 : ℕ) : ℤ)+1 := by
  have h := pureFieldDimension (Option ι) k η
  rw [h]
  have := Fintype.card_pos (α := ι)
  simp only [Fintype.card_option]
  omega

def ambientFundamentalGraded : degreeCycles (.ofField (projection (Option ι) k)) (((Fintype.card ι-1 : ℕ) : ℤ)+1) :=
  ⟨fundamentalCycle _, fundamentalCycle_mem_of_genericDegree _ _ (hyperplane_ambient_dimension ι k)⟩

def hyperplaneFundamentalGraded : degreeCycles (.ofField (projection (Option ι) k)) ((Fintype.card ι-1 : ℕ) : ℤ) :=
  let i := hyperplane ι k
  let δ := CycleDimensionFunction.ofField (projection (Option ι) k)
  let c : degreeCycles (δ.onClosed i) ((Fintype.card ι-1 : ℕ) : ℤ) := ⟨fundamentalCycle _, by
    rw [ofField_onClosed,ofField_congr (hyperplane_projection ι k)]
    exact fundamentalCycle_mem_of_genericDegree _ _ (pureFieldDimension ι k)⟩
  closedGradedPush i δ _ c

theorem positive_hyperplane_cap :
    lineBundleCapCycles (.ofField (projection (Option ι) k)) ((Fintype.card ι-1 : ℕ) : ℤ)
      (twistOne_rankOne (Option ι) k) (ambientFundamentalGraded ι k) = QuotientAddGroup.mk' _ (hyperplaneFundamentalGraded ι k) :=
  cap_hyperplane_fundamental ι k _ (hyperplane_ambient_dimension ι k ⟨genericPoint _,by rw [genericPoints_eq_singleton]; rfl⟩) _ rfl _ rfl

variable {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- Over every pure-dimensional base (including nonreduced bases), the
positive tautological quotient line meets the projective fundamental
cycle in the relative hyperplane, with its intrinsic multiplicities. -/
theorem relative_hyperplane_cap {r : ℕ} (hs : PureFieldDimension s r) :
    let f := pullback.fst (projection (Option ι) k) s
    let t := f ≫ projection (Option ι) k
    let δ := CycleDimensionFunction.ofField t
    let i := overHyperplane ι k s
    letI := noetherianOverField t
    letI := noetherian_of_immersion i
    ∀ (p : ℤ) (_ : p = ((Fintype.card ι-1 : ℕ) : ℤ)+r),
    ∀ (a : degreeCycles δ (p+1)) (_ : a.val = fundamentalCycle _),
    ∀ (b : degreeCycles δ p) (_ : b.val = cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle _)),
    lineBundleCapCycles δ p (isRankOneSchemeModule_pullback f (twistOne_rankOne (Option ι) k)) a =
      QuotientAddGroup.mk' _ b := by
  dsimp only
  intro p hp
  subst p
  intro a ha b hb
  let f := pullback.fst (projection (Option ι) k) s
  have := noetherianOverField (f ≫ projection (Option ι) k)
  have := noetherian_of_immersion (overHyperplane ι k s)
  have hr : FibersOfPureDimension f r :=
    ChowPush.pureDimension_of_cartesian (IsPullback.of_hasPullback (projection (Option ι) k) s).flip
      (fibersOfPureDimension_fieldStructure s hs)
  have H := DFunLike.congr_fun (ChowPush.flat_lineBundleCapCycles f (projection (Option ι) k) hr
    ((Fintype.card ι-1 : ℕ) : ℤ) (twistOne_rankOne (Option ι) k)) (ambientFundamentalGraded ι k)
  simp only [AddMonoidHom.comp_apply] at H
  convert H using 1
  · apply congrArg _
    apply Subtype.ext
    exact ha.trans (fiberPullCycle_fundamental f).symm
  · rw [positive_hyperplane_cap,fieldFlatChowPull_mk]
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    rw [hb]
    change _ = fiberPullCycle f (cycleExtend _ (fundamentalCycle (scheme ι k)))
    rw [fiberPullCycle_closed_square (overHyperplane_cartesian ι k s).flip,fiberPullCycle_fundamental]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
