/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.MarkedLineCap

/-! # Chern normalization of the projective cylinder over a pure-dimensional base -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K]

theorem generic_dimension_one :
    (CycleDimensionFunction.ofField (toBase K)).dim (genericPoint (lineScheme K)) = 1 := by
  change ((pointTranscendenceDegree (toBase K) _).toNat : ℤ) = 1
  rw [generic_trdeg_one]
  simp

theorem mark_dimension_zero (b : Bool) :
    (CycleDimensionFunction.ofField (toBase K)).dim (mark K b) = 0 := by
  rw [mark_dim K _ b,generic_dimension_one]; rfl

def fundamentalOne : degreeCycles (.ofField (toBase K)) 1 :=
  ⟨fundamentalCycle _, by
    rw [fundamentalCycle_eq_pointBasisOne]; apply pointBasisOne_mem_degree
    exact generic_dimension_one K⟩

def markZero (b : Bool) : degreeCycles (.ofField (toBase K)) 0 :=
  ⟨pointBasisOne _ (mark K b),pointBasisOne_mem_degree _ _ _ (mark_dimension_zero K b)⟩

private theorem cast_neg_point {T : Scheme.{u}} [AlgebraicGeometry.IsNoetherian T]
    (δ : CycleDimensionFunction T) {i j : ℤ} (e : i = j) (a : degreeCycles δ i) :
    (e ▸ (-(QuotientAddGroup.mk' _ a) : ChowGroup δ i) : ChowGroup δ j) =
      -(QuotientAddGroup.mk' _ (⟨a.val,e ▸ a.property⟩ : degreeCycles δ j)) := by
  cases e
  rfl

theorem normalized_idealCap (b : Bool) :
    lineBundleCapCycles (.ofField (toBase K)) 0 (originIdealModule_rankOne K b) (fundamentalOne K) =
      -(QuotientAddGroup.mk' _ (markZero K b)) := by
  have hi : fundamentalOne K =
      (⟨pointBasisOne _ (genericPoint _),pointBasisOne_mem_degree _ _ _ (generic_dimension_one K)⟩ :
        degreeCycles (.ofField (toBase K)) 1) := Subtype.ext (fundamentalCycle_eq_pointBasisOne _)
  rw [hi,lineBundleCapCycles_integral_fundamental _ _ (generic_dimension_one K),lineBundleChowClass_originIdeal,cast_neg_point]
  rfl

variable {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]

theorem fundamental_markSection_extend (b : Bool) :
    cycleExtend (X := baseScheme K) (Y := lineScheme K) ⟨markSection K b,(markSection K b).isClosedEmbedding.injective⟩
      (fundamentalCycle _) = pointBasisOne _ (mark K b) := by
  rw [fundamentalCycle_eq_pointBasisOne,cycleExtend_pointBasisOne]
  congr 1
  change markSection K b (genericPoint _) = mark K b
  have h : markSection K b (genericPoint _) ∈ Set.range (markSection K b) := Set.mem_range_self _
  rwa [markSection_range_singleton] at h

theorem fiberPull_mark (b : Bool) :
    fiberPullCycle (first K s) (pointBasisOne _ (mark K b)) =
      cycleExtend (X := X) (Y := overScheme K s) ⟨marked K s b,(marked K s b).isClosedEmbedding.injective⟩
        (fundamentalCycle X) := by
  rw [← fundamental_markSection_extend K b,
    fiberPullCycle_closed_square (marked_cartesian K s b),fiberPullCycle_fundamental]

/-- The equality is on genuine integral Chow groups. The pullback of the
marked-point ideal has Chern cycle the negative of the entire marked
section, with the actual generic multiplicities of the base. -/
theorem relative_ideal_fundamental (b : Bool) {r : ℕ} (hX : PureFieldDimension s r) :
    let f := first K s
    let t := f ≫ toBase K
    let δ := CycleDimensionFunction.ofField t
    let m := marked K s b
    ∀ (p : ℤ) (hp : p = r),
    ∀ (a : degreeCycles δ (p+1)) (ha : a.val = fundamentalCycle (overScheme K s)),
    ∀ (z : degreeCycles δ p) (hz : z.val = cycleExtend ⟨m,m.isClosedEmbedding.injective⟩ (fundamentalCycle X)),
    lineBundleCapCycles δ p (isRankOneSchemeModule_pullback f (originIdealModule_rankOne K b)) a =
      -(QuotientAddGroup.mk' _ z) := by
  dsimp only
  intro p hp
  have ep : p = 0+(r:ℤ) := by omega
  clear hp
  subst p
  intro a ha z hz
  have hr : FibersOfPureDimension (first K s) r :=
    pureDimension_of_cartesian (IsPullback.of_hasPullback (toBase K) s).flip (fibersOfPureDimension_fieldStructure s hX)
  have h := DFunLike.congr_fun (flat_lineBundleCapCycles (first K s) (toBase K) hr 0 (originIdealModule_rankOne K b)) (fundamentalOne K)
  simp only [AddMonoidHom.comp_apply,normalized_idealCap,map_neg,fieldFlatChowPull_mk] at h
  convert h using 1
  · apply congrArg _
    apply Subtype.ext
    exact ha.trans (fiberPullCycle_fundamental (first K s)).symm
  · rw [normalized_idealCap K b,map_neg,fieldFlatChowPull_mk]
    apply congrArg Neg.neg
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact hz.trans (fiberPull_mark K s b).symm

end TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine

