/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExpectedZeroLine
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernLineNormalization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSectionZeroIdeal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineVerticalCycle
/-! # Fundamental Chow components under genuine flat and closed morphisms -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Relative ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section DimensionPart
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

theorem closedGradedPush_dimensionPart (i : X ⟶ Y) [IsClosedImmersion i]
    (δ : CycleDimensionFunction Y) (k : ℤ) (a : AlgebraicCycle X ℤ) :
    closedGradedPush i δ k (cycleDimensionPart (δ.onClosed i) k a) =
      cycleDimensionPart δ k (cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ a) := by
  let e : X ↪ Y := ⟨i,i.isClosedEmbedding.injective⟩
  apply Subtype.ext
  ext y
  change cycleExtend e _ y = _
  rw [cycleDimensionPart_apply]
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x,rfl⟩ := hy
    change cycleExtend e _ (e x) = (if δ.dim (i x) = k then cycleExtend e a (e x) else 0)
    rw [cycleExtend_apply_image (X:=X) (Y:=Y) e _ x,cycleExtend_apply_image (X:=X) (Y:=Y) e a x,cycleDimensionPart_apply]; rfl
  · rw [cycleExtend_apply_outside e _ hy,cycleExtend_apply_outside e a hy,ite_self]

theorem fiberPullGraded_dimensionPart (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension j r)
    (k : ℤ) (a : AlgebraicCycle Y ℤ) :
    fiberPullGraded j s hr k (cycleDimensionPart (.ofField s) k a) =
      cycleDimensionPart (.ofField (j ≫ s)) (k+r) (fiberPullCycle j a) := by
  apply Subtype.ext
  ext x
  change fiberPullCycle j _ x = _
  rw [fiberPullCycle_at,cycleDimensionPart_apply,cycleDimensionPart_apply,fiberPullCycle_at]
  by_cases hz : fiberPointCycle j (j x) x=0
  · simp [hz]
  · let n := (CycleDimensionFunction.ofField s).dim (j x)
    have hh := fiberPullCycle_mem_degree j s hr n ⟨pointBasisOne Y (j x),pointBasisOne_mem_degree _ n _ rfl⟩
    change fiberPullCycle j (pointBasisOne Y (j x)) ∈ _ at hh
    rw [fiberPullCycle_pointBasisOne] at hh
    have hx := (mem_degreeCycles _ _ _).mp hh x hz
    change (CycleDimensionFunction.ofField (j ≫ s)).dim x=n+r at hx
    rw [hx]
    change (if n=k then a (j x) else 0) * _ = (if n+(r:ℤ)=k+r then _ else _)
    by_cases e : n=k <;> simp [e]

end DimensionPart

def fieldFundamentalFamily (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] : fieldChowFamily s :=
  letI := noetherianOverField s
  fun p ↦ QuotientAddGroup.mk (cycleDimensionPart (.ofField s) p (fundamentalCycle X))

def fieldClosedFundamentalFamily (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] (I : X.IdealSheafData) :
    fieldChowFamily s :=
  letI := noetherianOverField s
  fun p ↦ QuotientAddGroup.mk (cycleDimensionPart (.ofField s) p (closedSubschemeCycle I))

theorem flatPull_fundamentalFamily (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] {r : ℕ} (hr : FibersOfPureDimension j r) :
    letI := noetherianOverField s
    letI := noetherianOverField (j ≫ s)
    Graded.pull j s (j ≫ s) rfl hr (fieldFundamentalFamily s) = fieldFundamentalFamily (j ≫ s) := by
  let := noetherianOverField s
  let := noetherianOverField (j ≫ s)
  funext p
  rw [Graded.pull_apply j s (j ≫ s) rfl hr p (p-r) (by omega)]
  have H (k : ℤ) (hp : p=k+r) : fieldFlatChowPull j s (j ≫ s) rfl hr k p hp
      (fieldFundamentalFamily s k) = fieldFundamentalFamily (j ≫ s) p := by
    subst p
    apply congrArg (QuotientAddGroup.mk' (rationalEquivalences _ _))
    exact (fiberPullGraded_dimensionPart j s hr k _).trans (by rw [fiberPullCycle_fundamental])
  exact H _ (by omega)

theorem lineChern_expectedZero (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    {E : X.Modules} (h : HasLocalFrames E 1) (v : Γ(E,⊤)) (k : ℤ)
    (hX : ∀ x, (CycleDimensionFunction.ofField s).dim x ≤ k+1)
    (hZ : letI := noetherianOverField s; ∀ z : (VectorSection.zeroIdeal h v).subscheme,
      (CycleDimensionFunction.ofField s).dim ((VectorSection.zeroIdeal h v).subschemeι z) ≤ k)
    (hr : letI := noetherianOverField s; RegularZeroAtExpectedPoints (.ofField s) k 1 (VectorSection.zeroIdeal h v)) :
    letI := noetherianOverField s
    chowChernFamily E s 1 h 1 (fieldFundamentalFamily s) k =
      fieldClosedFundamentalFamily s (VectorSection.zeroIdeal h v) k := by
  let := noetherianOverField s
  let hM := (hasLocalFrames_one E).mp h
  have e := VectorSection.zeroIdeal_line h v
  rw [chowChernFamily_line E h s,e]
  apply lineBundleCapCycles_expectedZero (.ofField s) k hM v hX
  · let P := fun (I : X.IdealSheafData) ↦ ∀ z : I.subscheme, (CycleDimensionFunction.ofField s).dim (I.subschemeι z) ≤ k
    exact (congrArg P e).mp hZ
  · simpa only [e] using hr

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
