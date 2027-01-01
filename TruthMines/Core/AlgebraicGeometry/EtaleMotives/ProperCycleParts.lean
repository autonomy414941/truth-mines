/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalPartFunctoriality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCycleRestriction
/-! # Proper push of the homogeneous parts of integral cycles -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
open ProjectiveSpace
universe u
variable {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- A component of dimension n can only contribute to the component of
dimension n in Mathlib's multiplicity-sensitive direct image. -/
theorem gradedPush_dimensionPart (f : X ⟶ Y) [QuasiCompact f]
    (δ : CycleDimensionFunction X) (ε : CycleDimensionFunction Y) (p : ℤ) (a : AlgebraicCycle X ℤ) :
    gradedPush f δ ε p (cycleDimensionPart δ p a) = cycleDimensionPart ε p (nativePushHom f δ.dim ε.dim a) := by
  classical
  apply Subtype.ext
  ext y
  change (∑ᶠ x ∈ f ⁻¹' {y}, (cycleDimensionPart δ p a).val x * (AlgebraicCycle.mapCoeff f δ.dim ε.dim x : ℤ)) = _
  rw [cycleDimensionPart_apply]
  by_cases h : ε.dim y = p
  · rw [ite_eq_left h]
    change _ = ∑ᶠ x ∈ f ⁻¹' {y}, a x * (AlgebraicCycle.mapCoeff f δ.dim ε.dim x : ℤ)
    rw [←finsum_set_coe_eq_finsum_mem,←finsum_set_coe_eq_finsum_mem]
    apply finsum_congr
    intro x
    have ex : f x.val = y := x.prop
    by_cases hx : δ.dim x.val = p
    · simp [cycleDimensionPart_apply,hx]
    · have hn : δ.dim x.val ≠ ε.dim (f x.val) := by rwa [ex,h]
      simp [cycleDimensionPart_apply,hx,AlgebraicCycle.mapCoeff,hn]
  · rw [ite_eq_right h,←finsum_set_coe_eq_finsum_mem]
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    have ex : f x.val = y := x.prop
    by_cases hx : δ.dim x.val = p
    · have hn : p ≠ ε.dim (f x.val) := by rw [ex]; exact Ne.symm h
      simp [cycleDimensionPart_apply,hx,AlgebraicCycle.mapCoeff,hn]
    · simp [cycleDimensionPart_apply,hx]

variable {K : Type u} [Field K]
theorem push_fundamentalFamily_of_cycle (f : X ⟶ Y) [IsProper f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
    (t : X ⟶ Spec (.of K)) [LocallyOfFiniteType t] [QuasiCompact t] (e : f ≫ s = t)
    (c d : ℕ) (h : c • overPush f s (fundamentalCycle X) = d • fundamentalCycle Y) :
    c • Graded.push f s t e (fieldFundamentalFamily t) = d • fieldFundamentalFamily s := by
  subst t
  funext p
  let H := QuotientAddGroup.mk' (rationalEquivalences (CycleDimensionFunction.ofField s) p)
  change c • H (gradedPush f (.ofField (f ≫ s)) (.ofField s) p
    (cycleDimensionPart (.ofField (f ≫ s)) p (fundamentalCycle X))) = d • H (cycleDimensionPart (.ofField s) p (fundamentalCycle Y))
  rw [gradedPush_dimensionPart]
  change c • H (cycleDimensionPart (.ofField s) p (overPush f s (fundamentalCycle X))) = _
  rw [←map_nsmul,←map_nsmul,h,map_nsmul,map_nsmul]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
end
