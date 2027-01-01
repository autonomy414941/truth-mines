/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorDescentLeft
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorSymmetry
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowLocalization

/-! # The integral exterior product on Chow groups over a field

The degree-adding exterior product is bilinear on the actual Chow quotients.
On integral closed subschemes it is the full scheme-theoretic fundamental
cycle of their product, with local lengths at all components. There is no
perfectness, separability, geometric integrality, smoothness or projectivity
assumption. This is not the intersection product on one scheme.

References: Fulton, *Intersection Theory*, §1.10; Stacks Project, Tags 0FBV and 0EPH.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]

/-- Full principal divisors in the second argument give genuine rational
equivalences, by transport along the scheme interchange isomorphism. -/
theorem exterior_divisor_preserves_right (i j : ℤ) (a : degreeCycles (.ofField f) i) (W : IntegralSubscheme Y)
    (hw : (CycleDimensionFunction.ofField g).dim (W.inclusion (genericPoint W.carrier)) = j+1)
    (q : W.carrier.functionField) (hq : q ≠ 0) :
    exteriorCycle f g a.val (W.divisor q) ∈ relationCycles (.ofField (pullback.fst f g ≫ f)) (i+j) := by
  let s := (pullbackSymmetry g f).hom
  let := noetherian_of_immersion s
  let h := pullback.fst f g ≫ f
  let h' := pullback.fst g f ≫ g
  have he : s ≫ h = h' := by
    rw [show s ≫ h = (s ≫ pullback.fst f g) ≫ f from (Category.assoc ..).symm,
      pullbackSymmetry_hom_comp_fst,← pullback.condition]
  have hδ : (CycleDimensionFunction.ofField h).onClosed s = .ofField h' := (ofField_onClosed s h).trans (ofField_congr he)
  have ht := exterior_divisor_preserves_left g f j i W hw q hq a
  rw [add_comm j i] at ht
  have hpush := relationCycles_closed s (.ofField h') (.ofField h) (i+j) hδ _ ht
  exact (exteriorCycle_swap g f (W.divisor q) a.val) ▸ hpush

/-- Multiplication by a fixed integral cycle, already passed to Chow on the right. -/
def exteriorRightLift (i j : ℤ) (a : degreeCycles (.ofField f) i) :
    ChowGroup (.ofField g) j →+ ChowGroup (.ofField (pullback.fst f g ≫ f)) (i+j) :=
  ChowGroup.lift _ _ ((QuotientAddGroup.mk' _).comp (gradedExteriorCycle f g i j a)) (by
    intro W hw q hq
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact (mem_relationCycles_iff _ _ _).mp (exterior_divisor_preserves_right f g i j a W hw q hq))

/-- The first descent, bundled additively in both variables. -/
def exteriorRightHom (i j : ℤ) :
    degreeCycles (.ofField f) i →+ ChowGroup (.ofField g) j →+
      ChowGroup (.ofField (pullback.fst f g ≫ f)) (i+j) where
  toFun := exteriorRightLift f g i j
  map_zero' := by
    apply ChowGroup.hom_ext
    intro b
    change QuotientAddGroup.mk' _ (gradedExteriorCycle f g i j 0 b) = 0
    simp
  map_add' a a' := by
    apply ChowGroup.hom_ext
    intro b
    change QuotientAddGroup.mk' _ (gradedExteriorCycle f g i j (a+a') b) =
      QuotientAddGroup.mk' _ (gradedExteriorCycle f g i j a b) + QuotientAddGroup.mk' _ (gradedExteriorCycle f g i j a' b)
    simp

/-- The integral, degree-adding exterior product of actual Chow groups. -/
def chowExterior (i j : ℤ) : ChowGroup (.ofField f) i →+ ChowGroup (.ofField g) j →+
    ChowGroup (.ofField (pullback.fst f g ≫ f)) (i+j) :=
  ChowGroup.lift _ _ (exteriorRightHom f g i j) (by
    intro W hw q hq
    apply ChowGroup.hom_ext
    intro b
    change QuotientAddGroup.mk' _ (gradedExteriorCycle f g i j (W.divisorInDegree _ i hw q) b) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact (mem_relationCycles_iff _ _ _).mp (exterior_divisor_preserves_left f g i j W hw q hq b))

/-- On cycle representatives, the product is exactly the class of the
previously defined scheme-theoretic exterior cycle. -/
@[simp] theorem chowExterior_mk (i j : ℤ) (a : degreeCycles (.ofField f) i) (b : degreeCycles (.ofField g) j) :
    chowExterior f g i j (QuotientAddGroup.mk' _ a) (QuotientAddGroup.mk' _ b) =
      QuotientAddGroup.mk' _ (gradedExteriorCycle f g i j a b) := rfl

open scoped TensorProduct

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] in
/-- Stacks, Tag 0FBV, in its integral tensor-product form. For finite type
schemes over an arbitrary field the Noetherian instances on both factors
and their product are constructed, not supplied by the caller. -/
def chowExteriorTensor [QuasiCompact f] [QuasiCompact g] (i j : ℤ) :
    letI := noetherianOverField f
    letI := noetherianOverField g
    letI := noetherianOverField (pullback.fst f g ≫ f)
    (ChowGroup (.ofField f) i ⊗[ℤ] ChowGroup (.ofField g) j) →ₗ[ℤ]
      ChowGroup (.ofField (pullback.fst f g ≫ f)) (i+j) := by
  let := noetherianOverField f
  let := noetherianOverField g
  let := noetherianOverField (pullback.fst f g ≫ f)
  exact TensorProduct.lift (LinearMap.mk₂ ℤ (fun a b ↦ chowExterior f g i j a b)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))

@[simp] theorem chowExteriorTensor_tmul [QuasiCompact f] [QuasiCompact g] (i j : ℤ)
    (a : ChowGroup (.ofField f) i) (b : ChowGroup (.ofField g) j) :
    chowExteriorTensor f g i j (a ⊗ₜ[ℤ] b) = chowExterior f g i j a b := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
