/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.RationalCycleTransfer
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Rational Chow classes and the augmentation of the Čech square

All groups are scalar extensions of the geometric integral groups. The
Čech boundary uses the two actual proper projections with their common
point grading.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/-- Actual Chow groups with rational coefficients, without imposing additional relations. -/
abbrev RationalChowGroup (δ : CycleDimensionFunction X) (k : ℤ) := ℚ ⊗[ℤ] ChowGroup δ k

/-- Extension to rational coefficients of passage from cycles to their classes. -/
def ratChowQuot (δ : CycleDimensionFunction X) (k : ℤ) :
    ℚ ⊗[ℤ] degreeCycles δ k →ₗ[ℚ] RationalChowGroup δ k :=
  ratMap (QuotientAddGroup.mk' _)

theorem ratChowQuot_surjective (δ : CycleDimensionFunction X) (k : ℤ) :
    Function.Surjective (ratChowQuot δ k) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul q c =>
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
    exact ⟨q ⊗ₜ[ℤ] a,rfl⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add ..⟩

theorem ratMap_ext_one {A V : Type*} [AddCommGroup A] [AddCommGroup V] [Module ℚ V]
    {g h : ℚ ⊗[ℤ] A →ₗ[ℚ] V} (e : ∀ x : A, g (1 ⊗ₜ[ℤ] x) = h (1 ⊗ₜ[ℤ] x)) : g = h := by
  apply (LinearMap.liftBaseChangeEquiv ℚ).symm.injective
  ext x
  exact e x

variable (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)

theorem ratChowQuot_push :
    (ratChowQuot (.ofField s) k).comp (ratMap (gradedPush f (.ofField (f ≫ s)) _ k)) =
      (ratMap (properChowPush f s k)).comp (ratChowQuot (.ofField (f ≫ s)) k) :=
  ratMap_ext_one fun _ ↦ rfl

attribute [local instance] envelopeSquareNoetherian

/-- The cycle boundary on rational coefficients. -/
def ratCycleBoundary :
    ℚ ⊗[ℤ] degreeCycles (.ofField (pullback.fst f f ≫ f ≫ s)) k →ₗ[ℚ]
      ℚ ⊗[ℤ] degreeCycles (.ofField (f ≫ s)) k :=
  ratMap (gradedPush (pullback.fst f f) _ _ k) - ratMap (gradedPush (pullback.snd f f) _ _ k)

theorem ratChowQuot_boundary :
    (ratChowQuot (.ofField (f ≫ s)) k).comp (ratCycleBoundary f s k) =
      (ratMap (envelopeBoundary f s k)).comp (ratChowQuot (.ofField (pullback.fst f f ≫ f ≫ s)) k) := by
  apply ratMap_ext_one
  intro a
  let p := pullback.fst f f
  let q := pullback.snd f f
  let g := QuotientAddGroup.mk' (rationalEquivalences (.ofField (f ≫ s)) k)
  let v := gradedPush p (.ofField (p ≫ f ≫ s)) (.ofField (f ≫ s)) k a
  let w := gradedPush q (.ofField (p ≫ f ≫ s)) (.ofField (f ≫ s)) k a
  change ratChowQuot _ k ((1 : ℚ) ⊗ₜ[ℤ] v - 1 ⊗ₜ[ℤ] w) = 1 ⊗ₜ[ℤ] (g v - g w)
  rw [map_sub,TensorProduct.tmul_sub]
  rfl

theorem properChowPush_envelopeBoundary_zero :
    (properChowPush f s k).comp (envelopeBoundary f s k) = 0 := by
  apply ChowGroup.hom_ext
  intro a
  let p := pullback.fst f f
  let q := pullback.snd f f
  have eqt : p ≫ f ≫ s = q ≫ f ≫ s := by
    change pullback.fst f f ≫ f ≫ s = pullback.snd f f ≫ f ≫ s
    rw [← Category.assoc,pullback.condition,Category.assoc]
  change properChowPush f s k (QuotientAddGroup.mk' _ (gradedPush p _ _ k a) -
    QuotientAddGroup.mk' _ (gradedPush q _ _ k a)) = 0
  rw [map_sub,properChowPush_mk,properChowPush_mk,sub_eq_zero]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change nativePushHom f _ _ (nativePushHom p _ _ a.val) = nativePushHom f _ _ (nativePushHom q _ _ a.val)
  rw [nativePushHom_comp_ofField]
  have e := nativePushHom_comp_ofField q f s a.val
  simpa only [p,q,ofField_congr eqt,pullback.condition] using e.symm

theorem ratChowPush_boundary_zero :
    (ratMap (properChowPush f s k)).comp (ratMap (envelopeBoundary f s k)) = 0 := by
  apply ratMap_ext_one
  intro a
  change (1:ℚ) ⊗ₜ[ℤ] (properChowPush f s k (envelopeBoundary f s k a)) = 0
  rw [show properChowPush f s k (envelopeBoundary f s k a) = 0 from
    DFunLike.congr_fun (properChowPush_envelopeBoundary_zero f s k) a,TensorProduct.tmul_zero]

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
