module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FactorialPicardChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleLineBundleClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalChowQuotient
public import Mathlib.Algebra.Algebra.RestrictScalars

/-! # Codimension-one cycle class with rational coefficients
The existing geometric first Chern class of an actual line module
descends to divisor classes by the Picard--Chow isomorphism. Scalar
extension gives the map on the native rational Chow group into the
actual twist-one invariant module. -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]
variable {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of K))

/-- Geometric first Chern class on actual isomorphism classes of line
modules, without choosing any divisor representative. -/
def geometricPicardChernFun : SitePicardClasses Y.sheaf → geometricTateInvariants K Ω f l 2 1 :=
  Quotient.lift
    (fun L => geometricLineBundleChern K Ω l f L.1 ((locallyInhabited_frame_iff_scheme L.1).1 L.2))
    (fun L N ⟨e⟩ => geometricLineBundleChern_iso K Ω l f L.1
      ((locallyInhabited_frame_iff_scheme L.1).1 L.2) e
      ((locallyInhabited_frame_iff_scheme N.1).1 N.2))

theorem geometricPicardChernFun_add (a b : sitePicardGroup Y.sheaf) :
    geometricPicardChernFun K Ω l f (a+b) =
      geometricPicardChernFun K Ω l f a + geometricPicardChernFun K Ω l f b := by
  obtain ⟨M,rfl⟩ := sitePicardMk_surjective Y.sheaf a
  obtain ⟨N,rfl⟩ := sitePicardMk_surjective Y.sheaf b
  change geometricPicardChernFun K Ω l f (sitePicardGroupMk Y.sheaf M + sitePicardGroupMk Y.sheaf N) = _
  rw [sitePicard_add_mk]
  exact geometricLineBundleChern_tensor_add K Ω l f M.1
    ((locallyInhabited_frame_iff_scheme M.1).1 M.2) N.1
    ((locallyInhabited_frame_iff_scheme N.1).1 N.2)

/-- The geometric rational Kummer class is additive on the Picard group. -/
def geometricPicardChern :
    (sitePicardGroup Y.sheaf : Type _) →+ geometricTateInvariants K Ω f l 2 1 where
  toFun := geometricPicardChernFun K Ω l f
  map_add' := geometricPicardChernFun_add K Ω l f
  map_zero' := by
    have e := geometricPicardChernFun_add K Ω l f 0 0
    rw [zero_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)

variable [IsIntegral Y] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable (δ : CycleDimensionFunction Y)
variable (hUF : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))

/-- Actual geometric H²(1) cycle class on the integral Chow group
in codimension one; rational equivalence is already quotiented out. -/
def geometricChowChern : TopMinusOneChow δ →+ geometricTateInvariants K Ω f l 2 1 :=
  (geometricPicardChern K Ω l f).comp (picardChowAddEquiv δ hUF).symm.toAddMonoidHom

theorem geometricChowChern_lineBundle (M : SiteLineBundle Y.sheaf) :
    geometricChowChern K Ω l f δ hUF
      (lineBundleChowClass δ ((locallyInhabited_frame_iff_scheme M.1).1 M.2)) =
    geometricLineBundleChern K Ω l f M.1 ((locallyInhabited_frame_iff_scheme M.1).1 M.2) := by
  change geometricPicardChern K Ω l f
    ((picardChowAddEquiv δ hUF).symm ((picardChowAddEquiv δ hUF) (sitePicardGroupMk Y.sheaf M))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

/-- Rational codimension-one cycle class into the geometric degree-two
Tate-twisted Galois invariants, with rational scalar restriction.
No descent to numerical equivalence or surjectivity is assumed. -/
def rationalGeometricChowChern :
    RationalChowGroup δ (δ.dim (genericPoint Y)-1) →ₗ[ℚ]
      RestrictScalars ℚ ℚ_[l] ↥(geometricTateInvariants K Ω f l 2 1) :=
  (show TopMinusOneChow δ →+ RestrictScalars ℚ ℚ_[l]
    ↥(geometricTateInvariants K Ω f l 2 1) from
    geometricChowChern K Ω l f δ hUF).toIntLinearMap.liftBaseChange ℚ

theorem rationalGeometricChowChern_tmul (a : ℚ) (c : TopMinusOneChow δ) :
    rationalGeometricChowChern K Ω l f δ hUF (a ⊗ₜ[ℤ] c) =
      (algebraMap ℚ ℚ_[l] a) • geometricChowChern K Ω l f δ hUF c := by
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
