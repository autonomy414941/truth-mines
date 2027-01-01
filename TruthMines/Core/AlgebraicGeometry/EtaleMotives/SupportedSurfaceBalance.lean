/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HorizontalSurfaceDivisors
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SurfaceTameReciprocity

/-! # The integral horizontal/vertical balance at a closed point of the Cartier support

No proper-intersection hypothesis is imposed on the divisor of the second
rational function. Common vertical components contribute actual tame functions. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
attribute [local instance] FractionRing.liftAlgebra
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
  [IsNoetherianRing A] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing A]
variable (hd : ringKrullDim A = 2) (a : A) (g x : (FractionRing B)ˣ)
variable (hg : (g : FractionRing B) = algebraMap B (FractionRing B) (algebraMap A B a))

include hg
/-- On a horizontal component, the true second residue is the coefficient of
the rational divisor times the actual length of the Cartier zero on the curve. -/
theorem flag_horizontal (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1) (ha : a ∉ p.asIdeal) :
    flag (B := B) hd p g x =
      ((Spec (CommRingCat.of A)).ord (ChowPush.affineRatFunction (CommRingCat.of A)
        (Algebra.norm (FractionRing A) (x : FractionRing B))) p) *
      ((Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ) := by
  rw [flag, dif_pos hp, symbol_horizontal_norm_order p hp a ha g x hg, DivisorTame.residueOrder_zpow]
  exact congrArg (_ * ·) (DivisorTame.residueOrder_of_ring p hp hd ha)

/-- At the center of a local surface the sum of the actual horizontal
intersection coefficients equals the negative of the divisor orders of the
normalized tame functions on the vertical components. -/
theorem supported_principal_balance :
    (∑ᶠ p : PrimeSpectrum A, if p.asIdeal.height = 1 ∧ a ∉ p.asIdeal then
      ((Spec (CommRingCat.of A)).ord (ChowPush.affineRatFunction (CommRingCat.of A)
        (Algebra.norm (FractionRing A) (x : FractionRing B))) p) *
      ((Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ) else 0) =
    -(∑ᶠ p : PrimeSpectrum A, if a ∈ p.asIdeal then flag (B := B) hd p g x else 0) := by
  classical
  let t (p : PrimeSpectrum A) := flag (B := B) hd p g x
  let v (p : PrimeSpectrum A) := if a ∈ p.asIdeal then t p else 0
  let h (p : PrimeSpectrum A) := if a ∉ p.asIdeal then t p else 0
  have ht : (Function.support t).Finite := finite_flag_support hd g x
  have hv : (Function.support v).Finite := ht.subset (by
    intro p hp e
    exact hp (by simp [v,e]))
  have hh : (Function.support h).Finite := ht.subset (by
    intro p hp e
    exact hp (by simp [h,e]))
  have he (p : PrimeSpectrum A) : h p + v p = t p := by by_cases e : a ∈ p.asIdeal <;> simp [v,h,e]
  have tot := finsum_normed_orders_eq_zero (B := B) hd g x
  change (∑ᶠ p, t p) = 0 at tot
  have hvh : (∑ᶠ p, h p) = -(∑ᶠ p, v p) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← finsum_add_distrib hh hv]
    simpa only [he] using tot
  refine Eq.trans (finsum_congr ?_) hvh
  intro p
  by_cases hp : p.asIdeal.height = 1
  · by_cases ha : a ∈ p.asIdeal
    · simp [ha,h]
    · simp [ha,h,hp,t,flag_horizontal hd a g x hg p hp ha]
  · simp [hp,h,t,flag]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
