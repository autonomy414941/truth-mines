import CasselsWeierstrassGenericPointScratch
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassResidueOnRingScratch

open WeierstrassCurve Affine Polynomial
open scoped WithZero Polynomial.Bivariate

private def closeOnRing {A K : Type} [CommRing A] [Field K]
    (v : Valuation K ℤᵐ⁰) (f g : A →+* K) (hg : ∀ a, v (g a) ≤ 1) : Subring A where
  carrier := {a | v (f a - g a) < 1}
  zero_mem' := by simp [zero_lt_one]
  one_mem' := by simp [zero_lt_one]
  add_mem' {a b} ha hb := by
    change v (f a - g a) < 1 at ha
    change v (f b - g b) < 1 at hb
    change v (f (a+b)-g (a+b)) < 1
    rw [map_add,map_add,show f a+f b-(g a+g b) = (f a-g a)+(f b-g b) by ring]
    exact (v.map_add _ _).trans_lt (max_lt ha hb)
  neg_mem' {a} ha := by
    change v (f a - g a) < 1 at ha
    change v (f (-a)-g (-a)) < 1
    rw [map_neg,map_neg,neg_sub_neg,v.map_sub_swap]
    exact ha
  mul_mem' {a b} ha hb := by
    change v (f a - g a) < 1 at ha
    change v (f b - g b) < 1 at hb
    have hb' : v (f b) ≤ 1 := by
      rw [show f b = (f b-g b)+g b by ring]
      exact (v.map_add _ _).trans (max_le hb.le (hg b))
    change v (f (a*b)-g (a*b)) < 1
    rw [map_mul,map_mul,show f a*f b-g a*g b = (f a-g a)*f b+g a*(f b-g b) by ring]
    apply (v.map_add _ _).trans_lt
    apply max_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hb').trans_lt ha
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hg a)).trans_lt hb

variable {F K : Type} [Field F] [Field K] (W : WeierstrassCurve.Affine F)
local notation "Crd" => W.CoordinateRing

/-- Two evaluations of the native affine coordinate ring agree on
residues once they agree on the constants and on its two genuine
coordinates. The stronger strict valuation bound is preserved on the
entire ring. -/
theorem close_if_coordinate_residues_match (v : Valuation K ℤᵐ⁰) (f g : Crd →+* K)
    (hBound : ∀ z, v (g z) ≤ 1)
    (hC : ∀ c : F, v (f (algebraMap F Crd c)-g (algebraMap F Crd c)) < 1)
    (hX : v (f (algebraMap F[X] Crd X)-g (algebraMap F[X] Crd X)) < 1)
    (hY : v (f (AdjoinRoot.root W.polynomial)-g (AdjoinRoot.root W.polynomial)) < 1) (z : Crd) :
    v (f z-g z) < 1 := by
  let S := closeOnRing v f g hBound
  have hpoly (p : F[X]) : algebraMap F[X] Crd p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      have hca : algebraMap F[X] Crd (C a) ∈ S := by
        change algebraMap F Crd a ∈ S
        exact hC a
      exact S.mul_mem hca (S.pow_mem hX n)
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  change _ ∈ S
  rw [Algebra.smul_def,Algebra.smul_def,mul_one]
  exact S.add_mem (hpoly p) (S.mul_mem (hpoly q) hY)

#print axioms close_if_coordinate_residues_match

end CasselsWeierstrassResidueOnRingScratch
