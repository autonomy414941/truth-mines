module

public import TruthMines.Results.SparseLehmer.Products
public import TruthMines.Core.NumberTheory.MahlerMeasure.LogarithmicKernel
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Twisting by roots of unity

The kernel energy of a powered list can be charged to the original energy
once. The other twists are controlled jointly by the integral product of
divided differences. It would be too expensive to bound the new diagonal
by the exponent times the original one.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Real Polynomial Finset
open scoped ComplexConjugate Classical

private def twists (n : ℕ) := (nthRootsFinset n (1 : ℂ)).erase 1

variable {n : ℕ}

private lemma twists_card (hn : 0 < n) : #(twists n) = n - 1 := by
  rw [twists, card_erase_of_mem (one_mem_nthRootsFinset hn),
    (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset]

private lemma twists_norm (hn : 0 < n) {ζ : ℂ} (hζ : ζ ∈ twists n) : ‖ζ‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    ((mem_nthRootsFinset hn 1).mp (mem_erase.mp hζ).2) hn.ne'

private lemma twists_geom (hn : 0 < n) (w : ℂ) :
    ∏ ζ ∈ twists n, (w - ζ) = ∑ i ∈ range n, w ^ i := by
  have he : ∏ ζ ∈ twists n, (X - C ζ) = ∑ i ∈ range n, (X : ℂ[X]) ^ i := by
    apply mul_right_cancel₀ (show (X : ℂ[X]) - 1 ≠ 0 by simpa using X_sub_C_ne_zero (1 : ℂ))
    rw [geom_sum_mul, X_pow_sub_one_eq_prod hn (Complex.isPrimitiveRoot_exp n hn.ne')]
    simpa only [map_one, twists] using prod_erase_mul (nthRootsFinset n (1 : ℂ))
      (fun ζ ↦ X - C ζ) (one_mem_nthRootsFinset hn)
  simpa only [eval_prod, eval_sub, eval_X, eval_C, eval_finsetSum, eval_pow] using
    congrArg (eval w) he

private lemma twists_divided (hn : 0 < n) (x : ℂ) {y : ℂ} (hy : y ≠ 0) :
    ∏ ζ ∈ twists n, (x - ζ * y) = divided n x y := by
  calc
    _ = ∏ ζ ∈ twists n, (x / y - ζ) * y :=
      prod_congr rfl fun _ _ ↦ by rw [sub_mul, div_mul_cancel₀ _ hy]
    _ = (∑ i ∈ range n, (x / y) ^ i) * y ^ (n - 1) := by
      rw [prod_mul_distrib, prod_const, twists_card hn, twists_geom hn]
    _ = _ := by
      rw [sum_mul, divided]
      refine sum_congr rfl fun i hi ↦ ?_
      have he : y ^ (n - 1) = y ^ i * y ^ (n - 1 - i) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))]
      rw [div_pow, he, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hy)]

private lemma twists_product (hn : 0 < n) (w : ℂ) :
    ∏ ζ ∈ nthRootsFinset n (1 : ℂ), (w - ζ) = w ^ n - 1 := by
  simpa only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_one] using
    congrArg (eval w) (X_pow_sub_one_eq_prod hn (Complex.isPrimitiveRoot_exp n hn.ne')).symm

private lemma kernel_twists (hn : 0 < n) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    kernel (u ^ n) (v ^ n) = kernel u v + ∑ ζ ∈ twists n, -log ‖u * conj v - ζ‖ := by
  let w := u * conj v
  have hw : ‖w‖ < 1 := by
    rw [show w = u * conj v from rfl, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  have hne (ζ : ℂ) (hζ : ζ ∈ nthRootsFinset n 1) : ‖w - ζ‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    rw [he, Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hζ) hn.ne'] at hw
    exact lt_irrefl _ hw
  rw [kernel, map_pow, ← mul_pow, norm_sub_rev, ← twists_product hn, norm_prod,
    Real.log_prod hne, ← add_sum_erase _ _ (one_mem_nthRootsFinset hn), neg_add,
    kernel, norm_sub_rev (1 : ℂ), sum_neg_distrib]
  rfl

private lemma kernel_twisted (u v ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    -log ‖u * conj v - ζ‖ = kernel u (ζ * v) := by
  have he : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have h : (1 - u * conj (ζ * v)) * ζ = ζ - u * conj v := by
    rw [map_mul]
    linear_combination -u * conj v * he
  rw [kernel, norm_sub_rev, ← h, norm_mul, hζ, mul_one]

private lemma point_mul_unit (t : ℝ) (ζ y : ℂ) (hζ : ‖ζ‖ = 1) :
    point t (ζ * y) = ζ * point t y := by
  rw [point, point, denom, denom, size, size, norm_mul, hζ, one_mul, mul_div_assoc]

/-- Joint charge for all nonidentity twists. -/
theorem kernel_power {t : ℝ} (ht : 0 < t) (hn : 0 < n) {x y : ℂ}
    (hy : y ≠ 0) (hd : divided n x y ≠ 0) :
    kernel (point t x ^ n) (point t y ^ n) ≤ kernel (point t x) (point t y) +
      ((n : ℝ) - 1) * (cost x + cost y + t) - log ‖divided n x y‖ := by
  have hne := (prod_ne_zero_iff.mp (show ∏ ζ ∈ twists n, (x - ζ * y) ≠ 0 by
    rw [twists_divided hn x hy]; exact hd))
  have he : log ‖divided n x y‖ = ∑ ζ ∈ twists n, log ‖x - ζ * y‖ := by
    rw [← twists_divided hn x hy, norm_prod,
      Real.log_prod (fun ζ hζ ↦ norm_ne_zero_iff.mpr (hne ζ hζ))]
  have hc : ∑ _ ∈ twists n, (cost x + cost y + t) =
      ((n : ℝ) - 1) * (cost x + cost y + t) := by
    rw [sum_const, nsmul_eq_mul, twists_card hn, Nat.cast_sub hn, Nat.cast_one]
  rw [kernel_twists hn (point_inside ht x) (point_inside ht y), he, ← hc, add_sub_assoc,
    ← sum_sub_distrib]
  apply add_le_add_right
  refine sum_le_sum fun ζ hζ ↦ ?_
  have hnorm := twists_norm hn hζ
  have hcost : cost (ζ * y) = cost y := by rw [cost, size, norm_mul, hnorm, one_mul]; rfl
  rw [kernel_twisted _ _ _ hnorm, ← point_mul_unit _ _ _ hnorm]
  have h := kernel_chord ht.le ht.le (sub_ne_zero.mp (hne ζ hζ))
  rw [hcost, show (t + t) / 2 = t by ring] at h
  exact h

end TruthMines.Results.SparseLehmer
