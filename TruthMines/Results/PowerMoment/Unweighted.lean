module

public import TruthMines.Results.PowerMoment.RateSum

/-! # Summing the sector count over all discriminants -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def bare (B U n : ℕ) := 2 * (√(U:ℝ) * B) * rate n + 1

lemma root_product {δ : ℝ} (hd : 0 < δ) {B U : ℕ}
    (hu : 0 < U) (h : U ≤ B) :
    √(U:ℝ) * ((U^3:ℕ):ℝ)^(1/2+δ) ≤ (U:ℝ)^2 * (B:ℝ)^(3*δ) := by
  calc
    _ = (U:ℝ)^2 * (U:ℝ)^(3*δ) := by
      rw [sqrt_eq_rpow,Nat.cast_pow,← rpow_natCast_mul (by positivity),
        ← rpow_add (by positivity),← rpow_natCast,← rpow_add (by positivity)]
      push_cast
      ring_nf
    _ ≤ _ := by gcongr

lemma bare_sum {δ : ℝ} (hd : 0 < δ) {B U : ℕ} (hu : 0 < U) (h : U ≤ B) :
    ∑ n ∈ Icc 1 (U^3), bare B U n ≤
      (2*(∑' w, major δ w)+1) * (B:ℝ) * U^2 * (B:ℝ)^(3*δ) := by
  let M := ∑' w, major δ w
  have hm : 0 ≤ M := tsum_nonneg (major_nn _)
  have ht := rate_sum hd (U^3)
  have hB := hu.trans_le h
  simp only [bare,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
    Nat.card_Icc,Nat.add_sub_cancel]
  have hw : (U:ℝ)^3 ≤ (B:ℝ) * U^2 * (B:ℝ)^(3*δ) := calc
    _ = (U:ℝ) * U^2 * 1 := by ring
    _ ≤ _ := mul_le_mul (by gcongr)
      (one_le_rpow (by exact_mod_cast hB) (by positivity)) zero_le_one (by positivity)
  have hx := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * (√(U:ℝ) * B))
  have hy := mul_le_mul_of_nonneg_left (root_product hd hu h) (by positivity : 0 ≤ 2 * M * B)
  unfold M at hy
  push_cast
  linarith only [hw,hx,hy]

end PowerMoment
