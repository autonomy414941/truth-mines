module

public import TruthMines.Results.MahlerPeriods.SeparatedPowers
public import TruthMines.Results.MahlerPeriods.PrimeProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Small products from repeated digit blocks

At infinity the third row reads the difference of the two fractional
parts. The other two rows are offset by the finite places of the base.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Matrix Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def rows (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; x, -x, -1]

variable {b n i j C : ℕ} {x : ℝ}

theorem triple_ne_zero (hb : 1 < b) (x : ℝ) (i j : ℕ) : triple b x i j ≠ 0 := by
  intro h
  have hh : (b : ℤ) ^ j = 0 := congrFun h 0
  exact (by positivity : 0 < (b : ℤ) ^ j).ne' hh

private theorem real_product (b : ℕ) (x : ℝ) (i j : ℕ) :
    (∏ k, ‖(rows x).mulVec (fun l => (triple b x i j l : ℝ)) k‖) =
      (b : ℝ) ^ j * b ^ i * |tail b x j - tail b x i| := by
  rw [Fin.prod_univ_three]
  simp [mulVec, dotProduct, Fin.sum_univ_three, rows, triple,
    Real.norm_eq_abs, tail_eq]
  left
  congr 1
  ring

private theorem small_product (hb : 1 < b) {S : Finset Nat.Primes}
    (hS : (∏ v : S, ‖(b : ℚ_[v.val.val])‖) = (b : ℝ)⁻¹)
    (h : block (digit b x) n i = block (digit b x) n j) :
    (∏ k, ‖(rows x).mulVec (fun l => (triple b x i j l : ℝ)) k‖) *
      (∏ v : S, ∏ k, ‖(triple b x i j k : ℚ_[v.val.val])‖) ≤ ((b : ℝ) ^ n)⁻¹ := by
  rw [real_product]
  apply le_trans (mul_le_mul_of_nonneg_left (local_products hS i j _) (by positivity))
  rw [mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
  exact tail_close hb h

private theorem pref_bound (hb : 1 < b) (x : ℝ) (hij : i ≤ j) :
    |(pref b x j : ℝ) - pref b x i| ≤ (2 * |x| + 2) * b ^ j := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb.le
  have h (k : ℕ) (hk : k ≤ j) : |(pref b x k : ℝ)| ≤ |x| * b ^ j + 1 := by
    have ht := tail_bounds b x k
    rw [show (pref b x k : ℝ) = (b : ℝ) ^ k * x - tail b x k by rw [tail_eq]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (by positivity : 0 < (b : ℝ) ^ k), abs_of_nonneg ht.1, mul_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' hk) (abs_nonneg _)) ht.2.le
  apply (abs_sub _ _).trans
  linarith [h j le_rfl, h i hij, one_le_pow₀ (n := j) hb']

private theorem height (hb : 1 < b) (hij : i ≤ j) (hj : j ≤ C * n)
    (hn : 2 * |x| + 2 ≤ (b : ℝ) ^ n) :
    ‖triple b x i j‖ ≤ (b : ℝ) ^ ((C + 1) * n) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb.le
  have hp : (b : ℝ) ^ j ≤ (b : ℝ) ^ (C * n) := pow_le_pow_right₀ hb' hj
  rw [add_mul, one_mul, pow_add, mul_comm]
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro k
  fin_cases k <;> simp [triple, Int.norm_eq_abs]
  · exact hp.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb'))
  · exact (pow_le_pow_right₀ hb' hij).trans
      (hp.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb')))
  · exact (pref_bound hb x hij).trans (mul_le_mul hn hp (by positivity) (by positivity))

theorem digit_inequality (hb : 1 < b) {S : Finset Nat.Primes}
    (hS : (∏ v : S, ‖(b : ℚ_[v.val.val])‖) = (b : ℝ)⁻¹)
    (C : ℕ) (x : ℝ) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i ≤ j → j ≤ C * n →
    block (digit b x) n i = block (digit b x) n j →
    (∏ k, ‖(rows x).mulVec (fun l => (triple b x i j l : ℝ)) k‖) *
      (∏ v : S, ∏ k, ‖(triple b x i j k : ℚ_[v.val.val])‖) ≤
        ‖triple b x i j‖ ^ (-((C : ℝ) + 1)⁻¹) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb').eventually
    (eventually_ge_atTop (2 * |x| + 2))] with n hn i j hij hj h
  apply (small_product hb hS h).trans
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (triple_ne_zero hb x i j))
    (height hb hij hj hn) (by simp; positivity))
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (b : ℝ))]
  push_cast
  rw [show ((C : ℝ) + 1) * n * -((C : ℝ) + 1)⁻¹ = -(n : ℝ) by field_simp,
    Real.rpow_neg (by positivity), Real.rpow_natCast]

end TruthMines.MahlerPeriods.Digits
