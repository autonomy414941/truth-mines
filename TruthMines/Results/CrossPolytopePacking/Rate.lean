module

public import TruthMines.Results.CrossPolytopePacking.Spherical
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two explicit rates for the spherical tests

For a degree interval of fixed length starting near `a n`, the subdiagonal
coefficients of the monic recurrence tend to `a(1+a)/(1+2a)²`.
We use a small slack in the degree and the binomial theorem for the dimension.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

/-- A test available for all finite families in dimension `n`. -/
def HasRate (t R : ℝ) (n : ℕ) : Prop :=
  ∃ D : ℕ, (D : ℝ) ≤ exp (R * n) ∧
    ∀ {α ι : Type} [Fintype α] [Fintype ι], Fintype.card ι = n →
      ∀ v : α → ι → ℝ, (∀ x, inner (v x) (v x) = 1) →
        Test (fun x y => inner (v x) (v y)) t D

private lemma dim_bound {n k : ℕ} {q x y R : ℝ}
    (hq : 0 < q) (hk : (k : ℝ) ≤ q * n) (hy : 0 ≤ y)
    (hx : 1 + q ≤ exp x) (hy' : 1 + 1 / q ≤ exp y) (hR : x + q * y ≤ R) :
    ((n + k).choose k : ℝ) ≤ exp (R * n) := by
  calc
    _ ≤ (1 + q)^n * (1 + 1 / q)^k := by
      apply le_of_mul_le_mul_left _ (pow_pos hq k)
      rw [mul_left_comm, ← mul_pow, show q * (1 + 1 / q) = 1 + q by field_simp; ring,
        ← pow_add, add_comm (1 : ℝ) q, add_pow]
      simpa only [one_pow, mul_one] using single_le_sum
        (f := fun i => q^i * (1 : ℝ)^(n+k-i) * ↑((n+k).choose i))
        (fun i _ => by positivity) (mem_range.mpr (show k < n+k+1 by omega))
    _ ≤ (exp x)^n * (exp y)^k := by gcongr
    _ = exp (n * x + k * y) := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hk hy,
        mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) n)])

private lemma beta_bound {n k : ℕ} {r a q : ℝ}
    (hn : 5 ≤ n) (ha : 0 < a) (hq : a < q)
    (h₁ : a*n + 3 ≤ (k : ℝ)) (h₂ : (k : ℝ) ≤ q*n+1)
    (hr : r^2 * (1 + 2*q)^2 ≤ a * (1+a)) : r^2 ≤ beta n k := by
  have h := axis_gt hn k
  have hu : axis n k ≤ (1 + 2*q)*n := by unfold axis; linarith
  have hq' := ha.trans hq
  rw [beta, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  calc
    _ ≤ r^2 * (((1 + 2*q)*n) * ((1 + 2*q)*n)) := by gcongr; linarith
    _ = r^2 * (1 + 2*q)^2 * (n : ℝ)^2 := by ring
    _ ≤ a * (1+a) * (n : ℝ)^2 := by gcongr
    _ = (a*n) * ((1+a)*n) := by ring
    _ ≤ _ := by gcongr <;> linarith

lemma rate_of_parameters {t R : ℝ} (L : ℕ) (r a q x y : ℝ)
    (hr : 0 < r) (ht : t * ((L : ℝ)+1) ≤ 2*r*L)
    (ha : 0 < a) (hq : a < q) (hb : r^2 * (1 + 2*q)^2 ≤ a * (1+a))
    (hy : 0 ≤ y) (hx : 1 + q ≤ exp x) (hy' : 1 + 1/q ≤ exp y) (hR : x + q*y ≤ R) :
    ∀ᶠ n : ℕ in atTop, HasRate t R n := by
  filter_upwards [eventually_ge_atTop 5,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((L : ℝ)+5)/(q-a)))]
    with n hn hn'
  let m := ⌈a*n⌉₊ + 3
  have hm : (m+L+1 : ℕ) ≤ q*(n : ℝ) := by
    have := (div_le_iff₀ (sub_pos.mpr hq)).mp hn'
    dsimp [m]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a * n by positivity)]
  refine ⟨(n+(m+L+1)).choose (m+L+1), dim_bound (ha.trans hq) hm hy hx hy' hR, ?_⟩
  intro α ι _ _ e v hv
  subst n
  apply spherical_test v hv hn hr ht
  intro i hi
  refine beta_bound hn ha hq ?_ ?_ hb
  · dsimp [m]
    push_cast
    linarith [Nat.le_ceil (a * Fintype.card ι), Nat.cast_nonneg (α := ℝ) i]
  · push_cast at hm ⊢
    linarith [show (i : ℝ) ≤ L by exact_mod_cast hi]

private lemma tail_exp {a b : ℝ} {k : ℕ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : b ≤ ∑ i ∈ range 6, a^i / (i.factorial : ℝ)) :
    2.7182818283^k * b ≤ exp ((k : ℝ) + a) := by
  rw [exp_add, show (k : ℝ) = k * (1 : ℝ) by simp, exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
    (h.trans (sum_le_exp_of_nonneg ha _)) hb (by positivity)

theorem first_rate : ∀ᶠ n : ℕ in atTop, HasRate 0.272 0.096852 n := by
  refine rate_of_parameters 20000 0.13601 0.019594 0.019596 0.019407 3.952
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ (by norm_num)
  · refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]
  · rw [show (3.952 : ℝ) = ↑(3 : ℕ) + 0.952 by norm_num]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg
      (show (0 : ℝ) ≤ 0.952 by norm_num) 9) (show (0 : ℝ) ≤ 2.7182818283^3 by norm_num) |>.trans
      (show (2.7182818283 : ℝ)^3 * exp 0.952 ≤ _ from ?_))
    · norm_num [sum_range_succ, Nat.factorial]
    · rw [exp_add, show (↑(3 : ℕ) : ℝ) = ↑(3 : ℕ) * (1 : ℝ) by simp, exp_nat_mul]
      gcongr
      exact exp_one_gt_d9.le

theorem second_rate : ∀ᶠ n : ℕ in atTop, HasRate 0.052 0.005634 n := by
  refine rate_of_parameters 20000 0.02601 0.000678 0.000679 0.000679 7.296
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ (by norm_num)
  · linarith [add_one_le_exp (0.000679 : ℝ)]
  · rw [show (7.296 : ℝ) = ↑(7 : ℕ) + 0.296 by norm_num]
    refine le_trans (b := 2.7182818283^7 * 1.3444) (by norm_num)
      (tail_exp (by norm_num) (by norm_num) ?_)
    norm_num [sum_range_succ, Nat.factorial]

end TruthMines.Results.CrossPolytopePacking
