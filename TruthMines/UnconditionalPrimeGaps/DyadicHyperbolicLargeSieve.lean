import TruthMines.UnconditionalPrimeGaps.TypeICharacterBoundsAndStripL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dyadic Hyperbolic Bilinear Large Sieve

Packages `hyperbolic_bilinear_large_sieve` and `stripCoeff_l2_le` with exact dyadic
partitioning of `[Q₁, Q₂]` and `(M_lo, M_hi]` using block count `L = K^4` (so `√L = K^2` and
`√√L = K`, avoiding all real fractional exponents).

This single reusable theorem `dyadic_hyperbolic_bilinear_bound` bounds all three large-range
sums in Vaughan's identity (`S₁` for `d > D₀`, `S₂` for `r > D₀`, and Type II `S₃`).
-/

set_option autoImplicit false

open scoped BigOperators
open DirichletCharacter Classical

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Elementary square-root subadditivity and dyadic interval partition -/

lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h1 : (Real.sqrt (x + y)) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg hx hy), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  exact le_of_sq_le_sq h1 (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))

lemma sqrt_add3_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z :=
  (sqrt_add_le_sqrt_add_sqrt (add_nonneg hx hy) hz).trans
    (add_le_add (sqrt_add_le_sqrt_add_sqrt hx hy) le_rfl)

/-- Exact dyadic partition of `Finset.Icc a b` (`1 ≤ a ≤ b`) into `T` blocks
`[a * 2^t, min b (a * 2^(t+1) - 1)]`, where `b < a * 2^T`. -/
lemma sum_Icc_eq_dyadic {α : Type*} [AddCommMonoid α]
    (a b T : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hT : b < a * 2 ^ T) (f : ℕ → α) :
    (∑ n ∈ Finset.Icc a b, f n) =
      ∑ t ∈ Finset.range T,
        ∑ n ∈ Finset.Icc (a * 2 ^ t) (min b (a * 2 ^ (t + 1) - 1)), f n := by
  have hrec : ∀ k : ℕ,
      (∑ t ∈ Finset.range k,
        ∑ n ∈ Finset.Icc (a * 2 ^ t) (min b (a * 2 ^ (t + 1) - 1)), f n) =
      ∑ n ∈ Finset.Icc a (min b (a * 2 ^ k - 1)), f n := by
    intro k
    induction k with
    | zero =>
        have hempty : Finset.Icc a (min b (a * 2 ^ 0 - 1)) = ∅ := by
          ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty]; simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisj : Disjoint (Finset.Icc a (min b (a * 2 ^ k - 1)))
            (Finset.Icc (a * 2 ^ k) (min b (a * 2 ^ (k + 1) - 1))) := by
          rw [Finset.disjoint_left]; intro n hn1 hn2
          rw [Finset.mem_Icc] at hn1 hn2; omega
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have ha2k : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right a (by omega)
        have h2k1 : a * 2 ^ (k + 1) = a * 2 ^ k + a * 2 ^ k := by ring
        omega
  have hfinal := hrec T
  have hmin : min b (a * 2 ^ T - 1) = b := min_eq_left (by omega)
  rw [hmin] at hfinal
  exact hfinal.symm

/-- Number of dyadic steps `T = Nat.log 2 b + 1` always satisfies `b < a * 2 ^ T` for `a ≥ 1`. -/
lemma lt_mul_two_pow_log_succ (a b : ℕ) (ha : 1 ≤ a) :
    b < a * 2 ^ (Nat.log 2 b + 1) := by
  have hlt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
  nlinarith


/-- Exact half-open dyadic partition of `Finset.Icc (a + 1) b` (`1 ≤ a ≤ b`) into `T` blocks
`(a * 2^t, min b (a * 2^(t+1))]`, where `b ≤ a * 2^T`. -/
lemma sum_Icc_succ_eq_dyadic {α : Type*} [AddCommMonoid α]
    (a b T : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hT : b ≤ a * 2 ^ T) (f : ℕ → α) :
    (∑ n ∈ Finset.Icc (a + 1) b, f n) =
      ∑ t ∈ Finset.range T,
        ∑ n ∈ Finset.Icc (a * 2 ^ t + 1) (min b (a * 2 ^ (t + 1))), f n := by
  have hrec : ∀ k : ℕ,
      (∑ t ∈ Finset.range k,
        ∑ n ∈ Finset.Icc (a * 2 ^ t + 1) (min b (a * 2 ^ (t + 1))), f n) =
      ∑ n ∈ Finset.Icc (a + 1) (min b (a * 2 ^ k)), f n := by
    intro k
    induction k with
    | zero =>
        have hempty : Finset.Icc (a + 1) (min b (a * 2 ^ 0)) = ∅ := by
          ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty]; simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisj : Disjoint (Finset.Icc (a + 1) (min b (a * 2 ^ k)))
            (Finset.Icc (a * 2 ^ k + 1) (min b (a * 2 ^ (k + 1)))) := by
          rw [Finset.disjoint_left]; intro n hn1 hn2
          rw [Finset.mem_Icc] at hn1 hn2; omega
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have ha2k : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right a (by omega)
        have h2k1 : a * 2 ^ (k + 1) = a * 2 ^ k + a * 2 ^ k := by ring
        omega
  have hfinal := hrec T
  have hmin : min b (a * 2 ^ T) = b := min_eq_left hT
  rw [hmin] at hfinal
  exact hfinal.symm

/-! ### 2. Single dyadic block bound -/

/-- On a single dyadic pair `[Q, Q_hi]` (`Q ≤ Q_hi ≤ 2 Q`, `Q_hi^2 ≤ X`) and `(M, M + M₂]`
(`1 ≤ M`, `M₂ ≤ M`, `M + M₂ ≤ X`) with `L = K^4` (`K ≥ 1`), the hyperbolic bilinear character
sum admits an explicit algebraic bound free of fractional powers. -/
theorem dyadic_hyperbolic_bilinear_single
    (Q Q_hi M M₂ N₂ X K : ℕ)
    (hQ : 1 ≤ Q) (hQ_le : Q ≤ Q_hi) (hQ_hi : Q_hi ≤ 2 * Q) (hQ_X : Q_hi ^ 2 ≤ X)
    (hM : 1 ≤ M) (hM₂ : M₂ ≤ M) (hMX : M + M₂ ≤ X)
    (hN₂ : N₂ ≤ X / M) (hK : 1 ≤ K)
    (a b : ℕ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ≤ A * ((Nat.divisors m).card : ℝ))
    (hb : ∀ n ∈ Finset.Icc 1 N₂, ‖b n‖ ≤ B) :
    (∑ q ∈ Finset.Icc Q Q_hi, ((1 : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M + 1) (M + M₂),
          ∑ n ∈ (Finset.Icc 1 N₂).filter (fun n => m * n ≤ X),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
    40 * A * B * (harmonicSum X) ^ 64 *
      ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
       (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
       Real.sqrt ((M : ℝ) * (X : ℝ)) +
       (X : ℝ) / (Q : ℝ) +
       (X : ℝ) / (K : ℝ) +
       (X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ)) +
       Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) := by
  have hX_ge1 : 1 ≤ X := by omega
  have hH_ge1 : (1 : ℝ) ≤ harmonicSum X := by
    unfold harmonicSum
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX_ge1⟩
    calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) :=
          Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) h1
  have hH_pow_le : (harmonicSum X) ^ 2 ≤ (harmonicSum X) ^ 64 :=
    pow_le_pow_right₀ hH_ge1 (by norm_num)
  have hL : 1 ≤ K ^ 4 := Nat.one_le_pow 4 K (by omega)
  have hmain := hyperbolic_bilinear_large_sieve Q Q_hi M M₂ 0 N₂ X (K ^ 4) hQ hQ_le hL a b
  simp only [zero_add] at hmain
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hpi_le : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have hQhi_le : (Q_hi : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hQ_hi
  have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂
  have hN2_le : (N₂ : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    have h1 : (N₂ : ℝ) ≤ ((X / M : ℕ) : ℝ) := by exact_mod_cast hN₂
    have h2 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self X M
    exact h1.trans h2
  have hbw_le : (blockWidth M₂ (K ^ 4) : ℝ) ≤ (M : ℝ) / ((K : ℝ) ^ 4) + 1 := by
    unfold blockWidth
    have hK4_pos : 0 < K ^ 4 := by omega
    have hK4R_pos : (0 : ℝ) < ((K ^ 4 : ℕ) : ℝ) := by exact_mod_cast hK4_pos
    have hdiv : (((M₂ + K ^ 4 - 1) / K ^ 4 : ℕ) : ℝ) ≤
        ((M₂ + K ^ 4 - 1 : ℕ) : ℝ) / ((K ^ 4 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hK4R_pos]
      exact_mod_cast Nat.div_mul_le_self _ _
    have hnum : ((M₂ + K ^ 4 - 1 : ℕ) : ℝ) ≤ (M : ℝ) + (K : ℝ) ^ 4 := by
      have : M₂ + K ^ 4 - 1 ≤ M + K ^ 4 := by omega
      exact_mod_cast this
    calc (blockWidth M₂ (K ^ 4) : ℝ)
        ≤ ((M₂ + K ^ 4 - 1 : ℕ) : ℝ) / ((K ^ 4 : ℕ) : ℝ) := hdiv
      _ ≤ ((M : ℝ) + (K : ℝ) ^ 4) / ((K : ℝ) ^ 4) := by
          push_cast; exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = (M : ℝ) / ((K : ℝ) ^ 4) + 1 := by field_simp [hK_pos.ne']
  -- Bound the two L² norms of a and b.
  have ha_l2 : (∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2) ≤
      2 * A ^ 2 * (M : ℝ) * (harmonicSum X) ^ 4 := by
    have h1 : (∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2) ≤
        A ^ 2 * ∑ m ∈ Finset.Icc 1 (M + M₂), ((Nat.divisors m).card : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      calc (∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2)
          ≤ ∑ m ∈ Finset.Icc (M + 1) (M + M₂), A ^ 2 * ((Nat.divisors m).card : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hpt := ha m hm
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
            linarith [show (A * ((Nat.divisors m).card : ℝ)) ^ 2 =
                A ^ 2 * ((Nat.divisors m).card : ℝ) ^ 2 by ring]
        _ ≤ ∑ m ∈ Finset.Icc 1 (M + M₂), A ^ 2 * ((Nat.divisors m).card : ℝ) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    have hmom := sum_divisors_pow_le 2 (M + M₂)
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at hmom
    have hH_mono : harmonicSum (M + M₂) ≤ harmonicSum X := by
      unfold harmonicSum
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    have hMM : ((M + M₂ : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + M₂ ≤ 2 * M)
    calc (∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2)
        ≤ A ^ 2 * (((M + M₂ : ℕ) : ℝ) * (harmonicSum (M + M₂)) ^ 4) :=
          h1.trans (mul_le_mul_of_nonneg_left hmom (sq_nonneg A))
      _ ≤ A ^ 2 * ((2 * (M : ℝ)) * (harmonicSum X) ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
          exact mul_le_mul hMM (pow_le_pow_left₀ (harmonicSum_nonneg _) hH_mono 4)
            (by positivity) (by positivity)
      _ = 2 * A ^ 2 * (M : ℝ) * (harmonicSum X) ^ 4 := by ring
  have hb_l2 : (∑ n ∈ Finset.Icc 1 N₂, ‖b n‖ ^ 2) ≤ B ^ 2 * ((X : ℝ) / (M : ℝ)) := by
    calc (∑ n ∈ Finset.Icc 1 N₂, ‖b n‖ ^ 2)
        ≤ ∑ _n ∈ Finset.Icc 1 N₂, B ^ 2 :=
          Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2
      _ = (N₂ : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have : N₂ + 1 - 1 = N₂ := by omega
          rw [this]
      _ ≤ ((X : ℝ) / (M : ℝ)) * B ^ 2 := mul_le_mul_of_nonneg_right hN2_le (sq_nonneg B)
      _ = B ^ 2 * ((X : ℝ) / (M : ℝ)) := by ring
  -- Part A: Interior block term bound.
  have hsqrtK4 : Real.sqrt (((K ^ 4 : ℕ) : ℝ)) = (K : ℝ) ^ 2 := by
    have : ((K ^ 4 : ℕ) : ℝ) = ((K : ℝ) ^ 2) ^ 2 := by push_cast; ring
    rw [this, Real.sqrt_sq (sq_nonneg _)]
  have hfacA : Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ (K ^ 4) : ℝ)) *
        ∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2) ≤
      A * (harmonicSum X) ^ 2 *
        (3 * (Q : ℝ) * Real.sqrt (M : ℝ) +
         4 * (M : ℝ) / (K : ℝ) ^ 2 +
         4 * Real.sqrt (M : ℝ)) := by
    have hcoeff : (Q_hi : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ (K ^ 4) : ℝ) ≤
        4 * (Q : ℝ) ^ 2 + 8 * (M : ℝ) / (K : ℝ) ^ 4 + 8 := by
      have hq2 : (Q_hi : ℝ) ^ 2 ≤ 4 * (Q : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg Q_hi) hQhi_le 2
        linarith [show (2 * (Q : ℝ)) ^ 2 = 4 * (Q : ℝ) ^ 2 by ring]
      have hbw : 2 * Real.pi * (blockWidth M₂ (K ^ 4) : ℝ) ≤ 8 * ((M : ℝ) / (K : ℝ) ^ 4 + 1) := by
        calc 2 * Real.pi * (blockWidth M₂ (K ^ 4) : ℝ)
            ≤ 8 * (blockWidth M₂ (K ^ 4) : ℝ) := mul_le_mul_of_nonneg_right hpi_le (Nat.cast_nonneg _)
          _ ≤ 8 * ((M : ℝ) / (K : ℝ) ^ 4 + 1) := mul_le_mul_of_nonneg_left hbw_le (by norm_num)
      linarith [show 8 * ((M : ℝ) / (K : ℝ) ^ 4 + 1) = 8 * (M : ℝ) / (K : ℝ) ^ 4 + 8 by ring]
    have hprod : ((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ (K ^ 4) : ℝ)) *
          (∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2) ≤
        (A * (harmonicSum X) ^ 2) ^ 2 *
          ((3 * (Q : ℝ) * Real.sqrt (M : ℝ)) ^ 2 +
           (4 * (M : ℝ) / (K : ℝ) ^ 2) ^ 2 +
           (4 * Real.sqrt (M : ℝ)) ^ 2) := by
      have hmul := mul_le_mul hcoeff ha_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine hmul.trans ?_
      have hsqM : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
      have hinner : (4 * (Q : ℝ) ^ 2 + 8 * (M : ℝ) / (K : ℝ) ^ 4 + 8) * (2 * (M : ℝ)) ≤
          (3 * (Q : ℝ) * Real.sqrt (M : ℝ)) ^ 2 +
          (4 * (M : ℝ) / (K : ℝ) ^ 2) ^ 2 +
          (4 * Real.sqrt (M : ℝ)) ^ 2 := by
        have h1 : (3 * (Q : ℝ) * Real.sqrt (M : ℝ)) ^ 2 = 9 * (Q : ℝ) ^ 2 * (M : ℝ) := by
          rw [mul_pow, mul_pow, hsqM]; ring
        have h2 : (4 * (M : ℝ) / (K : ℝ) ^ 2) ^ 2 = 16 * (M : ℝ) ^ 2 / (K : ℝ) ^ 4 := by ring
        have h3 : (4 * Real.sqrt (M : ℝ)) ^ 2 = 16 * (M : ℝ) := by
          rw [mul_pow, hsqM]; ring
        rw [h1, h2, h3]
        have hqm_nn : 0 ≤ (Q : ℝ) ^ 2 * (M : ℝ) := by positivity
        linarith [show (4 * (Q : ℝ) ^ 2 + 8 * (M : ℝ) / (K : ℝ) ^ 4 + 8) * (2 * (M : ℝ)) =
            8 * (Q : ℝ) ^ 2 * (M : ℝ) + 16 * (M : ℝ) ^ 2 / (K : ℝ) ^ 4 + 16 * (M : ℝ) by ring]
      calc (4 * (Q : ℝ) ^ 2 + 8 * (M : ℝ) / (K : ℝ) ^ 4 + 8) *
              (2 * A ^ 2 * (M : ℝ) * (harmonicSum X) ^ 4)
          = (A * (harmonicSum X) ^ 2) ^ 2 *
              ((4 * (Q : ℝ) ^ 2 + 8 * (M : ℝ) / (K : ℝ) ^ 4 + 8) * (2 * (M : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
    calc Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ (K ^ 4) : ℝ)) *
            ∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2)
        ≤ Real.sqrt ((A * (harmonicSum X) ^ 2) ^ 2 *
            ((3 * (Q : ℝ) * Real.sqrt (M : ℝ)) ^ 2 +
             (4 * (M : ℝ) / (K : ℝ) ^ 2) ^ 2 +
             (4 * Real.sqrt (M : ℝ)) ^ 2)) := Real.sqrt_le_sqrt hprod
      _ = A * (harmonicSum X) ^ 2 *
            Real.sqrt ((3 * (Q : ℝ) * Real.sqrt (M : ℝ)) ^ 2 +
              (4 * (M : ℝ) / (K : ℝ) ^ 2) ^ 2 +
              (4 * Real.sqrt (M : ℝ)) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ A * (harmonicSum X) ^ 2 *
            (Real.sqrt ((3 * (Q : ℝ) * Real.sqrt (M : ℝ)) ^ 2) +
             Real.sqrt ((4 * (M : ℝ) / (K : ℝ) ^ 2) ^ 2) +
             Real.sqrt ((4 * Real.sqrt (M : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sqrt_add3_le (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)) (by positivity)
      _ = A * (harmonicSum X) ^ 2 *
            (3 * (Q : ℝ) * Real.sqrt (M : ℝ) +
             4 * (M : ℝ) / (K : ℝ) ^ 2 +
             4 * Real.sqrt (M : ℝ)) := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hfacB : Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N₂, ‖b n‖ ^ 2) ≤
      B * (2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 3 * ((X : ℝ) / (M : ℝ))) := by
    have hcoeff : (Q_hi : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ) ≤
        4 * (Q : ℝ) ^ 2 + 9 * ((X : ℝ) / (M : ℝ)) := by
      have hq2 : (Q_hi : ℝ) ^ 2 ≤ 4 * (Q : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg Q_hi) hQhi_le 2
        linarith [show (2 * (Q : ℝ)) ^ 2 = 4 * (Q : ℝ) ^ 2 by ring]
      have h2 : 2 * Real.pi * (N₂ : ℝ) ≤ 9 * ((X : ℝ) / (M : ℝ)) := by
        have hXM_nn : 0 ≤ (X : ℝ) / (M : ℝ) := by positivity
        calc 2 * Real.pi * (N₂ : ℝ) ≤ 8 * (N₂ : ℝ) := mul_le_mul_of_nonneg_right hpi_le (Nat.cast_nonneg _)
          _ ≤ 8 * ((X : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left hN2_le (by norm_num)
          _ ≤ 9 * ((X : ℝ) / (M : ℝ)) := by linarith
      linarith
    have hprod : ((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) * (∑ n ∈ Finset.Icc 1 N₂, ‖b n‖ ^ 2) ≤
        B ^ 2 * ((2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) ^ 2 + (3 * ((X : ℝ) / (M : ℝ))) ^ 2) := by
      have hmul := mul_le_mul hcoeff hb_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      refine hmul.trans ?_
      have hsqXM : (Real.sqrt ((X : ℝ) / (M : ℝ))) ^ 2 = (X : ℝ) / (M : ℝ) :=
        Real.sq_sqrt (by positivity)
      have heq : (4 * (Q : ℝ) ^ 2 + 9 * ((X : ℝ) / (M : ℝ))) * (B ^ 2 * ((X : ℝ) / (M : ℝ))) =
          B ^ 2 * ((2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) ^ 2 + (3 * ((X : ℝ) / (M : ℝ))) ^ 2) := by
        rw [mul_pow, mul_pow, hsqXM]; ring
      exact heq.le
    calc Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) * ∑ n ∈ Finset.Icc 1 N₂, ‖b n‖ ^ 2)
        ≤ Real.sqrt (B ^ 2 * ((2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) ^ 2 +
            (3 * ((X : ℝ) / (M : ℝ))) ^ 2)) := Real.sqrt_le_sqrt hprod
      _ = B * Real.sqrt ((2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) ^ 2 +
            (3 * ((X : ℝ) / (M : ℝ))) ^ 2) := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
      _ ≤ B * (Real.sqrt ((2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) ^ 2) +
            Real.sqrt ((3 * ((X : ℝ) / (M : ℝ))) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (sq_nonneg _)) hB
      _ = B * (2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 3 * ((X : ℝ) / (M : ℝ))) := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hinterior_bound :
      (Real.sqrt (((K ^ 4 : ℕ) : ℝ)) / (Q : ℝ)) *
        Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (blockWidth M₂ (K ^ 4) : ℝ)) *
          ∑ m ∈ Finset.Icc (M + 1) (M + M₂), ‖a m‖ ^ 2) *
        Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (N₂ : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N₂, ‖b n‖ ^ 2) ≤
      21 * A * B * (harmonicSum X) ^ 2 *
        ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
         (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
         Real.sqrt ((M : ℝ) * (X : ℝ)) +
         (X : ℝ) / (Q : ℝ)) := by
    rw [hsqrtK4]
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left hfacA (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2 / (Q : ℝ)))
      hfacB (Real.sqrt_nonneg _) (by positivity)
    refine hmul.trans ?_
    have hsqM_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hM_mul_XM : Real.sqrt (M : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) = Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_mul hM_pos.le, mul_div_cancel₀ _ hM_pos.ne']
    have hM_mul_XM2 : (M : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) = Real.sqrt ((M : ℝ) * (X : ℝ)) := by
      rw [Real.sqrt_div hX_nn, mul_div_assoc']
      have h1 : (M : ℝ) / Real.sqrt (M : ℝ) = Real.sqrt (M : ℝ) := by
        rw [div_eq_iff hsqM_pos.ne', Real.mul_self_sqrt hM_pos.le]
      calc (M : ℝ) * Real.sqrt (X : ℝ) / Real.sqrt (M : ℝ)
          = ((M : ℝ) / Real.sqrt (M : ℝ)) * Real.sqrt (X : ℝ) := by ring
        _ = Real.sqrt (M : ℝ) * Real.sqrt (X : ℝ) := by rw [h1]
        _ = Real.sqrt ((M : ℝ) * (X : ℝ)) := (Real.sqrt_mul hM_pos.le _).symm
    have hsqM_div : Real.sqrt (M : ℝ) * ((X : ℝ) / (M : ℝ)) = (X : ℝ) / Real.sqrt (M : ℝ) := by
      rw [eq_div_iff hsqM_pos.ne']
      calc Real.sqrt (M : ℝ) * ((X : ℝ) / (M : ℝ)) * Real.sqrt (M : ℝ)
          = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * ((X : ℝ) / (M : ℝ)) := by ring
        _ = (M : ℝ) * ((X : ℝ) / (M : ℝ)) := by rw [Real.mul_self_sqrt hM_pos.le]
        _ = (X : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
    have hexpand : ((K : ℝ) ^ 2 / (Q : ℝ)) *
        (3 * (Q : ℝ) * Real.sqrt (M : ℝ) + 4 * (M : ℝ) / (K : ℝ) ^ 2 + 4 * Real.sqrt (M : ℝ)) *
        (2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 3 * ((X : ℝ) / (M : ℝ))) =
        6 * (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
        9 * (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
        8 * Real.sqrt ((M : ℝ) * (X : ℝ)) +
        12 * (X : ℝ) / (Q : ℝ) +
        8 * (K : ℝ) ^ 2 * Real.sqrt (X : ℝ) +
        12 * (K : ℝ) ^ 2 * (X : ℝ) / ((Q : ℝ) * Real.sqrt (M : ℝ)) := by
      have hK2_ne : (K : ℝ) ^ 2 ≠ 0 := by positivity
      calc ((K : ℝ) ^ 2 / (Q : ℝ)) *
            (3 * (Q : ℝ) * Real.sqrt (M : ℝ) + 4 * (M : ℝ) / (K : ℝ) ^ 2 + 4 * Real.sqrt (M : ℝ)) *
            (2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 3 * ((X : ℝ) / (M : ℝ)))
          = 6 * (K : ℝ) ^ 2 * (Q : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) +
            9 * (K : ℝ) ^ 2 * (Real.sqrt (M : ℝ) * ((X : ℝ) / (M : ℝ))) +
            8 * ((M : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) +
            12 * ((M : ℝ) * ((X : ℝ) / (M : ℝ))) / (Q : ℝ) +
            8 * (K : ℝ) ^ 2 * (Real.sqrt (M : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ))) +
            12 * (K : ℝ) ^ 2 * (Real.sqrt (M : ℝ) * ((X : ℝ) / (M : ℝ))) / (Q : ℝ) := by
              field_simp [hQ_pos.ne', hK2_ne]; ring
        _ = _ := by
              rw [hM_mul_XM, hM_mul_XM2, hsqM_div, mul_div_cancel₀ _ hM_pos.ne']
              ring
    have hdom1 : 8 * (K : ℝ) ^ 2 * Real.sqrt (X : ℝ) ≤
        8 * (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) := by
      have h1 : (1 : ℝ) * (8 * (K : ℝ) ^ 2 * Real.sqrt (X : ℝ)) ≤
          (Q : ℝ) * (8 * (K : ℝ) ^ 2 * Real.sqrt (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hQ_ge1 (by positivity)
      linarith
    have hdom2 : 12 * (K : ℝ) ^ 2 * (X : ℝ) / ((Q : ℝ) * Real.sqrt (M : ℝ)) ≤
        12 * (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hsqM_pos
      have := mul_le_mul_of_nonneg_right hQ_ge1 hsqM_pos.le
      linarith
    have hinner : ((K : ℝ) ^ 2 / (Q : ℝ)) *
        (3 * (Q : ℝ) * Real.sqrt (M : ℝ) + 4 * (M : ℝ) / (K : ℝ) ^ 2 + 4 * Real.sqrt (M : ℝ)) *
        (2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 3 * ((X : ℝ) / (M : ℝ))) ≤
        21 * ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
         (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
         Real.sqrt ((M : ℝ) * (X : ℝ)) +
         (X : ℝ) / (Q : ℝ)) := by
      rw [hexpand]
      have hnn1 : 0 ≤ (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) := by positivity
      have hnn2 : 0 ≤ (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) := by positivity
      have hnn3 : 0 ≤ Real.sqrt ((M : ℝ) * (X : ℝ)) := Real.sqrt_nonneg _
      have hnn4 : 0 ≤ (X : ℝ) / (Q : ℝ) := by positivity
      have he1 : 6 * (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) =
          6 * ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ)) := by ring
      have he2 : 9 * (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) =
          9 * ((K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ)) := by ring
      have he3 : 12 * (X : ℝ) / (Q : ℝ) = 12 * ((X : ℝ) / (Q : ℝ)) := by ring
      have he4 : 8 * (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) =
          8 * ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ)) := by ring
      have he5 : 12 * (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) =
          12 * ((K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ)) := by ring
      linarith
    calc ((K : ℝ) ^ 2 / (Q : ℝ)) *
          (A * (harmonicSum X) ^ 2 *
            (3 * (Q : ℝ) * Real.sqrt (M : ℝ) + 4 * (M : ℝ) / (K : ℝ) ^ 2 + 4 * Real.sqrt (M : ℝ))) *
          (B * (2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 3 * ((X : ℝ) / (M : ℝ))))
        = A * B * (harmonicSum X) ^ 2 *
          (((K : ℝ) ^ 2 / (Q : ℝ)) *
            (3 * (Q : ℝ) * Real.sqrt (M : ℝ) + 4 * (M : ℝ) / (K : ℝ) ^ 2 + 4 * Real.sqrt (M : ℝ)) *
            (2 * (Q : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 3 * ((X : ℝ) / (M : ℝ)))) := by ring
      _ ≤ A * B * (harmonicSum X) ^ 2 *
          (21 * ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
           (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
           Real.sqrt ((M : ℝ) * (X : ℝ)) +
           (X : ℝ) / (Q : ℝ))) := mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by ring
  -- Part B: Strip term bound via stripCoeff_l2_le.
  have hstrip_q : (∑ q ∈ Finset.Icc Q Q_hi, (1 : ℝ) / (q : ℝ)) ≤ 2 := by
    calc (∑ q ∈ Finset.Icc Q Q_hi, (1 : ℝ) / (q : ℝ))
        ≤ ∑ _q ∈ Finset.Icc Q Q_hi, (1 : ℝ) / (Q : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact one_div_le_one_div_of_le hQ_pos (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
      _ = ((Q_hi + 1 - Q : ℕ) : ℝ) * ((1 : ℝ) / (Q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ ≤ (2 * (Q : ℝ)) * ((1 : ℝ) / (Q : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : Q_hi + 1 - Q ≤ 2 * Q)
      _ = 2 := by field_simp [hQ_pos.ne']
  have hstrip_l2 := stripCoeff_l2_le M M₂ 0 N₂ X (K ^ 4) hM hL a b A B hA hB ha
    (by simpa using hb)
  have hstrip_supp : (M₂ : ℝ) * ((X : ℝ) * (blockWidth M₂ (K ^ 4) : ℝ) / ((M : ℝ) ^ 2) + 1) ≤
      (X : ℝ) / (K : ℝ) ^ 4 + (X : ℝ) / (M : ℝ) + (M : ℝ) := by
    have h1 : (X : ℝ) * (blockWidth M₂ (K ^ 4) : ℝ) / ((M : ℝ) ^ 2) ≤
        (X : ℝ) * ((M : ℝ) / (K : ℝ) ^ 4 + 1) / ((M : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbw_le hX_nn) (by positivity)
    have h2 : (M₂ : ℝ) * ((X : ℝ) * (blockWidth M₂ (K ^ 4) : ℝ) / ((M : ℝ) ^ 2) + 1) ≤
        (M : ℝ) * ((X : ℝ) * ((M : ℝ) / (K : ℝ) ^ 4 + 1) / ((M : ℝ) ^ 2) + 1) :=
      mul_le_mul hM2_le (by linarith) (by positivity) hM_pos.le
    have h3 : (M : ℝ) * ((X : ℝ) * ((M : ℝ) / (K : ℝ) ^ 4 + 1) / ((M : ℝ) ^ 2) + 1) =
        (X : ℝ) / (K : ℝ) ^ 4 + (X : ℝ) / (M : ℝ) + (M : ℝ) := by
      field_simp [hM_pos.ne', hK_pos.ne']
    linarith
  have hstrip_bound :
      Real.sqrt (∑ q ∈ Finset.Icc Q Q_hi, (1 : ℝ) / (q : ℝ)) *
        Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ)) *
          ∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M M₂ 0 N₂ X (K ^ 4) a b k‖ ^ 2) ≤
      5 * A * B * (harmonicSum X) ^ 64 *
        ((X : ℝ) / (K : ℝ) +
         (X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ)) +
         Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) := by
    have hQX : (Q_hi : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ) ≤ 9 * (X : ℝ) := by
      have hq2 : (Q_hi : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hQ_X
      have h2 : 2 * Real.pi * (X : ℝ) ≤ 8 * (X : ℝ) := mul_le_mul_of_nonneg_right hpi_le hX_nn
      linarith
    have hsqrt_supp : Real.sqrt ((M₂ : ℝ) * ((X : ℝ) * (blockWidth M₂ (K ^ 4) : ℝ) / ((M : ℝ) ^ 2) + 1)) ≤
        Real.sqrt (X : ℝ) / (K : ℝ) ^ 2 + Real.sqrt (X : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt (M : ℝ) := by
      calc Real.sqrt ((M₂ : ℝ) * ((X : ℝ) * (blockWidth M₂ (K ^ 4) : ℝ) / ((M : ℝ) ^ 2) + 1))
          ≤ Real.sqrt ((X : ℝ) / (K : ℝ) ^ 4 + (X : ℝ) / (M : ℝ) + (M : ℝ)) :=
            Real.sqrt_le_sqrt hstrip_supp
        _ ≤ Real.sqrt ((X : ℝ) / (K : ℝ) ^ 4) + Real.sqrt ((X : ℝ) / (M : ℝ)) + Real.sqrt (M : ℝ) :=
            sqrt_add3_le (by positivity) (by positivity) hM_pos.le
        _ = Real.sqrt (X : ℝ) / (K : ℝ) ^ 2 + Real.sqrt (X : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt (M : ℝ) := by
            rw [Real.sqrt_div hX_nn, Real.sqrt_div hX_nn]
            have : Real.sqrt ((K : ℝ) ^ 4) = (K : ℝ) ^ 2 := by
              rw [show (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
            rw [this]
    have hsqrt_X256 : Real.sqrt ((X : ℝ) * (harmonicSum X) ^ 256) =
        Real.sqrt (X : ℝ) * (harmonicSum X) ^ 128 := by
      rw [Real.sqrt_mul hX_nn, show (harmonicSum X) ^ 256 = ((harmonicSum X) ^ 128) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hl2_clean : (∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M M₂ 0 N₂ X (K ^ 4) a b k‖ ^ 2) ≤
        (A * B * (harmonicSum X) ^ 64) ^ 2 *
          ((X : ℝ) / (K : ℝ) ^ 2 + (X : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((M : ℝ) * (X : ℝ))) := by
      have h1 := hstrip_l2.trans (mul_le_mul_of_nonneg_right hsqrt_supp (by positivity))
      rw [hsqrt_X256] at h1
      refine h1.trans ?_
      have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_nn
      have hMX_eq : Real.sqrt (M : ℝ) * Real.sqrt (X : ℝ) = Real.sqrt ((M : ℝ) * (X : ℝ)) :=
        (Real.sqrt_mul hM_pos.le _).symm
      have heq : (Real.sqrt (X : ℝ) / (K : ℝ) ^ 2 + Real.sqrt (X : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt (M : ℝ)) *
          ((A * B) ^ 2 * (Real.sqrt (X : ℝ) * (harmonicSum X) ^ 128)) =
          (A * B * (harmonicSum X) ^ 64) ^ 2 *
          ((Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) / (K : ℝ) ^ 2 +
           (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) / Real.sqrt (M : ℝ) +
           (Real.sqrt (M : ℝ) * Real.sqrt (X : ℝ))) := by ring
      rw [heq, hsqX, hMX_eq]
    have hprod_strip : (∑ q ∈ Finset.Icc Q Q_hi, (1 : ℝ) / (q : ℝ)) *
        (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ)) *
          ∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M M₂ 0 N₂ X (K ^ 4) a b k‖ ^ 2) ≤
        (5 * A * B * (harmonicSum X) ^ 64) ^ 2 *
          (((X : ℝ) / (K : ℝ)) ^ 2 +
           ((X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ))) ^ 2 +
           (Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) ^ 2) := by
      have hmul1 := mul_le_mul hQX hl2_clean (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have hmul2 := mul_le_mul hstrip_q hmul1 (by positivity) (by norm_num)
      refine hmul2.trans ?_
      have hsq1 : (Real.sqrt (Real.sqrt (M : ℝ))) ^ 2 = Real.sqrt (M : ℝ) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsq2 : (Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) ^ 2 = Real.sqrt ((M : ℝ) * (X : ℝ)) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsqX : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) := Real.sq_sqrt hX_nn
      have heq : 2 * (9 * (X : ℝ) * ((A * B * (harmonicSum X) ^ 64) ^ 2 *
          ((X : ℝ) / (K : ℝ) ^ 2 + (X : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((M : ℝ) * (X : ℝ))))) =
          18 * (A * B * (harmonicSum X) ^ 64) ^ 2 *
          (((X : ℝ) / (K : ℝ)) ^ 2 +
           ((X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ))) ^ 2 +
           (Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) ^ 2) := by
        simp_rw [div_pow, mul_pow, hsq1, hsq2, hsqX]; ring
      rw [heq]
      have h18_le : 18 * (A * B * (harmonicSum X) ^ 64) ^ 2 ≤
          (5 * A * B * (harmonicSum X) ^ 64) ^ 2 := by
        have hnn : 0 ≤ (A * B * (harmonicSum X) ^ 64) ^ 2 := sq_nonneg _
        linarith [show (5 * A * B * (harmonicSum X) ^ 64) ^ 2 =
            25 * (A * B * (harmonicSum X) ^ 64) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h18_le (by positivity)
    calc Real.sqrt (∑ q ∈ Finset.Icc Q Q_hi, (1 : ℝ) / (q : ℝ)) *
          Real.sqrt (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ)) *
            ∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M M₂ 0 N₂ X (K ^ 4) a b k‖ ^ 2)
        = Real.sqrt ((∑ q ∈ Finset.Icc Q Q_hi, (1 : ℝ) / (q : ℝ)) *
            (((Q_hi : ℝ) ^ 2 + 2 * Real.pi * (X : ℝ)) *
              ∑ k ∈ Finset.Icc 1 X, ‖stripCoeff M M₂ 0 N₂ X (K ^ 4) a b k‖ ^ 2)) := by
            rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)]
      _ ≤ Real.sqrt ((5 * A * B * (harmonicSum X) ^ 64) ^ 2 *
            (((X : ℝ) / (K : ℝ)) ^ 2 +
             ((X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ))) ^ 2 +
             (Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) ^ 2)) :=
            Real.sqrt_le_sqrt hprod_strip
      _ = 5 * A * B * (harmonicSum X) ^ 64 *
            Real.sqrt (((X : ℝ) / (K : ℝ)) ^ 2 +
              ((X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ))) ^ 2 +
              (Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ 5 * A * B * (harmonicSum X) ^ 64 *
            ((X : ℝ) / (K : ℝ) +
             (X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ)) +
             Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (sqrt_add3_le (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)).trans ?_
            rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  -- Combine interior + strip.
  have hcomb := hmain.trans (add_le_add hinterior_bound hstrip_bound)
  have h21_le : 21 * A * B * (harmonicSum X) ^ 2 ≤ 40 * A * B * (harmonicSum X) ^ 64 := by
    have h1 : 21 * (A * B) * (harmonicSum X) ^ 2 ≤ 21 * (A * B) * (harmonicSum X) ^ 64 :=
      mul_le_mul_of_nonneg_left hH_pow_le (by positivity)
    have h2 : 0 ≤ A * B * (harmonicSum X) ^ 64 := by positivity
    linarith
  have h5_le : 5 * A * B * (harmonicSum X) ^ 64 ≤ 40 * A * B * (harmonicSum X) ^ 64 := by
    have : 0 ≤ A * B * (harmonicSum X) ^ 64 := by positivity
    linarith
  have hA1 : 0 ≤ (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
      (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
      Real.sqrt ((M : ℝ) * (X : ℝ)) + (X : ℝ) / (Q : ℝ) := by positivity
  have hA2 : 0 ≤ (X : ℝ) / (K : ℝ) + (X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ)) +
      Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ))) := by positivity
  calc _ ≤ 21 * A * B * (harmonicSum X) ^ 2 *
            ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
             (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
             Real.sqrt ((M : ℝ) * (X : ℝ)) + (X : ℝ) / (Q : ℝ)) +
          5 * A * B * (harmonicSum X) ^ 64 *
            ((X : ℝ) / (K : ℝ) + (X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ)) +
             Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) := hcomb
    _ ≤ 40 * A * B * (harmonicSum X) ^ 64 *
            ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (X : ℝ) +
             (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) +
             Real.sqrt ((M : ℝ) * (X : ℝ)) + (X : ℝ) / (Q : ℝ)) +
          40 * A * B * (harmonicSum X) ^ 64 *
            ((X : ℝ) / (K : ℝ) + (X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ)) +
             Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ)))) :=
        add_le_add (mul_le_mul_of_nonneg_right h21_le hA1) (mul_le_mul_of_nonneg_right h5_le hA2)
    _ = _ := by ring


/-! ### 3. Full dyadic hyperbolic bilinear large sieve bound -/

/-- **Full Dyadic Hyperbolic Bilinear Large Sieve Bound**:
For any `1 ≤ Q₁ ≤ Q₂` with `Q₂^2 ≤ X`, any `1 ≤ M_lo < M_hi ≤ X`, and any `K ≥ 1`,
if `‖a m‖ ≤ A * τ(m)` on `(M_lo, M_hi]` and `‖b n‖ ≤ B` on `[1, X]`, then
`∑_{q=Q₁}^{Q₂} (1/φ(q)) ∑*_{χ mod q} ‖∑_{m ∈ (M_lo, M_hi]} ∑_{n ∈ [1, X], m*n ≤ X} a_m b_n χ(mn)‖`
is bounded by `(log₂ Q₂ + 1) * (log₂ M_hi + 1)` times the explicit single-block bound at
`(Q₁, Q₂, M_lo, M_hi, K)`. -/
theorem dyadic_hyperbolic_bilinear_bound
    (Q₁ Q₂ M_lo M_hi X K : ℕ)
    (hQ₁ : 1 ≤ Q₁) (hQ₁₂ : Q₁ ≤ Q₂) (hQ₂X : Q₂ ^ 2 ≤ X)
    (hM_lo : 1 ≤ M_lo) (hM_lt : M_lo < M_hi) (hM_hiX : M_hi ≤ X) (hK : 1 ≤ K)
    (a b : ℕ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Icc (M_lo + 1) M_hi, ‖a m‖ ≤ A * ((Nat.divisors m).card : ℝ))
    (hb : ∀ n ∈ Finset.Icc 1 X, ‖b n‖ ≤ B) :
    (∑ q ∈ Finset.Icc Q₁ Q₂, ((1 : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ m ∈ Finset.Icc (M_lo + 1) M_hi,
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m * n ≤ X),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
    ((Nat.log 2 Q₂ + 1 : ℕ) : ℝ) * ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) *
      (40 * A * B * (harmonicSum X) ^ 64 *
        ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
         (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) +
         Real.sqrt ((M_hi : ℝ) * (X : ℝ)) +
         (X : ℝ) / (Q₁ : ℝ) +
         (X : ℝ) / (K : ℝ) +
         (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) +
         Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ))))) := by
  set TQ := Nat.log 2 Q₂ + 1
  set TM := Nat.log 2 M_hi + 1
  have hTQ : Q₂ < Q₁ * 2 ^ TQ := lt_mul_two_pow_log_succ Q₁ Q₂ hQ₁
  have hTM : M_hi ≤ M_lo * 2 ^ TM := (lt_mul_two_pow_log_succ M_lo M_hi hM_lo).le
  rw [sum_Icc_eq_dyadic Q₁ Q₂ TQ hQ₁ hQ₁₂ hTQ]
  have hq_block : ∀ tq ∈ Finset.range TQ,
      (∑ q ∈ Finset.Icc (Q₁ * 2 ^ tq) (min Q₂ (Q₁ * 2 ^ (tq + 1) - 1)),
        ((1 : ℝ) / (Nat.totient q : ℝ)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc (M_lo + 1) M_hi,
              ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m * n ≤ X),
                a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
      ((TM : ℕ) : ℝ) *
        (40 * A * B * (harmonicSum X) ^ 64 *
          ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
           (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) +
           Real.sqrt ((M_hi : ℝ) * (X : ℝ)) +
           (X : ℝ) / (Q₁ : ℝ) +
           (X : ℝ) / (K : ℝ) +
           (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) +
           Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ))))) := by
    intro tq _
    set qLo := Q₁ * 2 ^ tq
    set qHi := min Q₂ (Q₁ * 2 ^ (tq + 1) - 1)
    by_cases hq_emp : qHi < qLo
    · have hempty : Finset.Icc qLo qHi = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      have hH_nn : 0 ≤ harmonicSum X := harmonicSum_nonneg X
      positivity
    · push Not at hq_emp
      have htri_m : (∑ q ∈ Finset.Icc qLo qHi, ((1 : ℝ) / (Nat.totient q : ℝ)) *
            (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ m ∈ Finset.Icc (M_lo + 1) M_hi,
                ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m * n ≤ X),
                  a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
          ∑ tm ∈ Finset.range TM,
            ∑ q ∈ Finset.Icc qLo qHi, ((1 : ℝ) / (Nat.totient q : ℝ)) *
              (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ‖∑ m ∈ Finset.Icc (M_lo * 2 ^ tm + 1) (min M_hi (M_lo * 2 ^ (tm + 1))),
                  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m * n ≤ X),
                    a m * b n * χ ((m * n : ℕ) : ZMod q)‖) := by
        rw [Finset.sum_comm (s := Finset.range TM)]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_comm (s := Finset.range TM)]
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [sum_Icc_succ_eq_dyadic M_lo M_hi TM hM_lo hM_lt.le hTM]
        exact norm_sum_le _ _
      refine htri_m.trans ?_
      have hterm_m : ∀ tm ∈ Finset.range TM,
          (∑ q ∈ Finset.Icc qLo qHi, ((1 : ℝ) / (Nat.totient q : ℝ)) *
            (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ m ∈ Finset.Icc (M_lo * 2 ^ tm + 1) (min M_hi (M_lo * 2 ^ (tm + 1))),
                ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m * n ≤ X),
                  a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) ≤
          40 * A * B * (harmonicSum X) ^ 64 *
            ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
             (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) +
             Real.sqrt ((M_hi : ℝ) * (X : ℝ)) +
             (X : ℝ) / (Q₁ : ℝ) +
             (X : ℝ) / (K : ℝ) +
             (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) +
             Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ)))) := by
        intro tm _
        set M := M_lo * 2 ^ tm
        set mEnd := min M_hi (M_lo * 2 ^ (tm + 1))
        by_cases hm_emp : mEnd < M + 1
        · have hempty : Finset.Icc (M + 1) mEnd = ∅ := Finset.Icc_eq_empty (by omega)
          simp [hempty]
          have hH_nn : 0 ≤ harmonicSum X := harmonicSum_nonneg X
          positivity
        · push Not at hm_emp
          have h2tq : 1 ≤ 2 ^ tq := Nat.one_le_pow tq 2 (by omega)
          have h2tm : 1 ≤ 2 ^ tm := Nat.one_le_pow tm 2 (by omega)
          have hqLo_ge : Q₁ ≤ qLo := Nat.le_mul_of_pos_right Q₁ (by omega)
          have hqHi_le : qHi ≤ Q₂ := min_le_left _ _
          have hqHi_2 : qHi ≤ 2 * qLo := by
            have : qHi ≤ Q₁ * 2 ^ (tq + 1) - 1 := min_le_right _ _
            have : Q₁ * 2 ^ (tq + 1) = 2 * qLo := by dsimp [qLo]; ring
            omega
          have hqHi_X : qHi ^ 2 ≤ X := (Nat.pow_le_pow_left hqHi_le 2).trans hQ₂X
          set M₂ := mEnd - M
          have hM_ge : M_lo ≤ M := Nat.le_mul_of_pos_right M_lo (by omega)
          have hM_le_hi : M ≤ M_hi := by
            have : mEnd ≤ M_hi := min_le_left _ _
            omega
          have hM_pos : 1 ≤ M := by omega
          have hM_add : M + M₂ = mEnd := by dsimp [M₂]; omega
          have hM₂_le : M₂ ≤ M := by
            have h1 : mEnd ≤ M_lo * 2 ^ (tm + 1) := min_le_right _ _
            have h2 : M_lo * 2 ^ (tm + 1) = 2 * M := by dsimp [M]; ring
            omega
          have hMX : M + M₂ ≤ X := by
            rw [hM_add]; exact (min_le_left _ _).trans hM_hiX
          have hn_eq : ∀ m ∈ Finset.Icc (M + 1) (M + M₂),
              (Finset.Icc 1 X).filter (fun n => m * n ≤ X) =
              (Finset.Icc 1 (X / M)).filter (fun n => m * n ≤ X) := by
            intro m hm
            rw [Finset.mem_Icc] at hm
            ext n
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hn1, _⟩, hmn⟩
              have hn_div : n ≤ X / M :=
                (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by nlinarith)
              exact ⟨⟨hn1, hn_div⟩, hmn⟩
            · rintro ⟨⟨hn1, hn_div⟩, hmn⟩
              exact ⟨⟨hn1, hn_div.trans (Nat.div_le_self X M)⟩, hmn⟩
          have hrew_sum : (∑ q ∈ Finset.Icc qLo qHi, ((1 : ℝ) / (Nat.totient q : ℝ)) *
                (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                  ‖∑ m ∈ Finset.Icc (M + 1) mEnd,
                    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m * n ≤ X),
                      a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) =
              (∑ q ∈ Finset.Icc qLo qHi, ((1 : ℝ) / (Nat.totient q : ℝ)) *
                (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                  ‖∑ m ∈ Finset.Icc (M + 1) (M + M₂),
                    ∑ n ∈ (Finset.Icc 1 (X / M)).filter (fun n => m * n ≤ X),
                      a m * b n * χ ((m * n : ℕ) : ZMod q)‖)) := by
            rw [hM_add]
            refine Finset.sum_congr rfl fun q _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun χ _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [← hM_add] at hm
            rw [hn_eq m hm]
          rw [hrew_sum]
          have hsingle := dyadic_hyperbolic_bilinear_single qLo qHi M M₂ (X / M) X K
            (by omega) hq_emp hqHi_2 hqHi_X hM_pos hM₂_le hMX le_rfl hK a b A B hA hB
            (fun m hm => ha m (by
              rw [Finset.mem_Icc] at hm ⊢
              have : mEnd ≤ M_hi := min_le_left _ _
              omega))
            (fun n hn => hb n (by
              rw [Finset.mem_Icc] at hn ⊢
              exact ⟨hn.1, hn.2.trans (Nat.div_le_self X M)⟩))
          refine hsingle.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by have := harmonicSum_nonneg X; positivity)
          have hqLo_le_Q2 : (qLo : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast (hq_emp.trans hqHi_le)
          have hQ1_le_qLo : (Q₁ : ℝ) ≤ (qLo : ℝ) := by exact_mod_cast hqLo_ge
          have hMlo_le_M : (M_lo : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
          have hM_le_Mhi : (M : ℝ) ≤ (M_hi : ℝ) := by exact_mod_cast hM_le_hi
          have hQ1_pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (by omega : 0 < Q₁)
          have hMlo_pos : (0 : ℝ) < (M_lo : ℝ) := by exact_mod_cast (by omega : 0 < M_lo)
          have hsqMlo_pos : (0 : ℝ) < Real.sqrt (M_lo : ℝ) := Real.sqrt_pos.mpr hMlo_pos
          have hsq4Mlo_pos : (0 : ℝ) < Real.sqrt (Real.sqrt (M_lo : ℝ)) := Real.sqrt_pos.mpr hsqMlo_pos
          have ht1 : (K : ℝ) ^ 2 * (qLo : ℝ) * Real.sqrt (X : ℝ) ≤
              (K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqLo_le_Q2 (sq_nonneg _))
              (Real.sqrt_nonneg _)
          have ht2 : (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M : ℝ) ≤
              (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqMlo_pos (Real.sqrt_le_sqrt hMlo_le_M)
          have ht3 : Real.sqrt ((M : ℝ) * (X : ℝ)) ≤ Real.sqrt ((M_hi : ℝ) * (X : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hM_le_Mhi (Nat.cast_nonneg X))
          have ht4 : (X : ℝ) / (qLo : ℝ) ≤ (X : ℝ) / (Q₁ : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg X) hQ1_pos hQ1_le_qLo
          have ht6 : (X : ℝ) / Real.sqrt (Real.sqrt (M : ℝ)) ≤
              (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg X) hsq4Mlo_pos
              (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hMlo_le_M))
          have ht7 : Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M : ℝ) * (X : ℝ))) ≤
              Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht3) (Real.sqrt_nonneg _)
          linarith
      calc (∑ tm ∈ Finset.range TM, _)
          ≤ ∑ _tm ∈ Finset.range TM,
              (40 * A * B * (harmonicSum X) ^ 64 *
                ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
                 (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) +
                 Real.sqrt ((M_hi : ℝ) * (X : ℝ)) +
                 (X : ℝ) / (Q₁ : ℝ) +
                 (X : ℝ) / (K : ℝ) +
                 (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) +
                 Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ))))) :=
            Finset.sum_le_sum hterm_m
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (∑ tq ∈ Finset.range TQ, _)
      ≤ ∑ _tq ∈ Finset.range TQ,
          (((TM : ℕ) : ℝ) *
            (40 * A * B * (harmonicSum X) ^ 64 *
              ((K : ℝ) ^ 2 * (Q₂ : ℝ) * Real.sqrt (X : ℝ) +
               (K : ℝ) ^ 2 * (X : ℝ) / Real.sqrt (M_lo : ℝ) +
               Real.sqrt ((M_hi : ℝ) * (X : ℝ)) +
               (X : ℝ) / (Q₁ : ℝ) +
               (X : ℝ) / (K : ℝ) +
               (X : ℝ) / Real.sqrt (Real.sqrt (M_lo : ℝ)) +
               Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt ((M_hi : ℝ) * (X : ℝ)))))) :=
        Finset.sum_le_sum hq_block
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end TruthMines.UnconditionalPrimeGaps
