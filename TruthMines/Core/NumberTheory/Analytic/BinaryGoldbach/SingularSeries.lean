module

public import TruthMines.Core.NumberTheory.Analytic.BinaryGoldbach.RamanujanBound
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.SingularSeries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The singular series of the binary Goldbach problem

The singular series is the Euler product
`𝔖(n) = ∏_{p ∣ n} (1 + (p - 1)⁻¹) ∏_{p ∤ n} (1 - (p - 1)⁻²)` (`binarySingularSeries`).

* `hasProd_binaryLocalFactor`: for `n ≥ 1` the product converges to `∑_q μ(q)² c_q(n) / φ(q)²`.
* `binarySingularSeries_eq_zero`, `one_le_binarySingularSeries`: `𝔖(n) = 0` for odd `n`, and
  `𝔖(n) ≥ 1` for even `n ≥ 1`.
* `tsum_abs_binaryCoeff_le`: the series converges absolutely, with sum at most `4 (ω(n) + 1)`.
* `exists_sum_sq_binarySingularSeries_sub_le`: cutting the series at `q ≤ Q` costs
  `O(N (1 + log N) Q^{-1/8})` in mean square over `n ≤ N`. In contrast to the ternary problem there
  is no useful bound for the tail that is uniform in `n`.

## References

* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.2.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

/-- The factor at `p` of the singular series of the binary Goldbach problem. -/
noncomputable def binaryLocalFactor (n p : ℕ) : ℝ :=
  if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2

/-- **The singular series of the binary Goldbach problem**,
`𝔖(n) = ∏_{p ∣ n} (1 + (p - 1)⁻¹) ∏_{p ∤ n} (1 - (p - 1)⁻²)`. -/
noncomputable def binarySingularSeries (n : ℕ) : ℝ := ∏' p : Nat.Primes, binaryLocalFactor n p

/-- The coefficient `μ(q)² c_q(n) / φ(q)²` of the singular series, as a real arithmetic function
of `q`. -/
noncomputable def binaryCoeff (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q ↦ (μ q : ℝ) ^ 2 * (divisorCoeff n * (μ : ArithmeticFunction ℝ)) q / (q.totient : ℝ) ^ 2,
    by simp⟩

theorem binaryCoeff_apply (n q : ℕ) : binaryCoeff n q =
    (μ q : ℝ) ^ 2 * (divisorCoeff n * (μ : ArithmeticFunction ℝ)) q / (q.totient : ℝ) ^ 2 := rfl

theorem ofReal_binaryCoeff (n q : ℕ) :
    (binaryCoeff n q : ℂ) = (μ q : ℂ) ^ 2 * ramanujanSum q n / (q.totient : ℂ) ^ 2 := by
  rw [binaryCoeff_apply, ramanujanSum_eq_divisorCoeff_mul_moebius]
  push_cast
  rfl

private theorem isMultiplicative_binaryCoeff (n : ℕ) : (binaryCoeff n).IsMultiplicative := by
  have h := isMultiplicative_divisorCoeff_mul_moebius n
  refine ⟨by simp [binaryCoeff_apply, h.map_one], fun {a b} hab ↦ ?_⟩
  simp only [binaryCoeff_apply]
  rw [h.map_mul_of_coprime hab, isMultiplicative_moebius.map_mul_of_coprime hab,
    Nat.totient_mul hab]
  push_cast
  ring

/-! ### Convergence of the series -/

private theorem card_divisors_le_two_mul_sqrt (q : ℕ) : (#q.divisors : ℝ) ≤ 2 * √q := by
  have h1 : #q.divisors ≤ 2 * Nat.sqrt q := by
    have h2 : q.divisors ⊆ Ioc 0 (Nat.sqrt q) ∪ (Ioc 0 (Nat.sqrt q)).image (q / ·) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨⟨e, rfl⟩, h0⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h])
      have he0 : 0 < e := Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h])
      rw [mem_union, mem_image]
      rcases le_total d e with h | h
      · exact .inl (mem_Ioc.2 ⟨hd0, Nat.le_sqrt.2 (Nat.mul_le_mul_left d h)⟩)
      · exact .inr ⟨e, mem_Ioc.2 ⟨he0, Nat.le_sqrt.2 (Nat.mul_le_mul_right e h)⟩,
          Nat.mul_div_cancel _ he0⟩
    refine (card_le_card h2).trans ((card_union_le _ _).trans ?_)
    have h3 : #((Ioc 0 (Nat.sqrt q)).image (q / ·)) ≤ #(Ioc 0 (Nat.sqrt q)) := card_image_le
    rw [Nat.card_Ioc] at h3 ⊢
    omega
  calc (#q.divisors : ℝ) ≤ 2 * (Nat.sqrt q : ℝ) := by exact_mod_cast h1
    _ ≤ 2 * √q := by gcongr; exact Real.nat_sqrt_le_real_sqrt

/-- The coefficients of the singular series on average over `n ≤ N`. -/
private theorem sum_abs_binaryCoeff_le (N q : ℕ) :
    ∑ n ∈ Ioc 0 N, |binaryCoeff n q| ≤ N * (338 * (1 / (q : ℝ) ^ (5 / 4 : ℝ))) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have h1 : ∀ n, |binaryCoeff n q| ≤ ‖ramanujanSum q n‖ / (q.totient : ℝ) ^ 2 := fun n ↦ by
    have h2 : ((μ q : ℤ) : ℝ) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact_mod_cast abs_moebius_le_one
    rw [binaryCoeff_apply, ramanujanSum_eq_divisorCoeff_mul_moebius, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ((μ q : ℤ) : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < (q.totient : ℝ) ^ 2)]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) h2
  have h5 : (q : ℝ) ^ (7 / 4 : ℝ) ≤ 169 * (q.totient : ℝ) ^ 2 := by
    calc (q : ℝ) ^ (7 / 4 : ℝ) = ((q : ℝ) ^ (7 / 8 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqr.le]
          norm_num
      _ ≤ (13 * q.totient : ℝ) ^ 2 := by gcongr; exact rpow_le_totient hq
      _ = _ := by ring
  have h6 : (q : ℝ) ^ (7 / 4 : ℝ) = (q : ℝ) ^ (5 / 4 : ℝ) * √q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hqr]
    norm_num
  calc ∑ n ∈ Ioc 0 N, |binaryCoeff n q|
      ≤ (∑ n ∈ Ioc 0 N, ‖ramanujanSum q n‖) / (q.totient : ℝ) ^ 2 := by
        rw [sum_div]
        exact sum_le_sum fun n _ ↦ h1 n
    _ ≤ N * (2 * √q) / (q.totient : ℝ) ^ 2 := by
        gcongr
        refine (sum_norm_ramanujanSum_le q N).trans ?_
        gcongr
        exact card_divisors_le_two_mul_sqrt q
    _ ≤ _ := by
        rw [mul_div_assoc]
        gcongr
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * √q * (q : ℝ) ^ (5 / 4 : ℝ) = 2 * (q : ℝ) ^ (7 / 4 : ℝ) := by rw [h6]; ring
          _ ≤ 2 * (169 * (q.totient : ℝ) ^ 2) := by gcongr
          _ = _ := by ring

private theorem summable_abs_binaryCoeff {n : ℕ} (hn : 0 < n) :
    Summable fun q ↦ |binaryCoeff n q| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun q ↦ ?_)
    (((Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 338).mul_left
      (n : ℝ))
  exact (single_le_sum (f := fun m ↦ |binaryCoeff m q|) (fun _ _ ↦ abs_nonneg _)
    (mem_Ioc.2 ⟨hn, le_rfl⟩)).trans (sum_abs_binaryCoeff_le n q)

private theorem binaryCoeff_prime_pow_of_two_le {p : ℕ} (hp : p.Prime) (n : ℕ) {e : ℕ}
    (he : 2 ≤ e) : binaryCoeff n (p ^ e) = 0 := by
  rw [binaryCoeff_apply, moebius_eq_zero_of_not_squarefree]
  · simp
  · intro h
    have h1 := (Nat.squarefree_pow_iff hp.ne_one (by omega)).1 h
    omega

private theorem binaryCoeff_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    binaryCoeff n p = if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2) := by
  have hp1 : (0 : ℝ) < (p : ℕ) - 1 := by
    have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
    linarith
  rw [binaryCoeff_apply, divisorCoeff_mul_moebius_prime hp, moebius_apply_prime hp,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  split_ifs
  · push_cast
    field_simp
  · push_cast
    field_simp
    ring

/-- **The singular series as an Euler product.** For `n ≥ 1` the product over primes that defines
`𝔖(n)` converges to `∑_q μ(q)² c_q(n) / φ(q)²`. -/
theorem hasProd_binaryLocalFactor {n : ℕ} (hn : 0 < n) :
    HasProd (fun p : Nat.Primes ↦ binaryLocalFactor n p) (∑' q, binaryCoeff n q) := by
  have h := (isMultiplicative_binaryCoeff n).eulerProduct_hasProd (summable_abs_binaryCoeff hn)
  convert h using 2 with p
  rw [tsum_eq_sum (s := range 2) fun e he ↦ binaryCoeff_prime_pow_of_two_le p.2 n (by
      rwa [mem_range, not_lt] at he),
    sum_range_succ, sum_range_one, pow_zero, pow_one, (isMultiplicative_binaryCoeff n).map_one,
    binaryCoeff_prime p.2, binaryLocalFactor]
  split_ifs <;> ring

theorem binarySingularSeries_eq_tsum {n : ℕ} (hn : 0 < n) :
    binarySingularSeries n = ∑' q, binaryCoeff n q :=
  (hasProd_binaryLocalFactor hn).tprod_eq

/-- The singular series vanishes for odd `n`. -/
theorem binarySingularSeries_eq_zero {n : ℕ} (hn : Odd n) : binarySingularSeries n = 0 := by
  refine tprod_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, ?_⟩
  have h2 : ¬ 2 ∣ n := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hn
  change binaryLocalFactor n 2 = 0
  rw [binaryLocalFactor, ite_eq_right h2]
  norm_num

/-- **The singular series is at least `1` for even `n`.** -/
theorem one_le_binarySingularSeries {n : ℕ} (hn : 0 < n) (hn2 : Even n) :
    1 ≤ binarySingularSeries n := by
  rw [binarySingularSeries_eq_tsum hn]
  refine one_le_of_hasProd_primes (f := binaryLocalFactor n) (hasProd_binaryLocalFactor hn) ?_
    fun p hp ↦ ?_
  · rw [binaryLocalFactor, ite_eq_left (even_iff_two_dvd.1 hn2)]
    norm_num
  · have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
    rw [binaryLocalFactor]
    split_ifs
    · have h3 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      have h4 : 0 ≤ 1 / ((p : ℝ) - 1) := by
        have : (0 : ℝ) ≤ p - 1 := by linarith
        positivity
      linarith
    · exact le_rfl

/-! ### The absolute bound -/

private theorem prod_Icc_one_add_le (m : ℕ) :
    ∏ k ∈ Icc 2 (m + 2), ((1 : ℝ) + 1 / ((k : ℝ) - 1) ^ 2) ≤ 4 * ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      prod_insert (by simp)]
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    push_cast
    rw [show (m : ℝ) + 2 + 1 - 1 = m + 2 by ring]
    have h1 : (1 + 1 / ((m : ℝ) + 2) ^ 2) * (4 * (m + 1) / (m + 2)) =
        4 * (((m : ℝ) + 2) ^ 2 + 1) * (m + 1) / (m + 2) ^ 3 := by
      field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((m : ℝ) + 2)]

/-- **Absolute bound for the singular series**: `∑_q |μ(q)² c_q(n) / φ(q)²| ≤ 4 (ω(n) + 1)`. -/
theorem tsum_abs_binaryCoeff_le {n : ℕ} (hn : 0 < n) :
    ∑' q, |binaryCoeff n q| ≤ 4 * (#n.primeFactors + 1) := by
  have hmul := isMultiplicative_binaryCoeff n
  have hsum := summable_abs_binaryCoeff hn
  have h := EulerProduct.eulerProduct_hasProd (f := fun q ↦ |binaryCoeff n q|)
    (by simp [hmul.map_one]) (fun {a b} hab ↦ by rw [hmul.map_mul_of_coprime hab, abs_mul])
    (by simpa using hsum) (by simp)
  have hloc : ∀ p : Nat.Primes, ∑' e, |binaryCoeff n ((p : ℕ) ^ e)| ≤
      (if (p : ℕ) ∣ n then (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ else 1) * (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    intro p
    have hp1 : (0 : ℝ) < (p : ℕ) - 1 := by
      have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
      linarith
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    rw [tsum_eq_sum (s := range 2) fun e he ↦ by
        rw [binaryCoeff_prime_pow_of_two_le p.2 n (by rwa [mem_range, not_lt] at he), abs_zero],
      sum_range_succ, sum_range_one, pow_zero, pow_one, hmul.map_one, abs_one,
      binaryCoeff_prime p.2]
    split_ifs
    · have h1 : (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ = 1 + 1 / (((p : ℕ) : ℝ) - 1) := by
        have h2 : 1 - ((p : ℕ) : ℝ)⁻¹ ≠ 0 := by
          rw [← one_div, one_sub_div hp0.ne']
          positivity
        field_simp
        ring
      rw [h1, abs_of_pos (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (by
        have : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
        linarith)
    · rw [abs_neg, abs_of_pos (by positivity), one_mul]
  refine le_of_tendsto h (Filter.Eventually.of_forall fun s ↦ ?_)
  refine (prod_le_prod₀ (fun p _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) fun p _ ↦ hloc p).trans ?_
  rw [prod_mul_distrib, mul_comm]
  set ι : Nat.Primes ↪ ℕ := ⟨fun p : Nat.Primes ↦ (p : ℕ), Subtype.val_injective⟩ with hι
  have h1 : ∏ p ∈ s, (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 2) ≤ 4 := by
    calc ∏ p ∈ s, (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 2)
        = ∏ k ∈ s.map ι, (1 + 1 / ((k : ℝ) - 1) ^ 2) := by rw [prod_map]; rfl
      _ ≤ ∏ k ∈ Icc 2 (∑ p ∈ s, (p : ℕ) + 2), (1 + 1 / ((k : ℝ) - 1) ^ 2) := by
          refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun k _ ↦ by positivity) fun k _ _ ↦ ?_
          · intro k hk
            rw [mem_map] at hk
            obtain ⟨p, hp, rfl⟩ := hk
            have h3 : (p : ℕ) ≤ ∑ p ∈ s, (p : ℕ) :=
              single_le_sum (f := fun p : Nat.Primes ↦ (p : ℕ)) (fun _ _ ↦ Nat.zero_le _) hp
            exact mem_Icc.2 ⟨p.2.two_le, h3.trans (Nat.le_add_right _ _)⟩
          · have : 0 ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
            linarith
      _ ≤ _ := prod_Icc_one_add_le _
      _ ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have h2 : ∏ p ∈ s, (if (p : ℕ) ∣ n then (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ else 1) ≤
      #n.primeFactors + 1 := by
    have hinv : ∀ p ∈ n.primeFactors, 0 < 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := fun p hp ↦ by
      have h3 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have h4 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3
      have h5 : 0 < (p : ℝ)⁻¹ := by positivity
      constructor <;> linarith
    calc ∏ p ∈ s, (if (p : ℕ) ∣ n then (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ else 1)
        = ∏ p ∈ (s.filter fun p : Nat.Primes ↦ (p : ℕ) ∣ n).map ι, (1 - (p : ℝ)⁻¹)⁻¹ := by
          rw [prod_map, prod_filter]
          rfl
      _ ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
          refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun p hp ↦ ?_) fun p hp _ ↦
            (one_le_inv₀ (hinv p hp).1).2 (hinv p hp).2
          · intro p hp
            rw [mem_map] at hp
            obtain ⟨r, hr, rfl⟩ := hp
            exact Nat.mem_primeFactors.2 ⟨r.2, (mem_filter.1 hr).2, hn.ne'⟩
          · rw [mem_map] at hp
            obtain ⟨r, hr, rfl⟩ := hp
            exact inv_nonneg.2 (hinv r (Nat.mem_primeFactors.2
              ⟨r.2, (mem_filter.1 hr).2, hn.ne'⟩)).1.le
      _ ≤ _ := by
          rw [prod_inv_distrib]
          have h3 := one_div_card_le_prod n.primeFactors fun p hp ↦
            (Nat.prime_of_mem_primeFactors hp).two_le
          refine (inv_anti₀ (by positivity) h3).trans (le_of_eq ?_)
          rw [one_div, inv_inv]
  exact mul_le_mul h1 h2 (prod_nonneg fun p _ ↦ by
    split_ifs
    · have h3 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
      exact inv_nonneg.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ h3.le))
    · exact zero_le_one) (by norm_num)

/-- The absolute bound in terms of `log N`. -/
theorem tsum_abs_binaryCoeff_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    ∑' q, |binaryCoeff n q| ≤ 6 * (1 + Real.log N) := by
  refine (tsum_abs_binaryCoeff_le hn).trans ?_
  have h1 := card_primeFactors_mul_log_two_le hn
  have h2 : Real.log n ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnN)
  nlinarith [Real.log_two_gt_d9, (Nat.cast_nonneg #n.primeFactors : (0 : ℝ) ≤ _)]

/-- The partial sums of the singular series are at most `6 (1 + log N)` for `n ≤ N`. -/
theorem abs_sum_binaryCoeff_le {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) (Q : ℕ) :
    |∑ q ∈ Ioc 0 Q, binaryCoeff n q| ≤ 6 * (1 + Real.log N) :=
  (abs_sum_le_sum_abs _ _).trans (((summable_abs_binaryCoeff hn).sum_le_tsum _ fun _ _ ↦
    abs_nonneg _).trans (tsum_abs_binaryCoeff_le_log hn hnN))

/-! ### The tail on average -/

private theorem abs_binarySingularSeries_sub_le {n : ℕ} (hn : 0 < n) (Q : ℕ) :
    |binarySingularSeries n - ∑ q ∈ Ioc 0 Q, binaryCoeff n q| ≤
      ∑' q, if q ∈ Ioc 0 Q then 0 else |binaryCoeff n q| := by
  have hs := summable_abs_binaryCoeff hn
  have hs' : Summable fun q ↦ if q ∈ Ioc 0 Q then 0 else |binaryCoeff n q| :=
    Summable.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity)
      (fun q ↦ by split_ifs <;> first | exact abs_nonneg _ | exact le_rfl) hs
  rw [binarySingularSeries_eq_tsum hn, ← hs.of_abs.sum_add_tsum_compl (s := Ioc 0 Q),
    add_sub_cancel_left, tsum_subtype ((Ioc 0 Q : Finset ℕ) : Set ℕ)ᶜ, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs'.hasSum fun q ↦ ?_
  by_cases hq : q ∈ Ioc 0 Q
  · rw [Set.indicator_of_notMem (by simpa using hq), norm_zero, ite_eq_left hq]
  · rw [Set.indicator_of_mem (by simpa using hq), ite_eq_right hq, Real.norm_eq_abs]

/-- **The tail of the singular series in mean square**: cutting the series at `q ≤ Q` costs
`O(N (1 + log N) Q^{-1/8})` in the sum over `n ≤ N` of the squares of the errors. -/
theorem exists_sum_sq_binarySingularSeries_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 0 < Q →
    ∑ n ∈ Ioc 0 N, (binarySingularSeries n - ∑ q ∈ Ioc 0 Q, binaryCoeff n q) ^ 2 ≤
      C * N * (1 + Real.log N) / (Q : ℝ) ^ (1 / 8 : ℝ) := by
  have hmaj : Summable fun q : ℕ ↦ 338 * (1 / (q : ℝ) ^ (9 / 8 : ℝ)) :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left _
  set K := ∑' q : ℕ, 338 * (1 / (q : ℝ) ^ (9 / 8 : ℝ)) with hK
  have hK0 : 0 < K := hmaj.tsum_pos (fun q ↦ by positivity) 1 (by simp)
  refine ⟨6 * K, by positivity, fun N Q hQ ↦ ?_⟩
  have hQr : (0 : ℝ) < (Q : ℝ) ^ (1 / 8 : ℝ) := by
    have : (0 : ℝ) < Q := by exact_mod_cast hQ
    positivity
  have hL : 0 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
  set u : ℕ → ℕ → ℝ := fun n q ↦ if q ∈ Ioc 0 Q then 0 else |binaryCoeff n q| with hu
  have hu0 : ∀ n q, 0 ≤ u n q := fun n q ↦ by
    simp only [hu]
    split_ifs <;> positivity
  have hule : ∀ n q, u n q ≤ |binaryCoeff n q| := fun n q ↦ by
    simp only [hu]
    split_ifs <;> first | exact abs_nonneg _ | exact le_rfl
  have hus : ∀ n ∈ Ioc 0 N, Summable (u n) := fun n hn ↦
    Summable.of_nonneg_of_le (hu0 n) (hule n) (summable_abs_binaryCoeff (mem_Ioc.1 hn).1)
  -- the tail in mean
  have h1 : ∑ n ∈ Ioc 0 N, ∑' q, u n q ≤ N * (K / (Q : ℝ) ^ (1 / 8 : ℝ)) := by
    rw [← Summable.tsum_finsetSum hus]
    refine (Summable.tsum_le_tsum (fun q ↦ ?_) (summable_sum hus)
      ((hmaj.div_const ((Q : ℝ) ^ (1 / 8 : ℝ))).mul_left (N : ℝ))).trans (le_of_eq ?_)
    · by_cases hq : q ∈ Ioc 0 Q
      · simp only [hu, ite_eq_left hq, sum_const_zero]
        positivity
      · refine (sum_le_sum fun n _ ↦ hule n q).trans ((sum_abs_binaryCoeff_le N q).trans ?_)
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · simp
        have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
        have hQq : (Q : ℝ) ≤ q := by
          rw [mem_Ioc] at hq
          exact_mod_cast (show Q ≤ q by omega)
        have h2 : (q : ℝ) ^ (5 / 4 : ℝ) = (q : ℝ) ^ (9 / 8 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hqr]
          norm_num
        rw [h2, mul_div_assoc, div_div]
        gcongr
    · rw [tsum_mul_left, tsum_div_const]
  calc ∑ n ∈ Ioc 0 N, (binarySingularSeries n - ∑ q ∈ Ioc 0 Q, binaryCoeff n q) ^ 2
      ≤ ∑ n ∈ Ioc 0 N, 6 * (1 + Real.log N) * ∑' q, u n q := by
        refine sum_le_sum fun n hn ↦ ?_
        have h2 := abs_binarySingularSeries_sub_le (mem_Ioc.1 hn).1 Q
        have h3 : ∑' q, u n q ≤ 6 * (1 + Real.log N) :=
          ((hus n hn).tsum_le_tsum (hule n) (summable_abs_binaryCoeff (mem_Ioc.1 hn).1)).trans
            (tsum_abs_binaryCoeff_le_log (mem_Ioc.1 hn).1 (mem_Ioc.1 hn).2)
        rw [← sq_abs, sq]
        exact mul_le_mul (h2.trans h3) h2 (abs_nonneg _) (by positivity)
    _ ≤ 6 * (1 + Real.log N) * (N * (K / (Q : ℝ) ^ (1 / 8 : ℝ))) := by
        rw [← mul_sum]
        gcongr
    _ = _ := by ring

end TruthMines.Core.NumberTheory.Analytic
