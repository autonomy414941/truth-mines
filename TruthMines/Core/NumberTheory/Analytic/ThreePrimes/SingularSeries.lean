module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.RamanujanSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The singular series of the ternary Goldbach problem

The singular series is the Euler product
`𝔖(N) = ∏_{p ∣ N} (1 - (p - 1)⁻²) ∏_{p ∤ N} (1 + (p - 1)⁻³)` (`ternarySingularSeries`).

* `hasProd_ternaryLocalFactor`: the product converges, and equals `∑_q μ(q) c_q(N) / φ(q)³` with
  `c_q(N)` the Ramanujan sum.
* `exists_abs_ternarySingularSeries_sub_le`: cutting the series at `q ≤ Q` costs `O(1 / √Q)`,
  uniformly in `N`.
* `one_le_ternarySingularSeries`: `𝔖(N) ≥ 1` for odd `N`.

Three lemmas are shared with the binary problem: `one_le_of_hasProd_primes` (a lower bound for an
Euler product), `card_primeFactors_mul_log_two_le` and `rpow_le_totient`.

## References

* H. Davenport, *Multiplicative Number Theory*, §26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.1.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

/-- The Euler factor at `p` of the singular series of the ternary Goldbach problem. -/
noncomputable def ternaryLocalFactor (N p : ℕ) : ℝ :=
  if p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 + 1 / ((p : ℝ) - 1) ^ 3

/-- **The singular series of the ternary Goldbach problem**,
`𝔖(N) = ∏_{p ∣ N} (1 - (p - 1)⁻²) ∏_{p ∤ N} (1 + (p - 1)⁻³)`. -/
noncomputable def ternarySingularSeries (N : ℕ) : ℝ := ∏' p : Nat.Primes, ternaryLocalFactor N p

/-- The coefficient `μ(q) c_q(N) / φ(q)³` of the singular series, as a real arithmetic function
of `q`. -/
noncomputable def ternaryCoeff (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q ↦ μ q * (divisorCoeff N * (μ : ArithmeticFunction ℝ)) q / (q.totient : ℝ) ^ 3, by simp⟩

theorem ternaryCoeff_apply (N q : ℕ) : ternaryCoeff N q =
    μ q * (divisorCoeff N * (μ : ArithmeticFunction ℝ)) q / (q.totient : ℝ) ^ 3 := rfl

theorem ofReal_ternaryCoeff (N q : ℕ) :
    (ternaryCoeff N q : ℂ) = μ q * ramanujanSum q N / (q.totient : ℂ) ^ 3 := by
  rw [ternaryCoeff_apply, ramanujanSum_eq_divisorCoeff_mul_moebius]
  push_cast
  rfl

private theorem isMultiplicative_ternaryCoeff (N : ℕ) : (ternaryCoeff N).IsMultiplicative := by
  have h := isMultiplicative_divisorCoeff_mul_moebius N
  refine ⟨by simp [ternaryCoeff_apply, h.map_one], fun {a b} hab ↦ ?_⟩
  simp only [ternaryCoeff_apply]
  rw [h.map_mul_of_coprime hab, isMultiplicative_moebius.map_mul_of_coprime hab,
    Nat.totient_mul hab]
  push_cast
  ring

/-! ### Lower bound for Euler's function -/

/-- For a finite set `s` of integers at least `2`, `∏_{p ∈ s} (1 - 1 / p) ≥ 1 / (|s| + 1)`. -/
theorem one_div_card_le_prod (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    1 / ((#s : ℝ) + 1) ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h ↦ lt_irrefl _ (hmax a h)
    have h1 : #s + 2 ≤ a := by
      have h2 : s ⊆ Ico 2 a := fun x hx ↦ mem_Ico.2 ⟨hs x (mem_insert_of_mem hx), hmax x hx⟩
      have h3 := card_le_card h2
      have h4 := hs a (mem_insert_self a s)
      rw [Nat.card_Ico] at h3
      omega
    have h1r : (#s : ℝ) + 2 ≤ a := by exact_mod_cast h1
    have h5 : ((#s : ℝ) + 1) / (#s + 2) ≤ 1 - (a : ℝ)⁻¹ := by
      have h6 : (a : ℝ)⁻¹ ≤ ((#s : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) h1r
      have h7 : ((#s : ℝ) + 1) / (#s + 2) = 1 - ((#s : ℝ) + 2)⁻¹ := by
        field_simp
        ring
      linarith
    rw [prod_insert ha, card_insert_of_notMem ha]
    calc (1 : ℝ) / ((#s + 1 : ℕ) + 1) = ((#s : ℝ) + 1) / (#s + 2) * (1 / (#s + 1)) := by
          push_cast
          field_simp
          ring
      _ ≤ _ := mul_le_mul h5 (ih fun p hp ↦ hs p (mem_insert_of_mem hp)) (by positivity)
          (le_trans (by positivity) h5)

/-- An integer `q ≥ 1` has at most `log q / log 2` prime factors. -/
theorem card_primeFactors_mul_log_two_le {q : ℕ} (hq : 0 < q) :
    #q.primeFactors * Real.log 2 ≤ Real.log q := by
  have h3 : 2 ^ #q.primeFactors ≤ q :=
    (pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h3)

/-- `φ(q) ≥ q^{7/8} / 13`. -/
theorem rpow_le_totient {q : ℕ} (hq : 0 < q) :
    (q : ℝ) ^ (7 / 8 : ℝ) ≤ 13 * q.totient := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors q
    have h' := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at h'
    exact h'
  have h2 := one_div_card_le_prod q.primeFactors fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).two_le
  have h4 := card_primeFactors_mul_log_two_le hq
  have h5 : Real.log q ≤ 8 * (q : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div hqr.le (by norm_num : (0 : ℝ) < 1 / 8)
    linarith
  have h6 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
  have h7 : (#q.primeFactors : ℝ) + 1 ≤ 13 * (q : ℝ) ^ (1 / 8 : ℝ) := by
    nlinarith [Real.log_two_gt_d9, (Nat.cast_nonneg #q.primeFactors : (0 : ℝ) ≤ _)]
  have h8 : (q : ℝ) = (q : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hqr]
    norm_num
  have h9 : (0 : ℝ) < (q : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have h10 : (q : ℝ) / (#q.primeFactors + 1) ≤ q.totient := by
    rw [h1, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h2 hqr.le
  rw [div_le_iff₀ (by exact_mod_cast Nat.succ_pos _)] at h10
  refine le_of_mul_le_mul_right ?_ h9
  calc (q : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) = q := h8.symm
    _ ≤ q.totient * (#q.primeFactors + 1) := h10
    _ ≤ q.totient * (13 * (q : ℝ) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
    _ = _ := by ring

/-! ### Convergence of the series -/

private theorem abs_ternaryCoeff_mul_sqrt_le (N q : ℕ) :
    |ternaryCoeff N q| * √q ≤ 169 * (1 / (q : ℝ) ^ (5 / 4 : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [Nat.cast_zero, Real.sqrt_zero, mul_zero]
    positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have h1 : |(divisorCoeff N * (μ : ArithmeticFunction ℝ)) q| ≤ q.totient := by
    have h := norm_ramanujanSum_le q N
    rwa [ramanujanSum_eq_divisorCoeff_mul_moebius, Complex.norm_real, Real.norm_eq_abs] at h
  have h2 : |((μ q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have h3 : |ternaryCoeff N q| ≤ 1 / (q.totient : ℝ) ^ 2 := by
    rw [ternaryCoeff_apply, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
      (q.totient : ℝ) ^ 3), div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 1 * (q.totient : ℝ) * (q.totient : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have h4 := rpow_le_totient hq
  have h5 : (q : ℝ) ^ (7 / 4 : ℝ) ≤ 169 * (q.totient : ℝ) ^ 2 := by
    calc (q : ℝ) ^ (7 / 4 : ℝ) = ((q : ℝ) ^ (7 / 8 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqr.le]
          norm_num
      _ ≤ (13 * q.totient : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have h6 : (q : ℝ) ^ (7 / 4 : ℝ) = (q : ℝ) ^ (5 / 4 : ℝ) * √q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hqr]
    norm_num
  calc |ternaryCoeff N q| * √q ≤ 1 / (q.totient : ℝ) ^ 2 * √q := by gcongr
    _ ≤ 169 * (1 / (q : ℝ) ^ (5 / 4 : ℝ)) := by
        rw [one_div_mul_eq_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
          mul_comm, ← h6]
        exact h5

private theorem summable_majorant :
    Summable fun q : ℕ ↦ 169 * (1 / (q : ℝ) ^ (5 / 4 : ℝ)) :=
  (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left _

private theorem abs_ternaryCoeff_le (N q : ℕ) :
    |ternaryCoeff N q| ≤ 169 * (1 / (q : ℝ) ^ (5 / 4 : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  refine le_trans ?_ (abs_ternaryCoeff_mul_sqrt_le N q)
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.2 (by exact_mod_cast hq))

private theorem summable_norm_ternaryCoeff (N : ℕ) : Summable fun q ↦ ‖ternaryCoeff N q‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (abs_ternaryCoeff_le N) summable_majorant

private theorem tsum_ternaryCoeff_prime_pow (N : ℕ) (p : Nat.Primes) :
    ∑' e, ternaryCoeff N ((p : ℕ) ^ e) = ternaryLocalFactor N p := by
  have hp := p.2
  have hp1 : (0 : ℝ) < (p : ℕ) - 1 := by
    have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
    linarith
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_one, pow_zero, pow_one, (isMultiplicative_ternaryCoeff N).map_one,
      ternaryCoeff_apply, divisorCoeff_mul_moebius_prime hp, moebius_apply_prime hp,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le, ternaryLocalFactor]
    split_ifs
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  · intro e he
    rw [mem_range, not_lt] at he
    rw [ternaryCoeff_apply, moebius_eq_zero_of_not_squarefree]
    · simp
    · intro h
      have h1 := (Nat.squarefree_pow_iff hp.ne_one (by omega)).1 h
      omega

/-- **The singular series as an Euler product.** The product over primes that defines `𝔖(N)`
converges to `∑_q μ(q) c_q(N) / φ(q)³`. -/
theorem hasProd_ternaryLocalFactor (N : ℕ) :
    HasProd (fun p : Nat.Primes ↦ ternaryLocalFactor N p) (∑' q, ternaryCoeff N q) := by
  have h := (isMultiplicative_ternaryCoeff N).eulerProduct_hasProd (summable_norm_ternaryCoeff N)
  simpa only [tsum_ternaryCoeff_prime_pow] using h

theorem ternarySingularSeries_eq_tsum (N : ℕ) :
    ternarySingularSeries N = ∑' q, ternaryCoeff N q :=
  (hasProd_ternaryLocalFactor N).tprod_eq

/-- Cutting the singular series at `q ≤ Q` costs `O(1 / √Q)`, uniformly in `N`, and the partial sums
are bounded. -/
theorem exists_abs_ternarySingularSeries_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 0 < Q →
    |ternarySingularSeries N - ∑ q ∈ Ioc 0 Q, ternaryCoeff N q| ≤ C / √Q ∧
      |∑ q ∈ Ioc 0 Q, ternaryCoeff N q| ≤ C := by
  have hs := summable_majorant
  set C := ∑' q : ℕ, 169 * (1 / (q : ℝ) ^ (5 / 4 : ℝ)) with hC
  have hC0 : 0 < C :=
    hs.tsum_pos (fun q ↦ by positivity) 1 (by simp)
  refine ⟨C, hC0, fun N Q hQ ↦ ⟨?_, ?_⟩⟩
  · have hQr : (0 : ℝ) < √Q := Real.sqrt_pos.2 (by exact_mod_cast hQ)
    have hf : Summable (ternaryCoeff N) := (summable_norm_ternaryCoeff N).of_norm
    rw [ternarySingularSeries_eq_tsum, ← hf.sum_add_tsum_compl (s := Ioc 0 Q), add_sub_cancel_left,
      tsum_subtype ((Ioc 0 Q : Finset ℕ) : Set ℕ)ᶜ, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (hs.hasSum.div_const √Q) fun q ↦ ?_
    by_cases hq : q ∈ Ioc 0 Q
    · rw [Set.indicator_of_notMem (by simpa using hq), norm_zero]
      positivity
    · rw [Set.indicator_of_mem (by simpa using hq), le_div_iff₀ hQr]
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp
      have hQq : Q ≤ q := by
        rw [mem_Ioc] at hq
        omega
      refine le_trans ?_ (abs_ternaryCoeff_mul_sqrt_le N q)
      rw [Real.norm_eq_abs]
      gcongr
  · calc _ ≤ ∑ q ∈ Ioc 0 Q, |ternaryCoeff N q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Ioc 0 Q, 169 * (1 / (q : ℝ) ^ (5 / 4 : ℝ)) :=
          sum_le_sum fun q _ ↦ abs_ternaryCoeff_le N q
      _ ≤ C := hs.sum_le_tsum _ fun q _ ↦ by positivity

/-! ### Lower bound for odd `N` -/

private theorem half_le_prod_Icc (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℝ) / 2 ≤ ∏ p ∈ Icc 3 m, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
  have h : ∏ p ∈ Icc 3 m, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) = (m : ℝ) / (2 * ((m : ℝ) - 1)) := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (m : ℝ) ≠ 0 := by linarith
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp), ih]
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [h, div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- An infinite product over the primes is at least `1` if its factor at `2` is `2` and each factor
at an odd prime `p` is at least `1 - (p - 1)⁻²`. -/
theorem one_le_of_hasProd_primes {f : ℕ → ℝ} {a : ℝ}
    (hf : HasProd (fun p : Nat.Primes ↦ f p) a) (h2 : f 2 = 2)
    (h3 : ∀ p : ℕ, 3 ≤ p → 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ f p) : 1 ≤ a := by
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ge_of_tendsto hf ((Filter.eventually_ge_atTop {two}).mono fun s hs ↦ ?_)
  have hmem : two ∈ s := hs (mem_singleton_self two)
  have hge : ∀ p ∈ s.erase two, 3 ≤ (p : ℕ) := fun p hp ↦ by
    have h3 := p.2.two_le
    have h4 : (p : ℕ) ≠ 2 := fun h ↦ (mem_erase.1 hp).1 (Subtype.ext h)
    omega
  have hfac : ∀ p : ℕ, 3 ≤ p → 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧
      1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := fun p hp ↦ by
    have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have h3 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by nlinarith)]
      nlinarith
    have h4 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    constructor <;> linarith
  have hlow : (1 : ℝ) / 2 ≤ ∏ p ∈ s.erase two, f p := by
    calc (1 : ℝ) / 2 ≤ ∏ p ∈ Icc 3 (2 + ∑ p ∈ s, (p : ℕ)), (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) :=
          half_le_prod_Icc _ (by omega)
      _ ≤ ∏ p ∈ (s.erase two).map ⟨fun p : Nat.Primes ↦ (p : ℕ), Subtype.val_injective⟩,
            (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
          refine prod_le_prod_of_subset_of_le_one₀ ?_ (fun p hp ↦ ?_) fun p hp _ ↦ ?_
          · intro p hp
            rw [mem_map] at hp
            obtain ⟨r, hr, rfl⟩ := hp
            have h3 : (r : ℕ) ≤ ∑ p ∈ s, (p : ℕ) :=
              single_le_sum (f := fun p : Nat.Primes ↦ (p : ℕ)) (fun _ _ ↦ Nat.zero_le _)
                (mem_of_mem_erase hr)
            exact mem_Icc.2 ⟨hge r hr, h3.trans (Nat.le_add_left _ _)⟩
          · exact (hfac p (mem_Icc.1 hp).1).1
          · exact (hfac p (mem_Icc.1 hp).1).2
      _ = ∏ p ∈ s.erase two, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by rw [prod_map]; rfl
      _ ≤ _ := prod_le_prod₀ (fun p hp ↦ (hfac _ (hge p hp)).1) fun p hp ↦ h3 p (hge p hp)
  have htwo : f (two : ℕ) = 2 := h2
  rw [← mul_prod_erase s _ hmem, htwo]
  linarith

/-- **The singular series is at least `1` for odd `N`.** -/
theorem one_le_ternarySingularSeries {N : ℕ} (hN : Odd N) : 1 ≤ ternarySingularSeries N := by
  rw [ternarySingularSeries_eq_tsum]
  refine one_le_of_hasProd_primes (f := ternaryLocalFactor N) (hasProd_ternaryLocalFactor N) ?_
    fun p hp ↦ ?_
  · have h2N : ¬ 2 ∣ N := by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.2 hN
    rw [ternaryLocalFactor, ite_eq_right h2N]
    norm_num
  · have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
    rw [ternaryLocalFactor]
    split_ifs
    · exact le_rfl
    · have h3 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      have h4 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 3 := by
        have : (0 : ℝ) ≤ p - 1 := by linarith
        positivity
      linarith

end TruthMines.Core.NumberTheory.Analytic
