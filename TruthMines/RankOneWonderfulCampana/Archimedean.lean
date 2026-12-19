module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds

/-!
# Archimedean determinant weight, monotone Riemann sums, and sub-power divisor bounds

Analytic ingredients connecting the discrete coprime determinant main term on `[-N, N]⁴`
to the continuous Archimedean density `archWeight (m / N²)` and the Tamagawa factor `6 / π²`:
* Sub-power divisor and logarithmic bounds (`four_pow_omega_le_sq_divisors`,
  `divisor_card_le_rpow`, `one_add_log_le_rpow`);
* Möbius reciprocal-square series `(∑' e : ℕ, μ(e) / e²) = 6 / π²` with explicit partial-sum
  tail bound `≤ 1 / M` (`abs_sum_moebius_div_sq_sub_le`);
* General 1D monotone and antitone Riemann sum bounds via telescoping endpoint variation;
* Exact evaluation of the 1D triangular slice integral `∫ z in (0)..x, archPhi λ x z =
  archTriangle λ x`, eliminating the `(x, z) → (0, 0)` Jacobian singularity and showing
  `archWeight λ` is bounded in `[0, 16]`, antitone on `[0, ∞)`, strictly positive on `[0, 2)`,
  and `0` on `[2, ∞)`;
* Coprime 2D lattice-to-integral approximation `coprime_sum_archPhi_approx`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.omega

@[expose] public noncomputable section

namespace RankOneWonderfulCampana

/-! ## Sub-power divisor and logarithmic bounds -/

/-- `4^{ω(n)} ≤ τ(n)²` for every positive integer `n ≥ 1`. -/
lemma four_pow_omega_le_sq_divisors {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ) ^ (ω n) ≤ (n.divisors.card : ℝ) ^ 2 := by
  suffices h2 : 2 ^ (ω n) ≤ n.divisors.card by
    have h2r : ((2 : ℝ) ^ (ω n)) ≤ (n.divisors.card : ℝ) := by exact_mod_cast h2
    calc
      (4 : ℝ) ^ (ω n) = ((2 : ℝ) ^ (ω n)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (n.divisors.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2r 2
  revert hn
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun m => 1 ≤ m → 2 ^ (ω m) ≤ m.divisors.card)
    ?_ ?_ ?_ ?_ n
  · intro p k hp hk _
    rw [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk.ne', pow_one,
      Nat.divisors_prime_pow hp, card_map, card_range]
    omega
  · intro h0; omega
  · intro _
    rw [ArithmeticFunction.cardDistinctFactors_one, pow_zero]
    decide
  · intro a b ha hb hcop iha ihb _
    rw [ArithmeticFunction.cardDistinctFactors_mul hcop, pow_add,
      hcop.card_divisors_mul]
    exact Nat.mul_le_mul (iha ha.le) (ihb hb.le)

/-- Elementary multiplicative divisor bound: for every `ε > 0`, there exists `C > 0`
such that `τ(n) ≤ C * n^ε` for all `n ≥ 1`. -/
lemma divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P₀ : ℕ := ⌈(4 : ℝ) ^ (1 / ε)⌉₊ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M₀ : ℝ := 2 + 2 / (ε * Real.log 2)
  have hM₀_ge1 : 1 ≤ M₀ := by
    have : 0 < 2 / (ε * Real.log 2) := by positivity
    dsimp [M₀]; linarith
  let smallCount (n : ℕ) : ℕ := #(n.primeFactors.filter (· < P₀))
  have hsmall_le (n : ℕ) : smallCount n ≤ P₀ := by
    dsimp [smallCount]
    refine (card_le_card (t := Finset.range P₀) fun p hp => ?_).trans (le_of_eq (card_range P₀))
    exact mem_range.mpr (mem_filter.mp hp).2
  have hmult : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ M₀ ^ (smallCount n) * (n : ℝ) ^ ε := by
    intro n
    refine Nat.recOnPosPrimePosCoprime
      (motive := fun m => 1 ≤ m → (m.divisors.card : ℝ) ≤ M₀ ^ (smallCount m) * (m : ℝ) ^ ε)
      ?_ ?_ ?_ ?_ n
    · intro p k hp hk _
      rw [Nat.divisors_prime_pow hp, card_map, card_range]
      have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk.ne' hp
      by_cases hlt : p < P₀
      · have hsc : smallCount (p ^ k) = 1 := by
          dsimp [smallCount]; rw [hpf, filter_singleton, ite_eq_left hlt, card_singleton]
        rw [hsc, pow_one]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hpk_ge : 1 + ε * Real.log 2 * (k : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
          calc
            1 + ε * Real.log 2 * (k : ℝ)
                ≤ Real.exp (ε * Real.log 2 * (k : ℝ)) := by
                  linarith [Real.add_one_le_exp (ε * Real.log 2 * (k : ℝ))]
            _ = ((2 : ℝ) ^ k) ^ ε := by
                  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
                    Real.log_pow]
                  congr 1; ring
            _ ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
                  push_cast
                  exact Real.rpow_le_rpow (by positivity)
                    (pow_le_pow_left₀ (by norm_num) hp2 k) hε.le
        have hlin : ((k + 1 : ℕ) : ℝ) ≤ M₀ * (1 + ε * Real.log 2 * (k : ℝ)) := by
          push_cast
          have hc : (2 / (ε * Real.log 2)) * (ε * Real.log 2 * (k : ℝ)) = 2 * (k : ℝ) := by
            field_simp [hε.ne', hlog2_pos.ne']
          have hpos1 : 0 ≤ (2 / (ε * Real.log 2)) := by positivity
          have hpos2 : 0 ≤ 2 * (ε * Real.log 2 * (k : ℝ)) := by positivity
          dsimp [M₀]
          nlinarith
        exact hlin.trans (mul_le_mul_of_nonneg_left hpk_ge (by linarith))
      · have hge : P₀ ≤ p := le_of_not_gt hlt
        have hsc : smallCount (p ^ k) = 0 := by
          dsimp [smallCount]; rw [hpf, filter_singleton, ite_eq_right hlt, card_empty]
        rw [hsc, pow_zero, one_mul]
        have hp_ge4 : (4 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
          have h1 : (4 : ℝ) ^ (1 / ε) ≤ (⌈(4 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈(4 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by
            have : ⌈(4 : ℝ) ^ (1 / ε)⌉₊ ≤ p := by dsimp [P₀] at hge; omega
            exact_mod_cast this
          exact h1.trans h2
        have hpε_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ ε := by
          calc
            (4 : ℝ) = ((4 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_ge4 hε.le
        have h4k : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ j ih =>
            push_cast at ih ⊢
            rw [pow_succ]
            have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            linarith
        calc
          ((k + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ k := h4k k
          _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) hpε_ge4 k
          _ = ((p ^ k : ℕ) : ℝ) ^ ε := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ε) k,
              ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
              Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
    · intro h0; omega
    · intro _
      dsimp [smallCount]; simp
    · intro a b ha hb hcop iha ihb _
      have hsc_add : smallCount (a * b) = smallCount a + smallCount b := by
        dsimp [smallCount]
        rw [hcop.primeFactors_mul, filter_union,
          card_union_of_disjoint
            (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hcop.disjoint_primeFactors)]
      rw [hcop.card_divisors_mul, Nat.cast_mul, hsc_add, pow_add, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      calc
        (a.divisors.card : ℝ) * (b.divisors.card : ℝ)
            ≤ (M₀ ^ smallCount a * (a : ℝ) ^ ε) * (M₀ ^ smallCount b * (b : ℝ) ^ ε) :=
          mul_le_mul (iha ha.le) (ihb hb.le) (Nat.cast_nonneg _) (by positivity)
        _ = (M₀ ^ smallCount a * M₀ ^ smallCount b) * ((a : ℝ) ^ ε * (b : ℝ) ^ ε) := by ring
  refine ⟨M₀ ^ P₀, by positivity, fun n hn => (hmult n hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM₀_ge1 (hsmall_le n)) (by positivity)

/-- `1 + log x ≤ (1 + 1 / ε) * x^ε` for all `x ≥ 1` and `ε > 0`. -/
lemma one_add_log_le_rpow {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxε_ge1 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have hlog : Real.log x ≤ (1 / ε) * x ^ ε := by
    have h1 : ε * Real.log x = Real.log (x ^ ε) := (Real.log_rpow hx_pos ε).symm
    have h2 : Real.log (x ^ ε) ≤ x ^ ε := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [← h1] at h2
    exact (le_div_iff₀' hε).mpr h2 |>.trans_eq (by ring)
  nlinarith

/-! ## Möbius reciprocal-square evaluation `∑' e, μ(e) / e² = 6 / π²` -/

private lemma mobius_divisor_sum_eq (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have he : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast he

/-- Exact evaluation `∑' e : ℕ, (μ(e) : ℝ) / e² = 6 / π²`. -/
lemma tsum_moebius_div_sq :
    (∑' e : ℕ, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  let f (e : ℕ) : ℝ := (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2
  let g (k : ℕ) : ℝ := 1 / (k : ℝ) ^ 2
  have hf_abs (e : ℕ) : |f e| ≤ g e := by
    dsimp [f, g]
    rw [abs_div, abs_of_nonneg (sq_nonneg (e : ℝ))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one (n := e)) (sq_nonneg _)
  have hg_sum : Summable g := hasSum_zeta_two.summable
  have hf_sum : Summable f :=
    Summable.of_norm_bounded hg_sum (fun e => by simpa [Real.norm_eq_abs] using hf_abs e)
  -- Show `(∑' e, f e) * (π² / 6) = 1` by taking `R → ∞` on `(∑_{e ≤ R} f e) * (∑_{k ≤ R} g k)`.
  suffices hprod : (∑' e : ℕ, f e) * (Real.pi ^ 2 / 6) = 1 by
    have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
    calc
      (∑' e : ℕ, f e) = ((∑' e : ℕ, f e) * (Real.pi ^ 2 / 6)) / (Real.pi ^ 2 / 6) := by
        field_simp [hpi]
      _ = 1 / (Real.pi ^ 2 / 6) := by rw [hprod]
      _ = 6 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
  have hf_tend : Tendsto (fun R : ℕ => ∑ e ∈ Finset.range (R + 1), f e) atTop (𝓝 (∑' e, f e)) :=
    (hf_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hg_tend : Tendsto (fun R : ℕ => ∑ k ∈ Finset.range (R + 1), g k) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    (hasSum_zeta_two.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hmul_tend := hf_tend.mul hg_tend
  -- Bound `|(∑_{e ≤ R} f e) * (∑_{k ≤ R} g k) - 1| ≤ 8 / √R` for `R ≥ 4`!
  have hlim_one : Tendsto (fun R : ℕ =>
      (∑ e ∈ Finset.range (R + 1), f e) * (∑ k ∈ Finset.range (R + 1), g k)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((8 / δ) ^ 2 + 4)
    refine ⟨N₀, fun R hR => ?_⟩
    rw [Real.dist_eq]
    have hR4 : 4 ≤ R := by
      have : (4 : ℝ) < (N₀ : ℝ) := by
        have : (0 : ℝ) ≤ (8 / δ) ^ 2 := sq_nonneg _
        linarith
      have hN4 : 4 < N₀ := by exact_mod_cast this
      omega
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g]
    have hrange_Icc_f : ∑ e ∈ Finset.range (R + 1), f e = ∑ e ∈ Finset.Icc 1 R, f e := by
      have hr : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp), hf0, zero_add]
    have hrange_Icc_g : ∑ k ∈ Finset.range (R + 1), g k = ∑ k ∈ Finset.Icc 1 R, g k := by
      have hr : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp), hg0, zero_add]
    rw [hrange_Icc_f, hrange_Icc_g, sum_mul_sum, ← sum_product']
    -- Partition `Icc 1 R ×ˢ Icc 1 R` into `ek.1 * ek.2 ≤ R` and `ek.1 * ek.2 > R`.
    let Box := Finset.Icc 1 R ×ˢ Finset.Icc 1 R
    let Low := Box.filter fun ek => ek.1 * ek.2 ≤ R
    let High := Box.filter fun ek => ¬ (ek.1 * ek.2 ≤ R)
    have hpart : ∑ ek ∈ Box, f ek.1 * g ek.2 =
        (∑ ek ∈ Low, f ek.1 * g ek.2) + (∑ ek ∈ High, f ek.1 * g ek.2) :=
      (sum_filter_add_sum_filter_not Box (fun ek => ek.1 * ek.2 ≤ R) _).symm
    -- Show `∑ ek ∈ Low, f ek.1 * g ek.2 = 1` via `n = ek.1 * ek.2 ∈ Icc 1 R` and `mobius_indicator`!
    have hLow_one : ∑ ek ∈ Low, f ek.1 * g ek.2 = 1 := by
      have hmaps : ∀ ek ∈ Low, ek.1 * ek.2 ∈ Finset.Icc 1 R := by
        intro ek hek
        obtain ⟨hB, hle⟩ := mem_filter.mp hek
        obtain ⟨h1, h2⟩ := mem_product.mp hB
        rw [mem_Icc] at h1 h2 ⊢
        exact ⟨Nat.mul_pos h1.1 h2.1, hle⟩
      rw [← sum_fiberwise_of_maps_to hmaps]
      have hfib (n : ℕ) (hn : n ∈ Finset.Icc 1 R) :
          ∑ ek ∈ Low.filter (fun ek => ek.1 * ek.2 = n), f ek.1 * g ek.2 =
            if n = 1 then 1 else 0 := by
        rw [mem_Icc] at hn
        have hterm_n : ∀ ek ∈ Low.filter (fun ek => ek.1 * ek.2 = n),
            f ek.1 * g ek.2 = (ArithmeticFunction.moebius ek.1 : ℝ) / (n : ℝ) ^ 2 := by
          intro ek hek
          have hmul : ek.1 * ek.2 = n := (mem_filter.mp hek).2
          dsimp [f, g]
          rw [div_mul_div_comm, mul_one, ← mul_pow, ← Nat.cast_mul, hmul]
        rw [sum_congr rfl hterm_n, ← sum_div]
        -- Biject `Low.filter (ek.1 * ek.2 = n)` with `n.divisors` via `ek ↦ ek.1`!
        have hbij : ∑ ek ∈ Low.filter (fun ek => ek.1 * ek.2 = n),
              (ArithmeticFunction.moebius ek.1 : ℝ) =
            ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) := by
          refine sum_bij (fun ek _ => ek.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ek hek
            exact Nat.mem_divisors.mpr ⟨⟨ek.2, (mem_filter.mp hek).2.symm⟩, by omega⟩
          · rintro ⟨e₁, k₁⟩ h₁ ⟨e₂, k₂⟩ h₂ (rfl : e₁ = e₂)
            have hm1 : e₁ * k₁ = n := (mem_filter.mp h₁).2
            have hm2 : e₁ * k₂ = n := (mem_filter.mp h₂).2
            have he1_pos : 0 < e₁ := (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp h₁).1).1).1).1
            exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left he1_pos (hm1.trans hm2.symm))
          · intro d hd
            have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            let k := n / d
            have hdk : d * k = n := Nat.mul_div_cancel' hdvd
            have hd_le : d ≤ R := (Nat.le_of_dvd hn.1 hdvd).trans hn.2
            have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) hd_pos
            have hk_le : k ≤ R := (Nat.div_le_self n d).trans hn.2
            refine ⟨(d, k), ?_, rfl⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_le⟩,
              mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, hdk.le.trans hn.2⟩, hdk⟩
        rw [hbij, mobius_divisor_sum_eq]
        by_cases h1 : n = 1
        · subst h1; norm_num
        · rw [ite_eq_right h1, zero_div]
      rw [sum_congr rfl hfib, sum_ite_eq' _ 1 (fun _ => (1 : ℝ)),
        ite_eq_left (mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    rw [hpart, hLow_one, add_sub_cancel_left]
    -- Bound `|∑ ek ∈ High, f ek.1 * g ek.2|`: every `(e, k) ∈ High` has `e > √R` or `k > √R`!
    let S : ℕ := Nat.sqrt R
    have hS2 : 2 ≤ S := by
      dsimp [S]; exact Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ R)
    have htail_sq (A : ℕ) (hA : 2 ≤ A) :
        ∑ m ∈ Finset.Icc (A + 1) R, g m ≤ 1 / (A : ℝ) := by
      by_cases hAR : A + 1 ≤ R
      · have htele (m : ℕ) (hm : m ∈ Finset.Icc (A + 1) R) :
            g m ≤ 1 / (((m - 1 : ℕ) : ℝ)) - 1 / (m : ℝ) := by
          rw [mem_Icc] at hm
          have hm2 : 2 ≤ m := by omega
          have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
            have : 0 < m - 1 := by omega
            exact_mod_cast this
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          dsimp [g]
          rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', hsub]
          have hnum : 1 * (m : ℝ) - ((m : ℝ) - 1) * 1 = 1 := by ring
          rw [hnum]
          exact one_div_le_one_div_of_le (mul_pos (by rwa [← hsub]) hm_pos)
            (by nlinarith : ((m : ℝ) - 1) * (m : ℝ) ≤ (m : ℝ) ^ 2)
        refine (sum_le_sum htele).trans ?_
        -- Telescope `∑ m ∈ Icc (A + 1) R, (1/(m-1) - 1/m) = 1/A - 1/R ≤ 1/A`.
        have htel_eq : ∀ B : ℕ, A ≤ B →
            ∑ m ∈ Finset.Icc (A + 1) B, (1 / (((m - 1 : ℕ) : ℝ)) - 1 / (m : ℝ)) =
              1 / (A : ℝ) - 1 / (B : ℝ) := by
          intro B hAB
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : A + 1 ≤ k + 1), ih, Nat.add_sub_cancel]
            ring
        rw [htel_eq R (by omega)]
        linarith [show (0 : ℝ) ≤ 1 / (R : ℝ) by positivity]
      · rw [Finset.Icc_eq_empty hAR, sum_empty]; positivity
    have hg_all_le : ∑ k ∈ Finset.Icc 1 R, g k ≤ 2 := by
      have hsplit1 : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit1, sum_insert (by simp)]
      have hg1 : g 1 = 1 := by simp [g]
      have ht1 : ∑ m ∈ Finset.Icc 2 R, g m ≤ 1 := by
        have h2 : Finset.Icc 2 R = insert 2 (Finset.Icc 3 R) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [h2, sum_insert (by simp)]
        have hg2 : g 2 = 1 / 4 := by dsimp [g]; norm_num
        have ht2 : ∑ m ∈ Finset.Icc 3 R, g m ≤ 1 / 2 := by
          simpa using htail_sq 2 (le_refl 2)
        rw [hg2]; linarith
      linarith
    have hHigh_sub : High ⊆
        (Finset.Icc (S + 1) R ×ˢ Finset.Icc 1 R) ∪ (Finset.Icc 1 R ×ˢ Finset.Icc (S + 1) R) := by
      intro ek hek
      obtain ⟨hB, hgt⟩ := mem_filter.mp hek
      obtain ⟨h1, h2⟩ := mem_product.mp hB
      rw [mem_union, mem_product, mem_product]
      by_contra hneither
      push Not at hneither
      have heS : ek.1 ≤ S := by
        by_contra h
        exact hneither.1 (mem_Icc.mpr ⟨by omega, (mem_Icc.mp h1).2⟩) h2
      have hkS : ek.2 ≤ S := by
        by_contra h
        exact hneither.2 h1 (mem_Icc.mpr ⟨by omega, (mem_Icc.mp h2).2⟩)
      have hmul_le : ek.1 * ek.2 ≤ R :=
        (Nat.mul_le_mul heS hkS).trans (Nat.sqrt_le R)
      exact hgt hmul_le
    have hg_nn (n : ℕ) : 0 ≤ g n := div_nonneg zero_le_one (sq_nonneg _)
    have hHigh_le : |∑ ek ∈ High, f ek.1 * g ek.2| ≤ 4 / (S : ℝ) := by
      calc
        |∑ ek ∈ High, f ek.1 * g ek.2|
            ≤ ∑ ek ∈ High, |f ek.1 * g ek.2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ ek ∈ High, g ek.1 * g ek.2 := by
              refine sum_le_sum fun ek _ => ?_
              rw [abs_mul, abs_of_nonneg (hg_nn ek.2)]
              exact mul_le_mul_of_nonneg_right (hf_abs ek.1) (hg_nn ek.2)
        _ ≤ ∑ ek ∈ (Finset.Icc (S + 1) R ×ˢ Finset.Icc 1 R) ∪
              (Finset.Icc 1 R ×ˢ Finset.Icc (S + 1) R), g ek.1 * g ek.2 :=
              sum_le_sum_of_subset_of_nonneg hHigh_sub (fun x _ _ => mul_nonneg (hg_nn x.1) (hg_nn x.2))
        _ ≤ (∑ ek ∈ Finset.Icc (S + 1) R ×ˢ Finset.Icc 1 R, g ek.1 * g ek.2) +
              (∑ ek ∈ Finset.Icc 1 R ×ˢ Finset.Icc (S + 1) R, g ek.1 * g ek.2) := by
              have hu_inter := Finset.sum_union_inter
                (s₁ := Finset.Icc (S + 1) R ×ˢ Finset.Icc 1 R)
                (s₂ := Finset.Icc 1 R ×ˢ Finset.Icc (S + 1) R)
                (f := fun ek => g ek.1 * g ek.2)
              have hi_nn : 0 ≤ ∑ ek ∈ (Finset.Icc (S + 1) R ×ˢ Finset.Icc 1 R) ∩
                  (Finset.Icc 1 R ×ˢ Finset.Icc (S + 1) R), g ek.1 * g ek.2 :=
                sum_nonneg fun x _ => mul_nonneg (hg_nn x.1) (hg_nn x.2)
              linarith
        _ = (∑ e ∈ Finset.Icc (S + 1) R, g e) * (∑ k ∈ Finset.Icc 1 R, g k) +
              (∑ e ∈ Finset.Icc 1 R, g e) * (∑ k ∈ Finset.Icc (S + 1) R, g k) := by
              rw [sum_product, ← sum_mul_sum, sum_product, ← sum_mul_sum]
        _ ≤ (1 / (S : ℝ)) * 2 + 2 * (1 / (S : ℝ)) := by
              have hts := htail_sq S hS2
              have hpos_t : 0 ≤ ∑ e ∈ Finset.Icc (S + 1) R, g e :=
                sum_nonneg fun x _ => hg_nn x
              have hpos_a : 0 ≤ ∑ e ∈ Finset.Icc 1 R, g e :=
                sum_nonneg fun x _ => hg_nn x
              nlinarith
        _ = 4 / (S : ℝ) := by ring
    have h4S_lt : 4 / (S : ℝ) < δ := by
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
      have h2S_gt : Real.sqrt (R : ℝ) < 2 * (S : ℝ) := by
        have hlt_succ : R < (S + 1) ^ 2 := by
          dsimp [S]; rw [sq]; exact Nat.lt_succ_sqrt R
        have hreal_lt : (R : ℝ) < ((S : ℝ) + 1) ^ 2 := by exact_mod_cast hlt_succ
        have hsqrt_lt : Real.sqrt (R : ℝ) < (S : ℝ) + 1 :=
          (Real.sqrt_lt' (by positivity)).mpr hreal_lt
        have hS2_real : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
        linarith
      have hR_gt : (8 / δ) ^ 2 < (R : ℝ) := by
        have hNR : (N₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        linarith
      have h8δ_lt : 8 / δ < Real.sqrt (R : ℝ) :=
        (Real.lt_sqrt (by positivity)).mpr hR_gt
      have h8δ_2S : 8 / δ < 2 * (S : ℝ) := h8δ_lt.trans h2S_gt
      rw [div_lt_iff₀ hS_pos]
      have : (8 / δ) * δ = 8 := div_mul_cancel₀ 8 hδ.ne'
      have hmul := mul_lt_mul_of_pos_right h8δ_2S hδ
      linarith
    exact lt_of_le_of_lt hHigh_le h4S_lt
  exact tendsto_nhds_unique hmul_tend hlim_one

/-- Partial-sum tail bound `|(∑_{1 ≤ e ≤ M} μ(e) / e²) - 6 / π²| ≤ 1 / M` for all `M ≥ 1`. -/
lemma abs_sum_moebius_div_sq_sub_le {M : ℕ} (hM : 1 ≤ M) :
    |(∑ e ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) -
        6 / Real.pi ^ 2| ≤ 1 / (M : ℝ) := by
  by_cases hM1 : M = 1
  · subst hM1
    simp only [Icc_self, sum_singleton, ArithmeticFunction.moebius_apply_one, Int.cast_one,
      Nat.cast_one, one_pow, div_one]
    have h1_le : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
      have hs := hasSum_zeta_two.summable.sum_le_tsum ({1} : Finset ℕ)
        (fun _ _ => by positivity)
      rw [hasSum_zeta_two.tsum_eq] at hs
      simpa using hs
    have h6_le : 6 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h6_pos : 0 < 6 / Real.pi ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hM2 : 2 ≤ M := by omega
    let f (e : ℕ) : ℝ := (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2
    have hf_abs (e : ℕ) : |f e| ≤ 1 / (e : ℝ) ^ 2 := by
      dsimp [f]
      rw [abs_div, abs_of_nonneg (sq_nonneg (e : ℝ))]
      exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one (n := e)) (sq_nonneg _)
    have hf_sum : Summable f :=
      Summable.of_norm_bounded hasSum_zeta_two.summable
        (fun e => by simpa [Real.norm_eq_abs] using hf_abs e)
    rw [← tsum_moebius_div_sq]
    change |(∑ e ∈ Finset.Icc 1 M, f e) - ∑' e, f e| ≤ 1 / (M : ℝ)
    rw [abs_sub_comm]
    have hf0 : f 0 = 0 := by simp [f]
    have hrange_eq : ∑ e ∈ Finset.range (M + 1), f e = ∑ e ∈ Finset.Icc 1 M, f e := by
      have hr : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp), hf0, zero_add]
    rw [← hrange_eq, ← hf_sum.sum_add_tsum_nat_add (M + 1), add_sub_cancel_left]
    -- Bound `|∑' k, f (k + (M + 1))| ≤ ∑' k, (1/(k + M) - 1/(k + M + 1)) = 1 / M`!
    have htele_hasSum : HasSum (fun k : ℕ =>
        1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) (1 / (M : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart (K : ℕ) :
            ∑ k ∈ Finset.range K, (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) =
              1 / (M : ℝ) - 1 / ((K + M : ℕ) : ℝ) := by
          induction K with
          | zero => simp
          | succ j ih =>
            rw [sum_range_succ, ih]
            have : j + 1 + M = j + M + 1 := by omega
            rw [this]; ring
        simp_rw [hpart]
        have hinv0 : Tendsto (fun K : ℕ => 1 / ((K + M : ℕ) : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun K : ℕ => ((K + M : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
        simpa using tendsto_const_nhds.sub hinv0
      · intro k
        have hpos1 : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by positivity
        have hle : ((k + M : ℕ) : ℝ) ≤ ((k + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        linarith [one_div_le_one_div_of_le hpos1 hle]
    have hdom (k : ℕ) : ‖f (k + (M + 1))‖ ≤
        1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ) := by
      rw [Real.norm_eq_abs]
      refine (hf_abs (k + (M + 1))).trans ?_
      have heq_n : k + (M + 1) = k + M + 1 := by omega
      rw [heq_n]
      have h1 : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by
        have : 0 < k + M := by omega
        exact_mod_cast this
      have h2 : (0 : ℝ) < ((k + M + 1 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ h1.ne' h2.ne']
      have hnum : 1 * ((k + M + 1 : ℕ) : ℝ) - ((k + M : ℕ) : ℝ) * 1 = 1 := by push_cast; ring
      rw [hnum]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      push_cast; nlinarith
    calc
      |∑' k : ℕ, f (k + (M + 1))|
          = ‖∑' k : ℕ, f (k + (M + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)) :=
        norm_tsum_le_tsum_norm ((hf_sum.comp_injective (add_left_injective (M + 1))).norm) |>.trans
          (Summable.tsum_le_tsum hdom
            ((hf_sum.comp_injective (add_left_injective (M + 1))).norm) htele_hasSum.summable)
      _ = 1 / (M : ℝ) := htele_hasSum.tsum_eq

/-! ## 1D Monotone and antitone Riemann sum bounds -/

/-- For a monotone function `f` on `[0, K * δ]` (`δ > 0`) bounded in `[0, B]`,
`|δ * ∑_{j = 1}^K f(j * δ) - ∫ x in (0)..(K * δ), f x| ≤ δ * B`. -/
lemma abs_riemann_sub_integral_of_monotoneOn {f : ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ) (_hB : 0 ≤ B)
    (K : ℕ) (hmono : MonotoneOn f (Set.Icc 0 ((K : ℝ) * δ)))
    (h0 : 0 ≤ f 0) (htop : f ((K : ℝ) * δ) ≤ B) :
    |δ * (∑ j ∈ Finset.Icc 1 K, f ((j : ℝ) * δ)) - ∫ x in (0)..((K : ℝ) * δ), f x| ≤ δ * B := by
  have hint_sub (a b : ℝ) (h0a : 0 ≤ a) (hab : a ≤ b) (hbK : b ≤ (K : ℝ) * δ) :
      IntervalIntegrable f MeasureTheory.volume a b := by
    refine (hmono.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc h0a hbK
  have hlow_up :
      (∫ x in (0)..((K : ℝ) * δ), f x) ≤ δ * (∑ j ∈ Finset.Icc 1 K, f ((j : ℝ) * δ)) ∧
      δ * (∑ j ∈ Finset.Icc 1 K, f ((j : ℝ) * δ)) - (∫ x in (0)..((K : ℝ) * δ), f x) ≤
        δ * (f ((K : ℝ) * δ) - f 0) := by
    -- Split `∫_0^{K δ} = ∑_{j = 1}^K ∫_{(j-1)δ}^{j δ}`!
    have hsplit_int : ∀ m : ℕ, m ≤ K →
        (∫ x in (0)..((m : ℝ) * δ), f x) =
          ∑ j ∈ Finset.Icc 1 m, ∫ x in (((j - 1 : ℕ) : ℝ) * δ)..((j : ℝ) * δ), f x := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, ← ih (by omega)]
        symm
        refine intervalIntegral.integral_add_adjacent_intervals
          (hint_sub 0 ((k : ℝ) * δ) le_rfl (by positivity) (by gcongr; exact_mod_cast (by omega : k ≤ K)))
          (hint_sub ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) (by positivity)
            (by gcongr; exact_mod_cast Nat.le_succ k) (by gcongr))
    rw [hsplit_int K le_rfl, mul_sum]
    have hcell (j : ℕ) (hj : j ∈ Finset.Icc 1 K) :
        δ * f (((j - 1 : ℕ) : ℝ) * δ) ≤ ∫ x in (((j - 1 : ℕ) : ℝ) * δ)..((j : ℝ) * δ), f x ∧
        (∫ x in (((j - 1 : ℕ) : ℝ) * δ)..((j : ℝ) * δ), f x) ≤ δ * f ((j : ℝ) * δ) := by
      rw [mem_Icc] at hj
      have ha0 : 0 ≤ ((j - 1 : ℕ) : ℝ) * δ := by positivity
      have hab : ((j - 1 : ℕ) : ℝ) * δ ≤ (j : ℝ) * δ := by
        gcongr; exact_mod_cast Nat.sub_le j 1
      have hbK : (j : ℝ) * δ ≤ (K : ℝ) * δ := by gcongr; exact_mod_cast hj.2
      have hlen : (j : ℝ) * δ - ((j - 1 : ℕ) : ℝ) * δ = δ := by
        rw [Nat.cast_sub hj.1]; ring
      have hi := hint_sub _ _ ha0 hab hbK
      constructor
      · have hconst : ∫ _x in (((j - 1 : ℕ) : ℝ) * δ)..((j : ℝ) * δ), f (((j - 1 : ℕ) : ℝ) * δ) =
            δ * f (((j - 1 : ℕ) : ℝ) * δ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hi fun x hx =>
          hmono ⟨ha0, hab.trans hbK⟩ ⟨ ha0.trans hx.1, hx.2.trans hbK⟩ hx.1
      · have hconst : ∫ _x in (((j - 1 : ℕ) : ℝ) * δ)..((j : ℝ) * δ), f ((j : ℝ) * δ) =
            δ * f ((j : ℝ) * δ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hab hi intervalIntegrable_const fun x hx =>
          hmono ⟨ha0.trans hx.1, hx.2.trans hbK⟩ ⟨ha0.trans hab, hbK⟩ hx.2
    constructor
    · exact sum_le_sum fun j hj => (hcell j hj).2
    · rw [← sum_sub_distrib]
      refine (sum_le_sum fun j hj => sub_le_sub_left (hcell j hj).1 _).trans ?_
      have htel : ∀ m : ℕ,
          ∑ j ∈ Finset.Icc 1 m, (δ * f ((j : ℝ) * δ) - δ * f (((j - 1 : ℕ) : ℝ) * δ)) =
            δ * (f ((m : ℝ) * δ) - f 0) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.add_sub_cancel]
          ring
      rw [htel K]
  rw [abs_of_nonneg (sub_nonneg.mpr hlow_up.1)]
  refine hlow_up.2.trans ?_
  nlinarith

/-- Antitone version of `abs_riemann_sub_integral_of_monotoneOn` on `[0, K * δ]`. -/
lemma abs_riemann_sub_integral_of_antitoneOn {f : ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (K : ℕ) (hanti : AntitoneOn f (Set.Icc 0 ((K : ℝ) * δ)))
    (h0 : f 0 ≤ B) (hbot : 0 ≤ f ((K : ℝ) * δ)) :
    |δ * (∑ j ∈ Finset.Icc 1 K, f ((j : ℝ) * δ)) - ∫ x in (0)..((K : ℝ) * δ), f x| ≤ δ * B := by
  let g (x : ℝ) : ℝ := B - f x
  have hg_mono : MonotoneOn g (Set.Icc 0 ((K : ℝ) * δ)) := fun x hx y hy hxy =>
    sub_le_sub_left (hanti hx hy hxy) B
  have h1 := abs_riemann_sub_integral_of_monotoneOn hδ hB K hg_mono
    (sub_nonneg.mpr h0) (by dsimp [g]; linarith)
  have hint_f : IntervalIntegrable f MeasureTheory.volume 0 ((K : ℝ) * δ) := by
    have hu : Set.uIcc 0 ((K : ℝ) * δ) = Set.Icc 0 ((K : ℝ) * δ) :=
      Set.uIcc_of_le (by positivity)
    exact (hu ▸ hanti).intervalIntegrable
  have hint_eq : (∫ x in (0)..((K : ℝ) * δ), g x) =
      (K : ℝ) * δ * B - ∫ x in (0)..((K : ℝ) * δ), f x := by
    dsimp [g]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_f,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hsum_eq : δ * (∑ j ∈ Finset.Icc 1 K, g ((j : ℝ) * δ)) =
      (K : ℝ) * δ * B - δ * (∑ j ∈ Finset.Icc 1 K, f ((j : ℝ) * δ)) := by
    dsimp [g]
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [hsum_eq, hint_eq] at h1
  have habs_eq : |((K : ℝ) * δ * B - δ * ∑ j ∈ Finset.Icc 1 K, f ((j : ℝ) * δ)) -
        ((K : ℝ) * δ * B - ∫ x in (0)..((K : ℝ) * δ), f x)| =
      |δ * (∑ j ∈ Finset.Icc 1 K, f ((j : ℝ) * δ)) - ∫ x in (0)..((K : ℝ) * δ), f x| := by
    rw [← abs_neg]
    congr 1; ring
  rwa [← habs_eq]

/-! ## Archimedean determinant kernel and triangular 1D integral evaluation -/

/-- Overlap length `max(0, min(x, λ + z) - max(-x, λ - z))` of `[-x, x]` and `[λ - z, λ + z]`. -/
def archPsi (lam x z : ℝ) : ℝ :=
  max 0 (min x (lam + z) - max (-x) (lam - z))

/-- Symmetric three-way minimum form of `archPsi` for `λ ≥ 0`. -/
lemma archPsi_eq_min3 {lam : ℝ} (hlam : 0 ≤ lam) (x z : ℝ) :
    archPsi lam x z = max 0 (min (2 * x) (min (2 * z) (x + z - lam))) := by
  unfold archPsi
  congr 1
  rcases le_total x (lam + z) with h1 | h1 <;> rcases le_total (-x) (lam - z) with h2 | h2
  · rw [min_eq_left h1, max_eq_right h2]
    have hm1 : min (2 * z) (x + z - lam) = x + z - lam := min_eq_right (by linarith)
    have hm2 : min (2 * x) (x + z - lam) = x + z - lam := min_eq_right (by linarith)
    rw [hm1, hm2]; ring
  · rw [min_eq_left h1, max_eq_left h2]
    have hm : 2 * x ≤ min (2 * z) (x + z - lam) := le_min (by linarith) (by linarith)
    rw [min_eq_left hm]; ring
  · rw [min_eq_right h1, max_eq_right h2]
    have hm1 : min (2 * z) (x + z - lam) = 2 * z := min_eq_left (by linarith)
    have hm2 : min (2 * x) (2 * z) = 2 * z := min_eq_right (by linarith)
    rw [hm1, hm2]; ring
  · have hlam0 : lam = 0 := by linarith
    have hxz : x = z := by linarith
    subst hlam0 hxz
    have h2x : x + x - 0 = 2 * x := by ring
    rw [zero_add, zero_sub, min_self, max_self, h2x, min_self, min_self]
    ring

lemma archPsi_symm {lam : ℝ} (hlam : 0 ≤ lam) (x z : ℝ) :
    archPsi lam x z = archPsi lam z x := by
  rw [archPsi_eq_min3 hlam, archPsi_eq_min3 hlam]
  congr 1
  simp only [min_def, add_comm x z]
  split_ifs <;> linarith

lemma archPsi_nonneg (lam x z : ℝ) : 0 ≤ archPsi lam x z :=
  le_max_left 0 _

lemma archPsi_le_two_min {lam x z : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    archPsi lam x z ≤ 2 * min x z := by
  rw [archPsi_eq_min3 hlam]
  refine max_le (by positivity) ?_
  rw [two_mul_min_eq]
  · exact min_le_min_left _ (min_le_left _ _)
  where two_mul_min_eq : 2 * min x z = min (2 * x) (2 * z) :=
    Monotone.map_min (fun _ _ h => by linarith)

/-- Continuously extended Archimedean density `archPsi(λ, x, z) / (x * z)` on `(0, 1] × [0, 1]`. -/
def archPhi (lam x z : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if z ≤ 0 then (if x < lam then 0 else if lam < x then 2 / x else 1 / x)
  else archPsi lam x z / (x * z)

lemma archPhi_of_pos {lam x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    archPhi lam x z = archPsi lam x z / (x * z) := by
  unfold archPhi
  rw [ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr hz)]

lemma archPhi_symm_pos {lam x z : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) (hz : 0 < z) :
    archPhi lam x z = archPhi lam z x := by
  rw [archPhi_of_pos hx hz, archPhi_of_pos hz hx, archPsi_symm hlam, mul_comm x z]

lemma archPhi_nonneg {lam x z : ℝ} (_hlam : 0 ≤ lam) : 0 ≤ archPhi lam x z := by
  unfold archPhi
  split_ifs with hx hz h1 h2
  · exact le_rfl
  · exact le_rfl
  · have : 0 < x := not_le.mp hx; positivity
  · have : 0 < x := not_le.mp hx; positivity
  · have hx' : 0 < x := not_le.mp hx
    have hz' : 0 < z := not_le.mp hz
    exact div_nonneg (archPsi_nonneg lam x z) (mul_pos hx' hz').le

lemma archPhi_le_two_div_left {lam x z : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) :
    archPhi lam x z ≤ 2 / x := by
  unfold archPhi
  rw [ite_eq_right (not_le.mpr hx)]
  split_ifs with hz h1 h2
  · positivity
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (by norm_num) hx.le
  · have hz' : 0 < z := not_le.mp hz
    have hpsi : archPsi lam x z ≤ 2 * z :=
      (archPsi_le_two_min hlam hx.le hz'.le).trans (mul_le_mul_of_nonneg_left (min_le_right x z) (by norm_num))
    calc
      archPsi lam x z / (x * z) ≤ (2 * z) / (x * z) :=
        div_le_div_of_nonneg_right hpsi (mul_pos hx hz').le
      _ = 2 / x := by field_simp [hx.ne', hz'.ne']

/-- Monotone increasing triangular profile `Υ(s) = 1 + s - s log |s|` on `(-1, 1]` (`0` for `s ≤ -1`). -/
def upsilon (s : ℝ) : ℝ :=
  if s ≤ -1 then 0 else if s = 0 then 1 else 1 + s - s * Real.log |s|

lemma upsilon_neg_one : upsilon (-1) = 0 := by norm_num [upsilon]
lemma upsilon_zero : upsilon 0 = 1 := by norm_num [upsilon]
lemma upsilon_one : upsilon 1 = 2 := by norm_num [upsilon]

lemma upsilon_neg_symm {s : ℝ} (hs1 : -1 < s) (hs0 : s < 0) :
    upsilon s = 2 - upsilon (-s) := by
  unfold upsilon
  rw [ite_eq_right (by linarith), ite_eq_right hs0.ne,
    ite_eq_right (by linarith), ite_eq_right (by linarith), abs_neg]
  ring

lemma upsilon_monotoneOn : MonotoneOn upsilon (Set.Iic 1) := by
  -- First prove monotonicity on `(0, 1]`.
  have hpos_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
      upsilon a ≤ upsilon b := by
    unfold upsilon
    rw [ite_eq_right (by linarith), ite_eq_right ha.ne',
      ite_eq_right (by linarith), ite_eq_right (by linarith),
      abs_of_pos ha, abs_of_pos (lt_of_lt_of_le ha hab)]
    -- Write `a = t * b` with `t = a / b ∈ (0, 1]`.
    have hb_pos : 0 < b := lt_of_lt_of_le ha hab
    let t : ℝ := a / b
    have ht_pos : 0 < t := div_pos ha hb_pos
    have ht_le1 : t ≤ 1 := (div_le_one hb_pos).mpr hab
    have ha_eq : a = t * b := div_mul_cancel₀ a hb_pos.ne' |>.symm
    have h1 : 0 ≤ 1 - t + t * Real.log t := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
      rw [mul_sub, mul_inv_cancel₀ ht_pos.ne', mul_one] at hmul
      linarith
    have h2 : 0 ≤ b * (t - 1) * Real.log b := by
      have hlog_b : Real.log b ≤ 0 := Real.log_nonpos hb_pos.le hb
      have ht1 : t - 1 ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb_pos.le ht1) hlog_b
    have hid : (1 + b - b * Real.log b) - (1 + a - a * Real.log a) =
        b * (1 - t + t * Real.log t) + b * (t - 1) * Real.log b := by
      rw [ha_eq, Real.log_mul ht_pos.ne' hb_pos.ne']
      ring
    have : 0 ≤ b * (1 - t + t * Real.log t) + b * (t - 1) * Real.log b :=
      add_nonneg (mul_nonneg hb_pos.le h1) h2
    linarith
  have hpos_ge_one {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) : 1 ≤ upsilon b := by
    unfold upsilon
    rw [ite_eq_right (by linarith), ite_eq_right hb0.ne', abs_of_pos hb0]
    have : Real.log b ≤ 0 := Real.log_nonpos hb0.le hb1
    have : 0 ≤ -b * Real.log b := mul_nonneg_of_nonpos_of_nonpos (by linarith) this
    linarith
  have hpos_le_two {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) : upsilon b ≤ 2 := by
    simpa [upsilon_one] using hpos_mono hb0 hb1 le_rfl
  intro a ha b hb hab
  rw [Set.mem_Iic] at ha hb
  by_cases ha_le : a ≤ -1
  · have hua : upsilon a = 0 := by unfold upsilon; rw [ite_eq_left ha_le]
    rw [hua]
    by_cases hb_le : b ≤ -1
    · unfold upsilon; rw [ite_eq_left hb_le]
    · push Not at hb_le
      rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
      · rw [upsilon_neg_symm hb_le hb_neg]
        linarith [hpos_le_two (by linarith : 0 < -b) (by linarith : -b ≤ 1)]
      · rw [upsilon_zero]; norm_num
      · linarith [hpos_ge_one hb_pos hb]
  · push Not at ha_le
    have hb_gt : -1 < b := lt_of_lt_of_le ha_le hab
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
      · rw [upsilon_neg_symm ha_le ha_neg, upsilon_neg_symm hb_gt hb_neg]
        linarith [hpos_mono (by linarith : 0 < -b) (by linarith : -b ≤ -a) (by linarith : -a ≤ 1)]
      · rw [upsilon_neg_symm ha_le ha_neg, upsilon_zero]
        linarith [hpos_ge_one (by linarith : 0 < -a) (by linarith : -a ≤ 1)]
      · rw [upsilon_neg_symm ha_le ha_neg]
        have h1 := hpos_ge_one (by linarith : 0 < -a) (by linarith : -a ≤ 1)
        have h2 := hpos_ge_one hb_pos hb
        linarith
    · rcases eq_or_lt_of_le hab with rfl | hb_pos
      · exact le_rfl
      · rw [upsilon_zero]; exact hpos_ge_one hb_pos hb
    · exact hpos_mono ha_pos hab hb

lemma upsilon_nonneg {s : ℝ} (hs : s ≤ 1) : 0 ≤ upsilon s := by
  by_cases h : s ≤ -1
  · unfold upsilon; rw [ite_eq_left h]
  · simpa [upsilon_neg_one] using upsilon_monotoneOn (by norm_num : (-1 : ℝ) ≤ 1) hs (le_of_not_ge h)

lemma upsilon_le_two {s : ℝ} (hs : s ≤ 1) : upsilon s ≤ 2 := by
  simpa [upsilon_one] using upsilon_monotoneOn hs le_rfl hs

/-- 1D triangular Archimedean profile `∫_0^x archPhi(λ, x, z) dz` on `[0, 1]`. -/
def archTriangle (lam x : ℝ) : ℝ :=
  if x ≤ 0 then (if lam ≤ 0 then 2 else 0) else upsilon (1 - lam / x)

lemma archTriangle_monotoneOn {lam : ℝ} (hlam : 0 ≤ lam) :
    MonotoneOn (archTriangle lam) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact le_rfl
    · unfold archTriangle
      rw [ite_eq_left le_rfl, ite_eq_right (not_le.mpr hy_pos)]
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · simp [upsilon_one]
      · rw [ite_eq_right (not_le.mpr hlam_pos)]
        exact upsilon_nonneg (by linarith [div_nonneg hlam_pos.le hy_pos.le])
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    unfold archTriangle
    rw [ite_eq_right (not_le.mpr hx_pos), ite_eq_right (not_le.mpr hy_pos)]
    apply upsilon_monotoneOn
    · rw [Set.mem_Iic]; linarith [div_nonneg hlam hx_pos.le]
    · rw [Set.mem_Iic]; linarith [div_nonneg hlam hy_pos.le]
    · have : lam / y ≤ lam / x := div_le_div_of_nonneg_left hlam hx_pos hxy
      linarith

lemma archTriangle_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ archTriangle lam x := by
  have h0 : 0 ≤ archTriangle lam 0 := by
    unfold archTriangle; rw [ite_eq_left le_rfl]; split_ifs <;> norm_num
  exact h0.trans (archTriangle_monotoneOn hlam (le_refl 0) hx hx)

lemma archTriangle_le_two {lam x : ℝ} (hlam : 0 ≤ lam) (_hx : 0 ≤ x) :
    archTriangle lam x ≤ 2 := by
  unfold archTriangle
  by_cases h1 : x ≤ 0
  · rw [ite_eq_left h1]; split_ifs <;> norm_num
  · rw [ite_eq_right h1]
    have hx' : 0 < x := not_le.mp h1
    exact upsilon_le_two (by linarith [div_nonneg hlam hx'.le])

lemma archTriangle_antitone_lam {x : ℝ} (_hx : 0 ≤ x) :
    AntitoneOn (fun lam => archTriangle lam x) (Set.Ici 0) := by
  intro l₁ hl₁ l₂ hl₂ h12
  rw [Set.mem_Ici] at hl₁ hl₂
  dsimp
  unfold archTriangle
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left hx0, ite_eq_left hx0]
    split_ifs with c1 c2
    · exact le_rfl
    · exfalso; linarith
    · norm_num
    · exact le_rfl
  · have hx_pos : 0 < x := not_le.mp hx0
    rw [ite_eq_right hx0, ite_eq_right hx0]
    apply upsilon_monotoneOn
    · rw [Set.mem_Iic]; linarith [div_nonneg hl₂ hx_pos.le]
    · rw [Set.mem_Iic]; linarith [div_nonneg hl₁ hx_pos.le]
    · have : l₁ / x ≤ l₂ / x := div_le_div_of_nonneg_right h12 hx_pos.le
      linarith

/-- Monotonicity/antitonicity and exact FTC evaluation of `z ↦ archPhi λ x z` on `[0, x]`. -/
lemma archPhi_mono_or_anti_on_Icc {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) :
    (x ≤ lam → MonotoneOn (archPhi lam x) (Set.Icc 0 x)) ∧
    (lam < x → AntitoneOn (archPhi lam x) (Set.Icc 0 x)) := by
  have hval (z : ℝ) (hz : z ∈ Set.Ioc 0 x) :
      archPhi lam x z = max 0 (min (2 / x) ((x - lam) / (x * z) + 1 / x)) := by
    rw [archPhi_of_pos hx hz.1, archPsi_eq_min3 hlam]
    have hmin2 : min (2 * x) (min (2 * z) (x + z - lam)) = min (2 * z) (x + z - lam) :=
      min_eq_right ((min_le_left _ _).trans (by linarith [hz.2]))
    rw [hmin2]
    have hxz_pos : 0 < x * z := mul_pos hx hz.1
    have hdiv_mono : Monotone (fun t : ℝ => t / (x * z)) :=
      fun _ _ h => div_le_div_of_nonneg_right h hxz_pos.le
    rw [hdiv_mono.map_max, zero_div, hdiv_mono.map_min]
    have h1 : (2 * z) / (x * z) = 2 / x := by field_simp [hx.ne', hz.1.ne']
    have h2 : (x + z - lam) / (x * z) = (x - lam) / (x * z) + 1 / x := by
      field_simp [hx.ne', hz.1.ne']; ring
    rw [h1, h2]
  constructor
  · intro hxl a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · rcases eq_or_lt_of_le hab with rfl | hb_pos
      · exact le_rfl
      · rcases eq_or_lt_of_le hxl with rfl | hxl_lt
        · -- `x = lam`: `archPhi x x z = 1 / x` on all of `[0, x]`!
          have h0 : archPhi x x 0 = 1 / x := by
            unfold archPhi; simp [not_le.mpr hx]
          have hb_eq : archPhi x x b = 1 / x := by
            rw [hval b ⟨hb_pos, hb.2⟩]
            simp only [sub_self, zero_div, zero_add]
            have hle : 1 / x ≤ 2 / x := div_le_div_of_nonneg_right (by norm_num) hx.le
            rw [min_eq_right hle, max_eq_right (by positivity)]
          rw [h0, hb_eq]
        · have h0 : archPhi lam x 0 = 0 := by
            unfold archPhi; rw [ite_eq_right (not_le.mpr hx), ite_eq_left le_rfl, ite_eq_left hxl_lt]
          rw [h0]; exact archPhi_nonneg hlam
    · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      rw [hval a ⟨ha_pos, ha.2⟩, hval b ⟨hb_pos, hb.2⟩]
      apply max_le_max_left
      apply min_le_min_left
      have hneg : 0 ≤ lam - x := sub_nonneg.mpr hxl
      have hdiv : (lam - x) / (x * b) ≤ (lam - x) / (x * a) :=
        div_le_div_of_nonneg_left hneg (mul_pos hx ha_pos) (mul_le_mul_of_nonneg_left hab hx.le)
      have e1 : (x - lam) / (x * a) = -((lam - x) / (x * a)) := by ring
      have e2 : (x - lam) / (x * b) = -((lam - x) / (x * b)) := by ring
      rw [e1, e2]; linarith
  · intro hlx a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · have h0 : archPhi lam x 0 = 2 / x := by
        unfold archPhi
        rw [ite_eq_right (not_le.mpr hx), ite_eq_left le_rfl,
          ite_eq_right (not_lt.mpr hlx.le), ite_eq_left hlx]
      rw [h0]; exact archPhi_le_two_div_left hlam hx
    · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      rw [hval a ⟨ha_pos, ha.2⟩, hval b ⟨hb_pos, hb.2⟩]
      apply max_le_max_left
      apply min_le_min_left
      have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ x - lam) (mul_pos hx ha_pos)
        (mul_le_mul_of_nonneg_left hab hx.le)
      linarith

/-- Exact 1D inner integral `∫ z in (0)..x, archPhi λ x z = archTriangle λ x` for `λ ≥ 0, x > 0`. -/
lemma integral_archPhi_zero_to_self {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) :
    (∫ z in (0)..x, archPhi lam x z) = archTriangle lam x := by
  have hma := archPhi_mono_or_anti_on_Icc hlam hx
  have hint_sub (a b : ℝ) (h0a : 0 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
      IntervalIntegrable (archPhi lam x) MeasureTheory.volume a b := by
    by_cases hxl : x ≤ lam
    · refine ((hma.1 hxl).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc h0a hbx
    · refine ((hma.2 (lt_of_not_ge hxl)).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc h0a hbx
  -- Helper: on any `[a, b] ⊆ (0, x]` where `0 ≤ x + z - lam ≤ 2 * z`, the integral of `archPhi`
  -- equals `((x - lam) / x) * (log b - log a) + (b - a) / x`!
  have hftc_log (a b : ℝ) (ha_pos : 0 < a) (hab : a ≤ b) (hbx : b ≤ x)
      (hmid : ∀ z ∈ Set.Icc a b, 0 ≤ x + z - lam ∧ x + z - lam ≤ 2 * z) :
      (∫ z in a..b, archPhi lam x z) =
        ((x - lam) / x) * (Real.log b - Real.log a) + (b - a) / x := by
    let F (z : ℝ) : ℝ := ((x - lam) / x) * Real.log z + z / x
    let f' (z : ℝ) : ℝ := ((x - lam) / x) * z⁻¹ + 1 / x
    have heq_on : Set.EqOn (archPhi lam x) f' (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le ha_pos hz.1
      obtain ⟨hm1, hm2⟩ := hmid z hz
      rw [archPhi_of_pos hx hz_pos, archPsi_eq_min3 hlam]
      have hmin1 : min (2 * z) (x + z - lam) = x + z - lam := min_eq_right hm2
      have hmin2 : min (2 * x) (x + z - lam) = x + z - lam :=
        min_eq_right (hm2.trans (by linarith [hz.2.trans hbx]))
      rw [hmin1, hmin2, max_eq_right hm1]
      dsimp [f']
      field_simp [hx.ne', hz_pos.ne']; ring
    rw [intervalIntegral.integral_congr heq_on]
    have hderiv : ∀ z ∈ Set.uIcc a b, HasDerivAt F (f' z) z := by
      rw [Set.uIcc_of_le hab]
      intro z hz
      have hz_ne : z ≠ 0 := (lt_of_lt_of_le ha_pos hz.1).ne'
      dsimp [F, f']
      have hd1 := (Real.hasDerivAt_log hz_ne).const_mul ((x - lam) / x)
      have hd2 : HasDerivAt (fun t : ℝ => t / x) (1 / x) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const x⁻¹
      exact hd1.add hd2
    have hint_f' : IntervalIntegrable f' MeasureTheory.volume a b :=
      (hint_sub a b ha_pos.le hab hbx).congr (heq_on.mono Set.uIoc_subset_uIcc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f']
    dsimp [F]; ring
  unfold archTriangle
  rw [ite_eq_right (not_le.mpr hx)]
  -- Four geometric cases: `2 x ≤ lam`, `lam / 2 < x < lam`, `x = lam`, `lam < x`.
  by_cases h2x : 2 * x ≤ lam
  · -- Case 1: `2 x ≤ lam` (`1 - lam / x ≤ -1`), integrand is `0` on `(0, x]`!
    have hs_le : 1 - lam / x ≤ -1 := by
      have : 2 ≤ lam / x := (le_div_iff₀ hx).mpr h2x
      linarith
    have hu0 : upsilon (1 - lam / x) = 0 := by unfold upsilon; rw [ite_eq_left hs_le]
    rw [hu0]
    have hzero_on : Set.EqOn (archPhi lam x) (fun _ => 0) (Set.uIcc 0 x) := by
      rw [Set.uIcc_of_le hx.le]
      intro z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
      · unfold archPhi
        rw [ite_eq_right (not_le.mpr hx), ite_eq_left le_rfl, ite_eq_left (by linarith : x < lam)]
      · rw [archPhi_of_pos hx hz_pos, archPsi_eq_min3 hlam]
        have hneg : min (2 * x) (min (2 * z) (x + z - lam)) ≤ 0 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith [hz.2]))
        rw [max_eq_left hneg, zero_div]
    rw [intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero]
  · push Not at h2x
    rcases lt_trichotomy x lam with hxl | rfl | hlx
    · -- Case 2: `lam / 2 < x < lam`: split at `a = lam - x ∈ (0, x)`!
      let a : ℝ := lam - x
      have ha_pos : 0 < a := by dsimp [a]; linarith
      have hax : a ≤ x := by dsimp [a]; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 a le_rfl ha_pos.le hax) (hint_sub a x ha_pos.le hax le_rfl)]
      have hleft0 : (∫ z in (0)..a, archPhi lam x z) = 0 := by
        have hz0 : Set.EqOn (archPhi lam x) (fun _ => 0) (Set.uIcc 0 a) := by
          rw [Set.uIcc_of_le ha_pos.le]
          intro z hz
          rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
          · unfold archPhi
            rw [ite_eq_right (not_le.mpr hx), ite_eq_left le_rfl, ite_eq_left hxl]
          · rw [archPhi_of_pos hx hz_pos, archPsi_eq_min3 hlam]
            have hneg : min (2 * x) (min (2 * z) (x + z - lam)) ≤ 0 :=
              (min_le_right _ _).trans ((min_le_right _ _).trans (by dsimp [a] at hz; linarith [hz.2]))
            rw [max_eq_left hneg, zero_div]
        rw [intervalIntegral.integral_congr hz0, intervalIntegral.integral_zero]
      rw [hleft0, zero_add, hftc_log a x ha_pos hax le_rfl fun z hz => by
        dsimp [a] at hz; exact ⟨by linarith [hz.1], by linarith [hz.1]⟩]
      -- Simplify to `upsilon (1 - lam / x)`.
      unfold upsilon
      have hs_gt : ¬ (1 - lam / x ≤ -1) := not_le.mpr (by
        have : lam / x < 2 := (div_lt_iff₀ hx).mpr h2x; linarith)
      have hs_ne : 1 - lam / x ≠ 0 := by
        have : 1 < lam / x := (one_lt_div hx).mpr hxl; linarith
      have hs_neg : 1 - lam / x < 0 := by
        have : 1 < lam / x := (one_lt_div hx).mpr hxl; linarith
      rw [ite_eq_right hs_gt, ite_eq_right hs_ne, abs_of_neg hs_neg]
      have hlog_eq : Real.log (-(1 - lam / x)) = Real.log a - Real.log x := by
        have hdiv_eq : -(1 - lam / x) = a / x := by dsimp [a]; field_simp [hx.ne']; ring
        rw [hdiv_eq, Real.log_div ha_pos.ne' hx.ne']
      rw [hlog_eq]; dsimp [a]; field_simp [hx.ne']; ring
    · -- Case 3: `x = lam`: `archPhi x x z = 1 / x` on `(0, x]`!
      have heq_const : Set.EqOn (archPhi x x) (fun _ => 1 / x) (Set.uIcc 0 x) := by
        rw [Set.uIcc_of_le hx.le]
        intro z hz
        rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
        · unfold archPhi; simp [not_le.mpr hx]
        · rw [archPhi_of_pos hx hz_pos, archPsi_eq_min3 hlam]
          have h1 : x + z - x = z := by ring
          rw [h1, min_eq_right (by linarith [hz_pos] : z ≤ 2 * z),
            min_eq_right (by linarith [hz.2] : z ≤ 2 * x), max_eq_right hz_pos.le]
          field_simp [hx.ne', hz_pos.ne']
      rw [intervalIntegral.integral_congr heq_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_self hx.ne',
        sub_self, upsilon_zero]
      field_simp [hx.ne']
    · -- Case 4: `lam < x`: subcase `lam = 0` vs `0 < lam < x`!
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · have heq_const : Set.EqOn (archPhi 0 x) (fun _ => 2 / x) (Set.uIcc 0 x) := by
          rw [Set.uIcc_of_le hx.le]
          intro z hz
          rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
          · unfold archPhi
            rw [ite_eq_right (not_le.mpr hx), ite_eq_left le_rfl,
              ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]
          · rw [archPhi_of_pos hx hz_pos, archPsi_eq_min3 le_rfl]
            have h1 : min (2 * z) (x + z - 0) = 2 * z := min_eq_left (by linarith [hz.2])
            have h2 : min (2 * x) (2 * z) = 2 * z := min_eq_right (by linarith [hz.2])
            rw [h1, h2, max_eq_right (by linarith [hz_pos])]
            field_simp [hx.ne', hz_pos.ne']
        rw [intervalIntegral.integral_congr heq_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, zero_div, sub_zero, upsilon_one]
        field_simp [hx.ne']
      · let a : ℝ := x - lam
        have ha_pos : 0 < a := by dsimp [a]; linarith
        have hax : a ≤ x := by dsimp [a]; linarith
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_sub 0 a le_rfl ha_pos.le hax) (hint_sub a x ha_pos.le hax le_rfl)]
        have hleft_const : (∫ z in (0)..a, archPhi lam x z) = 2 * a / x := by
          have hz_c : Set.EqOn (archPhi lam x) (fun _ => 2 / x) (Set.uIcc 0 a) := by
            rw [Set.uIcc_of_le ha_pos.le]
            intro z hz
            rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
            · unfold archPhi
              rw [ite_eq_right (not_le.mpr hx), ite_eq_left le_rfl,
                ite_eq_right (not_lt.mpr hlx.le), ite_eq_left hlx]
            · rw [archPhi_of_pos hx hz_pos, archPsi_eq_min3 hlam]
              have h1 : min (2 * z) (x + z - lam) = 2 * z :=
                min_eq_left (by dsimp [a] at hz; linarith [hz.2])
              have h2 : min (2 * x) (2 * z) = 2 * z :=
                min_eq_right (by dsimp [a] at hz; linarith [hz.2])
              rw [h1, h2, max_eq_right (by linarith [hz_pos])]
              field_simp [hx.ne', hz_pos.ne']
          rw [intervalIntegral.integral_congr hz_c,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          ring
        rw [hleft_const, hftc_log a x ha_pos hax le_rfl fun z hz => by
          dsimp [a] at hz; exact ⟨by linarith [hz.1, ha_pos], by linarith [hz.1]⟩]
        unfold upsilon
        have hs_pos : 0 < 1 - lam / x := by
          have : lam / x < 1 := (div_lt_one hx).mpr hlx; linarith
        rw [ite_eq_right (by linarith), ite_eq_right hs_pos.ne', abs_of_pos hs_pos]
        have hlog_eq : Real.log (1 - lam / x) = Real.log a - Real.log x := by
          have hdiv_eq : 1 - lam / x = a / x := by dsimp [a]; field_simp [hx.ne']
          rw [hdiv_eq, Real.log_div ha_pos.ne' hx.ne']
        rw [hlog_eq]; dsimp [a]; field_simp [hx.ne']; ring

/-! ## Global Archimedean weight `archWeight` and its properties -/

/-- Total 4-quadrant Archimedean determinant density `W(λ) = 8 * ∫_0^1 archTriangle(λ, x) dx`. -/
def archWeight (lam : ℝ) : ℝ :=
  8 * ∫ x in (0)..1, archTriangle lam x

lemma archTriangle_intervalIntegrable {lam : ℝ} (hlam : 0 ≤ lam) :
    IntervalIntegrable (archTriangle lam) MeasureTheory.volume 0 1 := by
  refine ((archTriangle_monotoneOn hlam).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Ici_self

lemma archWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ archWeight lam := by
  unfold archWeight
  refine mul_nonneg (by norm_num) ?_
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx => archTriangle_nonneg hlam hx.1

lemma archWeight_le_sixteen {lam : ℝ} (hlam : 0 ≤ lam) : archWeight lam ≤ 16 := by
  unfold archWeight
  have hle : (∫ x in (0)..1, archTriangle lam x) ≤ ∫ _x in (0)..1, (2 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one (archTriangle_intervalIntegrable hlam)
      intervalIntegrable_const fun x hx => archTriangle_le_two hlam hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma archWeight_eq_zero_of_two_le {lam : ℝ} (hlam : 2 ≤ lam) : archWeight lam = 0 := by
  unfold archWeight
  have heq : Set.EqOn (archTriangle lam) (fun _ => (0 : ℝ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    unfold archTriangle
    split_ifs with hx0 h0
    · exfalso; linarith
    · rfl
    · have hx_pos : 0 < x := not_le.mp hx0
      have hs_le : 1 - lam / x ≤ -1 := by
        have : 2 ≤ lam / x := (le_div_iff₀ hx_pos).mpr (by linarith [hx.2])
        linarith
      unfold upsilon; rw [ite_eq_left hs_le]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero, mul_zero]

lemma archWeight_antitoneOn : AntitoneOn archWeight (Set.Ici 0) := by
  intro l₁ hl₁ l₂ hl₂ h12
  unfold archWeight
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact intervalIntegral.integral_mono_on zero_le_one
    (archTriangle_intervalIntegrable hl₂) (archTriangle_intervalIntegrable hl₁)
    fun x hx => archTriangle_antitone_lam hx.1 hl₁ hl₂ h12

lemma archWeight_pos_of_lt_two {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam < 2) :
    0 < archWeight lam := by
  unfold archWeight
  refine mul_pos (by norm_num) ?_
  let x₀ : ℝ := (1 + lam / 2) / 2
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith
  have hx₀_lt1 : x₀ < 1 := by dsimp [x₀]; linarith
  have htri_pos : 0 < archTriangle lam x₀ := by
    unfold archTriangle
    rw [ite_eq_right (not_le.mpr hx₀_pos)]
    have hs_gt : -1 < 1 - lam / x₀ := by
      have : lam / x₀ < 2 := (div_lt_iff₀ hx₀_pos).mpr (by dsimp [x₀]; linarith)
      linarith
    rcases lt_trichotomy (1 - lam / x₀) 0 with hneg | heq0 | hpos
    · rw [upsilon_neg_symm hs_gt hneg]
      -- Show `upsilon (-(1 - lam / x₀)) < 2` since `0 < -(1 - lam / x₀) < 1`!
      let t : ℝ := -(1 - lam / x₀)
      have ht0 : 0 < t := by dsimp [t]; linarith
      have ht1 : t < 1 := by dsimp [t]; linarith
      have hut : upsilon t < 2 := by
        unfold upsilon
        rw [ite_eq_right (by linarith), ite_eq_right ht0.ne', abs_of_pos ht0]
        -- `1 + t - t * log t < 2 ↔ 0 < 1 - t + t * log t`, wait: at `t < 1`, `upsilon t < 2`!
        -- Prove `1 + t - t * log t < 2`: let `u = 1 / t > 1`; `log u ≤ u - 1`? Need strict `<`!
        -- Or even simpler: for `t ∈ (0, 1)`, `log t < t - 1`? No, check `t = 1/2`: `1 + 1/2 + 1/2 log 2 < 2`!
        -- Actually for ANY `t ∈ (0, 1)`, `log (1 / t) > 0` and `-t * log t < 1 - t` because
        -- `Real.log_lt_sub_one_of_pos (inv_pos.mpr ht0) (by intro h; have := inv_eq_one.mp h; linarith)`!
        have hstrict := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht0)
          (fun h => ht1.ne (inv_eq_one.mp h))
        rw [Real.log_inv] at hstrict
        have hmul := mul_lt_mul_of_pos_left hstrict ht0
        rw [mul_sub, mul_inv_cancel₀ ht0.ne', mul_one] at hmul
        linarith
      dsimp [t] at hut
      linarith
    · rw [heq0, upsilon_zero]; norm_num
    · unfold upsilon
      rw [ite_eq_right (by linarith), ite_eq_right hpos.ne', abs_of_pos hpos]
      have hs_le1 : 1 - lam / x₀ ≤ 1 := by linarith [div_nonneg h0 hx₀_pos.le]
      have : Real.log (1 - lam / x₀) ≤ 0 := Real.log_nonpos hpos.le hs_le1
      have : 0 ≤ -(1 - lam / x₀) * Real.log (1 - lam / x₀) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) this
      linarith
  have hint1 : IntervalIntegrable (archTriangle lam) MeasureTheory.volume 0 x₀ := by
    refine ((archTriangle_monotoneOn h0).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx₀_pos.le]; exact Set.Icc_subset_Ici_self
  have hint2 : IntervalIntegrable (archTriangle lam) MeasureTheory.volume x₀ 1 := by
    refine ((archTriangle_monotoneOn h0).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx₀_lt1.le]; exact fun y hy => hx₀_pos.le.trans hy.1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft_nn : 0 ≤ ∫ x in (0)..x₀, archTriangle lam x :=
    intervalIntegral.integral_nonneg hx₀_pos.le fun x hx => archTriangle_nonneg h0 hx.1
  have hright_ge : (1 - x₀) * archTriangle lam x₀ ≤ ∫ x in x₀..1, archTriangle lam x := by
    have hconst : ∫ _x in x₀..1, archTriangle lam x₀ = (1 - x₀) * archTriangle lam x₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hx₀_lt1.le intervalIntegrable_const hint2 fun x hx =>
      archTriangle_monotoneOn h0 hx₀_pos.le (hx₀_pos.le.trans hx.1) hx.1
  have : 0 < (1 - x₀) * archTriangle lam x₀ := mul_pos (by linarith) htri_pos
  linarith

lemma upsilon_sub_le {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    upsilon b - upsilon a ≤ 4 * (b - a) ^ (1 / 2 : ℝ) := by
  have hd_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  -- Helper on `(0, 1]`: `upsilon y - upsilon x ≤ 2 * (y - x)^(1/2)` for `0 < x ≤ y ≤ 1`.
  have hpos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
      upsilon y - upsilon x ≤ 2 * (y - x) ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
      unfold upsilon
      rw [ite_eq_right (by linarith), ite_eq_right hy_pos.ne',
        ite_eq_right (by linarith), ite_eq_right hx.ne',
        abs_of_pos hy_pos, abs_of_pos hx]
      let d : ℝ := y - x
      have hd_pos : 0 < d := sub_pos.mpr hlt
      -- `(1 + y - y log y) - (1 + x - x log x) = d + x * log(x / y) - d * log y ≤ d * (1 - log d)`.
      have hx_log_neg : x * Real.log (x / y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx.le
          (Real.log_nonpos (div_nonneg hx.le hy_pos.le) ((div_le_one hy_pos).mpr hxy))
      have hlog_dy : Real.log d ≤ Real.log y := Real.log_le_log hd_pos (by dsimp [d]; linarith)
      have hdiff_id : (1 + y - y * Real.log y) - (1 + x - x * Real.log x) =
          d + x * Real.log (x / y) - d * Real.log y := by
        dsimp [d]; rw [Real.log_div hx.ne' hy_pos.ne']; ring
      have hstep1 : (1 + y - y * Real.log y) - (1 + x - x * Real.log x) ≤
          d * (1 - Real.log d) := by
        rw [hdiff_id]
        have : d * Real.log d ≤ d * Real.log y := mul_le_mul_of_nonneg_left hlog_dy hd_pos.le
        linarith
      -- `1 - log d = 1 + 2 * log (d^(-1/2)) ≤ 1 + 2 * (d^(-1/2) - 1) = 2 * d^(-1/2) - 1`!
      have hsqrt_pos : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
      have hlog_inv : -Real.log d ≤ 2 * ((d ^ (1 / 2 : ℝ))⁻¹ - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
        rw [Real.log_inv, Real.log_rpow hd_pos] at h1
        linarith
      have hmul_d : d * (1 - Real.log d) ≤ d * (2 * (d ^ (1 / 2 : ℝ))⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
      have hsq_d : d = (d ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      have hsimp : d * (2 * (d ^ (1 / 2 : ℝ))⁻¹ - 1) = 2 * d ^ (1 / 2 : ℝ) - d := by
        have hd_mul : d * (d ^ (1 / 2 : ℝ))⁻¹ = d ^ (1 / 2 : ℝ) := by
          nth_rw 1 [hsq_d]; rw [sq, mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
        calc d * (2 * (d ^ (1 / 2 : ℝ))⁻¹ - 1)
            = 2 * (d * (d ^ (1 / 2 : ℝ))⁻¹) - d := by ring
          _ = 2 * d ^ (1 / 2 : ℝ) - d := by rw [hd_mul]
      linarith [hstep1, hmul_d, hsimp]
  -- Also `upsilon y - 1 ≤ 2 * y^(1/2)` for `0 ≤ y ≤ 1`.
  have hzero_pos {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
      upsilon y - 1 ≤ 2 * y ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · simp [upsilon_zero]
    · unfold upsilon
      rw [ite_eq_right (by linarith), ite_eq_right hy_pos.ne', abs_of_pos hy_pos]
      have hsqrt_pos : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy_pos _
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
      rw [Real.log_inv, Real.log_rpow hy_pos] at h1
      have hlog_inv : -Real.log y ≤ 2 * ((y ^ (1 / 2 : ℝ))⁻¹ - 1) := by linarith
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - Real.log y ≤ 2 * (y ^ (1 / 2 : ℝ))⁻¹ - 1) hy_pos.le
      have hsq_y : y = (y ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
      have hsimp : y * (2 * (y ^ (1 / 2 : ℝ))⁻¹ - 1) = 2 * y ^ (1 / 2 : ℝ) - y := by
        have hy_mul : y * (y ^ (1 / 2 : ℝ))⁻¹ = y ^ (1 / 2 : ℝ) := by
          nth_rw 1 [hsq_y]; rw [sq, mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
        calc y * (2 * (y ^ (1 / 2 : ℝ))⁻¹ - 1)
            = 2 * (y * (y ^ (1 / 2 : ℝ))⁻¹) - y := by ring
          _ = 2 * y ^ (1 / 2 : ℝ) - y := by rw [hy_mul]
      linarith
  by_cases hbig : 1 ≤ b - a
  · have hle2 : upsilon b - upsilon a ≤ 2 := by
      linarith [upsilon_le_two hb, upsilon_nonneg (hab.trans hb)]
    have hge1 : (1 : ℝ) ≤ (b - a) ^ (1 / 2 : ℝ) := Real.one_le_rpow hbig (by norm_num)
    linarith
  · push Not at hbig
    -- Clamp `a' := max (-1) a` (`upsilon a = upsilon a'` and `b - a' ≤ b - a`).
    by_cases hb_le : b ≤ -1
    · have ha_le : a ≤ -1 := hab.trans hb_le
      unfold upsilon; rw [ite_eq_left hb_le, ite_eq_left ha_le, sub_self]; positivity
    · push Not at hb_le
      let a' : ℝ := max (-1) a
      have ha'_eq : upsilon a = upsilon a' := by
        dsimp [a']
        by_cases ha1 : a ≤ -1
        · rw [max_eq_left ha1, upsilon_neg_one]; unfold upsilon; rw [ite_eq_left ha1]
        · rw [max_eq_right (le_of_not_ge ha1)]
      have ha'b : a' ≤ b := max_le hb_le.le hab
      have hdiff_le : (b - a') ^ (1 / 2 : ℝ) ≤ (b - a) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr ha'b) (by dsimp [a']; linarith [le_max_right (-1) a]) (by norm_num)
      rw [ha'_eq]
      suffices h_a' : upsilon b - upsilon a' ≤ 4 * (b - a') ^ (1 / 2 : ℝ) by
        linarith
      have ha'_ge : -1 ≤ a' := le_max_left _ _
      rcases eq_or_lt_of_le ha'_ge with heq_neg1 | ha'_gt
      · rw [← heq_neg1, upsilon_neg_one, sub_zero]
        -- `-1 < b ≤ 1` and `b - (-1) = b + 1`:
        rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
        · rw [upsilon_neg_symm hb_le hb_neg]
          have h1 := hpos (by linarith : 0 < -b) (by linarith : -b ≤ 1) le_rfl
          rw [upsilon_one] at h1
          have : 1 - (-b) = b - (-1) := by ring
          rw [this] at h1
          have : 0 ≤ (b - (-1)) ^ (1 / 2 : ℝ) := by positivity
          linarith
        · rw [upsilon_zero]; norm_num
        · exfalso; dsimp [a'] at heq_neg1
          have : a ≤ -1 := by
            by_contra h; rw [max_eq_right (le_of_not_ge h)] at heq_neg1; linarith
          linarith
      · -- Now `-1 < a' ≤ b ≤ 1`!
        rcases lt_trichotomy a' 0 with ha'_neg | ha'_zero | ha'_pos
        · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
          · rw [upsilon_neg_symm hb_le hb_neg, upsilon_neg_symm ha'_gt ha'_neg]
            have h1 := hpos (by linarith : 0 < -b) (by linarith : -b ≤ -a') (by linarith : -a' ≤ 1)
            have : -a' - (-b) = b - a' := by ring
            rw [this] at h1
            have : 0 ≤ (b - a') ^ (1 / 2 : ℝ) := by positivity
            linarith
          · rw [upsilon_zero, upsilon_neg_symm ha'_gt ha'_neg]
            have h1 := hzero_pos (by linarith : 0 ≤ -a') (by linarith : -a' ≤ 1)
            have heq0 : (0 - a' : ℝ) = -a' := zero_sub a'
            rw [heq0]
            have : 0 ≤ (-a') ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
            linarith
          · -- `a' < 0 < b`: split at `0`!
            have h1 := hzero_pos hb_pos.le hb
            have h2 : 1 - upsilon a' ≤ 2 * (-a') ^ (1 / 2 : ℝ) := by
              rw [upsilon_neg_symm ha'_gt ha'_neg]
              linarith [hzero_pos (by linarith : 0 ≤ -a') (by linarith : -a' ≤ 1)]
            have hb_le_d : b ^ (1 / 2 : ℝ) ≤ (b - a') ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hb_pos.le (by linarith) (by norm_num)
            have ha_le_d : (-a') ^ (1 / 2 : ℝ) ≤ (b - a') ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
            linarith
        · rw [ha'_zero, upsilon_zero]
          have hb0 : 0 ≤ b := by linarith
          have h1 := hzero_pos hb0 hb
          rw [sub_zero]
          have : 0 ≤ b ^ (1 / 2 : ℝ) := Real.rpow_nonneg hb0 _
          linarith
        · have h1 := hpos ha'_pos ha'b hb
          have : 0 ≤ (b - a') ^ (1 / 2 : ℝ) := by positivity
          linarith

/-- Hölder-`1/3` continuity of `archWeight`: for `0 ≤ l₁ ≤ l₂`,
`archWeight l₁ - archWeight l₂ ≤ 48 * (l₂ - l₁)^(1/3)`. -/
lemma archWeight_sub_le {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (h12 : l₁ ≤ l₂) :
    archWeight l₁ - archWeight l₂ ≤ 48 * (l₂ - l₁) ^ (1 / 3 : ℝ) := by
  let Δ : ℝ := l₂ - l₁
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr h12
  have hl₂ : 0 ≤ l₂ := hl₁.trans h12
  rcases eq_or_lt_of_le hΔ_nn with h0 | hΔ_pos
  · have : l₂ = l₁ := by dsimp [Δ] at h0; linarith
    subst this; simp
  · by_cases hΔ1 : 1 ≤ Δ
    · have hle16 : archWeight l₁ - archWeight l₂ ≤ 16 := by
        linarith [archWeight_le_sixteen hl₁, archWeight_nonneg hl₂]
      have h1_le : (1 : ℝ) ≤ Δ ^ (1 / 3 : ℝ) := Real.one_le_rpow hΔ1 (by norm_num)
      linarith
    · push Not at hΔ1
      let x₀ : ℝ := Δ ^ (1 / 3 : ℝ)
      have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hΔ_pos _
      have hx₀_lt1 : x₀ < 1 := Real.rpow_lt_one hΔ_nn hΔ1 (by norm_num)
      unfold archWeight
      rw [← mul_sub, ← intervalIntegral.integral_sub
        (archTriangle_intervalIntegrable hl₁) (archTriangle_intervalIntegrable hl₂)]
      let diff (x : ℝ) : ℝ := archTriangle l₁ x - archTriangle l₂ x
      have hint_d : IntervalIntegrable diff MeasureTheory.volume 0 1 :=
        (archTriangle_intervalIntegrable hl₁).sub (archTriangle_intervalIntegrable hl₂)
      have hint1 : IntervalIntegrable diff MeasureTheory.volume 0 x₀ :=
        hint_d.mono_set (by rw [Set.uIcc_of_le hx₀_pos.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hx₀_lt1.le)
      have hint2 : IntervalIntegrable diff MeasureTheory.volume x₀ 1 :=
        hint_d.mono_set (by rw [Set.uIcc_of_le hx₀_lt1.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left hx₀_pos.le)
      change 8 * (∫ x in (0)..1, diff x) ≤ 48 * x₀
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hleft : (∫ x in (0)..x₀, diff x) ≤ 2 * x₀ := by
        have hc : ∫ _x in (0)..x₀, (2 : ℝ) = 2 * x₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        rw [← hc]
        refine intervalIntegral.integral_mono_on hx₀_pos.le hint1 intervalIntegrable_const fun x hx => ?_
        dsimp [diff]
        linarith [archTriangle_le_two hl₁ hx.1, archTriangle_nonneg hl₂ hx.1]
      have hright : (∫ x in x₀..1, diff x) ≤ 4 * x₀ := by
        have hc : ∫ _x in x₀..1, (4 * x₀) = (1 - x₀) * (4 * x₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        refine (intervalIntegral.integral_mono_on (g := fun _ => 4 * x₀)
          hx₀_lt1.le hint2 intervalIntegrable_const fun x hx => ?_).trans ?_
        · have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx.1
          dsimp [diff]
          unfold archTriangle
          rw [ite_eq_right (not_le.mpr hx_pos), ite_eq_right (not_le.mpr hx_pos)]
          have hu := upsilon_sub_le
            (show 1 - l₂ / x ≤ 1 - l₁ / x by
              have : l₁ / x ≤ l₂ / x := div_le_div_of_nonneg_right h12 hx_pos.le; linarith)
            (by linarith [div_nonneg hl₁ hx_pos.le])
          have hsub_eq : (1 - l₁ / x) - (1 - l₂ / x) = Δ / x := by dsimp [Δ]; ring
          rw [hsub_eq] at hu
          have hdiv_le : Δ / x ≤ Δ ^ (2 / 3 : ℝ) := by
            have h1 : Δ / x ≤ Δ / x₀ := div_le_div_of_nonneg_left hΔ_pos.le hx₀_pos hx.1
            have h2 : Δ / x₀ = Δ ^ (2 / 3 : ℝ) := by
              dsimp [x₀]
              nth_rw 1 [← Real.rpow_one Δ]
              rw [← Real.rpow_sub hΔ_pos]; norm_num
            exact h1.trans_eq h2
          have hrpow : (Δ / x) ^ (1 / 2 : ℝ) ≤ x₀ := by
            calc (Δ / x) ^ (1 / 2 : ℝ) ≤ (Δ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
              _ = x₀ := by dsimp [x₀]; rw [← Real.rpow_mul hΔ_nn]; norm_num
          linarith
        · rw [hc]
          nlinarith
      linarith

/-! ## 2D Lattice-to-integral and Möbius-inverted coprime lattice bounds -/

/-- 2D Riemann sum approximation on `(0, 1]²` via triangular folding and 1D monotone bounds:
for `M ≥ 1`, `δ > 0` with `M * δ ≤ 1 < (M + 1) * δ`, and `0 ≤ λ`:
`|δ² * ∑_{1 ≤ u, q ≤ M} archPhi(λ, u * δ, q * δ) - archWeight λ / 4| ≤ 14 * δ * (1 + log M)`. -/
lemma grid_sum_archPhi_approx {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) {M : ℕ} (hM : 1 ≤ M)
    (hM_le : (M : ℝ) * δ ≤ 1) (hM_gt : 1 < ((M + 1 : ℕ) : ℝ) * δ) :
    |δ ^ 2 * (∑ u ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 M,
        archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) - archWeight lam / 4| ≤
      14 * δ * (1 + Real.log (M : ℝ)) := by
  have hM_pos : 0 < M := by omega
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  -- Step 1: Fold `∑_{1 ≤ u, q ≤ M}` into `2 * ∑_{1 ≤ u ≤ M} ∑_{1 ≤ q ≤ u} - ∑_{1 ≤ u ≤ M} diag`.
  have hfold : ∑ u ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 M,
        archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ) =
      2 * (∑ u ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 u,
        archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) -
      ∑ u ∈ Finset.Icc 1 M, archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ) := by
    -- Partition `(Icc 1 M) ×ˢ (Icc 1 M)` into `q ≤ u` and `u < q`!
    rw [← sum_product']
    let Box := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
    have hsplit : ∑ uq ∈ Box, archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ) =
        (∑ uq ∈ Box.filter (fun uq => uq.2 ≤ uq.1),
          archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ)) +
        (∑ uq ∈ Box.filter (fun uq => ¬ (uq.2 ≤ uq.1)),
          archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ)) :=
      (sum_filter_add_sum_filter_not Box (fun uq => uq.2 ≤ uq.1) _).symm
    have htri_le : ∑ uq ∈ Box.filter (fun uq => uq.2 ≤ uq.1),
          archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ) =
        ∑ u ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 u,
          archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ) := by
      have heq_set : Box.filter (fun uq => uq.2 ≤ uq.1) =
          (Finset.Icc 1 M).biUnion (fun u => (Finset.Icc 1 u).map
            ⟨fun q => (u, q), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨u, q⟩
        simp only [Box, mem_filter, mem_product, mem_Icc, mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hu, hq⟩, hqu⟩
          exact ⟨u, hu, q, ⟨hq.1, hqu⟩, rfl⟩
        · rintro ⟨u', hu', q', hq', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨hu', hq'.1, hq'.2.trans hu'.2⟩, hq'.2⟩
      rw [heq_set, sum_biUnion]
      · refine sum_congr rfl fun u _ => ?_
        rw [sum_map]; rfl
      · intro u₁ _ u₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_map] at hp1 hp2
        obtain ⟨q₁, _, rfl⟩ := hp1
        obtain ⟨q₂, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
    -- Swap `(u, q) ↦ (q, u)` on `u < q` using `archPhi_symm_pos`!
    have htri_gt : ∑ uq ∈ Box.filter (fun uq => ¬ (uq.2 ≤ uq.1)),
          archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ) =
        (∑ u ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 u,
          archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) -
        ∑ u ∈ Finset.Icc 1 M, archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ) := by
      have hswap : ∑ uq ∈ Box.filter (fun uq => ¬ (uq.2 ≤ uq.1)),
            archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ) =
          ∑ uq ∈ Box.filter (fun uq => uq.2 < uq.1),
            archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ) := by
        refine sum_bij (fun uq _ => (uq.2, uq.1)) ?_ ?_ ?_ ?_
        · rintro ⟨u, q⟩ h
          obtain ⟨hB, hlt⟩ := mem_filter.mp h
          obtain ⟨hu, hq⟩ := mem_product.mp hB
          dsimp at hlt
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hq, hu⟩, by dsimp; omega⟩
        · rintro ⟨u₁, q₁⟩ _ ⟨u₂, q₂⟩ _ h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
        · rintro ⟨u, q⟩ h
          obtain ⟨hB, hlt⟩ := mem_filter.mp h
          obtain ⟨hu, hq⟩ := mem_product.mp hB
          dsimp at hlt
          exact ⟨(q, u), mem_filter.mpr ⟨mem_product.mpr ⟨hq, hu⟩, by dsimp; omega⟩, rfl⟩
        · intro ⟨u, q⟩ h
          obtain ⟨hu, hq⟩ := mem_product.mp (mem_filter.mp h).1
          have hu_pos : 0 < (u : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (mem_Icc.mp hu).1) hδ
          have hq_pos : 0 < (q : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (mem_Icc.mp hq).1) hδ
          exact archPhi_symm_pos hlam hu_pos hq_pos
      rw [hswap]
      -- Split `q ≤ u` into `q < u` and `q = u`!
      have hpart_le : Box.filter (fun uq => uq.2 ≤ uq.1) =
          (Box.filter fun uq => uq.2 < uq.1) ∪ (Box.filter fun uq => uq.2 = uq.1) := by
        ext p
        simp only [mem_union, mem_filter]
        exact ⟨fun ⟨hB, hle⟩ => (lt_or_eq_of_le hle).imp (fun h => ⟨hB, h⟩) (fun h => ⟨hB, h⟩),
          fun h => h.elim (fun ⟨hB, hlt⟩ => ⟨hB, hlt.le⟩) (fun ⟨hB, heq⟩ => ⟨hB, heq.le⟩)⟩
      have hdisj_le : Disjoint (Box.filter fun uq => uq.2 < uq.1)
          (Box.filter fun uq => uq.2 = uq.1) := by
        rw [disjoint_left]; intro ⟨u, q⟩ h1 h2
        have l1 := (mem_filter.mp h1).2; have l2 := (mem_filter.mp h2).2; omega
      have hdiag : ∑ uq ∈ Box.filter (fun uq => uq.2 = uq.1),
            archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ) =
          ∑ u ∈ Finset.Icc 1 M, archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ) := by
        symm
        refine sum_bij (fun u _ => (u, u)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro u hu; exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hu⟩, rfl⟩
        · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
        · rintro ⟨u, q⟩ h
          obtain ⟨hB, heq⟩ := mem_filter.mp h
          dsimp at heq; subst heq
          exact ⟨q, (mem_product.mp hB).1, rfl⟩
      have hsum_u := sum_union hdisj_le (f := fun uq : ℕ × ℕ =>
        archPhi lam ((uq.1 : ℝ) * δ) ((uq.2 : ℝ) * δ))
      rw [← hpart_le, htri_le, hdiag] at hsum_u
      linarith
    rw [hsplit, htri_le, htri_gt]; ring
  -- Step 2: Bound diagonal sum `0 ≤ δ² * ∑_{1 ≤ u ≤ M} archPhi(λ, u δ, u δ) ≤ 2 δ (1 + log M)`.
  have hdiag_le : |δ ^ 2 * ∑ u ∈ Finset.Icc 1 M, archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ)| ≤
      2 * δ * (1 + Real.log (M : ℝ)) := by
    have hnn : 0 ≤ δ ^ 2 * ∑ u ∈ Finset.Icc 1 M, archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ) :=
      mul_nonneg (sq_nonneg δ) (sum_nonneg fun _ _ => archPhi_nonneg hlam)
    rw [abs_of_nonneg hnn, mul_sum]
    calc
      ∑ u ∈ Finset.Icc 1 M, δ ^ 2 * archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ)
          ≤ ∑ u ∈ Finset.Icc 1 M, 2 * δ * (u : ℝ)⁻¹ := by
            refine sum_le_sum fun u hu => ?_
            have hu_pos : 0 < (u : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hu).1
            have hle := archPhi_le_two_div_left hlam (z := (u : ℝ) * δ) (mul_pos hu_pos hδ)
            calc
              δ ^ 2 * archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ)
                  ≤ δ ^ 2 * (2 / ((u : ℝ) * δ)) := mul_le_mul_of_nonneg_left hle (sq_nonneg δ)
              _ = 2 * δ * (u : ℝ)⁻¹ := by field_simp [hu_pos.ne', hδ.ne']
      _ = 2 * δ * ∑ u ∈ Finset.Icc 1 M, (u : ℝ)⁻¹ := by rw [← mul_sum]
      _ ≤ 2 * δ * (1 + Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log M hM_pos) (by positivity)
  -- Step 3: Inner 1D Riemann sum over `1 ≤ q ≤ u`:
  -- `|δ * ∑_{q = 1}^u archPhi(λ, u δ, q δ) - archTriangle(λ, u δ)| ≤ 2 / u`!
  have hinner (u : ℕ) (hu : u ∈ Finset.Icc 1 M) :
      |δ * (∑ q ∈ Finset.Icc 1 u, archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) -
          archTriangle lam ((u : ℝ) * δ)| ≤ 2 / (u : ℝ) := by
    have hu_pos : 0 < (u : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hu).1
    have hx_pos : 0 < (u : ℝ) * δ := mul_pos hu_pos hδ
    rw [← integral_archPhi_zero_to_self hlam hx_pos]
    have hma := archPhi_mono_or_anti_on_Icc hlam hx_pos
    have hB_nn : 0 ≤ 2 / ((u : ℝ) * δ) := by positivity
    have herr : |δ * (∑ q ∈ Finset.Icc 1 u, archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) -
        ∫ z in (0)..((u : ℝ) * δ), archPhi lam ((u : ℝ) * δ) z| ≤
          δ * (2 / ((u : ℝ) * δ)) := by
      by_cases hxl : (u : ℝ) * δ ≤ lam
      · exact abs_riemann_sub_integral_of_monotoneOn hδ hB_nn u (hma.1 hxl)
          (archPhi_nonneg hlam) (archPhi_le_two_div_left hlam hx_pos)
      · exact abs_riemann_sub_integral_of_antitoneOn hδ hB_nn u (hma.2 (lt_of_not_ge hxl))
          (archPhi_le_two_div_left hlam hx_pos) (archPhi_nonneg hlam)
    refine herr.trans_eq ?_
    field_simp [hu_pos.ne', hδ.ne']
  have hinner_sum :
      |2 * δ * (∑ u ∈ Finset.Icc 1 M,
          (δ * ∑ q ∈ Finset.Icc 1 u, archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ))) -
        2 * δ * (∑ u ∈ Finset.Icc 1 M, archTriangle lam ((u : ℝ) * δ))| ≤
      4 * δ * (1 + Real.log (M : ℝ)) := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
    calc
      2 * δ * |∑ u ∈ Finset.Icc 1 M,
          (δ * (∑ q ∈ Finset.Icc 1 u, archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) -
            archTriangle lam ((u : ℝ) * δ))|
          ≤ 2 * δ * ∑ u ∈ Finset.Icc 1 M, (2 / (u : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hinner)
      _ = 4 * δ * ∑ u ∈ Finset.Icc 1 M, (u : ℝ)⁻¹ := by
            simp_rw [div_eq_mul_inv, ← mul_sum]; ring
      _ ≤ 4 * δ * (1 + Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log M hM_pos) (by positivity)
  -- Step 4: Outer 1D Riemann sum `|2 * δ * ∑_{u = 1}^M archTriangle(λ, u δ) - archWeight λ / 4| ≤ 8 * δ`!
  have houter :
      |2 * δ * (∑ u ∈ Finset.Icc 1 M, archTriangle lam ((u : ℝ) * δ)) - archWeight lam / 4| ≤
        8 * δ := by
    have hw_split : archWeight lam / 4 =
        2 * (∫ x in (0)..((M : ℝ) * δ), archTriangle lam x) +
          2 * (∫ x in ((M : ℝ) * δ)..1, archTriangle lam x) := by
      unfold archWeight
      have hi1 : IntervalIntegrable (archTriangle lam) MeasureTheory.volume 0 ((M : ℝ) * δ) := by
        refine ((archTriangle_monotoneOn hlam).mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by positivity)]; exact Set.Icc_subset_Ici_self
      have hi2 : IntervalIntegrable (archTriangle lam) MeasureTheory.volume ((M : ℝ) * δ) 1 := by
        refine ((archTriangle_monotoneOn hlam).mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hM_le]
        exact fun y hy => (by positivity : (0 : ℝ) ≤ (M : ℝ) * δ).trans hy.1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      ring
    rw [hw_split]
    have hr1 : |δ * (∑ u ∈ Finset.Icc 1 M, archTriangle lam ((u : ℝ) * δ)) -
        ∫ x in (0)..((M : ℝ) * δ), archTriangle lam x| ≤ 2 * δ := by
      simpa [mul_comm] using abs_riemann_sub_integral_of_monotoneOn hδ (by norm_num : (0 : ℝ) ≤ 2) M
        ((archTriangle_monotoneOn hlam).mono Set.Icc_subset_Ici_self)
        (archTriangle_nonneg hlam le_rfl) (archTriangle_le_two hlam (by positivity))
    have htail : |∫ x in ((M : ℝ) * δ)..1, archTriangle lam x| ≤ 2 * δ := by
      have hi2 : IntervalIntegrable (archTriangle lam) MeasureTheory.volume ((M : ℝ) * δ) 1 := by
        refine ((archTriangle_monotoneOn hlam).mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hM_le]
        exact fun y hy => (by positivity : (0 : ℝ) ≤ (M : ℝ) * δ).trans hy.1
      have hnn : 0 ≤ ∫ x in ((M : ℝ) * δ)..1, archTriangle lam x :=
        intervalIntegral.integral_nonneg hM_le fun x hx =>
          archTriangle_nonneg hlam ((by positivity : (0 : ℝ) ≤ (M : ℝ) * δ).trans hx.1)
      rw [abs_of_nonneg hnn]
      have hle : (∫ x in ((M : ℝ) * δ)..1, archTriangle lam x) ≤
          ∫ _x in ((M : ℝ) * δ)..1, (2 : ℝ) :=
        intervalIntegral.integral_mono_on hM_le hi2 intervalIntegrable_const fun x hx =>
          archTriangle_le_two hlam ((by positivity : (0 : ℝ) ≤ (M : ℝ) * δ).trans hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have h1_sub : 1 - (M : ℝ) * δ < δ := by push_cast at hM_gt; linarith
      linarith
    have hdecomp : 2 * δ * (∑ u ∈ Finset.Icc 1 M, archTriangle lam ((u : ℝ) * δ)) -
          (2 * (∫ x in (0)..((M : ℝ) * δ), archTriangle lam x) +
            2 * (∫ x in ((M : ℝ) * δ)..1, archTriangle lam x)) =
        2 * (δ * (∑ u ∈ Finset.Icc 1 M, archTriangle lam ((u : ℝ) * δ)) -
          ∫ x in (0)..((M : ℝ) * δ), archTriangle lam x) -
          2 * (∫ x in ((M : ℝ) * δ)..1, archTriangle lam x) := by ring
    rw [hdecomp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Combine Steps 1–4!
  have hmain_id :
      δ ^ 2 * (∑ u ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 M,
          archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) - archWeight lam / 4 =
        (2 * δ * (∑ u ∈ Finset.Icc 1 M,
            (δ * ∑ q ∈ Finset.Icc 1 u, archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ))) -
          2 * δ * (∑ u ∈ Finset.Icc 1 M, archTriangle lam ((u : ℝ) * δ))) +
        (2 * δ * (∑ u ∈ Finset.Icc 1 M, archTriangle lam ((u : ℝ) * δ)) -
          archWeight lam / 4) -
        (δ ^ 2 * ∑ u ∈ Finset.Icc 1 M, archPhi lam ((u : ℝ) * δ) ((u : ℝ) * δ)) := by
    rw [hfold]
    have hpull : ∑ u ∈ Finset.Icc 1 M,
        (δ * ∑ q ∈ Finset.Icc 1 u, archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) =
        δ * (∑ u ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 u,
          archPhi lam ((u : ℝ) * δ) ((q : ℝ) * δ)) := (mul_sum _ _ _).symm
    rw [hpull]
    ring
  rw [hmain_id]
  refine (abs_sub _ _).trans ?_
  have h12 := (abs_add_le _ _).trans (add_le_add hinner_sum houter)
  nlinarith

/-- Möbius-inverted coprime 2D lattice sum approximation:
for `1 ≤ g ≤ N` and `0 ≤ λ`:
`|∑_{1 ≤ u, q ≤ N / g, Coprime u q} g * archPhi(λ, g u / N, g q / N) -
  (N² / g) * (6 / π²) * (archWeight λ / 4)| ≤ 22 * N * (1 + log N)²`. -/
theorem coprime_sum_archPhi_approx {N g : ℕ} (hg1 : 1 ≤ g) (hgN : g ≤ N)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    |(∑ uq ∈ (Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g)).filter
          (fun uq => Nat.Coprime uq.1 uq.2),
        (g : ℝ) * archPhi lam (((g * uq.1 : ℕ) : ℝ) / (N : ℝ))
          (((g * uq.2 : ℕ) : ℝ) / (N : ℝ))) -
      ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4)| ≤
    22 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (hg1.trans hgN)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hg_real : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℕ := N / g
  have hK1 : 1 ≤ K := Nat.div_pos hgN (by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (hg1.trans hgN))
  let F_uq (u q : ℕ) : ℝ :=
    (g : ℝ) * archPhi lam (((g * u : ℕ) : ℝ) / (N : ℝ)) (((g * q : ℕ) : ℝ) / (N : ℝ))
  -- Step 1: Expand `1_{Coprime u q} = ∑_{e ∣ gcd u q} μ(e)` over `1 ≤ e ≤ K`!
  have hmob_expand :
      (∑ uq ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun uq => Nat.Coprime uq.1 uq.2),
        F_uq uq.1 uq.2) =
      ∑ e ∈ Finset.Icc 1 K,
        (ArithmeticFunction.moebius e : ℝ) *
          (∑ u₁ ∈ Finset.Icc 1 (N / (g * e)), ∑ q₁ ∈ Finset.Icc 1 (N / (g * e)),
            F_uq (e * u₁) (e * q₁)) := by
    rw [sum_filter]
    have hind_mob (uq : ℕ × ℕ) (huq : uq ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K) :
        (if Nat.Coprime uq.1 uq.2 then F_uq uq.1 uq.2 else 0) =
          ∑ e ∈ Finset.Icc 1 K,
            (if e ∣ uq.1 ∧ e ∣ uq.2 then (ArithmeticFunction.moebius e : ℝ) * F_uq uq.1 uq.2 else 0) := by
      obtain ⟨hu, hq⟩ := mem_product.mp huq
      rw [mem_Icc] at hu hq
      have hgcd_pos : 0 < Nat.gcd uq.1 uq.2 := Nat.gcd_pos_of_pos_left _ hu.1
      have hgcd_le : Nat.gcd uq.1 uq.2 ≤ K := (Nat.le_of_dvd hu.1 (Nat.gcd_dvd_left _ _)).trans hu.2
      have hfilt_eq : (Finset.Icc 1 K).filter (fun e => e ∣ uq.1 ∧ e ∣ uq.2) =
          (Nat.gcd uq.1 uq.2).divisors := by
        ext e
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, h1, h2⟩
          exact ⟨Nat.dvd_gcd h1 h2, hgcd_pos.ne'⟩
        · rintro ⟨hd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd hgcd_pos, (Nat.le_of_dvd hgcd_pos hd).trans hgcd_le⟩,
            hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩
      rw [← sum_filter, hfilt_eq, ← sum_mul, mobius_divisor_sum_eq]
      by_cases hc : Nat.Coprime uq.1 uq.2
      · rw [ite_eq_left hc, ite_eq_left (hc.gcd_eq_one), one_mul]
      · have hne1 : Nat.gcd uq.1 uq.2 ≠ 1 := hc
        rw [ite_eq_right hc, ite_eq_right hne1, zero_mul]
    rw [sum_congr rfl hind_mob, sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [mem_Icc] at he
    rw [← sum_filter, ← mul_sum]
    congr 1
    -- Biject `(u, q) ∈ (Icc 1 K ×ˢ Icc 1 K)` with `e ∣ u ∧ e ∣ q` onto `(u₁, q₁) ∈ Icc 1 (N / (g * e))²`!
    have hdiv_eq : K / e = N / (g * e) := Nat.div_div_eq_div_mul N g e
    rw [← sum_product']
    symm
    refine sum_bij (fun uq₁ _ => (e * uq₁.1, e * uq₁.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨u₁, q₁⟩ h₁
      obtain ⟨hu₁, hq₁⟩ := mem_product.mp h₁
      rw [mem_Icc, ← hdiv_eq] at hu₁ hq₁
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩,
        dvd_mul_right e u₁, dvd_mul_right e q₁⟩
      · exact Nat.mul_pos he.1 hu₁.1
      · exact (Nat.mul_le_mul_left e hu₁.2).trans (Nat.mul_div_le K e)
      · exact Nat.mul_pos he.1 hq₁.1
      · exact (Nat.mul_le_mul_left e hq₁.2).trans (Nat.mul_div_le K e)
    · rintro ⟨u₁, q₁⟩ _ ⟨u₂, q₂⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left he.1 h1) (Nat.eq_of_mul_eq_mul_left he.1 h2)
    · rintro ⟨u, q⟩ h
      obtain ⟨hB, ⟨u₁, rfl⟩, ⟨q₁, rfl⟩⟩ := mem_filter.mp h
      obtain ⟨hu, hq⟩ := mem_product.mp hB
      rw [mem_Icc] at hu hq
      dsimp at hu hq
      have hu₁_pos : 1 ≤ u₁ :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu; exact absurd hu.1 (by decide)
      have hq₁_pos : 1 ≤ q₁ :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; exact absurd hq.1 (by decide)
      have hu₁_le : u₁ ≤ N / (g * e) := by
        rw [← hdiv_eq]; exact (Nat.le_div_iff_mul_le he.1).mpr (by linarith [hu.2])
      have hq₁_le : q₁ ≤ N / (g * e) := by
        rw [← hdiv_eq]; exact (Nat.le_div_iff_mul_le he.1).mpr (by linarith [hq.2])
      exact ⟨(u₁, q₁), mem_product.mpr ⟨mem_Icc.mpr ⟨hu₁_pos, hu₁_le⟩,
        mem_Icc.mpr ⟨hq₁_pos, hq₁_le⟩⟩, rfl⟩
  change |(∑ uq ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun uq => Nat.Coprime uq.1 uq.2),
      F_uq uq.1 uq.2) -
    ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4)| ≤ _
  rw [hmob_expand]
  -- Step 2: Apply `grid_sum_archPhi_approx` for each `e ∈ Icc 1 K` (`δ_e = g * e / N`, `M_e = N / (g * e) ≥ 1`).
  have hterm_approx (e : ℕ) (he : e ∈ Finset.Icc 1 K) :
      |(ArithmeticFunction.moebius e : ℝ) *
          (∑ u₁ ∈ Finset.Icc 1 (N / (g * e)), ∑ q₁ ∈ Finset.Icc 1 (N / (g * e)),
            F_uq (e * u₁) (e * q₁)) -
        ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
          (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4))| ≤
      14 * (N : ℝ) * (1 + Real.log (N : ℝ)) * (e : ℝ)⁻¹ := by
    rw [mem_Icc] at he
    have he_real : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he.1
    have hge_le : g * e ≤ N := by
      calc g * e ≤ g * K := Nat.mul_le_mul_left g he.2
        _ ≤ N := Nat.mul_div_le N g
    let M_e : ℕ := N / (g * e)
    have hMe1 : 1 ≤ M_e := Nat.div_pos hge_le (Nat.mul_pos (by omega) he.1)
    let δ_e : ℝ := ((g * e : ℕ) : ℝ) / (N : ℝ)
    have hδ_pos : 0 < δ_e :=
      div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) he.1)) hN_real
    have hMe_le : (M_e : ℝ) * δ_e ≤ 1 := by
      dsimp [M_e, δ_e]
      rw [mul_div_assoc', div_le_one hN_real]
      exact_mod_cast Nat.div_mul_le_self N (g * e)
    have hMe_gt : 1 < ((M_e + 1 : ℕ) : ℝ) * δ_e := by
      dsimp [M_e, δ_e]
      rw [mul_div_assoc', one_lt_div hN_real]
      have hlt : N < (N / (g * e) + 1) * (g * e) := by
        have := Nat.lt_div_mul_add (a := N) (b := g * e) (Nat.mul_pos (by omega) he.1)
        linarith [Nat.add_mul (N / (g * e)) 1 (g * e), one_mul (g * e)]
      exact_mod_cast hlt
    have hgrid := grid_sum_archPhi_approx hlam hδ_pos hMe1 hMe_le hMe_gt
    -- Match `F_uq (e * u₁) (e * q₁)` with `g * archPhi(λ, u₁ * δ_e, q₁ * δ_e)`!
    have hF_eq (u₁ q₁ : ℕ) :
        F_uq (e * u₁) (e * q₁) = (g : ℝ) * archPhi lam ((u₁ : ℝ) * δ_e) ((q₁ : ℝ) * δ_e) := by
      dsimp [F_uq, δ_e]
      congr 2 <;> (push_cast; ring)
    simp_rw [hF_eq, ← mul_sum]
    let S_grid : ℝ := ∑ u₁ ∈ Finset.Icc 1 M_e, ∑ q₁ ∈ Finset.Icc 1 M_e,
      archPhi lam ((u₁ : ℝ) * δ_e) ((q₁ : ℝ) * δ_e)
    change |(ArithmeticFunction.moebius e : ℝ) * ((g : ℝ) * S_grid) -
        ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
          (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4))| ≤ _
    have hscale_id :
        (ArithmeticFunction.moebius e : ℝ) * ((g : ℝ) * S_grid) -
          ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
            (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4)) =
        (ArithmeticFunction.moebius e : ℝ) * (((N : ℝ) ^ 2 / ((g : ℝ) * (e : ℝ) ^ 2))) *
          (δ_e ^ 2 * S_grid - archWeight lam / 4) := by
      have hδ_val : δ_e = ((g : ℝ) * (e : ℝ)) / (N : ℝ) := by dsimp [δ_e]; push_cast; rfl
      rw [hδ_val]
      field_simp [hN_real.ne', hg_real.ne', he_real.ne']
    rw [hscale_id, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (N : ℝ) ^ 2 / ((g : ℝ) * (e : ℝ) ^ 2))]
    have hmu_le : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
      exact_mod_cast abs_moebius_le_one (n := e)
    have hMe_N : Real.log (M_e : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self N (g * e))
    calc
      |(ArithmeticFunction.moebius e : ℝ)| * ((N : ℝ) ^ 2 / ((g : ℝ) * (e : ℝ) ^ 2)) *
          |δ_e ^ 2 * (∑ u₁ ∈ Finset.Icc 1 M_e, ∑ q₁ ∈ Finset.Icc 1 M_e,
            archPhi lam ((u₁ : ℝ) * δ_e) ((q₁ : ℝ) * δ_e)) - archWeight lam / 4|
          ≤ 1 * ((N : ℝ) ^ 2 / ((g : ℝ) * (e : ℝ) ^ 2)) *
              (14 * δ_e * (1 + Real.log (N : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hmu_le (by positivity))
              (hgrid.trans ?_) (abs_nonneg _) (by positivity)
            gcongr
      _ = 14 * (N : ℝ) * (1 + Real.log (N : ℝ)) * (e : ℝ)⁻¹ := by
            dsimp [δ_e]; push_cast
            field_simp [hN_real.ne', hg_real.ne', he_real.ne']
  -- Step 3: Sum `hterm_approx` over `1 ≤ e ≤ K` and bound the Möbius tail `K = N / g`!
  have hsum_err :
      |(∑ e ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius e : ℝ) *
            (∑ u₁ ∈ Finset.Icc 1 (N / (g * e)), ∑ q₁ ∈ Finset.Icc 1 (N / (g * e)),
              F_uq (e * u₁) (e * q₁))) -
        (∑ e ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
          (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4))| ≤
      14 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
    rw [sum_mul, ← sum_sub_distrib]
    calc
      |∑ e ∈ Finset.Icc 1 K, _|
          ≤ ∑ e ∈ Finset.Icc 1 K,
              (14 * (N : ℝ) * (1 + Real.log (N : ℝ)) * (e : ℝ)⁻¹) :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm_approx)
      _ = 14 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ e ∈ Finset.Icc 1 K, (e : ℝ)⁻¹ := by
            rw [← mul_sum]
      _ ≤ 14 * (N : ℝ) * (1 + Real.log (N : ℝ)) * (1 + Real.log (K : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log K (by omega)) (by positivity)
      _ ≤ 14 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
            have hKN : Real.log (K : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self N g)
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmob_tail :
      |(∑ e ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
          (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4)) -
        ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4)| ≤
      8 * (N : ℝ) := by
    have hfactor :
        (∑ e ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
            (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4)) -
          ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4) =
        ((∑ e ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) -
          6 / Real.pi ^ 2) * (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4)) := by ring
    rw [hfactor, abs_mul]
    have h1 := abs_sum_moebius_div_sq_sub_le hK1
    have hw_nn : 0 ≤ ((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4) :=
      mul_nonneg (by positivity) (div_nonneg (archWeight_nonneg hlam) (by norm_num))
    rw [abs_of_nonneg hw_nn]
    have hw_le : archWeight lam / 4 ≤ 4 := by linarith [archWeight_le_sixteen hlam]
    -- Note `N < (K + 1) * g ≤ 2 * K * g`, so `N / (g * K) ≤ 2`!
    have hNK : (N : ℝ) ≤ 2 * (g : ℝ) * (K : ℝ) := by
      have hlt : N < N / g * g + g := Nat.lt_div_mul_add (a := N) (b := g) (by omega)
      have hK_def : N / g = K := rfl
      rw [hK_def] at hlt
      have hle_nat : N ≤ 2 * g * K := by nlinarith
      exact_mod_cast hle_nat
    have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      |(∑ e ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) - 6 / Real.pi ^ 2| *
          (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4))
          ≤ (1 / (K : ℝ)) * (((N : ℝ) ^ 2 / (g : ℝ)) * 4) := by
            refine mul_le_mul h1 ?_ hw_nn (by positivity)
            exact mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ 8 * (N : ℝ) := by
            rw [one_div, inv_mul_eq_div, div_le_iff₀ hK_real]
            have hdiv_g : ((N : ℝ) ^ 2 / (g : ℝ)) * 4 ≤ ((N : ℝ) * (2 * (g : ℝ) * (K : ℝ)) / (g : ℝ)) * 4 := by
              rw [sq]; gcongr
            refine hdiv_g.trans_eq ?_
            field_simp [hg_real.ne']; ring
  have h1_le_log : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
  have hsplit_tot :
      (∑ e ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius e : ℝ) *
            (∑ u₁ ∈ Finset.Icc 1 (N / (g * e)), ∑ q₁ ∈ Finset.Icc 1 (N / (g * e)),
              F_uq (e * u₁) (e * q₁))) -
        ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4) =
      ((∑ e ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius e : ℝ) *
            (∑ u₁ ∈ Finset.Icc 1 (N / (g * e)), ∑ q₁ ∈ Finset.Icc 1 (N / (g * e)),
              F_uq (e * u₁) (e * q₁))) -
        (∑ e ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
          (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4))) +
      ((∑ e ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2) *
          (((N : ℝ) ^ 2 / (g : ℝ)) * (archWeight lam / 4)) -
        ((N : ℝ) ^ 2 / (g : ℝ)) * (6 / Real.pi ^ 2) * (archWeight lam / 4)) := by ring
  rw [hsplit_tot]
  refine (abs_add_le _ _).trans ?_
  nlinarith [hsum_err, hmob_tail]

end RankOneWonderfulCampana
