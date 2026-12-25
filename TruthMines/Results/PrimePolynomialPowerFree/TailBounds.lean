module

public import TruthMines.Results.PrimePolynomialPowerFree.LocalDensity
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting

/-!
# Medium- and large-prime power-divisor tail bounds at prime arguments

Combines the Selberg $\Lambda^2$ Brun--Titchmarsh single-linear-form upper bound
(`linearFormsPrimeCount_one_le_of_cutoff`) on medium prime powers $\ell^k \le N^{1/3}$ with the
Belyi--`abc` divisor-excess weighted power-divisor moment bound (`PowerFree.power_divisors` and
`PowerFree.prefix_of_weighted`) on large prime powers $\ell^k > N^{1/3}$ to show that prime-power
divisors $\ell^k \mid |F(p)|$ outside an arbitrarily large finite prime set $s$ contribute an
arbitrarily small fraction of $\pi(N)$.
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset
  TruthMines.Core.NumberTheory.PowerFree
  TruthMines.Core.NumberTheory.Sieve
  TruthMines.Core.NumberTheory.Arith.Prime
open scoped Topology Classical

namespace TruthMines.Results.PrimePolynomialPowerFree

/-- Selberg Brun--Titchmarsh bound for primes $p \le N$ with $\ell^k < p$ and $\ell^k \mid |F(p)|$
at a single prime $\ell$ and arbitrary sieve cutoff $z \ge 1$. -/
theorem medium_prime_single_le (F : ℤ[X]) {k ℓ N z : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k)
    (hz : 1 ≤ z) :
    (#(N.primesLE.filter fun p : ℕ => ℓ ^ k < p ∧ ℓ ^ k ∣ value F p) : ℝ) ≤
      (2 * (N : ℝ) / log ((z : ℝ) + 1)) * frequency F k ℓ +
        rho F (ℓ ^ k) * ((z : ℝ) + (z : ℝ) ^ 2) := by
  set q := ℓ ^ k
  have hq_pos : 0 < q := pow_pos hℓ.pos k
  have hq1 : 1 ≤ q := hq_pos
  let R := (range q).filter fun r : ℕ => q ∣ value F r
  have hsub : N.primesLE.filter (fun p : ℕ => q < p ∧ q ∣ value F p) ⊆
      R.biUnion fun r => N.primesLE.filter (fun p : ℕ => q < p ∧ p % q = r) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hp_pr, hqp, hdvd⟩
    exact mem_biUnion.mpr ⟨p % q, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hq_pos),
      (same_residue F (Nat.mod_modEq p q)).mpr hdvd⟩,
      mem_filter.mpr ⟨hp_pr, hqp, rfl⟩⟩
  have hfiber : ∀ r ∈ R,
      (#(N.primesLE.filter fun p : ℕ => q < p ∧ p % q = r) : ℝ) ≤
        2 * (((N : ℝ) / (q : ℝ)) / log ((z : ℝ) + 1)) + (z : ℝ) + (z : ℝ) ^ 2 := by
    intro r _
    have hinj : #(N.primesLE.filter fun p : ℕ => q < p ∧ p % q = r) ≤
        linearFormsPrimeCount 1 (fun _ => (q : ℤ)) (fun _ => (r : ℤ)) ((N : ℝ) / (q : ℝ)) := by
      rw [linearFormsPrimeCount]
      refine card_le_card_of_injOn (fun p : ℕ => p / q) (fun p hp => ?_)
        (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · rcases mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hp_le, hqp, hrem⟩
        rcases Nat.mem_primesLE.mp hp_le with ⟨hpN, hp_prime⟩
        rw [mem_coe, mem_linearFormsPrimeFinset_iff]
        refine ⟨⟨Nat.div_pos hqp.le hq_pos, ?_⟩, fun _ => ⟨p, hp_prime, ?_⟩⟩
        · refine (Nat.div_le_div_right hpN).trans (Nat.le_floor ?_)
          rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
          exact_mod_cast Nat.div_mul_le_self N q
        · have hdiv : q * (p / q) + r = p := by
            rw [← hrem]; exact Nat.div_add_mod p q
          exact_mod_cast hdiv
      · rcases mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨_, _, hr₁⟩
        rcases mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨_, _, hr₂⟩
        dsimp only at heq
        rw [← Nat.div_add_mod p₁ q, ← Nat.div_add_mod p₂ q, heq, hr₁, hr₂]
    have hbt := linearFormsPrimeCount_one_le_of_cutoff hq1 (r : ℤ)
      (by positivity : 0 ≤ (N : ℝ) / (q : ℝ)) hz
    have htot_ge : ((q : ℝ)) / 2 ≤ (q.totient : ℝ) := by
      simpa only [q, Nat.cast_pow] using totient_prime_pow_ge_half hℓ hk
    have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hq_div_tot : (q : ℝ) / (q.totient : ℝ) ≤ 2 := by
      rw [div_le_iff₀ htot_pos]; linarith
    have hlog_pos : 0 < log ((z : ℝ) + 1) := log_pos (by exact_mod_cast (by omega : 1 < z + 1))
    have hy_nn : 0 ≤ ((N : ℝ) / (q : ℝ)) / log ((z : ℝ) + 1) := by positivity
    calc (#(N.primesLE.filter fun p : ℕ => q < p ∧ p % q = r) : ℝ)
        ≤ (linearFormsPrimeCount 1 (fun _ => (q : ℤ)) (fun _ => (r : ℤ))
            ((N : ℝ) / (q : ℝ)) : ℝ) := Nat.cast_le.mpr hinj
      _ ≤ ((q : ℝ) / (q.totient : ℝ)) * (((N : ℝ) / (q : ℝ)) / log ((z : ℝ) + 1)) +
            (z : ℝ) + (z : ℝ) ^ 2 := hbt
      _ ≤ 2 * (((N : ℝ) / (q : ℝ)) / log ((z : ℝ) + 1)) + (z : ℝ) + (z : ℝ) ^ 2 := by
            gcongr
  have hcard : (#(N.primesLE.filter fun p : ℕ => q < p ∧ q ∣ value F p) : ℝ) ≤
      ∑ r ∈ R, (#(N.primesLE.filter fun p : ℕ => q < p ∧ p % q = r) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hcard.trans ((sum_le_sum hfiber).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← rho_eq_card F q]
  have hfreq : rho F q * (2 * (((N : ℝ) / (q : ℝ)) / log ((z : ℝ) + 1))) =
      (2 * (N : ℝ) / log ((z : ℝ) + 1)) * frequency F k ℓ := by
    simp only [frequency, q, Nat.cast_pow]
    ring
  linarith

private def medPrimes (s : Finset Nat.Primes) (M : ℕ) : Finset Nat.Primes :=
  ((Icc 1 M).subtype Nat.Prime) \ s

private lemma mem_medPrimes_iff (s : Finset Nat.Primes) (M : ℕ) (ℓ : Nat.Primes) :
    ℓ ∈ medPrimes s M ↔ ℓ.val ≤ M ∧ ℓ ∉ s :=
  Finset.mem_sdiff.trans <|
    and_congr_left' <|
      (Finset.mem_subtype (p := Nat.Prime) (s := Icc 1 M) (a := ℓ)).trans <|
        Finset.mem_Icc.trans ⟨fun h => h.2, fun hle => ⟨ℓ.property.one_le, hle⟩⟩

private lemma medium_prime_cutoff_eval (F : ℤ[X]) {k ℓ N : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k)
    (hN : 2 ≤ N) :
    (#(N.primesLE.filter fun p : ℕ => ℓ ^ k < p ∧ ℓ ^ k ∣ value F p) : ℝ) ≤
      8 * ((N : ℝ) / log (N : ℝ)) * frequency F k ℓ +
        rho F (ℓ ^ k) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
  set z := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans hN_gt1
  have hz1 : 1 ≤ z := Nat.le_floor <| by
    simpa only [Nat.cast_one] using Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hbase := medium_prime_single_le F hℓ hk (N := N) hz1
  have hlt_z1 : (N : ℝ) ^ (1 / 4 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog_ge : (1 / 4 : ℝ) * log (N : ℝ) ≤ log ((z : ℝ) + 1) := by
    rw [← Real.log_rpow hN_pos]
    exact Real.log_le_log (by positivity) hlt_z1.le
  have hlogN_pos : 0 < log (N : ℝ) := Real.log_pos hN_gt1
  have hmain_coeff : 2 * (N : ℝ) / log ((z : ℝ) + 1) ≤ 8 * ((N : ℝ) / log (N : ℝ)) := by
    calc 2 * (N : ℝ) / log ((z : ℝ) + 1)
        ≤ 2 * (N : ℝ) / ((1 / 4 : ℝ) * log (N : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
      _ = 8 * ((N : ℝ) / log (N : ℝ)) := by ring
  have hz_le : (z : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hz_ge1 : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hrem_le : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (z : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz_le 2
    have hrpow_sq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    nlinarith
  have hfreq_nn : 0 ≤ frequency F k ℓ := div_nonneg (rho_nonneg F _) (by positivity)
  have hrho_nn : 0 ≤ rho F (ℓ ^ k) := rho_nonneg F _
  calc (#(N.primesLE.filter fun p : ℕ => ℓ ^ k < p ∧ ℓ ^ k ∣ value F p) : ℝ)
      ≤ (2 * (N : ℝ) / log ((z : ℝ) + 1)) * frequency F k ℓ +
          rho F (ℓ ^ k) * ((z : ℝ) + (z : ℝ) ^ 2) := hbase
    _ ≤ 8 * ((N : ℝ) / log (N : ℝ)) * frequency F k ℓ +
          rho F (ℓ ^ k) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hmain_coeff hfreq_nn)
          (mul_le_mul_of_nonneg_left hrem_le hrho_nn)

private lemma large_prime_tail_bound {F : ℤ[X]} {k : ℕ} (hF : Simple F) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let M := ⌊(N : ℝ) ^ (1 / (3 * (k : ℝ)))⌋₊
      (#(N.primesLE.filter fun p : ℕ =>
        value F p ≠ 0 ∧ ∃ ℓ : Nat.Primes, M < ℓ.val ∧ ℓ.val ^ k ∣ value F p) : ℝ) ≤
        C * (N : ℝ) ^ (11 / 12 : ℝ) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hl : 1 ≤ l := by omega
  obtain ⟨C₂, hC₂, hw⟩ := power_divisors hF (1 / 12 : ℝ) (by norm_num)
  refine ⟨4 * C₂, by positivity, fun N hN => ?_⟩
  intro M
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by positivity
  let B := N.primesLE.filter fun p : ℕ =>
    value F p ≠ 0 ∧ ∃ ℓ : Nat.Primes, M < ℓ.val ∧ ℓ.val ^ (l + 1) ∣ value F p
  let L : Finset ℕ := (N.primesLE.biUnion fun p => (value F p).primeFactors).filter fun m => M < m
  have hB_le : (#B : ℝ) ≤ ∑ m ∈ L, actual F (l + 1) (N + 1) m := by
    have hpt : ∀ p ∈ B, (1 : ℝ) ≤ ∑ m ∈ L, hit F (l + 1) m p := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp_pr, hval, ℓ, hMℓ, hdvd⟩
      have hℓ_dvd : ℓ.val ∣ value F p := (dvd_pow_self ℓ.val (by omega)).trans hdvd
      have hℓ_mem : ℓ.val ∈ L := mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨p, hp_pr, Nat.mem_primeFactors.mpr ⟨ℓ.property, hℓ_dvd, hval⟩⟩, hMℓ⟩
      have hhit : hit F (l + 1) ℓ.val p = 1 := by simp [hit, hval, hdvd]
      rw [← hhit]
      exact single_le_sum (fun m _ => hit_nonneg F (l + 1) m p) hℓ_mem
    have hsub_range : B ⊆ range (N + 1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1)
    calc (#B : ℝ) = ∑ _p ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ B, ∑ m ∈ L, hit F (l + 1) m p := sum_le_sum hpt
      _ ≤ ∑ n ∈ range (N + 1), ∑ m ∈ L, hit F (l + 1) m n :=
          sum_le_sum_of_subset_of_nonneg hsub_range fun n _ _ =>
            sum_nonneg fun m _ => hit_nonneg F (l + 1) m n
      _ = ∑ m ∈ L, actual F (l + 1) (N + 1) m := Finset.sum_comm
  have hm_pow : ∀ m ∈ L, (N : ℝ) ^ (1 / 6 : ℝ) ≤ (m : ℝ) ^ l := by
    intro m hm
    have hMm : M < m := (mem_filter.mp hm).2
    have hrm : (N : ℝ) ^ (1 / (3 * ((l + 1 : ℕ) : ℝ))) < (m : ℝ) := Nat.lt_of_floor_lt hMm
    have hexp : (1 / 6 : ℝ) ≤ (l : ℝ) / (3 * ((l + 1 : ℕ) : ℝ)) := by
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; linarith
    calc (N : ℝ) ^ (1 / 6 : ℝ)
        ≤ (N : ℝ) ^ ((l : ℝ) / (3 * ((l + 1 : ℕ) : ℝ))) := rpow_le_rpow_of_exponent_le hN1 hexp
      _ = ((N : ℝ) ^ (1 / (3 * ((l + 1 : ℕ) : ℝ)))) ^ l := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, one_div_mul_eq_div]
      _ ≤ (m : ℝ) ^ l := pow_le_pow_left₀ (by positivity) hrm.le l
  have hw_bound := hw (N + 1) l (by omega) hl L
  have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (1 + 1 / 12 : ℝ) ≤
      4 * ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ)) := by
    have h2N : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hpow2 : (2 : ℝ) ^ (1 + 1 / 12 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (1 + 1 / 12 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 4 := by norm_num
    calc ((N + 1 : ℕ) : ℝ) ^ (1 + 1 / 12 : ℝ)
        ≤ (2 * (N : ℝ)) ^ (1 + 1 / 12 : ℝ) := rpow_le_rpow (by positivity) h2N (by norm_num)
      _ = (2 : ℝ) ^ (1 + 1 / 12 : ℝ) * (N : ℝ) ^ (1 + 1 / 12 : ℝ) :=
          mul_rpow zero_le_two hN_pos.le
      _ ≤ 4 * (N : ℝ) ^ (1 + 1 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_right hpow2 (by positivity)
      _ = 4 * ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ)) := by
          rw [← rpow_add hN_pos]; norm_num
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (N : ℝ) ^ (1 / 6 : ℝ) by positivity)
  calc (N : ℝ) ^ (1 / 6 : ℝ) * (#B : ℝ)
      ≤ (N : ℝ) ^ (1 / 6 : ℝ) * ∑ m ∈ L, actual F (l + 1) (N + 1) m :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
    _ = ∑ m ∈ L, (N : ℝ) ^ (1 / 6 : ℝ) * actual F (l + 1) (N + 1) m := mul_sum ..
    _ ≤ ∑ m ∈ L, (m : ℝ) ^ l * actual F (l + 1) (N + 1) m :=
        sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hm_pow m hm) (actual_nonneg ..)
    _ ≤ C₂ * ((N + 1 : ℕ) : ℝ) ^ (1 + 1 / 12 : ℝ) := hw_bound
    _ ≤ C₂ * (4 * ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ))) :=
        mul_le_mul_of_nonneg_left hN1_le hC₂.le
    _ = (N : ℝ) ^ (1 / 6 : ℝ) * (4 * C₂ * (N : ℝ) ^ (11 / 12 : ℝ)) := by ring

private lemma sublinear_tendsto_zero :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (11 / 12 : ℝ) / ((N : ℝ) / log (N : ℝ))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ => log x / x ^ (1 / 12 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).tendsto_div_nhds_zero
  refine (hreal.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  dsimp only [Function.comp_apply]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  have hsplit : (N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) := by
    rw [← rpow_add hN_pos]; norm_num
  have hp1 : (N : ℝ) ^ (11 / 12 : ℝ) ≠ 0 := (rpow_pos_of_pos hN_pos _).ne'
  calc log (N : ℝ) / (N : ℝ) ^ (1 / 12 : ℝ)
      = ((N : ℝ) ^ (11 / 12 : ℝ) * log (N : ℝ)) /
          ((N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ)) := by
          rw [mul_div_mul_left _ _ hp1]
    _ = ((N : ℝ) ^ (11 / 12 : ℝ) * log (N : ℝ)) / (N : ℝ) := by rw [hsplit]
    _ = (N : ℝ) ^ (11 / 12 : ℝ) / ((N : ℝ) / log (N : ℝ)) := by rw [div_div_eq_mul_div]

/-- Uniform prime-tail bound for a single separable integer polynomial $F$ and exponent $k \ge 2$:
for every $\eta > 0$, there exists a finite set of primes $s_0$ such that for every finite prime
set $s \supseteq s_0$, eventually in $N$,
$$\#\{p \le N \text{ prime} : \exists \ell \notin s,\ \ell^k \mid |F(p)|\} \le \eta \, \pi(N).$$ -/
theorem prime_tail_bound {F : ℤ[X]} {k : ℕ} (hF : Simple F) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : Finset Nat.Primes, ∀ s : Finset Nat.Primes, s₀ ⊆ s →
      ∀ᶠ N : ℕ in atTop,
        (#(N.primesLE.filter fun p : ℕ =>
          ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ℓ.val ^ k ∣ value F p) : ℝ) ≤
          η * (N.primeCounting : ℝ) := by
  let g : Nat.Primes → ℝ := fun ℓ => frequency F k ℓ.val
  have hg_nn : ∀ ℓ, 0 ≤ g ℓ := fun _ => div_nonneg (rho_nonneg F _) (by positivity)
  have hg_sum : Summable g := prime_frequency (frequencies hF hk)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Finset Nat.Primes, (∑' ℓ, g ℓ) - ∑ ℓ ∈ s₀, g ℓ < η / 32 := by
    have hlim : Tendsto (fun s : Finset Nat.Primes => (∑' ℓ, g ℓ) - ∑ ℓ ∈ s, g ℓ)
        atTop (𝓝 ((∑' ℓ, g ℓ) - ∑' ℓ, g ℓ)) := tendsto_const_nhds.sub hg_sum.hasSum
    rw [sub_self] at hlim
    exact (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 32))).exists
  obtain ⟨l, hl_eq⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hl1 : 1 ≤ l := by omega
  obtain ⟨C₁, hC₁, hpref⟩ : Prefix (fun m => rho F (m ^ k)) (1 / 2 : ℝ) := by
    rw [hl_eq]
    exact prefix_of_weighted hF.ne_zero (power_divisors hF) hl1 (by norm_num)
  obtain ⟨C₂, hC₂, hlarge⟩ := large_prime_tail_bound hF hk
  let K : ℝ := 1 + (F.natDegree : ℝ) + 2 * C₁ + C₂
  have hK_pos : 0 < K := by positivity
  have hpi_ratio : Tendsto (fun N : ℕ => (N.primeCounting : ℝ) / ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 1) :=
    (primes_ratio.comp tendsto_natCast_atTop_atTop).congr fun N => by
      simp [Function.comp_apply, Nat.floor_natCast]
  have hsub_zero : Tendsto
      (fun N : ℕ => K * ((N : ℝ) ^ (11 / 12 : ℝ) / ((N : ℝ) / log (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using sublinear_tendsto_zero.const_mul K
  refine ⟨s₀, fun s hs => ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    hpi_ratio.eventually (lt_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)),
    hsub_zero.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))]
    with N hN2 hpi_low hsub_small
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans hN_gt1
  have hscale_pos : 0 < (N : ℝ) / log (N : ℝ) := div_pos hN_pos (log_pos hN_gt1)
  have hscale_le_pi : (N : ℝ) / log (N : ℝ) ≤ (3 / 2 : ℝ) * (N.primeCounting : ℝ) := by
    have h1 : (2 / 3 : ℝ) * ((N : ℝ) / log (N : ℝ)) ≤ (N.primeCounting : ℝ) :=
      ((lt_div_iff₀ hscale_pos).mp hpi_low).le
    linarith
  have hKN_le : K * (N : ℝ) ^ (11 / 12 : ℝ) ≤ (η / 2) * (N.primeCounting : ℝ) := by
    have h1 : K * (N : ℝ) ^ (11 / 12 : ℝ) ≤ (η / 3) * ((N : ℝ) / log (N : ℝ)) := by
      rw [← mul_div_assoc] at hsub_small
      exact ((div_lt_iff₀ hscale_pos).mp hsub_small).le
    nlinarith
  set M := ⌊(N : ℝ) ^ (1 / (3 * (k : ℝ)))⌋₊
  set P := M ^ k
  let T := N.primesLE.filter fun p : ℕ => ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ℓ.val ^ k ∣ value F p
  let T_small := N.primesLE.filter fun p : ℕ => p ≤ P
  let T_roots := N.primesLE.filter fun p : ℕ => value F p = 0
  let T_large := N.primesLE.filter fun p : ℕ =>
    value F p ≠ 0 ∧ ∃ ℓ : Nat.Primes, M < ℓ.val ∧ ℓ.val ^ k ∣ value F p
  let T_med := (medPrimes s M).biUnion fun ℓ =>
    N.primesLE.filter fun p : ℕ => ℓ.val ^ k < p ∧ ℓ.val ^ k ∣ value F p
  have hT_sub : T ⊆ T_small ∪ (T_roots ∪ (T_large ∪ T_med)) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hp_pr, ℓ, hℓ_not, hdvd⟩
    by_cases hpP : p ≤ P
    · exact mem_union_left _ (mem_filter.mpr ⟨hp_pr, hpP⟩)
    · refine mem_union_right _ ?_
      by_cases hval0 : value F p = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hp_pr, hval0⟩)
      · refine mem_union_right _ ?_
        by_cases hℓM : M < ℓ.val
        · exact mem_union_left _ (mem_filter.mpr ⟨hp_pr, hval0, ℓ, hℓM, hdvd⟩)
        · refine mem_union_right _ (mem_biUnion.mpr ⟨ℓ,
            (mem_medPrimes_iff s M ℓ).mpr ⟨not_lt.mp hℓM, hℓ_not⟩,
            mem_filter.mpr ⟨hp_pr, ?_, hdvd⟩⟩)
          exact lt_of_le_of_lt (Nat.pow_le_pow_left (not_lt.mp hℓM) k) (not_le.mp hpP)
  have hsmall_card : (#T_small : ℝ) ≤ (N : ℝ) ^ (11 / 12 : ℝ) := by
    have hsubP : T_small ⊆ Icc 1 P := fun p hp => mem_Icc.mpr
      ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_le, (mem_filter.mp hp).2⟩
    have hcardP : (#T_small : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (card_le_card hsubP).trans (by simp)
    have hM_le : (M : ℝ) ≤ (N : ℝ) ^ (1 / (3 * (k : ℝ))) := Nat.floor_le (by positivity)
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hP_le : (P : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      calc (P : ℝ) = (M : ℝ) ^ k := by simp [P]
        _ ≤ ((N : ℝ) ^ (1 / (3 * (k : ℝ)))) ^ k := pow_le_pow_left₀ (by positivity) hM_le k
        _ = (N : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
            congr 1; field_simp
    exact hcardP.trans (hP_le.trans (rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
  have hroots_card : (#T_roots : ℝ) ≤ (F.natDegree : ℝ) * (N : ℝ) ^ (11 / 12 : ℝ) := by
    have hr : #T_roots ≤ F.natDegree := count_roots hF.ne_zero T_roots fun p hp =>
      Int.natAbs_eq_zero.mp (mem_filter.mp hp).2
    exact (Nat.cast_le (α := ℝ).mpr hr).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hN1 (by norm_num)))
  have hlarge_card : (#T_large : ℝ) ≤ C₂ * (N : ℝ) ^ (11 / 12 : ℝ) := hlarge N hN2
  have hmed_card : (#T_med : ℝ) ≤
      (η / 2) * (N.primeCounting : ℝ) + 2 * C₁ * (N : ℝ) ^ (11 / 12 : ℝ) := by
    have hbi : (#T_med : ℝ) ≤ ∑ ℓ ∈ medPrimes s M,
        (#(N.primesLE.filter fun p : ℕ => ℓ.val ^ k < p ∧ ℓ.val ^ k ∣ value F p) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hsum_med := hbi.trans (sum_le_sum fun ℓ _ =>
      medium_prime_cutoff_eval F ℓ.property (by omega) hN2)
    rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum_med
    have htail_sum : ∑ ℓ ∈ medPrimes s M, g ℓ ≤ η / 32 := by
      have hdisj : Disjoint (medPrimes s M) s₀ := Finset.disjoint_left.mpr fun ℓ hℓ hs₀_mem =>
        ((mem_medPrimes_iff s M ℓ).mp hℓ).2 (hs hs₀_mem)
      have hunion : ∑ ℓ ∈ medPrimes s M ∪ s₀, g ℓ ≤ ∑' ℓ, g ℓ :=
        hg_sum.sum_le_tsum (medPrimes s M ∪ s₀) fun ℓ _ => hg_nn ℓ
      rw [sum_union hdisj] at hunion
      linarith
    have hmain_part : 8 * ((N : ℝ) / log (N : ℝ)) * (∑ ℓ ∈ medPrimes s M, g ℓ) ≤
        (η / 2) * (N.primeCounting : ℝ) := by
      calc 8 * ((N : ℝ) / log (N : ℝ)) * (∑ ℓ ∈ medPrimes s M, g ℓ)
          ≤ 8 * ((3 / 2 : ℝ) * (N.primeCounting : ℝ)) * (η / 32) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hscale_le_pi (by norm_num)) htail_sum
              (sum_nonneg fun ℓ _ => hg_nn ℓ) (by positivity)
        _ = (3 / 8 : ℝ) * η * (N.primeCounting : ℝ) := by ring
        _ ≤ (η / 2) * (N.primeCounting : ℝ) := by
            have hpi_nn : (0 : ℝ) ≤ N.primeCounting := Nat.cast_nonneg _
            nlinarith
    have hM1 : 1 ≤ M := Nat.le_floor <| by
      simpa only [Nat.cast_one] using
        Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 1 / (3 * (k : ℝ)) by positivity)
    let imgM := (medPrimes s M).image (fun x : Nat.Primes => x.val)
    have himg_sub : imgM ⊆ Icc 1 M := by
      intro m hm
      rcases mem_image.mp hm with ⟨ℓ, hℓ, rfl⟩
      exact mem_Icc.mpr ⟨ℓ.property.one_le, ((mem_medPrimes_iff s M ℓ).mp hℓ).1⟩
    have hrho_sum : ∑ ℓ ∈ medPrimes s M, rho F (ℓ.val ^ k) ≤ C₁ * (M : ℝ) ^ (1 + 1 / 2 : ℝ) := by
      have hinj : Set.InjOn (fun x : Nat.Primes => x.val) (medPrimes s M : Set Nat.Primes) :=
        fun _ _ _ _ h => Subtype.ext h
      exact (Finset.sum_image (f := fun m => rho F (m ^ k))
        (g := fun x : Nat.Primes => x.val) hinj).symm.trans_le (hpref M hM1 imgM himg_sub)
    have hM_rpow : (M : ℝ) ^ (1 + 1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hM_le6 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hexp : 1 / (3 * (k : ℝ)) ≤ (1 / 6 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact (Nat.floor_le (by positivity)).trans (rpow_le_rpow_of_exponent_le hN1 hexp)
      calc (M : ℝ) ^ (1 + 1 / 2 : ℝ)
          ≤ ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (1 + 1 / 2 : ℝ) :=
            rpow_le_rpow (by positivity) hM_le6 (by norm_num)
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← rpow_mul hN_pos.le]; norm_num
    have herr_part : (∑ ℓ ∈ medPrimes s M, rho F (ℓ.val ^ k)) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        2 * C₁ * (N : ℝ) ^ (11 / 12 : ℝ) := by
      calc (∑ ℓ ∈ medPrimes s M, rho F (ℓ.val ^ k)) * (2 * (N : ℝ) ^ (1 / 2 : ℝ))
          ≤ (C₁ * (N : ℝ) ^ (1 / 4 : ℝ)) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (hrho_sum.trans (mul_le_mul_of_nonneg_left hM_rpow hC₁.le)) (by positivity)
        _ = 2 * C₁ * (N : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show (C₁ * (N : ℝ) ^ (1 / 4 : ℝ)) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) =
              2 * C₁ * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) by ring,
              ← rpow_add hN_pos]
            norm_num
        _ ≤ 2 * C₁ * (N : ℝ) ^ (11 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hN1 (by norm_num))
              (by positivity)
    exact hsum_med.trans (add_le_add hmain_part herr_part)
  have hunion_card : (#T : ℝ) ≤ (#T_small : ℝ) + (#T_roots : ℝ) + (#T_large : ℝ) + (#T_med : ℝ) := by
    have hnat : #T ≤ #T_small + (#T_roots + (#T_large + #T_med)) :=
      (card_le_card hT_sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_union_le _ _) _)) _))
    have hcast : (#T : ℝ) ≤ (#T_small : ℝ) + ((#T_roots : ℝ) + ((#T_large : ℝ) + (#T_med : ℝ))) := by
      exact_mod_cast hnat
    linarith
  have hK_expand : (1 + (F.natDegree : ℝ) + 2 * C₁ + C₂) * (N : ℝ) ^ (11 / 12 : ℝ) =
      K * (N : ℝ) ^ (11 / 12 : ℝ) := rfl
  linarith

/-- Uniform prime-tail bound for a finite family $\mathcal{F}$ of separable integer polynomials and
exponent $k \ge 2$. -/
theorem family_prime_tail_bound {ℱ : Finset ℤ[X]} {k : ℕ} (hℱ : ∀ F ∈ ℱ, Simple F)
    (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : Finset Nat.Primes, ∀ s : Finset Nat.Primes, s₀ ⊆ s →
      ∀ᶠ N : ℕ in atTop,
        (#(N.primesLE.filter fun p : ℕ =>
          ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p) : ℝ) ≤
          η * (N.primeCounting : ℝ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, fun s _ => Eventually.of_forall fun N => ?_⟩
    simp only [notMem_empty, false_and, exists_false, and_false, filter_false, card_empty,
      Nat.cast_zero]
    positivity
  · have hcard_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    have hη_div : 0 < η / (#ℱ : ℝ) := div_pos hη hcard_pos
    choose sF hsF using fun (F : {G // G ∈ ℱ}) =>
      prime_tail_bound (hℱ F.val F.property) hk hη_div
    let s₀ : Finset Nat.Primes := ℱ.attach.biUnion sF
    refine ⟨s₀, fun s hs => ?_⟩
    have hev : ∀ᶠ N : ℕ in atTop, ∀ F : {G // G ∈ ℱ},
        (#(N.primesLE.filter fun p : ℕ =>
          ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ℓ.val ^ k ∣ value F.val p) : ℝ) ≤
          (η / (#ℱ : ℝ)) * (N.primeCounting : ℝ) :=
      (eventually_all.mpr fun F => hsF F s ((subset_biUnion_of_mem sF (mem_attach ℱ F)).trans hs))
    filter_upwards [hev] with N hN
    have hsub : N.primesLE.filter
        (fun p : ℕ => ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p) ⊆
        ℱ.attach.biUnion fun F =>
          N.primesLE.filter (fun p : ℕ => ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ℓ.val ^ k ∣ value F.val p) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp_pr, ℓ, hℓ_not, F, hF_mem, hdvd⟩
      exact mem_biUnion.mpr ⟨⟨F, hF_mem⟩, mem_attach ℱ ⟨F, hF_mem⟩,
        mem_filter.mpr ⟨hp_pr, ℓ, hℓ_not, hdvd⟩⟩
    have hbi : (#(N.primesLE.filter
        fun p : ℕ => ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p) : ℝ) ≤
        ∑ F ∈ ℱ.attach, (#(N.primesLE.filter
          fun p : ℕ => ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ℓ.val ^ k ∣ value F.val p) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    refine hbi.trans ((sum_le_sum fun F _ => hN F).trans ?_)
    rw [sum_const, card_attach, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hcard_pos.ne']

end TruthMines.Results.PrimePolynomialPowerFree
