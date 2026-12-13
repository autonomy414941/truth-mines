import TruthMines.NonWieferichPrimes.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Silverman's Theorem: Conditional Infinitude and Logarithmic Lower Bound for Non-Wieferich Primes

Compounding on `AbcConjecture` from `TruthMines.RamanujanTauPrimeValuesAndAbcBounds` (and providing
`NatAbcHypothesis`, matching the `ℕ`-triple formulation of `OAI.NumberTheory.ABC.ClassicalABC`),
this module formalizes Silverman's 1988 theorem in full generality for every base `a ≥ 2`:

1. `abcConjecture_implies_natAbc`: `AbcConjecture → NatAbcHypothesis`.
2. `uPart_pow_sub_one_lower_bound`: under `NatAbcHypothesis`, `uPart (a ^ n - 1) ≥ c · a ^ (n / 3)`.
3. `non_wieferich_primes_infinite_of_abc` and `non_wieferich_primes_infinite_of_abcConjecture`:
   `{p : ℕ | p.Prime ∧ ¬ IsWieferichPrime a p}.Infinite` for every `a ≥ 2`.
4. `non_wieferich_count_lower_bound_of_abc` and `non_wieferich_count_lower_bound_of_abcConjecture`:
   quantitative logarithmic lower bound
   `#{p ≤ x : p prime ∧ ¬ IsWieferichPrime a p} ≥ (1 / (6 * log a)) * log x - C`
   for all `x ≥ a`, proved via elementary order-of-element double counting (without PNT).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.NonWieferichPrimes

open TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-- The Masser–Oesterlé `abc` conjecture formulated over positive natural triples `(a, b, c)`,
matching `OAI.NumberTheory.ABC.ClassicalABC.abc.variants.lt_constant_mul`. -/
def NatAbcHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → a + b = c →
          (c : ℝ) ≤ K * ((natRadical (a * b * c) : ℝ) ^ (1 + ε))

/-- Bridge from Truth Mines' `AbcConjecture` (over `ℤ`) to `NatAbcHypothesis` (over `ℕ`). -/
theorem abcConjecture_implies_natAbc (habc : AbcConjecture) : NatAbcHypothesis := by
  intro ε hε
  rcases habc ε hε with ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun a b c ha hb hc hcop hadd ↦ ?_⟩
  have haZ : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hbZ : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hcZ : (c : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
  have haddZ : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hadd
  have hbound := hC (a : ℤ) (b : ℤ) (c : ℤ) haZ hbZ hcZ hcopZ haddZ
  have hrad : intRadical ((a : ℤ) * (b : ℤ) * (c : ℤ)) = natRadical (a * b * c) := by
    unfold intRadical
    have hmul : ((a : ℤ) * (b : ℤ) * (c : ℤ)).natAbs = a * b * c := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Int.natAbs_natCast]
    rw [hmul]
  have hc_abs : |((c : ℤ) : ℝ)| = (c : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg c)]
  rw [hc_abs, hrad] at hbound
  exact hbound

private lemma natRadical_pow {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    natRadical (a ^ n) = natRadical a := by
  apply natRadical_eq_of_same_prime_divisors (Nat.one_le_pow n a (by omega)) ha
  intro p hp
  exact ⟨fun h ↦ hp.dvd_of_dvd_pow h, fun h ↦ dvd_trans h (dvd_pow_self a (by omega))⟩

/-- Unconditional radical bound for the `abc` triple `(1, a ^ n - 1, a ^ n)`. -/
lemma natRadical_one_mul_pow_sub_one_mul_pow {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    (natRadical (1 * (a ^ n - 1) * a ^ n) : ℝ) ≤
      (a : ℝ) * Real.sqrt ((uPart (a ^ n - 1) : ℝ) * (a : ℝ) ^ n) := by
  have han_pos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
  have hm_pos : 1 ≤ a ^ n - 1 := by
    have : 2 ≤ a ^ n := by
      calc 2 ≤ a := ha
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have h1 : natRadical (1 * (a ^ n - 1) * a ^ n) = natRadical ((a ^ n - 1) * a ^ n) := by
    rw [one_mul]
  have h2 : natRadical ((a ^ n - 1) * a ^ n) ≤ natRadical (a ^ n - 1) * natRadical (a ^ n) :=
    natRadical_mul_le hm_pos han_pos
  have h3 : natRadical (a ^ n) = natRadical a := natRadical_pow (by omega) hn
  have h4 : natRadical a ≤ a := natRadical_le_self (by omega)
  have hrad_sq : natRadical (a ^ n - 1) ^ 2 ≤ uPart (a ^ n - 1) * a ^ n := by
    calc natRadical (a ^ n - 1) ^ 2
        ≤ uPart (a ^ n - 1) * (a ^ n - 1) := natRadical_sq_le_uPart_mul hm_pos
      _ ≤ uPart (a ^ n - 1) * a ^ n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hrad_sqrt : (natRadical (a ^ n - 1) : ℝ) ≤
      Real.sqrt ((uPart (a ^ n - 1) : ℝ) * (a : ℝ) ^ n) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hrad_sq
  have hrad_le_real : (natRadical (1 * (a ^ n - 1) * a ^ n) : ℝ) ≤
      (natRadical (a ^ n - 1) : ℝ) * (a : ℝ) := by
    rw [h1]
    have hnat : natRadical ((a ^ n - 1) * a ^ n) ≤ natRadical (a ^ n - 1) * a :=
      h2.trans (Nat.mul_le_mul_left _ (h3 ▸ h4))
    exact_mod_cast hnat
  calc (natRadical (1 * (a ^ n - 1) * a ^ n) : ℝ)
      ≤ (natRadical (a ^ n - 1) : ℝ) * (a : ℝ) := hrad_le_real
    _ = (a : ℝ) * (natRadical (a ^ n - 1) : ℝ) := by ring
    _ ≤ (a : ℝ) * Real.sqrt ((uPart (a ^ n - 1) : ℝ) * (a : ℝ) ^ n) := by
        exact mul_le_mul_of_nonneg_left hrad_sqrt (Nat.cast_nonneg a)

/-- Under `NatAbcHypothesis`, the unitary squarefree part `uPart (a ^ n - 1)` grows at least
exponentially: `c * a ^ (n / 3) ≤ uPart (a ^ n - 1)` for all `n ≥ 1`. -/
theorem uPart_pow_sub_one_lower_bound (habc : NatAbcHypothesis) {a : ℕ} (ha : 2 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (a : ℝ) ^ ((n : ℝ) / 3) ≤ (uPart (a ^ n - 1) : ℝ) := by
  rcases habc (1 / 2 : ℝ) (by norm_num) with ⟨K, hK_pos, hK⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  set M : ℝ := K ^ 4 * (a : ℝ) ^ 6
  have hM_pos : 0 < M := by positivity
  refine ⟨M ^ (-(1 : ℝ) / 3), Real.rpow_pos_of_pos hM_pos _, fun n hn ↦ ?_⟩
  have han_pos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
  have hm_pos : 1 ≤ a ^ n - 1 := by
    have : 2 ≤ a ^ n := by
      calc 2 ≤ a := ha
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have hadd : 1 + (a ^ n - 1) = a ^ n := by omega
  have hcop : Nat.Coprime 1 (a ^ n - 1) := Nat.coprime_one_left _
  have habc_n := hK 1 (a ^ n - 1) (a ^ n) (by omega) hm_pos han_pos hcop hadd
  set R : ℝ := (natRadical (1 * (a ^ n - 1) * a ^ n) : ℝ)
  set U : ℝ := (uPart (a ^ n - 1) : ℝ)
  have hR_nonneg : 0 ≤ R := Nat.cast_nonneg _
  have hU_pos : 0 < U := Nat.cast_pos.mpr (uPart_pos _)
  have han_real_pos : (0 : ℝ) < (a : ℝ) ^ n := pow_pos ha_pos n
  have h1_exp : (1 : ℝ) + (1 / 2 : ℝ) = (3 : ℝ) / 2 := by norm_num
  rw [h1_exp] at habc_n
  push_cast at habc_n
  -- Square `habc_n` to eliminate the `1/2` power
  have hsq : ((a : ℝ) ^ n) ^ 2 ≤ K ^ 2 * R ^ 3 := by
    have hpow2 := pow_le_pow_left₀ (by positivity) habc_n 2
    have hR3 : (R ^ ((3 : ℝ) / 2)) ^ 2 = R ^ 3 := by
      rw [← Real.rpow_natCast (R ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hR_nonneg]
      norm_num
    calc ((a : ℝ) ^ n) ^ 2 ≤ (K * R ^ ((3 : ℝ) / 2)) ^ 2 := hpow2
      _ = K ^ 2 * (R ^ ((3 : ℝ) / 2)) ^ 2 := by ring
      _ = K ^ 2 * R ^ 3 := by rw [hR3]
  -- Square again to eliminate `Real.sqrt`
  have hR_le := natRadical_one_mul_pow_sub_one_mul_pow ha hn
  have hR2_le : R ^ 2 ≤ (a : ℝ) ^ 2 * (U * (a : ℝ) ^ n) := by
    have hpow2 := pow_le_pow_left₀ hR_nonneg hR_le 2
    have hsqrt_sq : (Real.sqrt (U * (a : ℝ) ^ n)) ^ 2 = U * (a : ℝ) ^ n :=
      Real.sq_sqrt (by positivity)
    calc R ^ 2 ≤ ((a : ℝ) * Real.sqrt (U * (a : ℝ) ^ n)) ^ 2 := hpow2
      _ = (a : ℝ) ^ 2 * (Real.sqrt (U * (a : ℝ) ^ n)) ^ 2 := by ring
      _ = (a : ℝ) ^ 2 * (U * (a : ℝ) ^ n) := by rw [hsqrt_sq]
  have hpow4 : ((a : ℝ) ^ n) ^ 4 ≤ M * U ^ 3 * ((a : ℝ) ^ n) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsq 2
    have hR6 : (R ^ 3) ^ 2 = (R ^ 2) ^ 3 := by ring
    have hR2_3 : (R ^ 2) ^ 3 ≤ ((a : ℝ) ^ 2 * (U * (a : ℝ) ^ n)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hR2_le 3
    calc ((a : ℝ) ^ n) ^ 4 = (((a : ℝ) ^ n) ^ 2) ^ 2 := by ring
      _ ≤ (K ^ 2 * R ^ 3) ^ 2 := h1
      _ = K ^ 4 * (R ^ 2) ^ 3 := by rw [mul_pow, hR6]; ring
      _ ≤ K ^ 4 * ((a : ℝ) ^ 2 * (U * (a : ℝ) ^ n)) ^ 3 := by
          exact mul_le_mul_of_nonneg_left hR2_3 (by positivity)
      _ = M * U ^ 3 * ((a : ℝ) ^ n) ^ 3 := by dsimp only [M]; ring
  have han_le : (a : ℝ) ^ n ≤ M * U ^ 3 := by
    have h3_pos : (0 : ℝ) < ((a : ℝ) ^ n) ^ 3 := pow_pos han_real_pos 3
    have hmul : (a : ℝ) ^ n * ((a : ℝ) ^ n) ^ 3 ≤ (M * U ^ 3) * ((a : ℝ) ^ n) ^ 3 := by
      calc (a : ℝ) ^ n * ((a : ℝ) ^ n) ^ 3 = ((a : ℝ) ^ n) ^ 4 := by ring
        _ ≤ M * U ^ 3 * ((a : ℝ) ^ n) ^ 3 := hpow4
    exact le_of_mul_le_mul_right hmul h3_pos
  -- Take `(1/3)`-th power
  have h13 : ((a : ℝ) ^ n) ^ ((1 : ℝ) / 3) ≤ (M * U ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) han_le (by norm_num)
  have hlhs : ((a : ℝ) ^ n) ^ ((1 : ℝ) / 3) = (a : ℝ) ^ ((n : ℝ) / 3) := by
    rw [← Real.rpow_natCast (a : ℝ) n, ← Real.rpow_mul ha_pos.le]
    congr 1
    ring
  have hrhs : (M * U ^ 3) ^ ((1 : ℝ) / 3) = M ^ ((1 : ℝ) / 3) * U := by
    rw [Real.mul_rpow hM_pos.le (by positivity), ← Real.rpow_natCast U 3,
        ← Real.rpow_mul hU_pos.le]
    norm_num
  rw [hlhs, hrhs] at h13
  have hM_inv : M ^ (-(1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hM_pos]
    norm_num
  calc M ^ (-(1 : ℝ) / 3) * (a : ℝ) ^ ((n : ℝ) / 3)
      ≤ M ^ (-(1 : ℝ) / 3) * (M ^ ((1 : ℝ) / 3) * U) :=
        mul_le_mul_of_nonneg_left h13 (Real.rpow_nonneg hM_pos.le _)
    _ = (M ^ (-(1 : ℝ) / 3) * M ^ ((1 : ℝ) / 3)) * U := by ring
    _ = U := by rw [hM_inv, one_mul]

/-- **Silverman's Theorem (1988), Infinitude**: Assuming `NatAbcHypothesis`, there are infinitely
many non-Wieferich primes in any base `a ≥ 2`. -/
theorem non_wieferich_primes_infinite_of_abc (habc : NatAbcHypothesis) {a : ℕ} (ha : 2 ≤ a) :
    {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime a p}.Infinite := by
  intro hfin
  set F : Finset ℕ := hfin.toFinset
  set P : ℕ := ∏ p ∈ F, p
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun p hp ↦ ?_
    rw [Set.Finite.mem_toFinset] at hp
    exact hp.1.pos
  have hu_le_P : ∀ n : ℕ, 1 ≤ n → uPart (a ^ n - 1) ≤ P := by
    intro n hn
    have hdiv : uPart (a ^ n - 1) ∣ P := by
      unfold uPart
      have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ P) → (∏ p ∈ s, p) ∣ P := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert x t hx ih =>
          intro hst
          rw [Finset.prod_insert hx]
          have hx_info := hst x (Finset.mem_insert_self x t)
          have ht_dvd := ih (fun p hp ↦ hst p (Finset.mem_insert_of_mem hp))
          have hcop : x.Coprime (∏ p ∈ t, p) := by
            refine Nat.Coprime.prod_right fun p hp ↦ ?_
            have hp_info := hst p (Finset.mem_insert_of_mem hp)
            exact (Nat.coprime_primes hx_info.1 hp_info.1).mpr (fun heq ↦ hx (heq ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd hx_info.2 ht_dvd
      refine hgen _ fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hm_pos : 1 ≤ a ^ n - 1 := by
        have : 2 ≤ a ^ n := by
          calc 2 ≤ a := ha
            _ = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn
        omega
      rw [mem_natPrimeDivisors_iff hm_pos] at hp
      have hp_nw : ¬ IsWieferichPrime a p :=
        not_wieferich_of_dvd_not_sq_dvd ha hn hp.1.1 hp.1.2 hp.2
      have hp_mem : p ∈ F := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hp.1.1, hp_nw⟩
      exact ⟨hp.1.1, Finset.dvd_prod_of_mem _ hp_mem⟩
    exact Nat.le_of_dvd hP_pos hdiv
  rcases uPart_pow_sub_one_lower_bound habc ha with ⟨c, hc_pos, hc⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((P : ℝ) / c)
  have hm_ge : 1 ≤ m := by
    have : (0 : ℝ) < (P : ℝ) / c := div_pos (Nat.cast_pos.mpr hP_pos) hc_pos
    have : (0 : ℝ) < (m : ℝ) := lt_trans this hm
    exact_mod_cast Nat.pos_of_ne_zero (by
      intro h0
      rw [h0, Nat.cast_zero] at this
      exact lt_irrefl _ this)
  have hpow_ge : (m : ℝ) ≤ (a : ℝ) ^ (((3 * m : ℕ) : ℝ) / 3) := by
    have h3m : (((3 * m : ℕ) : ℝ) / 3) = (m : ℝ) := by
      push_cast
      ring
    rw [h3m, Real.rpow_natCast]
    have h2m : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
    have ham : 2 ^ m ≤ a ^ m := Nat.pow_le_pow_left ha m
    exact_mod_cast h2m.trans ham
  have hcontra : (P : ℝ) < (uPart (a ^ (3 * m) - 1) : ℝ) := by
    calc (P : ℝ) = c * ((P : ℝ) / c) := by field_simp
      _ < c * (m : ℝ) := mul_lt_mul_of_pos_left hm hc_pos
      _ ≤ c * (a : ℝ) ^ (((3 * m : ℕ) : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
      _ ≤ (uPart (a ^ (3 * m) - 1) : ℝ) := hc (3 * m) (by omega)
  have hle : (uPart (a ^ (3 * m) - 1) : ℝ) ≤ (P : ℝ) :=
    Nat.cast_le.mpr (hu_le_P (3 * m) (by omega))
  exact absurd hcontra (not_lt_of_ge hle)

/-- **Silverman's Theorem (1988), Infinitude** directly from Truth Mines' `AbcConjecture`. -/
theorem non_wieferich_primes_infinite_of_abcConjecture (habc : AbcConjecture) {a : ℕ}
    (ha : 2 ≤ a) : {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime a p}.Infinite :=
  non_wieferich_primes_infinite_of_abc (abcConjecture_implies_natAbc habc) ha

/-! ## Quantitative logarithmic lower bound `#{p ≤ x : ¬ IsWieferichPrime a p} ≥ c log x - C` -/

/-- The finite set of non-Wieferich primes `p ≤ x` in base `a`. -/
noncomputable def nonWieferichFinset (a : ℕ) (x : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 2 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ ¬ IsWieferichPrime a p)

/-- Counting function `#{p ≤ x : p prime ∧ ¬ IsWieferichPrime a p}`. -/
noncomputable def nonWieferichCount (a : ℕ) (x : ℝ) : ℕ :=
  (nonWieferichFinset a x).card

private lemma sum_Icc_one_nat (N : ℕ) :
    2 * ∑ n ∈ Finset.Icc 1 N, n = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma card_Icc_dvd_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card ≤ N / d := by
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) ⊆
      (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_image]
    rcases hn.2 with ⟨k, rfl⟩
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hn
      · exact hk
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hn.1.2)
  calc ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card
      ≤ ((Finset.Icc 1 (N / d)).image (fun k ↦ d * k)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_image_le
    _ = N / d := by simp

/-- **Silverman's Quantitative Theorem (1988)**: Assuming `NatAbcHypothesis`, for every base `a ≥ 2`
there exist `c > 0` (specifically `c = 1 / (6 * log a)`) and `C : ℝ` such that
`nonWieferichCount a x ≥ c * Real.log x - C` for all `x ≥ a`. -/
theorem non_wieferich_count_lower_bound_of_abc (habc : NatAbcHypothesis) {a : ℕ} (ha : 2 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x : ℝ, (a : ℝ) ≤ x →
      c * Real.log x - C ≤ (nonWieferichCount a x : ℝ) := by
  rcases uPart_pow_sub_one_lower_bound habc ha with ⟨c₀, hc₀_pos, hc₀⟩
  have ha_real_gt_one : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_real_gt_one
  refine ⟨1 / (6 * Real.log (a : ℝ)), -(Real.log c₀ / Real.log (a : ℝ)), by positivity,
    fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hlogx_ge : Real.log (a : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hx
  set q : ℝ := Real.log x / Real.log (a : ℝ)
  have hq_ge_one : 1 ≤ q := (one_le_div hloga_pos).mpr hlogx_ge
  set N : ℕ := ⌊q⌋₊
  have hN_ge_one : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hq_ge_one)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le_q : (N : ℝ) ≤ q := Nat.floor_le (by linarith)
  have hq_lt_N1 : q < (N : ℝ) + 1 := Nat.lt_floor_add_one q
  have haN_le_x : ((a ^ N : ℕ) : ℝ) ≤ x := by
    have h1 : (N : ℝ) * Real.log (a : ℝ) ≤ Real.log x := (le_div_iff₀ hloga_pos).mp hN_le_q
    have h2 : Real.log ((a ^ N : ℕ) : ℝ) ≤ Real.log x := by
      rw [Nat.cast_pow, Real.log_pow]
      exact h1
    exact (Real.log_le_log_iff (by positivity) hx_pos).mp h2
  -- Lower bound on ∑_{n=1}^N log (uPart (a^n - 1))
  have hlower_each : ∀ n ∈ Finset.Icc 1 N,
      Real.log c₀ + ((n : ℝ) / 3) * Real.log (a : ℝ) ≤ Real.log (uPart (a ^ n - 1) : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hcu := hc₀ n hn1
    have hc_pow_pos : 0 < c₀ * (a : ℝ) ^ ((n : ℝ) / 3) := by positivity
    have hlog := Real.log_le_log hc_pow_pos hcu
    rw [Real.log_mul hc₀_pos.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity)] at hlog
    exact hlog
  have hsum_n_real : (∑ n ∈ Finset.Icc 1 N, (n : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    have h := sum_Icc_one_nat N
    have hR : ((2 * ∑ n ∈ Finset.Icc 1 N, n : ℕ) : ℝ) = ((N * (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linarith
  have hlower_sum : (N : ℝ) * Real.log c₀ + (N : ℝ) * ((N : ℝ) + 1) / 6 * Real.log (a : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, Real.log (uPart (a ^ n - 1) : ℝ) := by
    calc (N : ℝ) * Real.log c₀ + (N : ℝ) * ((N : ℝ) + 1) / 6 * Real.log (a : ℝ)
        = ∑ n ∈ Finset.Icc 1 N, (Real.log c₀ + ((n : ℝ) / 3) * Real.log (a : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const]
            simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_div,
              ← Finset.sum_mul, hsum_n_real]
            ring
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (uPart (a ^ n - 1) : ℝ) :=
            Finset.sum_le_sum hlower_each
  -- Upper bound via double counting over nonWieferichFinset a x
  let U : ℕ → Finset ℕ := fun n ↦ (natPrimeDivisors (a ^ n - 1)).filter (fun p ↦ ¬ p ^ 2 ∣ a ^ n - 1)
  have hlog_uPart : ∀ n : ℕ, Real.log (uPart (a ^ n - 1) : ℝ) =
      ∑ p ∈ U n, Real.log (p : ℝ) := by
    intro n
    unfold uPart
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    rw [Finset.mem_filter] at hp
    unfold natPrimeDivisors at hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp.1).2.1.ne_zero
  have hU_sub : ∀ n ∈ Finset.Icc 1 N, U n ⊆ nonWieferichFinset a x := by
    intro n hn p hp
    have hn_Icc := Finset.mem_Icc.mp hn
    have hm_pos : 1 ≤ a ^ n - 1 := by
      have : 2 ≤ a ^ n := by
        calc 2 ≤ a := ha
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn_Icc.1
      omega
    rw [Finset.mem_filter, mem_natPrimeDivisors_iff hm_pos] at hp
    have hp_prime := hp.1.1
    have hp_dvd := hp.1.2
    have hp_nw : ¬ IsWieferichPrime a p :=
      not_wieferich_of_dvd_not_sq_dvd ha hn_Icc.1 hp_prime hp_dvd hp.2
    have hp_le_x : p ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have hp_le_pow : p ≤ a ^ N := by
        have h1 : p ≤ a ^ n - 1 := Nat.le_of_dvd hm_pos hp_dvd
        have h2 : a ^ n ≤ a ^ N := Nat.pow_le_pow_right (by omega) hn_Icc.2
        omega
      calc (p : ℝ) ≤ (a ^ N : ℕ) := by exact_mod_cast hp_le_pow
        _ ≤ x := haN_le_x
    classical
    unfold nonWieferichFinset
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.two_le, hp_le_x⟩, hp_prime, hp_nw⟩
  have hswap : ∑ n ∈ Finset.Icc 1 N, Real.log (uPart (a ^ n - 1) : ℝ) =
      ∑ p ∈ nonWieferichFinset a x,
        (((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card : ℝ) * Real.log (p : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, Real.log (uPart (a ^ n - 1) : ℝ)
        = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ U n, Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun n _ ↦ hlog_uPart n
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ nonWieferichFinset a x,
            (if p ∈ U n then Real.log (p : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext p
            simp only [Finset.mem_filter]
            exact ⟨fun hp ↦ ⟨hU_sub n hn hp, hp⟩, fun h ↦ h.2⟩
      _ = ∑ p ∈ nonWieferichFinset a x, ∑ n ∈ Finset.Icc 1 N,
            (if p ∈ U n then Real.log (p : ℝ) else 0) := Finset.sum_comm
      _ = ∑ p ∈ nonWieferichFinset a x,
            (((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have heach_p : ∀ p ∈ nonWieferichFinset a x,
      (((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card : ℝ) * Real.log (p : ℝ) ≤
        (N : ℝ) * Real.log (a : ℝ) := by
    intro p hp
    classical
    unfold nonWieferichFinset at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_prime : p.Prime := hp.2.1
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    by_cases hpa : p ∣ a
    · have hzero : (Finset.Icc 1 N).filter (fun n ↦ p ∈ U n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hpU
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have han1 : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
        have hm_pos : 1 ≤ a ^ n - 1 := by
          have : 2 ≤ a ^ n := by
            calc 2 ≤ a := ha
              _ = a ^ 1 := (pow_one a).symm
              _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn1
          omega
        rw [Finset.mem_filter, mem_natPrimeDivisors_iff hm_pos] at hpU
        have hpdvd_pow : p ∣ a ^ n := dvd_trans hpa (dvd_pow_self a (by omega))
        have hdvd1 : p ∣ a ^ n - (a ^ n - 1) := Nat.dvd_sub hpdvd_pow hpU.1.2
        have hsub1 : a ^ n - (a ^ n - 1) = 1 := by omega
        rw [hsub1] at hdvd1
        exact hp_prime.not_dvd_one hdvd1
      rw [hzero, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
    · let : Fact p.Prime := ⟨hp_prime⟩
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0
        exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
      have ha_unit : IsUnit (a : ZMod p) := isUnit_iff_ne_zero.mpr ha_ne
      set d : ℕ := orderOf (a : ZMod p)
      have hd_pos : 1 ≤ d := ha_unit.isOfFinOrder.orderOf_pos
      have haz_d : (a : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
      have had_modp : a ^ d ≡ 1 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa [Nat.cast_pow, Nat.cast_one] using haz_d
      have h1_le_ad : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
      have hp_dvd_ad : p ∣ a ^ d - 1 := (Nat.modEq_iff_dvd' h1_le_ad).mp had_modp.symm
      have had_sub_pos : 1 ≤ a ^ d - 1 := by
        have : 2 ≤ a ^ d := by
          calc 2 ≤ a := ha
            _ = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ d := Nat.pow_le_pow_right (by omega) hd_pos
        omega
      have hp_le_ad : p ≤ a ^ d := (Nat.le_of_dvd had_sub_pos hp_dvd_ad).trans (Nat.sub_le _ _)
      have hlogp_le : Real.log (p : ℝ) ≤ (d : ℝ) * Real.log (a : ℝ) := by
        have h1 : Real.log (p : ℝ) ≤ Real.log ((a ^ d : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hp_le_ad)
        simpa [Nat.cast_pow, Real.log_pow] using h1
      have hcard_le : ((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card ≤ N / d := by
        refine (Finset.card_le_card ?_).trans (card_Icc_dvd_le N d hd_pos)
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        refine ⟨hn.1, ?_⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn.1).1
        have han1 : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
        have hm_pos : 1 ≤ a ^ n - 1 := by
          have : 2 ≤ a ^ n := by
            calc 2 ≤ a := ha
              _ = a ^ 1 := (pow_one a).symm
              _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn1
          omega
        have hpU := hn.2
        rw [Finset.mem_filter, mem_natPrimeDivisors_iff hm_pos] at hpU
        have han_modp : a ^ n ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' han1).mpr hpU.1.2).symm
        have haz_n : (a : ZMod p) ^ n = 1 := by
          rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
          exact han_modp
        exact orderOf_dvd_of_pow_eq_one haz_n
      have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hcard_real : (((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        have h1 : (((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcard_le
        have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos_real]
          exact_mod_cast Nat.div_mul_le_self N d
        exact h1.trans h2
      calc (((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card : ℝ) * Real.log (p : ℝ)
          ≤ ((N : ℝ) / (d : ℝ)) * ((d : ℝ) * Real.log (a : ℝ)) :=
            mul_le_mul hcard_real hlogp_le hlogp_nonneg (by positivity)
        _ = (N : ℝ) * Real.log (a : ℝ) := by field_simp
  have hupper_sum : ∑ n ∈ Finset.Icc 1 N, Real.log (uPart (a ^ n - 1) : ℝ) ≤
      (nonWieferichCount a x : ℝ) * ((N : ℝ) * Real.log (a : ℝ)) := by
    rw [hswap]
    calc ∑ p ∈ nonWieferichFinset a x,
          (((Finset.Icc 1 N).filter (fun n ↦ p ∈ U n)).card : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ nonWieferichFinset a x, (N : ℝ) * Real.log (a : ℝ) :=
          Finset.sum_le_sum heach_p
      _ = (nonWieferichCount a x : ℝ) * ((N : ℝ) * Real.log (a : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, nonWieferichCount]
  have hcomb : (N : ℝ) * Real.log c₀ + (N : ℝ) * ((N : ℝ) + 1) / 6 * Real.log (a : ℝ) ≤
      (nonWieferichCount a x : ℝ) * ((N : ℝ) * Real.log (a : ℝ)) :=
    hlower_sum.trans hupper_sum
  have hN_loga_pos : 0 < (N : ℝ) * Real.log (a : ℝ) := mul_pos hN_pos hloga_pos
  have hdiv : ((N : ℝ) + 1) / 6 + Real.log c₀ / Real.log (a : ℝ) ≤
      (nonWieferichCount a x : ℝ) := by
    rw [← div_le_iff₀ hN_loga_pos] at hcomb
    have hsimp : ((N : ℝ) * Real.log c₀ + (N : ℝ) * ((N : ℝ) + 1) / 6 * Real.log (a : ℝ)) /
        ((N : ℝ) * Real.log (a : ℝ)) =
        ((N : ℝ) + 1) / 6 + Real.log c₀ / Real.log (a : ℝ) := by
      field_simp
      ring
    linarith [hcomb, hsimp]
  have hq_le : 1 / (6 * Real.log (a : ℝ)) * Real.log x - -(Real.log c₀ / Real.log (a : ℝ)) ≤
      ((N : ℝ) + 1) / 6 + Real.log c₀ / Real.log (a : ℝ) := by
    have hq_eq : 1 / (6 * Real.log (a : ℝ)) * Real.log x = q / 6 := by
      dsimp only [q]
      ring
    linarith [hq_lt_N1, hq_eq]
  exact hq_le.trans hdiv

/-- **Silverman's Quantitative Theorem (1988)** directly from Truth Mines' `AbcConjecture`. -/
theorem non_wieferich_count_lower_bound_of_abcConjecture (habc : AbcConjecture) {a : ℕ}
    (ha : 2 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x : ℝ, (a : ℝ) ≤ x →
      c * Real.log x - C ≤ (nonWieferichCount a x : ℝ) :=
  non_wieferich_count_lower_bound_of_abc (abcConjecture_implies_natAbc habc) ha

end TruthMines.NonWieferichPrimes
