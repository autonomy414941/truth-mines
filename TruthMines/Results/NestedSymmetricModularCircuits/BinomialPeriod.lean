module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Binomial Coefficient Periodicity Modulo Composite Integers

Elementary proof via Vandermonde convolution and `p`-adic factorization of the absorption
identity `i * N.choose i = N * (N - 1).choose (i - 1)` that for every `m > 0` and `s : ℕ`,
`binomialModPeriod m s = m * ∏ p ∈ m.primeFactors, p ^ Nat.log p (max 1 s)` is a uniform period
of `w ↦ (w.choose j : ZMod m)` for all `0 ≤ j ≤ s`, satisfies `2 * (s + 1) ≤ binomialModPeriod m s`
for every composite `m ≥ 4`, and satisfies `binomialModPeriod m s < m * s ^ m.primeFactors.card`
strictly whenever `m` has at least `2` distinct prime factors and `s ≥ 2`.
-/

@[expose] public section

namespace TruthMines.Results.NestedSymmetricModularCircuits

/-- Uniform period `P(m, s) = m · ∏_{p ∣ m} p^{⌊log_p(max(1, s))⌋}` of `w ↦ (w.choose j) mod m`
across all `0 ≤ j ≤ s` (Pago, ICALP 2026, Theorem 2.5 / Lemma 3.3). -/
def binomialModPeriod (m s : ℕ) : ℕ :=
  m * ∏ p ∈ m.primeFactors, p ^ Nat.log p (max 1 s)

theorem dvd_binomialModPeriod (m s : ℕ) : m ∣ binomialModPeriod m s :=
  dvd_mul_right m _

theorem binomialModPeriod_pos {m : ℕ} (hm : 0 < m) (s : ℕ) : 0 < binomialModPeriod m s := by
  refine Nat.mul_pos hm (Finset.prod_pos ?_)
  intro p hp
  exact Nat.pow_pos (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp))

@[simp]
theorem cast_binomialModPeriod (m s : ℕ) : (binomialModPeriod m s : ZMod m) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact dvd_binomialModPeriod m s

private theorem lt_binomialModPeriod_of_le {m s i : ℕ} (hm : 2 ≤ m) (hi : i ≤ s) :
    i < binomialModPeriod m s := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
  have hprod_pos : 0 < ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
    Finset.prod_pos fun q hq => Nat.pow_pos (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hq))
  have hdvd : m.minFac ^ Nat.log m.minFac (max 1 s) ∣
      ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
    Finset.dvd_prod_of_mem _ hmem
  have hle_prod : m.minFac ^ Nat.log m.minFac (max 1 s) ≤
      ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
    Nat.le_of_dvd hprod_pos hdvd
  have hlt : max 1 s < m.minFac ^ (Nat.log m.minFac (max 1 s) + 1) :=
    Nat.lt_pow_succ_log_self hp.one_lt (max 1 s)
  calc
    i ≤ max 1 s := le_trans hi (le_max_right 1 s)
    _ < m.minFac ^ (Nat.log m.minFac (max 1 s) + 1) := hlt
    _ = m.minFac * m.minFac ^ Nat.log m.minFac (max 1 s) := by rw [pow_succ']
    _ ≤ m * ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
      Nat.mul_le_mul (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)) hle_prod

private theorem dvd_choose_binomialModPeriod {m s i : ℕ}
    (hm : 0 < m) (hi1 : 1 ≤ i) (his : i ≤ s) :
    m ∣ (binomialModPeriod m s).choose i := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · exact one_dvd _
  set P := binomialModPeriod m s
  have hiP : i < P := lt_binomialModPeriod_of_le hm2 his
  have hchoose_pos : 0 < P.choose i := Nat.choose_pos (le_of_lt hiP)
  rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
  intro p
  by_cases hp_mem : p ∈ m.primeFactors
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have habs : i * P.choose i = P * (P - 1).choose (i - 1) := by
      have h1 : (P - 1 + 1) * (P - 1).choose (i - 1) =
          (P - 1 + 1).choose (i - 1 + 1) * (i - 1 + 1) :=
        Nat.add_one_mul_choose_eq (P - 1) (i - 1)
      have h2 : (i - 1 + 1) * (P - 1 + 1).choose (i - 1 + 1) =
          (P - 1 + 1) * (P - 1).choose (i - 1) := by
        linarith [h1]
      simpa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel (le_trans hi1 (le_of_lt hiP))] using h2
    have hP_pos : 0 < P := binomialModPeriod_pos hm s
    have hprev_pos : 0 < (P - 1).choose (i - 1) :=
      Nat.choose_pos (Nat.sub_le_sub_right (le_of_lt hiP) 1)
    have hfac_eq :
        i.factorization p + (P.choose i).factorization p =
          P.factorization p + ((P - 1).choose (i - 1)).factorization p := by
      have hL : (i * P.choose i).factorization p =
          i.factorization p + (P.choose i).factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega)]; rfl
      have hR : (P * (P - 1).choose (i - 1)).factorization p =
          P.factorization p + ((P - 1).choose (i - 1)).factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega)]; rfl
      rw [← hL, habs, hR]
    have hP_fac : m.factorization p + Nat.log p (max 1 s) ≤ P.factorization p := by
      dsimp [P, binomialModPeriod]
      have hprod_pos : 0 < ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
        Finset.prod_pos fun q hq => Nat.pow_pos (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hq))
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply]
      refine Nat.add_le_add_left ?_ _
      have hdvd : p ^ Nat.log p (max 1 s) ∣ ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
        Finset.dvd_prod_of_mem _ hp_mem
      have hle := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (Nat.pow_pos hp.pos))
        (by omega)).mpr hdvd p
      simpa [hp.factorization_pow] using hle
    have hi_fac : i.factorization p ≤ Nat.log p (max 1 s) := by
      apply Nat.le_log_of_pow_le hp.one_lt
      exact le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd i p))
        (le_trans his (le_max_right 1 s))
    omega
  · rw [← Nat.support_factorization] at hp_mem
    have hm0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_mem
    omega

/-- Uniform periodicity of binomial coefficients modulo `m`: for all `m > 0`, `w : ℕ`, and
`j ≤ s`, `(w + P(m, s)).choose j ≡ w.choose j (mod m)`. -/
theorem choose_add_binomialModPeriod {m s j : ℕ} (hm : 0 < m) (hj : j ≤ s) (w : ℕ) :
    ((w + binomialModPeriod m s).choose j : ZMod m) = (w.choose j : ZMod m) := by
  rw [Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => w.choose a * (binomialModPeriod m s).choose b) j]
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum]
  simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
  suffices hzero :
      ∑ k ∈ Finset.range j,
        ((w.choose k * (binomialModPeriod m s).choose (j - k) : ℕ) : ZMod m) = 0 by
    rw [hzero, zero_add]
  refine Finset.sum_eq_zero ?_
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Nat.cast_mul]
  have hdvd : m ∣ (binomialModPeriod m s).choose (j - k) :=
    dvd_choose_binomialModPeriod hm (by omega) (by omega)
  have h0 : ((binomialModPeriod m s).choose (j - k) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [h0, mul_zero]

/-- For every composite `m ≥ 4` (i.e. `2 ≤ m` and `¬ m.Prime`) and every `s : ℕ`,
`2 * (s + 1) ≤ binomialModPeriod m s`. -/
theorem two_mul_succ_le_binomialModPeriod {m : ℕ} (hm : 2 ≤ m) (hcomp : ¬ m.Prime) (s : ℕ) :
    2 * (s + 1) ≤ binomialModPeriod m s := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hmem : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
  have hsq : p * p ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hp2 : 2 ≤ p := hp.two_le
  have hdiv : 2 ≤ m / p := by
    have : 2 * p ≤ m := le_trans (Nat.mul_le_mul_right p hp2) hsq
    exact (Nat.le_div_iff_mul_le hp.pos).mpr this
  have hprod_pos : 0 < ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
    Finset.prod_pos fun q hq => Nat.pow_pos (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hq))
  have hle_prod : p ^ Nat.log p (max 1 s) ≤
      ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) :=
    Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hmem)
  have hlt : s < p * p ^ Nat.log p (max 1 s) := by
    calc
      s ≤ max 1 s := le_max_right 1 s
      _ < p ^ (Nat.log p (max 1 s) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (max 1 s)
      _ = p * p ^ Nat.log p (max 1 s) := by rw [pow_succ']
  have hs1 : s + 1 ≤ p * p ^ Nat.log p (max 1 s) := Nat.succ_le_of_lt hlt
  calc
    2 * (s + 1) ≤ (m / p) * (p * p ^ Nat.log p (max 1 s)) := Nat.mul_le_mul hdiv hs1
    _ = ((m / p) * p) * p ^ Nat.log p (max 1 s) := by ring
    _ = m * p ^ Nat.log p (max 1 s) := by rw [Nat.div_mul_cancel (Nat.minFac_dvd m)]
    _ ≤ m * ∏ q ∈ m.primeFactors, q ^ Nat.log q (max 1 s) := Nat.mul_le_mul_left m hle_prod

/-- Strict sub-power bound: whenever `m` has `r ≥ 2` distinct prime factors and `s ≥ 2`,
`binomialModPeriod m s < m * s ^ m.primeFactors.card` strictly (since no integer `s ≥ 2`
is simultaneously a power of two distinct primes). -/
theorem binomialModPeriod_lt_mul_pow {m s : ℕ}
    (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card) (hs : 2 ≤ s) :
    binomialModPeriod m s < m * s ^ m.primeFactors.card := by
  have hmax : max 1 s = s := max_eq_right (by omega)
  dsimp [binomialModPeriod]
  rw [hmax]
  refine Nat.mul_lt_mul_of_pos_left ?_ hm
  obtain ⟨p₁, hp₁_mem, p₂, hp₂_mem, hp_ne⟩ :
      ∃ p₁ ∈ m.primeFactors, ∃ p₂ ∈ m.primeFactors, p₁ ≠ p₂ := by
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hr
    rw [Finset.card_eq_two] at hs'_card
    obtain ⟨a, b, hab, rfl⟩ := hs'_card
    exact ⟨a, hs'_sub (by simp), b, hs'_sub (by simp), hab⟩
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
  have hnot_both : ¬ (p₁ ^ Nat.log p₁ s = s ∧ p₂ ^ Nat.log p₂ s = s) := by
    rintro ⟨he₁, he₂⟩
    have hlog1 : 1 ≤ Nat.log p₁ s := by
      by_contra h0
      have : Nat.log p₁ s = 0 := by omega
      rw [this, pow_zero] at he₁
      omega
    have hdvd1 : p₁ ∣ s := by
      rw [← he₁]
      exact dvd_pow_self p₁ (by omega)
    rw [← he₂] at hdvd1
    have hdvd_p : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow hdvd1
    exact hp_ne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd_p)
  have hex_lt : ∃ q ∈ m.primeFactors, q ^ Nat.log q s < s := by
    have hle₁ : p₁ ^ Nat.log p₁ s ≤ s := Nat.pow_log_le_self p₁ (by omega)
    have hle₂ : p₂ ^ Nat.log p₂ s ≤ s := Nat.pow_log_le_self p₂ (by omega)
    by_cases h1 : p₁ ^ Nat.log p₁ s = s
    · refine ⟨p₂, hp₂_mem, lt_of_le_of_ne hle₂ fun h2 => hnot_both ⟨h1, h2⟩⟩
    · exact ⟨p₁, hp₁_mem, lt_of_le_of_ne hle₁ h1⟩
  obtain ⟨q₀, hq₀_mem, hq₀_lt⟩ := hex_lt
  rw [← Finset.prod_erase_mul _ _ hq₀_mem]
  have hcard : m.primeFactors.card = (m.primeFactors.erase q₀).card + 1 :=
    (Finset.card_erase_add_one hq₀_mem).symm
  rw [hcard, pow_succ]
  have hrest_le :
      ∏ p ∈ m.primeFactors.erase q₀, p ^ Nat.log p s ≤
        s ^ (m.primeFactors.erase q₀).card := by
    calc
      ∏ p ∈ m.primeFactors.erase q₀, p ^ Nat.log p s ≤
          ∏ _p ∈ m.primeFactors.erase q₀, s := by
        refine Finset.prod_le_prod ?_
        intro p _
        exact Nat.pow_log_le_self p (by omega)
      _ = s ^ (m.primeFactors.erase q₀).card := by simp
  have hrest_pos : 0 < ∏ p ∈ m.primeFactors.erase q₀, p ^ Nat.log p s :=
    Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)))
  calc
    (∏ p ∈ m.primeFactors.erase q₀, p ^ Nat.log p s) * q₀ ^ Nat.log q₀ s <
        (∏ p ∈ m.primeFactors.erase q₀, p ^ Nat.log p s) * s :=
      Nat.mul_lt_mul_of_pos_left hq₀_lt hrest_pos
    _ ≤ s ^ (m.primeFactors.erase q₀).card * s :=
      Nat.mul_le_mul_right s hrest_le

end TruthMines.Results.NestedSymmetricModularCircuits
