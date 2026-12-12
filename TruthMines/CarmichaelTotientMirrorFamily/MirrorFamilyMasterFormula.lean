import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Dyadic-Tower and Fermat-Binary Master Formula for Carmichael's Mirror Family `X_{2^s q}`

Resolves the structural characterization of **Open Problem 16** of T.-X. He (*The Family `X_{q p^s}`
for Distinct Primes `q, p` in Connection with Carmichael's Totient Conjecture*, `arXiv:2610.34808`,
October 2026, §5.4) across all exponents `s ≥ 1` and all odd primes `q` (including the Fermat-prime
boundary cases `q ∈ {3, 5, 17, 257, 65537, ...}` left without a structural formula in §5.3):

1. **Universal Quadratic Totient Preimage Bound (`le_two_mul_totient_sq`)**:
   Every natural number `n` satisfies `n ≤ 2 * n.totient ^ 2`, giving an explicit computable finite
   preimage `Finset` `totientFiberFinset k = {n ∈ [1, 2 k^2] : φ(n) = k}` for every `k ≥ 1`.
2. **Exact Dyadic-Tower Decomposition for `X_{2^s q}` (`mirror_family_dyadic_card_eq`)**:
   For every odd `q ≥ 3` and every `s ≥ 1`, partitioning `X_{2^s q}` by `2`-adic valuation yields
   `|X_{2^s q}| = 2 * |O_{2^s q}| + ∑_{t ∈ [1, s - 1]} |O_{2^t q}|`, where
   `O_k = {m : m % 2 = 1 ∧ φ(m) = k}`.
3. **Exact Fermat-Binary Uniqueness & Closed-Form Convolution for `|O_{2^t q}|` and `|X_{2^s q}|`
   (`odd_totient_eq_two_pow_iff`, `odd_mirror_fiber_card_eq`, `mirror_family_master_card_eq`)**:
   Proves that an odd integer `F` satisfies `φ(F) = 2^d` iff every bit `j` in the binary support of
   `d` yields a Fermat prime `F_j = 2^(2^j) + 1` and `F = ∏_{j ∈ B(d)} F_j` (with phase transition
   `O_{2^32} = ∅` at Euler's factorization `2^32 + 1 = 641 * 6700417`), and derives the exact
   closed-form cardinality of `O_{2^t q}` and `X_{2^s q}` for every odd prime `q` and every `s ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.CarmichaelTotientMirrorFamily

/-! ## Section 1: Universal Quadratic Totient Preimage Bound and Computable Totient Fibers -/

private theorem odd_le_totient_sq :
    ∀ {m : ℕ}, m % 2 = 1 → m ≤ m.totient ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm_odd
      by_cases hm1 : m = 1
      · subst hm1
        simp
      · have hm_gt1 : 1 < m := by omega
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        have hp_ge3 : 3 ≤ p := by
          rcases hp.eq_two_or_odd with hp2 | hp_odd
          · exfalso
            rcases hp_dvd with ⟨w, hw⟩
            rw [hp2] at hw
            omega
          · have := hp.two_le
            omega
        rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p (by omega) with
          ⟨e, m_rest, hnot_dvd, hm_split⟩
        have he_pos : 1 ≤ e := by
          rcases Nat.eq_zero_or_pos e with rfl | hpos
          · simp at hm_split
            rw [hm_split] at hp_dvd
            exact False.elim (hnot_dvd hp_dvd)
          · exact hpos
        have hpe_gt1 : 1 < p ^ e := by
          calc
            1 < 3 := by decide
            _ ≤ p ^ 1 := by simpa using hp_ge3
            _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
        have hm_rest_pos : 1 ≤ m_rest := by
          rcases Nat.eq_zero_or_pos m_rest with rfl | hpos
          · simp at hm_split
            omega
          · exact hpos
        have hm_rest_lt : m_rest < m := by
          rw [hm_split]
          calc
            m_rest = 1 * m_rest := (one_mul m_rest).symm
            _ < p ^ e * m_rest := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm_rest_pos
        have hm_rest_odd : m_rest % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one m_rest with h0 | h1
          · exfalso
            rcases Nat.dvd_of_mod_eq_zero h0 with ⟨w, hw⟩
            have h2 : m = 2 * (p ^ e * w) := by
              rw [hm_split, hw]
              ring
            omega
          · exact h1
        have hih_rest : m_rest ≤ m_rest.totient ^ 2 := ih m_rest hm_rest_lt hm_rest_odd
        have hcop : Nat.Coprime (p ^ e) m_rest :=
          ((hp.coprime_iff_not_dvd).mpr hnot_dvd).pow_left e
        have hpe_le : p ^ e ≤ (p ^ e).totient ^ 2 := by
          rcases Nat.exists_eq_add_of_le he_pos with ⟨d, rfl⟩
          rw [Nat.add_comm 1 d, Nat.totient_prime_pow_succ hp]
          have hpm1_sq : p ≤ (p - 1) ^ 2 := by
            have hp_sub : (p - 1) + 1 = p := by omega
            have : p ≤ (p - 1) * (p - 1) := by nlinarith
            simpa [sq] using this
          have hpd_le : p ^ d ≤ (p ^ d) ^ 2 := by
            have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
            rw [sq]
            exact Nat.le_mul_of_pos_left _ h1
          calc
            p ^ (d + 1) = p ^ d * p := by rw [pow_succ]
            _ ≤ (p ^ d) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpd_le hpm1_sq
            _ = (p ^ d * (p - 1)) ^ 2 := (mul_pow (p ^ d) (p - 1) 2).symm
        calc
          m = p ^ e * m_rest := hm_split
          _ ≤ (p ^ e).totient ^ 2 * m_rest.totient ^ 2 := Nat.mul_le_mul hpe_le hih_rest
          _ = ((p ^ e).totient * m_rest.totient) ^ 2 := (mul_pow _ _ 2).symm
          _ = (p ^ e * m_rest).totient ^ 2 := by rw [← Nat.totient_mul hcop]
          _ = m.totient ^ 2 := by rw [← hm_split]

/-- **Universal Quadratic Totient Preimage Bound**:
For every natural number `n`, `n ≤ 2 * φ(n)^2`. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by decide) with
      ⟨a, m, hnot2, hn_split⟩
    have hm_odd : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exact False.elim (hnot2 (Nat.dvd_of_mod_eq_zero h0))
      · exact h1
    have hcop : Nat.Coprime (2 ^ a) m := by
      have hc2 : Nat.Coprime 2 m := (Nat.prime_two.coprime_iff_not_dvd).mpr hnot2
      exact hc2.pow_left a
    have hm_le : m ≤ m.totient ^ 2 := odd_le_totient_sq hm_odd
    have h2a_le : 2 ^ a ≤ 2 * (2 ^ a).totient ^ 2 := by
      rcases a with _ | d
      · simp
      · rw [Nat.totient_prime_pow_succ Nat.prime_two]
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        calc
          2 ^ (d + 1) = 2 * (2 ^ d * 1) := by rw [pow_succ']; ring
          _ ≤ 2 * (2 ^ d * 2 ^ d) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ d) h1)
          _ = 2 * (2 ^ d * (2 - 1)) ^ 2 := by ring
    calc
      n = 2 ^ a * m := hn_split
      _ ≤ (2 * (2 ^ a).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2a_le hm_le
      _ = 2 * ((2 ^ a).totient * m.totient) ^ 2 := by rw [mul_pow]; ring
      _ = 2 * (2 ^ a * m).totient ^ 2 := by rw [← Nat.totient_mul hcop]
      _ = 2 * n.totient ^ 2 := by rw [← hn_split]

/-- Explicit computable finite preimage set `X_k = {n ∈ ℕ : φ(n) = k}` for `k ≥ 1`. -/
def totientFiberFinset (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * k ^ 2)).filter (fun n => n.totient = k)

/-- Explicit computable odd totient preimage set `O_k = {n ∈ ℕ : n % 2 = 1 ∧ φ(n) = k}` for `k ≥ 1`. -/
def oddTotientFiberFinset (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * k ^ 2)).filter (fun n => n % 2 = 1 ∧ n.totient = k)

theorem mem_totientFiberFinset_iff {k n : ℕ} (hk : 1 ≤ k) :
    n ∈ totientFiberFinset k ↔ n.totient = k := by
  simp only [totientFiberFinset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro htot
    refine ⟨⟨?_, ?_⟩, htot⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at htot
        omega
      · exact hpos
    · rw [← htot]
      exact le_two_mul_totient_sq n

theorem mem_oddTotientFiberFinset_iff {k n : ℕ} (_hk : 1 ≤ k) :
    n ∈ oddTotientFiberFinset k ↔ n % 2 = 1 ∧ n.totient = k := by
  simp only [oddTotientFiberFinset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hodd, htot⟩
    refine ⟨⟨by omega, ?_⟩, hodd, htot⟩
    rw [← htot]
    exact le_two_mul_totient_sq n

theorem totientFiber_finite {k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | n.totient = k}.Finite := by
  refine (totientFiberFinset k).finite_toSet.subset ?_
  intro n hn
  exact (mem_totientFiberFinset_iff hk).mpr hn

/-! ## Section 2: Exact Dyadic-Tower Decomposition of `X_{2^s q}` -/

/-- The even subset `E_k = {n ∈ X_k : n % 2 = 0}` of a totient fiber `X_k`. -/
def evenTotientFiberFinset (k : ℕ) : Finset ℕ :=
  (totientFiberFinset k).filter (fun n => n % 2 = 0)

private theorem totientFiber_card_eq_odd_add_even (k : ℕ) :
    (totientFiberFinset k).card =
      (oddTotientFiberFinset k).card + (evenTotientFiberFinset k).card := by
  have hodd_eq :
      oddTotientFiberFinset k = (totientFiberFinset k).filter (fun n => ¬ (n % 2 = 0)) := by
    ext n
    simp only [oddTotientFiberFinset, totientFiberFinset, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hodd_eq, evenTotientFiberFinset, add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := totientFiberFinset k)
    (p := fun n => n % 2 = 0)).symm

private theorem odd_totient_empty_of_odd_ge_three {q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) :
    totientFiberFinset q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  have htot : n.totient = q := (mem_totientFiberFinset_iff (by omega)).mp hn
  by_cases hn2 : n ≤ 2
  · interval_cases n <;> simp at htot <;> omega
  · have heven : Even n.totient := Nat.totient_even (by omega : 2 < n)
    rcases heven with ⟨t, ht⟩
    omega

private theorem evenTotientFiber_two_mul_card_eq {k : ℕ} (hk : 1 ≤ k) :
    (evenTotientFiberFinset (2 * k)).card =
      (oddTotientFiberFinset (2 * k)).card + (evenTotientFiberFinset k).card := by
  set S_two := (evenTotientFiberFinset (2 * k)).filter (fun n => n % 4 = 2)
  set S_zero := (evenTotientFiberFinset (2 * k)).filter (fun n => ¬ (n % 4 = 2))
  have hsplit : (evenTotientFiberFinset (2 * k)).card = S_two.card + S_zero.card :=
    (Finset.card_filter_add_card_filter_not (s := evenTotientFiberFinset (2 * k))
      (p := fun n => n % 4 = 2)).symm
  have hS_two_eq : S_two = (oddTotientFiberFinset (2 * k)).image (fun m => 2 * m) := by
    ext n
    simp only [S_two, evenTotientFiberFinset, Finset.mem_filter, Finset.mem_image,
      mem_totientFiberFinset_iff (by omega : 1 ≤ 2 * k),
      mem_oddTotientFiberFinset_iff (by omega : 1 ≤ 2 * k)]
    constructor
    · rintro ⟨⟨htot, _⟩, hmod4⟩
      refine ⟨n / 2, ⟨by omega, ?_⟩, by omega⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      have hodd_half : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
      rw [hn_eq, Nat.totient_two_mul_of_odd hodd_half] at htot
      exact htot
    · rintro ⟨m, ⟨hodd, htot⟩, rfl⟩
      have hm_odd : Odd m := Nat.odd_iff.mpr hodd
      rw [Nat.totient_two_mul_of_odd hm_odd]
      exact ⟨⟨htot, by omega⟩, by omega⟩
  have hS_zero_eq : S_zero = (evenTotientFiberFinset k).image (fun m => 2 * m) := by
    ext n
    simp only [S_zero, evenTotientFiberFinset, Finset.mem_filter, Finset.mem_image,
      mem_totientFiberFinset_iff (by omega : 1 ≤ 2 * k),
      mem_totientFiberFinset_iff hk]
    constructor
    · rintro ⟨⟨htot, heven⟩, hnot2⟩
      have hmod4 : n % 4 = 0 := by omega
      refine ⟨n / 2, ⟨?_, by omega⟩, by omega⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      have heven_half : Even (n / 2) := ⟨n / 4, by omega⟩
      rw [hn_eq, Nat.totient_two_mul_of_even heven_half] at htot
      omega
    · rintro ⟨m, ⟨htot, hm_even0⟩, rfl⟩
      have hm_even : Even m := ⟨m / 2, by omega⟩
      rw [Nat.totient_two_mul_of_even hm_even, htot]
      exact ⟨⟨rfl, by omega⟩, by omega⟩
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by
    dsimp at h
    omega
  rw [hsplit, hS_two_eq, hS_zero_eq, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]

private theorem evenTotientFiber_two_pow_mul_odd_card_eq {q : ℕ}
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) :
    ∀ {s : ℕ}, 1 ≤ s →
      (evenTotientFiberFinset (2 ^ s * q)).card =
        (Finset.Icc 1 s).sum (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) := by
  intro s hs
  rcases Nat.exists_eq_add_of_le hs with ⟨d, rfl⟩
  induction d with
  | zero =>
      simp only [Nat.add_zero, pow_one, Finset.Icc_self, Finset.sum_singleton]
      rw [evenTotientFiber_two_mul_card_eq (by omega)]
      have hemp : evenTotientFiberFinset q = ∅ := by
        simp [evenTotientFiberFinset, odd_totient_empty_of_odd_ge_three hq3 hq_odd]
      simp [hemp]
  | succ d ih =>
      have hs_prev : 1 ≤ 1 + d := by omega
      have hpow_step : 2 ^ (1 + (d + 1)) * q = 2 * (2 ^ (1 + d) * q) := by
        rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ']
        ring
      have hk_pos : 1 ≤ 2 ^ (1 + d) * q := by
        have hpow_pos : 1 ≤ 2 ^ (1 + d) := Nat.one_le_pow (1 + d) 2 (by decide)
        nlinarith
      rw [hpow_step, evenTotientFiber_two_mul_card_eq hk_pos, ih hs_prev, ← hpow_step]
      have hIcc :
          insert (1 + (d + 1)) (Finset.Icc 1 (1 + d)) = Finset.Icc 1 (1 + (d + 1)) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnotMem : (1 + (d + 1)) ∉ Finset.Icc 1 (1 + d) := by
        simp only [Finset.mem_Icc]
        omega
      rw [← hIcc, Finset.sum_insert hnotMem]

/-- **Exact Dyadic-Tower Cardinality Formula for `X_{2^s q}`**:
For every odd `q ≥ 3` and every `s ≥ 1`,
`|X_{2^s q}| = 2 * |O_{2^s q}| + ∑_{t ∈ [1, s - 1]} |O_{2^t q}|`. -/
theorem mirror_family_dyadic_card_eq {q s : ℕ}
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hs : 1 ≤ s) :
    (totientFiberFinset (2 ^ s * q)).card =
      2 * (oddTotientFiberFinset (2 ^ s * q)).card +
        (Finset.Icc 1 (s - 1)).sum (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) := by
  rw [totientFiber_card_eq_odd_add_even, evenTotientFiber_two_pow_mul_odd_card_eq hq3 hq_odd hs]
  have hIcc : insert s (Finset.Icc 1 (s - 1)) = Finset.Icc 1 s := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotMem : s ∉ Finset.Icc 1 (s - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [← hIcc, Finset.sum_insert hnotMem]
  ring

/-! ## Section 3: Fermat-Binary Uniqueness and Closed-Form Master Formula for `X_{2^s q}` -/

private def binarySupportAux : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | fuel + 1, j, n =>
      if n == 0 then ∅
      else
        let rest := binarySupportAux fuel (j + 1) (n / 2)
        if n % 2 == 1 then insert j rest else rest

/-- Binary bit-index support `B(d)` of `d : ℕ` (`∑_{j ∈ B(d)} 2^j = d`). -/
def binarySupport (d : ℕ) : Finset ℕ :=
  binarySupportAux d 0 d

private theorem binarySupportAux_ge :
    ∀ {fuel j n x : ℕ}, x ∈ binarySupportAux fuel j n → j ≤ x
  | 0, _, _, _, h => by simp [binarySupportAux] at h
  | fuel + 1, j, n, x, h => by
      unfold binarySupportAux at h
      by_cases hn0 : (n == 0) = true
      · simp [hn0] at h
      · have hn0f : (n == 0) = false := Bool.eq_false_iff.mpr hn0
        rw [hn0f] at h
        dsimp at h
        by_cases hodd : (n % 2 == 1) = true
        · rw [hodd] at h
          simp only [↓reduceIte, Finset.mem_insert] at h
          rcases h with rfl | hrest
          · exact le_rfl
          · have := binarySupportAux_ge hrest
            omega
        · have hoddf : (n % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
          rw [hoddf] at h
          dsimp at h
          have := binarySupportAux_ge h
          omega

private theorem sum_two_pow_binarySupportAux :
    ∀ {fuel j n : ℕ}, n ≤ fuel →
      (binarySupportAux fuel j n).sum (fun i => 2 ^ i) = 2 ^ j * n
  | 0, j, n, hle => by
      have hn0 : n = 0 := by omega
      subst hn0
      simp [binarySupportAux]
  | fuel + 1, j, n, hle => by
      unfold binarySupportAux
      by_cases hn0 : (n == 0) = true
      · have : n = 0 := beq_iff_eq.mp hn0
        subst this
        simp
      · have hn0f : (n == 0) = false := Bool.eq_false_iff.mpr hn0
        have hn_pos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · exact False.elim (hn0 rfl)
          · exact hpos
        rw [hn0f]
        dsimp
        have hhalf_le : n / 2 ≤ fuel := by omega
        have hih := sum_two_pow_binarySupportAux (j := j + 1) hhalf_le
        have hnotMem : j ∉ binarySupportAux fuel (j + 1) (n / 2) := by
          intro hmem
          have := binarySupportAux_ge hmem
          omega
        by_cases hodd : (n % 2 == 1) = true
        · rw [hodd]
          simp only [↓reduceIte]
          rw [Finset.sum_insert hnotMem, hih, pow_succ]
          have hmod1 : n % 2 = 1 := beq_iff_eq.mp hodd
          have hdecomp : 1 + 2 * (n / 2) = n := by omega
          calc
            2 ^ j + 2 ^ j * 2 * (n / 2) = 2 ^ j * (1 + 2 * (n / 2)) := by ring
            _ = 2 ^ j * n := by rw [hdecomp]
        · have hoddf : (n % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
          rw [hoddf]
          dsimp
          rw [hih, pow_succ]
          have hmod0 : n % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
            · exact h0
            · exact False.elim (hodd (beq_iff_eq.mpr h1))
          have hdecomp : 2 * (n / 2) = n := by omega
          calc
            2 ^ j * 2 * (n / 2) = 2 ^ j * (2 * (n / 2)) := by ring
            _ = 2 ^ j * n := by rw [hdecomp]

theorem sum_two_pow_binarySupport (d : ℕ) :
    (binarySupport d).sum (fun i => 2 ^ i) = d := by
  simpa [binarySupport] using sum_two_pow_binarySupportAux (j := 0) (le_refl d)

private theorem dvd_sum_two_pow_of_ge {S : Finset ℕ} {m : ℕ}
    (hge : ∀ i ∈ S, m ≤ i) :
    2 ^ m ∣ S.sum (fun i => 2 ^ i) := by
  apply Finset.dvd_sum
  intro i hi
  rcases Nat.exists_eq_add_of_le (hge i hi) with ⟨c, rfl⟩
  exact ⟨2 ^ c, by rw [pow_add]⟩

private theorem finset_eq_empty_of_sum_two_pow_zero {S : Finset ℕ}
    (h0 : S.sum (fun i => 2 ^ i) = 0) : S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
  have hle : 2 ^ x ≤ S.sum (fun i => 2 ^ i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  omega

private theorem eq_binarySupportAux_of_sum_eq :
    ∀ {fuel j n : ℕ} {S : Finset ℕ},
      n ≤ fuel → (∀ i ∈ S, j ≤ i) →
      S.sum (fun i => 2 ^ i) = 2 ^ j * n →
      S = binarySupportAux fuel j n
  | 0, j, n, S, hle, _, hsum => by
      have hn0 : n = 0 := by omega
      subst hn0
      simp only [Nat.mul_zero] at hsum
      simpa [binarySupportAux] using finset_eq_empty_of_sum_two_pow_zero hsum
  | fuel + 1, j, n, S, hle, hge, hsum => by
      unfold binarySupportAux
      by_cases hn0 : (n == 0) = true
      · have hn_eq0 : n = 0 := beq_iff_eq.mp hn0
        subst hn_eq0
        simp only [Nat.mul_zero] at hsum
        simpa using finset_eq_empty_of_sum_two_pow_zero hsum
      · have hn0f : (n == 0) = false := Bool.eq_false_iff.mpr hn0
        rw [hn0f]
        dsimp
        have herase_ge : ∀ i ∈ S.erase j, j + 1 ≤ i := by
          intro i hi
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          have hlo : j ≤ i := hge i (Finset.mem_erase.mp hi).2
          omega
        rcases dvd_sum_two_pow_of_ge herase_ge with ⟨w, hw⟩
        have hpos_2j : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
        by_cases hjS : j ∈ S
        · have hsplit := (Finset.add_sum_erase S (fun i => 2 ^ i) hjS).symm
          rw [hsum, hw, pow_succ] at hsplit
          have hmul_eq : 2 ^ j * n = 2 ^ j * (1 + 2 * w) := by linarith [hsplit]
          have hn_eq : n = 1 + 2 * w := Nat.eq_of_mul_eq_mul_left hpos_2j hmul_eq
          have hodd_t : (n % 2 == 1) = true := beq_iff_eq.mpr (by omega)
          rw [hodd_t]
          dsimp
          have hhalf_eq : n / 2 = w := by omega
          have hhalf_le : n / 2 ≤ fuel := by omega
          have herase_sum : (S.erase j).sum (fun i => 2 ^ i) = 2 ^ (j + 1) * (n / 2) := by
            rw [hw, hhalf_eq]
          have hih := eq_binarySupportAux_of_sum_eq hhalf_le herase_ge herase_sum
          rw [← hih, Finset.insert_erase hjS]
        · have herase_self : S.erase j = S := Finset.erase_eq_of_notMem hjS
          rw [herase_self] at hw herase_ge
          have hmul_eq : 2 ^ j * (2 * w) = 2 ^ j * n := by
            have h1 : S.sum (fun i => 2 ^ i) = 2 ^ j * (2 * w) := by
              rw [hw, pow_succ]
              ring
            linarith [hsum, h1]
          have hn_eq : n = 2 * w := (Nat.eq_of_mul_eq_mul_left hpos_2j hmul_eq).symm
          have hodd_f : (n % 2 == 1) = false := Bool.eq_false_iff.mpr (fun h => by
            have h1 := beq_iff_eq.mp h
            omega)
          rw [hodd_f]
          dsimp
          have hhalf_eq : n / 2 = w := by omega
          have hhalf_le : n / 2 ≤ fuel := by omega
          have hS_sum : S.sum (fun i => 2 ^ i) = 2 ^ (j + 1) * (n / 2) := by
            rw [hw, hhalf_eq]
          exact eq_binarySupportAux_of_sum_eq hhalf_le herase_ge hS_sum

/-- Uniqueness of binary subset sum: `∑_{i ∈ S} 2^i = d ↔ S = binarySupport d`. -/
theorem eq_binarySupport_of_sum_two_pow_eq {S : Finset ℕ} {d : ℕ}
    (hsum : S.sum (fun i => 2 ^ i) = d) :
    S = binarySupport d :=
  eq_binarySupportAux_of_sum_eq (le_refl d) (fun _ _ => Nat.zero_le _) (by simpa using hsum)

/-- The `j`-th Fermat number `F_j = 2 ^ (2 ^ j) + 1`. -/
def fermatNumber (j : ℕ) : ℕ := 2 ^ (2 ^ j) + 1

/-- Canonical odd Fermat product `Φ(d) = ∏_{j ∈ B(d)} F_j`. -/
def fermatProduct (d : ℕ) : ℕ :=
  (binarySupport d).prod fermatNumber

/-- Predicate that every active bit `j ∈ B(d)` corresponds to a Fermat prime `F_j`. -/
def fermatBitValid (d : ℕ) : Prop :=
  ∀ j ∈ binarySupport d, (fermatNumber j).Prime

instance instDecidablePredFermatBitValid : DecidablePred fermatBitValid := by
  intro d
  dsimp [fermatBitValid]
  infer_instance

theorem fermatNumber_strictMono : StrictMono fermatNumber := by
  intro i j hij
  dsimp [fermatNumber]
  have h1 : 2 ^ i < 2 ^ j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hij
  have h2 : 2 ^ (2 ^ i) < 2 ^ (2 ^ j) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h1
  omega

theorem fermatNumber_odd (j : ℕ) : fermatNumber j % 2 = 1 := by
  dsimp [fermatNumber]
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  rcases Nat.exists_eq_add_of_le hpos with ⟨c, hc⟩
  rw [hc, Nat.add_comm 1 c, pow_succ']
  omega

private theorem add_one_dvd_odd_pow_add_one (a : ℕ) :
    ∀ t : ℕ, (a + 1) ∣ (a ^ (2 * t + 1) + 1)
  | 0 => by simp
  | t + 1 => by
      rcases a with _ | b
      · have h0 : (0 : ℕ) ^ (2 * (t + 1) + 1) + 1 = 1 := by
          rw [zero_pow (by omega)]
        rw [h0]
      · have hih := add_one_dvd_odd_pow_add_one (b + 1) t
        have hstep :
            (b + 1) ^ (2 * (t + 1) + 1) + 1 =
              (b + 2) * (b * (b + 1) ^ (2 * t + 1)) + ((b + 1) ^ (2 * t + 1) + 1) := by
          have hexp : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
          rw [hexp, pow_add]
          ring
        rw [hstep]
        exact Nat.dvd_add (dvd_mul_right (b + 2) _) hih

theorem prime_two_pow_add_one_eq_fermatNumber {c : ℕ}
    (hc : 1 ≤ c) (hp : (2 ^ c + 1).Prime) :
    ∃ j : ℕ, c = 2 ^ j ∧ 2 ^ c + 1 = fermatNumber j := by
  rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : c ≠ 0) 2 (by decide) with
    ⟨j, w, hnot2, hc_split⟩
  have hw_odd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · exact False.elim (hnot2 (Nat.dvd_of_mod_eq_zero h0))
    · exact h1
  by_cases hw1 : w = 1
  · subst hw1
    rw [Nat.mul_one] at hc_split
    exact ⟨j, hc_split, by rw [hc_split]; rfl⟩
  · exfalso
    have hw_ge3 : 3 ≤ w := by omega
    have hw_decomp : w = 2 * (w / 2) + 1 := by omega
    have hdvd : (2 ^ (2 ^ j) + 1) ∣ (2 ^ c + 1) := by
      have hpow : 2 ^ c = (2 ^ (2 ^ j)) ^ (2 * (w / 2) + 1) := by
        rw [← pow_mul, ← hw_decomp, ← hc_split]
      rw [hpow]
      exact add_one_dvd_odd_pow_add_one (2 ^ (2 ^ j)) (w / 2)
    have hgt1 : 1 < 2 ^ (2 ^ j) + 1 := by
      have : 1 ≤ 2 ^ (2 ^ j) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hlt_c : 2 ^ j < c := by
      rw [hc_split]
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      nlinarith
    have hlt_p : 2 ^ (2 ^ j) + 1 < 2 ^ c + 1 := by
      have : 2 ^ (2 ^ j) < 2 ^ c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt_c
      omega
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega

private theorem eq_two_pow_of_dvd_two_pow {x d : ℕ} (hdvd : x ∣ 2 ^ d) :
    ∃ c ≤ d, x = 2 ^ c := by
  have hx_ne0 : x ≠ 0 := by
    rintro rfl
    exact absurd (eq_zero_of_zero_dvd hdvd) (by positivity)
  rcases Nat.exists_eq_pow_mul_and_not_dvd hx_ne0 2 (by decide) with
    ⟨c, w, hnot2, rfl⟩
  have hw_dvd : w ∣ 2 ^ d := dvd_trans (dvd_mul_left w (2 ^ c)) hdvd
  have hcop : Nat.Coprime w (2 ^ d) := by
    have hcw2 : Nat.Coprime 2 w := (Nat.prime_two.coprime_iff_not_dvd).mpr hnot2
    exact (hcw2.pow_left d).symm
  have hw1 : w = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hw_dvd))
  subst hw1
  rw [Nat.mul_one] at hdvd ⊢
  have hle_pow : 2 ^ c ≤ 2 ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) hdvd
  have hle : c ≤ d := by
    by_contra hnot
    have hlt : d < c := by omega
    have : 2 ^ d < 2 ^ c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt
    omega
  exact ⟨c, hle, rfl⟩

private theorem coprime_finset_prod_right {α : Type*} [DecidableEq α]
    {x : ℕ} {S : Finset α} {f : α → ℕ}
    (h : ∀ a ∈ S, Nat.Coprime x (f a)) :
    Nat.Coprime x (S.prod f) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a T)).mul_right
        (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

private theorem prod_fermatNumber_odd_and_totient :
    ∀ (S : Finset ℕ),
      (∀ j ∈ S, (fermatNumber j).Prime) →
      (S.prod fermatNumber) % 2 = 1 ∧
        (S.prod fermatNumber).totient = 2 ^ (S.sum (fun j => 2 ^ j)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha_notMem ih =>
      intro hprime
      have hp_a : (fermatNumber a).Prime := hprime a (Finset.mem_insert_self a T)
      have hih := ih (fun j hj => hprime j (Finset.mem_insert_of_mem hj))
      have hcop : Nat.Coprime (fermatNumber a) (T.prod fermatNumber) := by
        apply coprime_finset_prod_right
        intro j hj
        have hp_j : (fermatNumber j).Prime := hprime j (Finset.mem_insert_of_mem hj)
        have hne_aj : a ≠ j := fun h => ha_notMem (h ▸ hj)
        have hne_F : fermatNumber a ≠ fermatNumber j :=
          fun h => hne_aj (fermatNumber_strictMono.injective h)
        exact (hp_a.coprime_iff_not_dvd).mpr fun hdvd =>
          hne_F ((hp_j.eq_one_or_self_of_dvd _ hdvd).resolve_left hp_a.ne_one)
      rw [Finset.prod_insert ha_notMem, Finset.sum_insert ha_notMem]
      refine ⟨?_, ?_⟩
      · rw [Nat.mul_mod, fermatNumber_odd a, hih.1]
      · rw [Nat.totient_mul hcop, Nat.totient_prime hp_a, hih.2]
        dsimp [fermatNumber]
        exact (pow_add 2 (2 ^ a) _).symm

/-- **Fermat-Binary Odd Totient Uniqueness (`φ(F) = 2^d` for Odd `F`)**:
An odd natural number `F` satisfies `φ(F) = 2^d` if and only if every bit in `binarySupport d`
yields a Fermat prime (`fermatBitValid d`) and `F = fermatProduct d`. -/
theorem odd_totient_eq_two_pow_iff {F d : ℕ} :
    (F % 2 = 1 ∧ F.totient = 2 ^ d) ↔ (fermatBitValid d ∧ F = fermatProduct d) := by
  constructor
  · revert d
    induction F using Nat.strong_induction_on with
    | h F ih =>
        intro d ⟨hF_odd, htot⟩
        by_cases hF1 : F = 1
        · subst hF1
          simp only [Nat.totient_one] at htot
          have hd0 : d = 0 := by
            rcases d with _ | d'
            · rfl
            · have : 2 ≤ 2 ^ (d' + 1) := by
                calc
                  2 = 2 ^ 1 := by simp
                  _ ≤ 2 ^ (d' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
          subst hd0
          exact ⟨fun j hj => by simp [binarySupport, binarySupportAux] at hj,
            by simp [fermatProduct, binarySupport, binarySupportAux]⟩
        · have hF_gt1 : 1 < F := by omega
          set p := F.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hp_dvd : p ∣ F := Nat.minFac_dvd F
          have hp_odd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with hp2 | hodd
            · exfalso; rcases hp_dvd with ⟨w, hw⟩; rw [hp2] at hw; omega
            · exact hodd
          have hp_ge3 : 3 ≤ p := by
            have := hp.two_le; omega
          rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : F ≠ 0) p (by omega) with
            ⟨e, F', hnot_p, hF_split⟩
          have he_pos : 1 ≤ e := by
            rcases Nat.eq_zero_or_pos e with rfl | hpos
            · simp at hF_split; rw [hF_split] at hp_dvd; exact False.elim (hnot_p hp_dvd)
            · exact hpos
          have hcop_pe : Nat.Coprime (p ^ e) F' :=
            ((hp.coprime_iff_not_dvd).mpr hnot_p).pow_left e
          have htot_split : p ^ (e - 1) * (p - 1) * F'.totient = 2 ^ d := by
            rcases Nat.exists_eq_add_of_le he_pos with ⟨k, rfl⟩
            have h1 : F.totient = (p ^ (1 + k)).totient * F'.totient := by
              rw [hF_split, Nat.totient_mul hcop_pe]
            rw [Nat.add_comm 1 k, Nat.totient_prime_pow_succ hp] at h1
            simpa [Nat.add_sub_cancel] using h1.symm.trans htot
          have he_eq1 : e = 1 := by
            by_contra hne1
            have hp_dvd_pow : p ∣ 2 ^ d := by
              have hp_pe : p ∣ p ^ (e - 1) := dvd_pow_self p (by omega)
              exact dvd_trans hp_pe ⟨(p - 1) * F'.totient, by
                have hmul : p ^ (e - 1) * ((p - 1) * F'.totient) = 2 ^ d := by
                  calc
                    p ^ (e - 1) * ((p - 1) * F'.totient)
                        = p ^ (e - 1) * (p - 1) * F'.totient := by ring
                    _ = 2 ^ d := htot_split
                exact hmul.symm⟩
            rcases eq_two_pow_of_dvd_two_pow hp_dvd_pow with ⟨c, _, hpc⟩
            rcases c with _ | c'
            · omega
            · rw [pow_succ'] at hpc; omega
          subst he_eq1
          simp only [Nat.sub_self, pow_zero, pow_one, one_mul] at htot_split hF_split hcop_pe
          rcases eq_two_pow_of_dvd_two_pow ⟨F'.totient, htot_split.symm⟩ with ⟨c, _, hpm1⟩
          rcases eq_two_pow_of_dvd_two_pow ⟨p - 1, by
            rw [Nat.mul_comm] at htot_split; exact htot_split.symm⟩ with ⟨d', _, hF'tot⟩
          have hc_pos : 1 ≤ c := by
            rcases c with _ | c'
            · simp at hpm1; omega
            · omega
          have hp_eq_2c : p = 2 ^ c + 1 := by omega
          rcases prime_two_pow_add_one_eq_fermatNumber hc_pos (hp_eq_2c ▸ hp) with
            ⟨j, rfl, hp_fermat⟩
          have hd_sum : 2 ^ j + d' = d := by
            have hpow_eq : 2 ^ (2 ^ j + d') = 2 ^ d := by
              rw [pow_add, ← hpm1, ← hF'tot, htot_split]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt; omega
            · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hgt; omega
          have hF'_pos : 1 ≤ F' := by
            rcases Nat.eq_zero_or_pos F' with rfl | hpos
            · simp at hF_split; omega
            · exact hpos
          have hF'_lt : F' < F := by
            rw [hF_split]
            nlinarith
          have hF'_odd : F' % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one F' with h0 | h1
            · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨w, hw⟩
              have h2 : F = 2 * (p * w) := by rw [hF_split, hw]; ring
              omega
            · exact h1
          rcases ih F' hF'_lt ⟨hF'_odd, hF'tot⟩ with ⟨hvalid', hF'_prod⟩
          have hj_notMem : j ∉ binarySupport d' := by
            intro hj_mem
            have hdvd_prod : fermatNumber j ∣ fermatProduct d' :=
              Finset.dvd_prod_of_mem fermatNumber hj_mem
            rw [← hp_fermat, ← hp_eq_2c, ← hF'_prod] at hdvd_prod
            exact hnot_p hdvd_prod
          have hS_eq : insert j (binarySupport d') = binarySupport d := by
            apply eq_binarySupport_of_sum_two_pow_eq
            rw [Finset.sum_insert hj_notMem, sum_two_pow_binarySupport d', hd_sum]
          refine ⟨?_, ?_⟩
          · intro i hi
            rw [← hS_eq, Finset.mem_insert] at hi
            rcases hi with rfl | hi'
            · rwa [← hp_fermat, ← hp_eq_2c]
            · exact hvalid' i hi'
          · calc
              F = p * F' := hF_split
              _ = fermatNumber j * (binarySupport d').prod fermatNumber := by
                rw [hp_eq_2c, hp_fermat, hF'_prod, fermatProduct]
              _ = (insert j (binarySupport d')).prod fermatNumber :=
                (Finset.prod_insert hj_notMem).symm
              _ = fermatProduct d := by rw [hS_eq, fermatProduct]
  · rintro ⟨hvalid, rfl⟩
    have h := prod_fermatNumber_odd_and_totient (binarySupport d) hvalid
    rw [sum_two_pow_binarySupport d] at h
    exact h

/-- **Euler's `F_5 = 2^32 + 1 = 641 * 6700417` Phase Transition**:
At `d = 32`, `oddTotientFiberFinset (2 ^ 32) = ∅` because `641 ∣ fermatNumber 5`. -/
theorem oddTotient_two_pow_thirtyTwo_empty :
    ¬ (fermatNumber 5).Prime ∧ oddTotientFiberFinset (2 ^ 32) = ∅ := by
  have hnot_p : ¬ (fermatNumber 5).Prime := by
    intro hp
    have hdvd : 641 ∣ fermatNumber 5 := by decide
    rcases hp.eq_one_or_self_of_dvd 641 hdvd with h1 | hself
    · norm_num at h1
    · revert hself; decide
  refine ⟨hnot_p, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro F hF
  have hmem := (mem_oddTotientFiberFinset_iff (by decide : 1 ≤ 2 ^ 32)).mp hF
  rcases odd_totient_eq_two_pow_iff.mp hmem with ⟨hvalid, _⟩
  have h5_mem : 5 ∈ binarySupport 32 := by
    have hsum : ({5} : Finset ℕ).sum (fun i => 2 ^ i) = 32 := by decide
    have hEq := eq_binarySupport_of_sum_two_pow_eq hsum
    rw [← hEq]
    simp
  exact hnot_p (hvalid 5 h5_mem)

/-- Active mixed-prime exponent set `{a ∈ [1, t] : Prime (2^a q + 1) ∧ fermatBitValid (t - a)}`. -/
def mixedPrimeExponents (t q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 t).filter (fun a => (2 ^ a * q + 1).Prime ∧ fermatBitValid (t - a))

/-- Indicator predicate for the Fermat-square branch `q^2 ⋅ Φ(t - 2^j) ∈ O_{2^t q}`. -/
def fermatSquareActive (t q : ℕ) : Prop :=
  ∃ j : ℕ, q = fermatNumber j ∧ 2 ^ j ≤ t ∧
    j ∉ binarySupport (t - 2 ^ j) ∧ fermatBitValid (t - 2 ^ j)

instance instDecidableFermatSquareActive (t q : ℕ) : Decidable (fermatSquareActive t q) := by
  have heq :
      fermatSquareActive t q ↔
        ∃ j ∈ Finset.range (t + 1),
          q = fermatNumber j ∧ 2 ^ j ≤ t ∧
            j ∉ binarySupport (t - 2 ^ j) ∧ fermatBitValid (t - 2 ^ j) := by
    constructor
    · rintro ⟨j, hq, hle, hnot, hv⟩
      have hj_lt : j < t + 1 := by
        have : j < 2 ^ j := Nat.lt_two_pow_self
        omega
      exact ⟨j, Finset.mem_range.mpr hj_lt, hq, hle, hnot, hv⟩
    · rintro ⟨j, _, hq, hle, hnot, hv⟩
      exact ⟨j, hq, hle, hnot, hv⟩
  exact decidable_of_iff' _ heq

private theorem mixed_prime_ne_fermatNumber {a q j : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) :
    2 ^ a * q + 1 ≠ fermatNumber j := by
  intro heq
  dsimp [fermatNumber] at heq
  have hmul : 2 ^ a * q = 2 ^ (2 ^ j) := by omega
  rcases eq_two_pow_of_dvd_two_pow ⟨2 ^ a, by rw [Nat.mul_comm]; exact hmul.symm⟩ with
    ⟨c, _, hqc⟩
  rcases c with _ | c'
  · have := hq.two_le; omega
  · rw [pow_succ'] at hqc; omega

private theorem coprime_mixed_prime_fermatProduct {a q d : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (hℓ : (2 ^ a * q + 1).Prime)
    (hvalid : fermatBitValid d) :
    Nat.Coprime (2 ^ a * q + 1) (fermatProduct d) := by
  dsimp [fermatProduct]
  apply coprime_finset_prod_right
  intro j hj
  have hp_j : (fermatNumber j).Prime := hvalid j hj
  have hne : 2 ^ a * q + 1 ≠ fermatNumber j := mixed_prime_ne_fermatNumber hq hq_odd
  exact (hℓ.coprime_iff_not_dvd).mpr fun hdvd =>
    hne ((hp_j.eq_one_or_self_of_dvd _ hdvd).resolve_left hℓ.ne_one)

private theorem not_sq_dvd_fermatProduct {q d : ℕ} (hq : q.Prime) (hvalid : fermatBitValid d) :
    ¬ (q ^ 2 ∣ fermatProduct d) := by
  dsimp [fermatProduct]
  have hvalid_all : ∀ j ∈ binarySupport d, (fermatNumber j).Prime := hvalid
  generalize binarySupport d = S at hvalid_all ⊢
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      intro hdvd
      have hle := Nat.le_of_dvd (by decide) hdvd
      have := hq.two_le
      nlinarith
  | @insert j T hj_notMem ih =>
      rw [Finset.prod_insert hj_notMem]
      intro hdvd
      have hp_j : (fermatNumber j).Prime := hvalid_all j (Finset.mem_insert_self j T)
      have hvalid_T : ∀ i ∈ T, (fermatNumber i).Prime :=
        fun i hi => hvalid_all i (Finset.mem_insert_of_mem hi)
      have hcop_jT : Nat.Coprime (fermatNumber j) (T.prod fermatNumber) := by
        apply coprime_finset_prod_right
        intro i hi
        have hp_i : (fermatNumber i).Prime := hvalid_T i hi
        have hne_ji : j ≠ i := fun h => hj_notMem (h ▸ hi)
        have hne_F : fermatNumber j ≠ fermatNumber i :=
          fun h => hne_ji (fermatNumber_strictMono.injective h)
        exact (hp_j.coprime_iff_not_dvd).mpr fun hd =>
          hne_F ((hp_i.eq_one_or_self_of_dvd _ hd).resolve_left hp_j.ne_one)
      have hq_dvd_prod : q ∣ fermatNumber j * T.prod fermatNumber :=
        dvd_trans ⟨q, by ring⟩ hdvd
      rcases hq.dvd_mul.mp hq_dvd_prod with hq_j | hq_T
      · have hqj_eq : q = fermatNumber j :=
          (hp_j.eq_one_or_self_of_dvd q hq_j).resolve_left hq.ne_one
        rw [← hqj_eq] at hcop_jT hdvd
        have hq_dvd_T : q ∣ T.prod fermatNumber := by
          rcases hdvd with ⟨w, hw⟩
          have h1 : q * (q * w) = q * T.prod fermatNumber := by
            calc
              q * (q * w) = q ^ 2 * w := by ring
              _ = q * T.prod fermatNumber := hw.symm
          exact ⟨w, (Nat.eq_of_mul_eq_mul_left hq.pos h1).symm⟩
        have hq_dvd_1 : q ∣ 1 := by
          rw [← hcop_jT]
          exact Nat.dvd_gcd (dvd_refl q) hq_dvd_T
        exact absurd (Nat.le_of_dvd (by decide) hq_dvd_1) (by linarith [hq.two_le])
      · have hcop_q2_j : Nat.Coprime (q ^ 2) (fermatNumber j) := by
          have hcqj : Nat.Coprime q (fermatNumber j) := by
            refine (hq.coprime_iff_not_dvd).mpr fun hd => ?_
            have hqj_eq : q = fermatNumber j :=
              (hp_j.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
            rw [← hqj_eq] at hcop_jT
            have hq_dvd_1 : q ∣ 1 := by
              rw [← hcop_jT]
              exact Nat.dvd_gcd (dvd_refl q) hq_T
            exact absurd (Nat.le_of_dvd (by decide) hq_dvd_1) (by linarith [hq.two_le])
          exact hcqj.pow_left 2
        exact ih hvalid_T (hcop_q2_j.dvd_of_dvd_mul_left hdvd)

private theorem decompose_odd_totient_two_pow_mul_prime {q : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) :
    ∀ {m t : ℕ}, 1 ≤ t → m % 2 = 1 → m.totient = 2 ^ t * q →
      (∃ j : ℕ, q = fermatNumber j ∧ 2 ^ j ≤ t ∧
        j ∉ binarySupport (t - 2 ^ j) ∧ fermatBitValid (t - 2 ^ j) ∧
        m = q ^ 2 * fermatProduct (t - 2 ^ j)) ∨
      (∃ a : ℕ, 1 ≤ a ∧ a ≤ t ∧ (2 ^ a * q + 1).Prime ∧
        fermatBitValid (t - a) ∧ m = (2 ^ a * q + 1) * fermatProduct (t - a)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro t ht1 hm_odd htot
      have hq_ge3 : 3 ≤ q := by
        have := hq.two_le
        omega
      have hm_gt1 : 1 < m := by
        rcases m with _ | _ | k
        · omega
        · simp at htot
          have : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
          nlinarith
        · omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_ge3 : 3 ≤ p := by
        rcases hp.eq_two_or_odd with hp2 | _
        · exfalso; rcases hp_dvd with ⟨w, hw⟩; rw [hp2] at hw; omega
        · have := hp.two_le; omega
      rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p (by omega) with
        ⟨e, m', hnot_p, hm_split⟩
      have he_pos : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · simp at hm_split; rw [hm_split] at hp_dvd; exact False.elim (hnot_p hp_dvd)
        · exact hpos
      have hcop_pe : Nat.Coprime (p ^ e) m' :=
        ((hp.coprime_iff_not_dvd).mpr hnot_p).pow_left e
      have hm'_pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm_split; omega
        · exact hpos
      have hm'_odd : m' % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one m' with h0 | h1
        · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨w, hw⟩
          have h2 : m = 2 * (p ^ e * w) := by rw [hm_split, hw]; ring
          omega
        · exact h1
      have hpe_gt1 : 1 < p ^ e := by
        calc
          1 < 3 := by decide
          _ ≤ p ^ 1 := by simpa using hp_ge3
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
      have hm'_lt : m' < m := by
        rw [hm_split]
        calc
          m' = 1 * m' := (one_mul m').symm
          _ < p ^ e * m' := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm'_pos
      have htot_prod : (p ^ e).totient * m'.totient = 2 ^ t * q := by
        rw [← Nat.totient_mul hcop_pe, ← hm_split, htot]
      by_cases hq_m' : q ∣ m'.totient
      · rcases hq_m' with ⟨w, hw_m'⟩
        have hpe_w : (p ^ e).totient * w = 2 ^ t := by
          have h1 : q * ((p ^ e).totient * w) = q * 2 ^ t := by
            calc
              q * ((p ^ e).totient * w) = (p ^ e).totient * (q * w) := by ring
              _ = (p ^ e).totient * m'.totient := by rw [← hw_m']
              _ = 2 ^ t * q := htot_prod
              _ = q * 2 ^ t := by ring
          exact Nat.eq_of_mul_eq_mul_left hq.pos h1
        rcases eq_two_pow_of_dvd_two_pow ⟨w, hpe_w.symm⟩ with ⟨c, hc_le, hpe_2c⟩
        rcases eq_two_pow_of_dvd_two_pow ⟨(p ^ e).totient, by rw [Nat.mul_comm]; exact hpe_w.symm⟩ with
          ⟨t', _, hw_2t'⟩
        have hsum_ct' : c + t' = t := by
          have hpow_eq : 2 ^ (c + t') = 2 ^ t := by
            rw [pow_add, ← hpe_2c, ← hw_2t', hpe_w]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt; omega
          · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hgt; omega
        have hm'_tot_eq : m'.totient = 2 ^ t' * q := by rw [hw_m', hw_2t', Nat.mul_comm]
        have ht'_pos : 1 ≤ t' := by
          rcases t' with _ | t''
          · simp at hm'_tot_eq
            have : m' ∈ totientFiberFinset q :=
              (mem_totientFiberFinset_iff (by omega)).mpr hm'_tot_eq
            rw [odd_totient_empty_of_odd_ge_three hq_ge3 hq_odd] at this
            simp at this
          · omega
        have hpe_odd : (p ^ e) % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (p ^ e) with h0 | h1
          · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨u, hu⟩
            have h2 : m = 2 * (u * m') := by rw [hm_split, hu]; ring
            omega
          · exact h1
        rcases ih m' hm'_lt ht'_pos hm'_odd hm'_tot_eq with
          ⟨j, hq_fj, h2j_le, hj_not, hval', hm'_eq⟩ |
          ⟨a, ha1, ha_le, hℓ_p, hval', hm'_eq⟩
        · left
          set F_new := p ^ e * fermatProduct (t' - 2 ^ j)
          have hcop_pF : Nat.Coprime (p ^ e) (fermatProduct (t' - 2 ^ j)) := by
            refine Nat.Coprime.coprime_dvd_right ?_ hcop_pe
            rw [hm'_eq]
            exact dvd_mul_left _ _
          have hF_new_odd : F_new % 2 = 1 := by
            dsimp [F_new]
            have hF'_odd2 : fermatProduct (t' - 2 ^ j) % 2 = 1 :=
              (odd_totient_eq_two_pow_iff.mpr ⟨hval', rfl⟩).1
            rw [Nat.mul_mod, hpe_odd, hF'_odd2]
          have hF_new_tot : F_new.totient = 2 ^ (t - 2 ^ j) := by
            dsimp [F_new]
            rw [Nat.totient_mul hcop_pF, hpe_2c,
              (odd_totient_eq_two_pow_iff.mpr ⟨hval', rfl⟩).2, ← pow_add]
            have hexp : c + (t' - 2 ^ j) = t - 2 ^ j := by omega
            rw [hexp]
          rcases odd_totient_eq_two_pow_iff.mp ⟨hF_new_odd, hF_new_tot⟩ with ⟨hval_new, hF_eq⟩
          have hj_not_new : j ∉ binarySupport (t - 2 ^ j) := by
            intro hj_in
            have hdvd_F : fermatNumber j ∣ F_new := by
              rw [hF_eq, fermatProduct]
              exact Finset.dvd_prod_of_mem fermatNumber hj_in
            rw [← hq_fj] at hdvd_F
            rcases hq.dvd_mul.mp hdvd_F with hq_pe | hq_old
            · have hqp : q = p := by
                have hqp' : q ∣ p := hq.dvd_of_dvd_pow hq_pe
                exact (hp.eq_one_or_self_of_dvd q hqp').resolve_left hq.ne_one
              rw [← hqp] at hnot_p
              exact hnot_p (by rw [hm'_eq]; exact dvd_trans (dvd_pow_self q (by decide)) (dvd_mul_right _ _))
            · dsimp [fermatProduct] at hq_old
              rw [hq_fj] at hq_old
              have hcop_j : Nat.Coprime (fermatNumber j) ((binarySupport (t' - 2 ^ j)).prod fermatNumber) := by
                apply coprime_finset_prod_right
                intro i hi
                have hp_i : (fermatNumber i).Prime := hval' i hi
                have hne_ji : j ≠ i := fun h => hj_not (h ▸ hi)
                have hne_F : fermatNumber j ≠ fermatNumber i :=
                  fun h => hne_ji (fermatNumber_strictMono.injective h)
                have hp_j : (fermatNumber j).Prime := hq_fj ▸ hq
                exact (hp_j.coprime_iff_not_dvd).mpr fun hd =>
                  hne_F ((hp_i.eq_one_or_self_of_dvd _ hd).resolve_left hp_j.ne_one)
              have h1 : fermatNumber j ∣ 1 := by
                rw [← hcop_j]
                exact Nat.dvd_gcd (dvd_refl _) hq_old
              have hfj_ge2 : 2 ≤ fermatNumber j := by rw [← hq_fj]; exact hq.two_le
              exact absurd (Nat.le_of_dvd (by decide) h1) (by omega)
          refine ⟨j, hq_fj, by omega, hj_not_new, hval_new, ?_⟩
          rw [hm_split, hm'_eq, ← hF_eq]
          dsimp [F_new]
          ring
        · right
          set F_new := p ^ e * fermatProduct (t' - a)
          have hcop_pF : Nat.Coprime (p ^ e) (fermatProduct (t' - a)) := by
            refine Nat.Coprime.coprime_dvd_right ?_ hcop_pe
            rw [hm'_eq]
            exact dvd_mul_left _ _
          have hF_new_odd : F_new % 2 = 1 := by
            dsimp [F_new]
            have hF'_odd2 : fermatProduct (t' - a) % 2 = 1 :=
              (odd_totient_eq_two_pow_iff.mpr ⟨hval', rfl⟩).1
            rw [Nat.mul_mod, hpe_odd, hF'_odd2]
          have hF_new_tot : F_new.totient = 2 ^ (t - a) := by
            dsimp [F_new]
            rw [Nat.totient_mul hcop_pF, hpe_2c,
              (odd_totient_eq_two_pow_iff.mpr ⟨hval', rfl⟩).2, ← pow_add]
            have hexp : c + (t' - a) = t - a := by omega
            rw [hexp]
          rcases odd_totient_eq_two_pow_iff.mp ⟨hF_new_odd, hF_new_tot⟩ with ⟨hval_new, hF_eq⟩
          refine ⟨a, ha1, by omega, hℓ_p, hval_new, ?_⟩
          rw [hm_split, hm'_eq, ← hF_eq]
          dsimp [F_new]
          ring
      · have hcop_qm' : Nat.Coprime q m'.totient := (hq.coprime_iff_not_dvd).mpr hq_m'
        have hm'_dvd_2t : m'.totient ∣ 2 ^ t :=
          hcop_qm'.symm.dvd_of_dvd_mul_right ⟨(p ^ e).totient, by
            rw [Nat.mul_comm] at htot_prod; exact htot_prod.symm⟩
        rcases eq_two_pow_of_dvd_two_pow hm'_dvd_2t with ⟨d, hd_le, hm'_2d⟩
        rcases odd_totient_eq_two_pow_iff.mp ⟨hm'_odd, hm'_2d⟩ with ⟨hval_d, hm'_prod⟩
        have hpe_tot : (p ^ e).totient = 2 ^ (t - d) * q := by
          have h2t : 2 ^ t = 2 ^ (t - d) * 2 ^ d := by
            rw [← pow_add, Nat.sub_add_cancel hd_le]
          have h1 : 2 ^ d * (p ^ e).totient = 2 ^ d * (2 ^ (t - d) * q) := by
            calc
              2 ^ d * (p ^ e).totient = (p ^ e).totient * m'.totient := by
                rw [← hm'_2d, Nat.mul_comm]
              _ = 2 ^ t * q := htot_prod
              _ = (2 ^ (t - d) * 2 ^ d) * q := by rw [h2t]
              _ = 2 ^ d * (2 ^ (t - d) * q) := by ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) h1
        rcases Nat.exists_eq_add_of_le he_pos with ⟨k, rfl⟩
        rw [Nat.add_comm 1 k, Nat.totient_prime_pow_succ hp] at hpe_tot
        rcases k with _ | k'
        · simp only [pow_zero, one_mul] at hpe_tot hm_split
          have hsub_pos : 1 ≤ t - d := by
            rcases Nat.eq_zero_or_pos (t - d) with h0 | hpos
            · rw [h0, pow_zero, one_mul] at hpe_tot
              have hp_eq : p = q + 1 := by omega
              have hp_even : p % 2 = 0 := by omega
              rcases hp.eq_two_or_odd with hp2 | hp_odd
              · omega
              · omega
            · exact hpos
          have hp_eq : p = 2 ^ (t - d) * q + 1 := by omega
          have hd_eq : t - (t - d) = d := by omega
          simp only [Nat.add_zero, pow_one] at hm_split
          right
          refine ⟨t - d, hsub_pos, by omega, hp_eq ▸ hp, hd_eq.symm ▸ hval_d, ?_⟩
          rw [hd_eq, ← hm'_prod, ← hp_eq, ← hm_split]
        · left
          have hp_dvd_rhs : p ∣ 2 ^ (t - d) * q :=
            ⟨p ^ k' * (p - 1), by
              calc
                2 ^ (t - d) * q = p ^ (k' + 1) * (p - 1) := hpe_tot.symm
                _ = p * (p ^ k' * (p - 1)) := by rw [pow_succ']; ring⟩
          have hcop_p2 : Nat.Coprime p (2 ^ (t - d)) := by
            have hcp2 : Nat.Coprime 2 p := by
              refine (Nat.prime_two.coprime_iff_not_dvd).mpr ?_
              rcases hp.eq_two_or_odd with hp2 | hp_odd
              · omega
              · rintro ⟨u, hu⟩; omega
            exact (hcp2.pow_left _).symm
          have hp_dvd_q : p ∣ q := hcop_p2.dvd_of_dvd_mul_left hp_dvd_rhs
          have hpq : p = q := (hq.eq_one_or_self_of_dvd p hp_dvd_q).resolve_left hp.ne_one
          subst hpq
          have hk'0 : k' = 0 := by
            rcases k' with _ | k''
            · rfl
            · exfalso
              have hq2_dvd : p * (p * (p ^ k'' * (p - 1))) = p * 2 ^ (t - d) := by
                calc
                  p * (p * (p ^ k'' * (p - 1)))
                      = p ^ (k'' + 1 + 1) * (p - 1) := by rw [pow_succ', pow_succ']; ring
                  _ = 2 ^ (t - d) * p := hpe_tot
                  _ = p * 2 ^ (t - d) := by ring
              have h1 : p * (p ^ k'' * (p - 1)) = 2 ^ (t - d) :=
                Nat.eq_of_mul_eq_mul_left hp.pos hq2_dvd
              have hp_dvd_2 : p ∣ 2 ^ (t - d) := ⟨p ^ k'' * (p - 1), h1.symm⟩
              have hp_dvd_1 : p ∣ 1 := by
                rw [← hcop_p2]
                exact Nat.dvd_gcd (dvd_refl p) hp_dvd_2
              exact absurd (Nat.le_of_dvd (by decide) hp_dvd_1) (by omega)
          subst hk'0
          simp only [Nat.zero_add, pow_one] at hpe_tot
          have hpm1_eq : p - 1 = 2 ^ (t - d) :=
            Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hpe_tot, Nat.mul_comm])
          have htd_pos : 1 ≤ t - d := by
            rcases Nat.eq_zero_or_pos (t - d) with h0 | hpos
            · rw [h0] at hpm1_eq; omega
            · exact hpos
          have hp_2td : p = 2 ^ (t - d) + 1 := by omega
          rcases prime_two_pow_add_one_eq_fermatNumber htd_pos (hp_2td ▸ hp) with
            ⟨j, htd_eq_2j, hp_fj⟩
          have hd_eq : d = t - 2 ^ j := by omega
          have hj_not : j ∉ binarySupport (t - 2 ^ j) := by
            intro hj_in
            rw [← hd_eq] at hj_in
            have hdvd_m' : fermatNumber j ∣ m' := by
              rw [hm'_prod, fermatProduct]
              exact Finset.dvd_prod_of_mem fermatNumber hj_in
            rw [← hp_fj, ← hp_2td] at hdvd_m'
            exact hnot_p hdvd_m'
          refine ⟨j, by rw [hp_2td, hp_fj], by omega, hj_not, hd_eq ▸ hval_d, ?_⟩
          rw [← hd_eq, ← hm'_prod, hm_split]

private theorem coprime_prime_two_pow_mul_add_one {q a : ℕ} (hq : q.Prime) :
    Nat.Coprime q (2 ^ a * q + 1) := by
  refine (hq.coprime_iff_not_dvd).mpr fun hdvd => ?_
  have hdvd_left : q ∣ 2 ^ a * q := dvd_mul_left q (2 ^ a)
  have hdvd_one : q ∣ (2 ^ a * q + 1) - 2 ^ a * q := Nat.dvd_sub hdvd hdvd_left
  rw [Nat.add_sub_cancel_left] at hdvd_one
  exact absurd (Nat.le_of_dvd (by decide) hdvd_one) (by linarith [hq.two_le])

/-- **Exact Closed-Form Cardinality of the Odd Mirror Fiber `O_{2^t q}`**:
For every odd prime `q` and every `t ≥ 1`,
`|O_{2^t q}| = |mixedPrimeExponents t q| + (if fermatSquareActive t q then 1 else 0)`. -/
theorem odd_mirror_fiber_card_eq {t q : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (ht : 1 ≤ t) :
    (oddTotientFiberFinset (2 ^ t * q)).card =
      (mixedPrimeExponents t q).card + (if fermatSquareActive t q then 1 else 0) := by
  set S_sq := (oddTotientFiberFinset (2 ^ t * q)).filter (fun m => q ^ 2 ∣ m)
  set S_mix := (oddTotientFiberFinset (2 ^ t * q)).filter (fun m => ¬ (q ^ 2 ∣ m))
  have hk_pos : 1 ≤ 2 ^ t * q :=
    Nat.mul_le_mul (Nat.one_le_pow t 2 (by decide)) hq.pos
  have hsplit : (oddTotientFiberFinset (2 ^ t * q)).card = S_mix.card + S_sq.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := oddTotientFiberFinset (2 ^ t * q))
      (p := fun m => q ^ 2 ∣ m)).symm
  let phiMap : ℕ → ℕ := fun a => (2 ^ a * q + 1) * fermatProduct (t - a)
  have hS_mix_eq : S_mix = (mixedPrimeExponents t q).image phiMap := by
    ext m
    simp only [S_mix, mixedPrimeExponents, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc,
      mem_oddTotientFiberFinset_iff hk_pos]
    constructor
    · rintro ⟨⟨hm_odd, htot⟩, hnot_q2⟩
      rcases decompose_odd_totient_two_pow_mul_prime hq hq_odd ht hm_odd htot with
        ⟨j, _, _, _, _, hm_eq⟩ | ⟨a, ha1, ha_le, hℓ, hval, hm_eq⟩
      · exact False.elim (hnot_q2 ⟨fermatProduct (t - 2 ^ j), hm_eq⟩)
      · exact ⟨a, ⟨⟨ha1, ha_le⟩, hℓ, hval⟩, hm_eq.symm⟩
    · rintro ⟨a, ⟨⟨ha1, ha_le⟩, hℓ, hval⟩, rfl⟩
      dsimp [phiMap]
      have hcop := coprime_mixed_prime_fermatProduct hq hq_odd hℓ hval
      have hF_prop := odd_totient_eq_two_pow_iff.mpr ⟨hval, rfl⟩
      have hℓ_odd : (2 ^ a * q + 1) % 2 = 1 := by
        rcases Nat.exists_eq_add_of_le ha1 with ⟨c, rfl⟩
        have h2 : 2 ^ (1 + c) * q + 1 = 2 * (2 ^ c * q) + 1 := by
          rw [Nat.add_comm 1 c, pow_succ']
          ring
        omega
      have hm_odd : ((2 ^ a * q + 1) * fermatProduct (t - a)) % 2 = 1 := by
        rw [Nat.mul_mod, hℓ_odd, hF_prop.1]
      have htot : ((2 ^ a * q + 1) * fermatProduct (t - a)).totient = 2 ^ t * q := by
        rw [Nat.totient_mul hcop, Nat.totient_prime hℓ, hF_prop.2, Nat.add_sub_cancel]
        calc
          (2 ^ a * q) * 2 ^ (t - a) = (2 ^ a * 2 ^ (t - a)) * q := by ring
          _ = 2 ^ (a + (t - a)) * q := by rw [← pow_add]
          _ = 2 ^ t * q := by rw [Nat.add_sub_cancel' ha_le]
      have hnot_q2 : ¬ (q ^ 2 ∣ (2 ^ a * q + 1) * fermatProduct (t - a)) := by
        have hcop_q2_ℓ : Nat.Coprime (q ^ 2) (2 ^ a * q + 1) :=
          (coprime_prime_two_pow_mul_add_one hq).pow_left 2
        intro hdvd
        exact not_sq_dvd_fermatProduct hq hval (hcop_q2_ℓ.dvd_of_dvd_mul_left hdvd)
      exact ⟨⟨hm_odd, htot⟩, hnot_q2⟩
  have hinj_mix : Set.InjOn phiMap (mixedPrimeExponents t q) := by
    intro a₁ ha₁ a₂ ha₂ heq
    simp only [mixedPrimeExponents, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    dsimp [phiMap] at heq
    have hℓ₁ : (2 ^ a₁ * q + 1).Prime := ha₁.2.1
    have hℓ₂ : (2 ^ a₂ * q + 1).Prime := ha₂.2.1
    have hcop₁₂ := coprime_mixed_prime_fermatProduct hq hq_odd hℓ₁ ha₂.2.2
    have hdvd_prod : (2 ^ a₁ * q + 1) ∣ (2 ^ a₂ * q + 1) * fermatProduct (t - a₂) :=
      ⟨fermatProduct (t - a₁), heq.symm⟩
    have hdvd_ℓ : (2 ^ a₁ * q + 1) ∣ (2 ^ a₂ * q + 1) :=
      hcop₁₂.dvd_of_dvd_mul_right hdvd_prod
    have hℓ_eq : 2 ^ a₁ * q + 1 = 2 ^ a₂ * q + 1 :=
      (hℓ₂.eq_one_or_self_of_dvd _ hdvd_ℓ).resolve_left hℓ₁.ne_one
    have hpow_eq : 2 ^ a₁ = 2 ^ a₂ :=
      Nat.eq_of_mul_eq_mul_right hq.pos (by omega)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt; omega
    · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hgt; omega
  have hcard_mix : S_mix.card = (mixedPrimeExponents t q).card := by
    rw [hS_mix_eq]
    exact Finset.card_image_of_injOn hinj_mix
  have hcard_sq : S_sq.card = if fermatSquareActive t q then 1 else 0 := by
    by_cases hact : fermatSquareActive t q
    · simp only [hact, ↓reduceIte]
      rcases hact with ⟨j, hq_fj, h2j_le, hj_not, hval⟩
      have hS_sq_singleton : S_sq = {q ^ 2 * fermatProduct (t - 2 ^ j)} := by
        ext m
        simp only [S_sq, Finset.mem_filter, Finset.mem_singleton,
          mem_oddTotientFiberFinset_iff hk_pos]
        constructor
        · rintro ⟨⟨hm_odd, htot⟩, hq2_dvd⟩
          rcases decompose_odd_totient_two_pow_mul_prime hq hq_odd ht hm_odd htot with
            ⟨j', hq_fj', _, _, _, hm_eq⟩ | ⟨a, _, _, _, hval_a, hm_eq⟩
          · have hjj' : j' = j := fermatNumber_strictMono.injective (hq_fj'.symm.trans hq_fj)
            subst hjj'
            exact hm_eq
          · exfalso
            have hcop_q2_ℓ : Nat.Coprime (q ^ 2) (2 ^ a * q + 1) :=
              (coprime_prime_two_pow_mul_add_one hq).pow_left 2
            rw [hm_eq] at hq2_dvd
            exact not_sq_dvd_fermatProduct hq hval_a (hcop_q2_ℓ.dvd_of_dvd_mul_left hq2_dvd)
        · rintro rfl
          have hF_prop := odd_totient_eq_two_pow_iff.mpr ⟨hval, rfl⟩
          have hcop_q2_F : Nat.Coprime (q ^ 2) (fermatProduct (t - 2 ^ j)) := by
            have hcqF : Nat.Coprime q (fermatProduct (t - 2 ^ j)) := by
              dsimp [fermatProduct]
              apply coprime_finset_prod_right
              intro i hi
              have hp_i : (fermatNumber i).Prime := hval i hi
              have hne_ji : j ≠ i := fun h => hj_not (h ▸ hi)
              have hne_F : q ≠ fermatNumber i := by
                rw [hq_fj]
                exact fun h => hne_ji (fermatNumber_strictMono.injective h)
              exact (hq.coprime_iff_not_dvd).mpr fun hd =>
                hne_F ((hp_i.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
            exact hcqF.pow_left 2
          have hq2_odd : (q ^ 2) % 2 = 1 := by
            rw [sq, Nat.mul_mod, hq_odd]
          have hm_odd : (q ^ 2 * fermatProduct (t - 2 ^ j)) % 2 = 1 := by
            rw [Nat.mul_mod, hq2_odd, hF_prop.1]
          have htot : (q ^ 2 * fermatProduct (t - 2 ^ j)).totient = 2 ^ t * q := by
            rw [Nat.totient_mul hcop_q2_F, show q ^ 2 = q ^ (1 + 1) from rfl,
              Nat.totient_prime_pow_succ hq, pow_one, hF_prop.2]
            have hqm1 : q - 1 = 2 ^ (2 ^ j) := by
              rw [hq_fj]; dsimp [fermatNumber]
            rw [hqm1]
            calc
              (q * 2 ^ (2 ^ j)) * 2 ^ (t - 2 ^ j)
                  = (2 ^ (2 ^ j) * 2 ^ (t - 2 ^ j)) * q := by ring
              _ = 2 ^ (2 ^ j + (t - 2 ^ j)) * q := by rw [← pow_add]
              _ = 2 ^ t * q := by rw [Nat.add_sub_cancel' h2j_le]
          exact ⟨⟨hm_odd, htot⟩, dvd_mul_right (q ^ 2) _⟩
      rw [hS_sq_singleton, Finset.card_singleton]
    · simp only [hact, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      simp only [S_sq, Finset.mem_filter, mem_oddTotientFiberFinset_iff hk_pos] at hm
      rcases hm with ⟨⟨hm_odd, htot⟩, hq2_dvd⟩
      rcases decompose_odd_totient_two_pow_mul_prime hq hq_odd ht hm_odd htot with
        ⟨j, hq_fj, h2j_le, hj_not, hval, _⟩ | ⟨a, _, _, _, hval_a, hm_eq⟩
      · exact hact ⟨j, hq_fj, h2j_le, hj_not, hval⟩
      · have hcop_q2_ℓ : Nat.Coprime (q ^ 2) (2 ^ a * q + 1) :=
          (coprime_prime_two_pow_mul_add_one hq).pow_left 2
        rw [hm_eq] at hq2_dvd
        exact not_sq_dvd_fermatProduct hq hval_a (hcop_q2_ℓ.dvd_of_dvd_mul_left hq2_dvd)
  rw [hsplit, hcard_mix, hcard_sq]

/-- Closed-form integer expression for `|O_{2^t q}|` across all `t ≥ 1` and all odd primes `q`. -/
def oddMirrorCardFormula (t q : ℕ) : ℕ :=
  (mixedPrimeExponents t q).card + (if fermatSquareActive t q then 1 else 0)

/-- **Master Closed-Form Formula for `|X_{2^s q}|` Across All `s ≥ 1` and All Odd Primes `q`
(Resolving the Structural Characterization of He's Open Problem 16, `arXiv:2610.34808` §5.4)**:
For every odd prime `q` (including Fermat primes `q ∈ {3, 5, 17, 257, 65537, ...}`) and every
exponent `s ≥ 1`:
`|X_{2^s q}| = 2 * oddMirrorCardFormula s q + ∑_{t ∈ [1, s - 1]} oddMirrorCardFormula t q`. -/
theorem mirror_family_master_card_eq {s q : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (hs : 1 ≤ s) :
    (totientFiberFinset (2 ^ s * q)).card =
      2 * oddMirrorCardFormula s q +
        (Finset.Icc 1 (s - 1)).sum (fun t => oddMirrorCardFormula t q) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [mirror_family_dyadic_card_eq hq3 hq_odd hs, odd_mirror_fiber_card_eq hq hq_odd hs]
  have hsum :
      (Finset.Icc 1 (s - 1)).sum (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) =
        (Finset.Icc 1 (s - 1)).sum (fun t => oddMirrorCardFormula t q) := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    exact odd_mirror_fiber_card_eq hq hq_odd ht1
  rw [hsum]
  rfl

end TruthMines.CarmichaelTotientMirrorFamily
