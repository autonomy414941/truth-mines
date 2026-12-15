module

public import TruthMines.TwinPrimeParityBarrier.ResidueAveragedShiftCollapse

/-!
# Exact Crossing-Collar Buchstab Collapse of `oddHyperbolaRegimeII` and `oddRegimeIIVonMangoldtSum` Onto Short Moduli `< E₀ * z`

This module resolves the large-divisor (`e → N`) and `m = 1` Dickman positive-subsum obstruction of
Regime II (`oddHyperbolaRegimeII` / `oddRegimeIIVonMangoldtSum`) by proving an **exact finite-sum
collapse** valid for **all** `1 ≤ E₀`, `z : ℕ`, and `1 ≤ k` (whether `E₀ < z` or `z ≤ E₀`):

1. **Prefix-Crossing Collar Pairs (`maxPrimeFac`, `regimeIIPrefixCutoff`, `regimeIICrossingPairs`,
   `mem_regimeIICrossingPairs_modulus_bounds`)**:
   Every `< z`-smooth odd squarefree divisor `e > E₀` has a unique prime-ordered prefix factorization
   `e = d * q * e''`, where `(d, q) ∈ regimeIICrossingPairs z E₀` satisfies `d ≤ E₀ < d * q`,
   `maxPrimeFac d < q < z`, and **every crossing modulus `d * q` lies strictly in
   `E₀ < d * q < E₀ * z`** (so at `(θ_E, β) = (10/100, 27/100)`, **every** Regime-II modulus
   satisfies `d * q ≤ N^{37/100} < N^{1/2}`!).

2. **Exact Short-Modulus & Crossing-Collar Buchstab Identities
   (`oddHyperbolaRegimeII_eq_prefixShortModulus_moebius`,
   `oddHyperbolaRegimeII_eq_crossingCollar_buchstab`,
   `oddRegimeIIVonMangoldtSum_eq_crossingCollar_quotientSum`)**:
   Summing `λ(k / (d * q * e''))` over all `< z`-smooth odd squarefree suffixes `e''` composed of
   primes in `(q, z)` collapses via Möbius inversion (`∑_{e'' ∣ R} μ(e'') = [R = 1]`), eliminating
   arbitrarily large smooth divisors `e ≤ N + 2` with **zero approximation error** and rewriting
   `oddRegimeIIVonMangoldtSum` as a pure quotient sum over `m = (n + 2) / (d * q)` across short
   crossing moduli `E₀ < d * q < E₀ * z` with sign `+λ(m)` (no residual `μ(d)` factor).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Greatest Prime Factor `maxPrimeFac` & Crossing-Collar Moduli `regimeIICrossingPairs` -/

/-- Greatest prime divisor of `d` (`0` when `d ≤ 1`). -/
def maxPrimeFac (d : ℕ) : ℕ :=
  ((Finset.Icc 1 d).filter (fun p => Nat.Prime p ∧ p ∣ d)).sup id

theorem le_maxPrimeFac_of_prime_dvd {d p : ℕ} (hd : 1 ≤ d) (hp : Nat.Prime p) (hpd : p ∣ d) :
    p ≤ maxPrimeFac d := by
  unfold maxPrimeFac
  have hmem : p ∈ (Finset.Icc 1 d).filter (fun q => Nat.Prime q ∧ q ∣ d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_of_dvd hd hpd⟩, hp, hpd⟩
  exact Finset.le_sup (f := id) hmem

theorem maxPrimeFac_le_iff {d P : ℕ} (hd : 1 ≤ d) :
    maxPrimeFac d ≤ P ↔ ∀ p : ℕ, Nat.Prime p → p ∣ d → p ≤ P := by
  unfold maxPrimeFac
  rw [Finset.sup_le_iff]
  constructor
  · intro h p hp hpd
    exact h p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_of_dvd hd hpd⟩, hp, hpd⟩)
  · intro h p hp_mem
    rcases Finset.mem_filter.mp hp_mem with ⟨_, hp, hpd⟩
    exact h p hp hpd

theorem maxPrimeFac_lt_iff {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    maxPrimeFac d < q ↔ ∀ p : ℕ, Nat.Prime p → p ∣ d → p < q := by
  have hle : maxPrimeFac d < q ↔ maxPrimeFac d ≤ q - 1 := by omega
  rw [hle, maxPrimeFac_le_iff hd]
  constructor
  · intro h p hp hpd; have := h p hp hpd; omega
  · intro h p hp hpd; have := h p hp hpd; omega

/-- Prefix prime threshold `max (maxPrimeFac d) (E₀ / d)` for the crossing prime `q` after `d`. -/
def regimeIIPrefixCutoff (E₀ d : ℕ) : ℕ :=
  max (maxPrimeFac d) (E₀ / d)

/-- Crossing-collar pairs `(d, q)` where `d ∈ smoothShortOddModuli z E₀` (`E₀ / z < d ≤ E₀`) and
`q ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z` (`d ≤ E₀ < d * q < E₀ * z`). -/
noncomputable def regimeIICrossingPairs (z E₀ : ℕ) : Finset (ℕ × ℕ) :=
  ((smoothShortOddModuli z E₀).filter (fun d => E₀ / z < d)).biUnion fun d =>
    (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).image (fun q => (d, q))

theorem mem_regimeIICrossingPairs_iff {z E₀ d q : ℕ} :
    (d, q) ∈ regimeIICrossingPairs z E₀ ↔
      d ∈ smoothShortOddModuli z E₀ ∧ E₀ / z < d ∧
        q ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z := by
  unfold regimeIICrossingPairs
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨d', ⟨hd', hgt⟩, q', hq', rfl, rfl⟩
    exact ⟨hd', hgt, hq'⟩
  · rintro ⟨hd, hgt, hq⟩
    exact ⟨d, ⟨hd, hgt⟩, q, hq, rfl, rfl⟩

/-- **Crossing-Collar Modulus Localization (`E₀ < d * q < E₀ * z`)**:
Every `(d, q) ∈ regimeIICrossingPairs z E₀` has `d * q` odd, squarefree, `< z`-smooth, and strictly
localized inside the short crossing collar `E₀ < d * q < E₀ * z`. -/
theorem mem_regimeIICrossingPairs_modulus_bounds
    {z E₀ d q : ℕ} (hmem : (d, q) ∈ regimeIICrossingPairs z E₀) :
    1 ≤ d ∧ d ≤ E₀ ∧ E₀ / z < d ∧
      Nat.Prime q ∧ q % 2 = 1 ∧ maxPrimeFac d < q ∧ q < z ∧
      Nat.Coprime d q ∧ Squarefree (d * q) ∧ (d * q) % 2 = 1 ∧
      E₀ < d * q ∧ d * q < E₀ * z := by
  classical
  rcases mem_regimeIICrossingPairs_iff.mp hmem with ⟨hd_sm, hdz, hq_mem⟩
  unfold smoothShortOddModuli at hd_sm
  rcases Finset.mem_filter.mp hd_sm with ⟨hd_Icc, hd_odd, hd_sq, hd_ltz⟩
  rcases Finset.mem_Icc.mp hd_Icc with ⟨hd1, hdE⟩
  unfold oddPrimesIoo regimeIIPrefixCutoff at hq_mem
  rcases Finset.mem_filter.mp hq_mem with ⟨hq_Ioo, hq_pr, hq_odd⟩
  rcases Finset.mem_Ioo.mp hq_Ioo with ⟨hmax_lt, hqz⟩
  have hmp_lt : maxPrimeFac d < q := (max_lt_iff.mp hmax_lt).1
  have hdiv_lt : E₀ / d < q := (max_lt_iff.mp hmax_lt).2
  have hcop : Nat.Coprime d q := by
    rw [Nat.coprime_comm]
    refine hq_pr.coprime_iff_not_dvd.mpr fun hqd => ?_
    have := le_maxPrimeFac_of_prime_dvd hd1 hq_pr hqd
    omega
  have hsq_dq : Squarefree (d * q) :=
    (Nat.squarefree_mul hcop).mpr ⟨hd_sq, hq_pr.squarefree⟩
  have hodd_dq : (d * q) % 2 = 1 := by
    rw [Nat.mul_mod, hd_odd, hq_odd]
  have hE_lt : E₀ < d * q := by
    have h1 : E₀ / d + 1 ≤ q := by omega
    have hmul : d * (E₀ / d + 1) ≤ d * q := Nat.mul_le_mul_left d h1
    have hdiv_mod := Nat.div_add_mod E₀ d
    have hmod_lt : E₀ % d < d := Nat.mod_lt E₀ hd1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hdq_lt : d * q < E₀ * z := by
    have h1 : d * q ≤ E₀ * q := Nat.mul_le_mul_right q hdE
    have h2 : E₀ * q < E₀ * z := Nat.mul_lt_mul_of_pos_left hqz (lt_of_lt_of_le zero_lt_one hd1 |>.trans_le hdE)
    exact lt_of_le_of_lt h1 h2
  exact ⟨hd1, hdE, hdz, hq_pr, hq_odd, hmp_lt, hqz, hcop, hsq_dq, hodd_dq, hE_lt, hdq_lt⟩

/-- When `z ≤ E₀`, the Regime-II prime collar `oddPrimesIoo E₀ z` is empty, so
`oddPrimeRegimeIISum z E₀ D N = 0` identically. -/
theorem oddPrimeRegimeIISum_eq_zero_of_le {z E₀ : ℕ} (hle : z ≤ E₀) (D N : ℕ) :
    oddPrimeRegimeIISum z E₀ D N = 0 := by
  rw [oddPrimeRegimeIISum_eq_neg_sum_oddPrimesIoo]
  have hempty : oddPrimesIoo E₀ z = ∅ := by
    unfold oddPrimesIoo
    rw [Finset.filter_eq_empty_iff]
    intro q hq
    rcases Finset.mem_Ioo.mp hq with ⟨h1, h2⟩
    omega
  rw [hempty]
  simp

private lemma if_true_eq {α : Type*} (p : Prop) [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  simp [hp]

private lemma if_false_eq {α : Type*} (p : Prop) [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  simp [hp]

/-! ### Part 2: Exact Prefix Bijection & Möbius Suffix Collapse of `oddHyperbolaRegimeII` -/

private lemma liouvilleSign_eq_moebius_of_squarefree {x : ℕ} (hx : 1 ≤ x) (hsq : Squarefree x) :
    liouvilleSign x = (ArithmeticFunction.moebius x : ℤ) := by
  have hid := moebius_mul_liouvilleSign_mul_eq hx (le_refl 1)
  have h1 : liouvilleSign 1 = 1 := by unfold liouvilleSign bigOmega; simp
  simp only [mul_one, h1, hsq, ↓reduceIte] at hid
  have hmul := congrArg (· * liouvilleSign x) hid
  rw [mul_assoc, liouvilleSign_sq x, mul_one, one_mul] at hmul
  exact hmul.symm

/-- Recursive stripping of all prime factors `≤ Q` from a positive integer `k`. -/
private def roughAbovePart (Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if h : 1 < k + 1 ∧ (k + 1).minFac ≤ Q then
        roughAbovePart Q ((k + 1) / (k + 1).minFac)
      else k + 1
termination_by k => k
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

private lemma roughAbovePart_props {Q : ℕ} (hQ : 2 ≤ Q) :
    ∀ {k : ℕ}, 1 ≤ k →
      1 ≤ roughAbovePart Q k ∧ (roughAbovePart Q k) % 2 = 1 ∧ roughAbovePart Q k ∣ k ∧
        (∀ p : ℕ, Nat.Prime p → (p ∣ roughAbovePart Q k ↔ Q < p ∧ p ∣ k)) ∧
        (∀ e : ℕ, (∀ p : ℕ, Nat.Prime p → p ∣ e → Q < p) →
          (e ∣ roughAbovePart Q k ↔ e ∣ k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1
    rcases k with _ | m
    · omega
    by_cases hcond : 1 < m + 1 ∧ (m + 1).minFac ≤ Q
    · have hrw : roughAbovePart Q (m + 1) = roughAbovePart Q ((m + 1) / (m + 1).minFac) := by
        conv_lhs => unfold roughAbovePart
        simp [hcond]
      rw [hrw]
      let p₀ := (m + 1).minFac
      have hp₀ : Nat.Prime p₀ := Nat.minFac_prime (by omega)
      have hp₀_dvd : p₀ ∣ (m + 1) := Nat.minFac_dvd (m + 1)
      have hp₀_leQ : p₀ ≤ Q := hcond.2
      let m' := (m + 1) / p₀
      have hmul : p₀ * m' = m + 1 := Nat.mul_div_cancel' hp₀_dvd
      have hm'_lt : m' < m + 1 := Nat.div_lt_self hk1 hp₀.one_lt
      have hm'_pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with hz | hpos
        · rw [hz, mul_zero] at hmul; omega
        · exact hpos
      have hm'_dvd : m' ∣ (m + 1) := ⟨p₀, by rw [mul_comm]; exact hmul.symm⟩
      rcases ih m' hm'_lt hm'_pos with ⟨hr1, hrodd, hrdvd, hpr, he_iff⟩
      refine ⟨hr1, hrodd, dvd_trans hrdvd hm'_dvd, ?_, ?_⟩
      · intro p hp
        rw [hpr p hp]
        constructor
        · rintro ⟨hQp, hpm'⟩; exact ⟨hQp, dvd_trans hpm' hm'_dvd⟩
        · rintro ⟨hQp, hpm⟩
          refine ⟨hQp, ?_⟩
          rw [← hmul] at hpm
          have hcop : Nat.Coprime p p₀ :=
            hp.coprime_iff_not_dvd.mpr fun hpp₀ => by
              have := (Nat.dvd_prime hp₀).mp hpp₀
              rcases this with rfl | rfl
              · exact hp.ne_one rfl
              · omega
          exact hcop.dvd_of_dvd_mul_left hpm
      · intro e he_gt
        rw [he_iff e he_gt]
        constructor
        · intro hem'; exact dvd_trans hem' hm'_dvd
        · intro hem
          rw [← hmul] at hem
          have hcop : Nat.Coprime e p₀ := by
            rw [Nat.coprime_comm]
            refine hp₀.coprime_iff_not_dvd.mpr fun hp₀e => ?_
            have := he_gt p₀ hp₀ hp₀e
            omega
          exact hcop.dvd_of_dvd_mul_left hem
    · have hrw : roughAbovePart Q (m + 1) = m + 1 := by
        conv_lhs => unfold roughAbovePart
        simp
        omega
      rw [hrw]
      have hodd : (m + 1) % 2 = 1 := by
        by_cases hm1 : m + 1 = 1
        · rw [hm1]
        · have hgtQ : Q < (m + 1).minFac := by omega
          by_contra hev
          have h2 : 2 ∣ (m + 1) := by omega
          have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h2
          omega
      refine ⟨hk1, hodd, dvd_rfl, ?_, fun _ _ => Iff.rfl⟩
      intro p hp
      constructor
      · intro hpm
        have hm1 : 1 < m + 1 := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hk1 hpm)
        have hgtQ : Q < (m + 1).minFac := by omega
        have hmin_le : (m + 1).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
        exact ⟨lt_of_lt_of_le hgtQ hmin_le, hpm⟩
      · exact And.right

/-- Prefix divisors `d ∣ e` with `d ≤ E₀` whose prime factors all precede the prime factors of
`e / d`. -/
private noncomputable def prefixShortDivisors (E₀ e : ℕ) : Finset ℕ := by
  classical
  exact e.divisors.filter fun d =>
    d ≤ E₀ ∧ ∀ p : ℕ, Nat.Prime p → p ∣ d →
      ∀ r : ℕ, Nat.Prime r → r ∣ e → ¬ (r ∣ d) → p < r

private lemma mem_prefixShortDivisors_iff {E₀ e d : ℕ} :
    d ∈ prefixShortDivisors E₀ e ↔
      d ∈ e.divisors ∧ d ≤ E₀ ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ d →
          ∀ r : ℕ, Nat.Prime r → r ∣ e → ¬ (r ∣ d) → p < r := by
  classical
  unfold prefixShortDivisors
  simp only [Finset.mem_filter]

private lemma one_mem_prefixShortDivisors {E₀ e : ℕ} (hE₀ : 1 ≤ E₀) (he : 1 ≤ e) :
    1 ∈ prefixShortDivisors E₀ e := by
  rw [mem_prefixShortDivisors_iff]
  refine ⟨Nat.mem_divisors.mpr ⟨one_dvd e, by omega⟩, hE₀, ?_⟩
  intro p hp hp1
  exact absurd (Nat.le_of_dvd zero_lt_one hp1) (not_le_of_gt hp.one_lt)

/-- **Exact Short-Modulus Prefix Collapse of `oddHyperbolaRegimeII`**:
For all `1 ≤ E₀`, `z : ℕ`, and `1 ≤ k`,
`oddHyperbolaRegimeII z E₀ k = -λ(k) * ∑_{d ∈ smoothShortOddModuli z E₀, E₀ / z < d} [d ∣ k ∧ ∃ p ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z, p ∣ k] * μ(d)`. -/
theorem oddHyperbolaRegimeII_eq_prefixShortModulus_moebius
    {E₀ k : ℕ} (z : ℕ) (hE₀ : 1 ≤ E₀) (hk : 1 ≤ k) :
    oddHyperbolaRegimeII z E₀ k =
      -liouvilleSign k *
        ∑ d ∈ (smoothShortOddModuli z E₀).filter (fun d => E₀ / z < d),
          if d ∣ k ∧ ((oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).filter (fun p => p ∣ k)).Nonempty
          then (ArithmeticFunction.moebius d : ℤ)
          else 0 := by
  classical
  -- Step 1: Rewrite `oddHyperbolaRegimeII z E₀ k = liouvilleSign k * ∑_{e ∈ S_hi} moebius e`:
  let S_hi := (smoothOddSqfreeDivisors z k).filter (fun e => E₀ < e)
  have hstep1 :
      oddHyperbolaRegimeII z E₀ k =
        liouvilleSign k * ∑ e ∈ S_hi, (ArithmeticFunction.moebius e : ℤ) := by
    unfold oddHyperbolaRegimeII
    let M_lo := k.divisors.filter
      (fun m => E₀ < k / m ∧ (k / m) % 2 = 1 ∧ Squarefree (k / m) ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ (k / m) → p < z)
    have hbij_m :
        (∑ m ∈ M_lo, liouvilleSign m) =
          ∑ e ∈ S_hi, liouvilleSign (k / e) := by
      refine Finset.sum_bij (fun m _ => k / m) ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm_div, hgt, hodd, hsq, hsm⟩
        have hmk : m ∣ k := Nat.dvd_of_mem_divisors hm_div
        have hkm_dvd : (k / m) ∣ k := Nat.div_dvd_of_dvd hmk
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkm_dvd, by omega⟩, hodd, hsq, hsm⟩, hgt⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have hd₁ : m₁ ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₁).1
        have hd₂ : m₂ ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₂).1
        have h1 : k / (k / m₁) = m₁ := Nat.div_div_self hd₁ (by omega)
        have h2 : k / (k / m₂) = m₂ := Nat.div_div_self hd₂ (by omega)
        rw [← h1, ← h2, heq]
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he_sm, hgt⟩
        rcases Finset.mem_filter.mp he_sm with ⟨he_div, hodd, hsq, hsm⟩
        have hek : e ∣ k := Nat.dvd_of_mem_divisors he_div
        have hke_dvd : (k / e) ∣ k := Nat.div_dvd_of_dvd hek
        have hinv : k / (k / e) = e := Nat.div_div_self hek (by omega)
        refine ⟨k / e, ?_, hinv⟩
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hke_dvd, by omega⟩, ?_⟩
        rw [hinv]
        exact ⟨hgt, hodd, hsq, hsm⟩
      · intro m hm
        have hmk : m ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
        rw [Nat.div_div_self hmk (by omega)]
    change (∑ m ∈ M_lo, liouvilleSign m) = _
    rw [hbij_m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases Finset.mem_filter.mp he with ⟨he_sm, hgt⟩
    rcases Finset.mem_filter.mp he_sm with ⟨he_div, _, hsq, _⟩
    have hek : e ∣ k := Nat.dvd_of_mem_divisors he_div
    have he1 : 1 ≤ e := by omega
    have hmul : e * (k / e) = k := Nat.mul_div_cancel' hek
    have hke1 : 1 ≤ k / e := by
      rcases Nat.eq_zero_or_pos (k / e) with hz | hp
      · rw [hz, mul_zero] at hmul; omega
      · exact hp
    have hid := moebius_mul_liouvilleSign_mul_eq he1 hke1
    rw [hmul] at hid
    simp only [hsq, ↓reduceIte, one_mul] at hid
    rw [← hid, mul_comm]
  rw [hstep1]
  -- Step 2: Partition `e ∈ S_hi` by `((d, q), e'')` with `e = d * q * e''`, `(d, q) ∈ regimeIICrossingPairs z E₀`,
  -- and `e'' ∈ smoothOddSqfreeDivisors z (roughAbovePart q k)`:
  let T_all : Finset ((ℕ × ℕ) × ℕ) :=
    ((regimeIICrossingPairs z E₀).filter (fun dq => dq.1 * dq.2 ∣ k)).biUnion fun dq =>
      (smoothOddSqfreeDivisors z (roughAbovePart dq.2 k)).image (fun e'' => (dq, e''))
  have hbij_e :
      (∑ e ∈ S_hi, (ArithmeticFunction.moebius e : ℤ)) =
        ∑ t ∈ T_all, -(ArithmeticFunction.moebius t.1.1 : ℤ) * (ArithmeticFunction.moebius t.2 : ℤ) := by
    refine Finset.sum_bij
      (fun e he =>
        let d := (prefixShortDivisors E₀ e).max'
          ⟨1, one_mem_prefixShortDivisors hE₀ (by
            have := (Finset.mem_filter.mp he).2; omega)⟩
        let q := (e / d).minFac
        let e'' := (e / d) / q
        ((d, q), e''))
      ?_ ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he_sm, hE_lt_e⟩
      unfold smoothOddSqfreeDivisors at he_sm
      rcases Finset.mem_filter.mp he_sm with ⟨he_div, he_odd, he_sq, he_ltz⟩
      have hek : e ∣ k := Nat.dvd_of_mem_divisors he_div
      have he1 : 1 ≤ e := by omega
      let hne_pref : (prefixShortDivisors E₀ e).Nonempty := ⟨1, one_mem_prefixShortDivisors hE₀ he1⟩
      let d := (prefixShortDivisors E₀ e).max' hne_pref
      have hd_mem : d ∈ prefixShortDivisors E₀ e := Finset.max'_mem _ hne_pref
      rcases mem_prefixShortDivisors_iff.mp hd_mem with ⟨hd_div, hd_leE, hd_pref⟩
      have hde : d ∣ e := Nat.dvd_of_mem_divisors hd_div
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
      have hmul_de : d * (e / d) = e := Nat.mul_div_cancel' hde
      have hed_gt1 : 1 < e / d := by
        by_contra hle1
        have h1 : e / d ≤ 1 := by omega
        have : d * (e / d) ≤ d * 1 := Nat.mul_le_mul_left d h1
        omega
      let q := (e / d).minFac
      have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd_ed : q ∣ (e / d) := Nat.minFac_dvd (e / d)
      have hqe : q ∣ e := dvd_trans hq_dvd_ed ⟨d, by rw [mul_comm]; exact hmul_de.symm⟩
      have hq_not_dvd_d : ¬ (q ∣ d) := by
        intro hqd
        have hsq_mul : q * q ∣ e := by
          rcases hqd with ⟨a, ha⟩
          rcases hq_dvd_ed with ⟨b, hb⟩
          refine ⟨a * b, ?_⟩
          calc e = d * (e / d) := hmul_de.symm
            _ = (q * a) * (q * b) := by rw [hb, ha]
            _ = (q * q) * (a * b) := by ring
        exact hq_pr.ne_one (Nat.isUnit_iff.mp (he_sq q hsq_mul))
      have hmp_lt_q : maxPrimeFac d < q := by
        rw [maxPrimeFac_lt_iff hd1 hq_pr.pos]
        intro p hp hpd
        exact hd_pref p hp hpd q hq_pr hqe hq_not_dvd_d
      -- `E₀ < d * q` by maximality of `d` in `prefixShortDivisors E₀ e`:
      have hdq_dvd_e : d * q ∣ e := by
        rcases hq_dvd_ed with ⟨c, hc⟩
        exact ⟨c, by calc e = d * (e / d) := hmul_de.symm
          _ = d * (q * c) := by rw [hc]
          _ = (d * q) * c := by ring⟩
      have hE_lt_dq : E₀ < d * q := by
        by_contra hle
        have hdq_le : d * q ≤ E₀ := by omega
        have hdq_pref : d * q ∈ prefixShortDivisors E₀ e := by
          rw [mem_prefixShortDivisors_iff]
          refine ⟨Nat.mem_divisors.mpr ⟨hdq_dvd_e, by omega⟩, hdq_le, ?_⟩
          intro p hp hpdq r hr hre hr_not
          have hr_not_d : ¬ (r ∣ d) := fun hrd => hr_not (dvd_mul_of_dvd_left hrd q)
          have hr_dvd_ed : r ∣ (e / d) := by
            rw [← hmul_de] at hre
            have hcop_rd : Nat.Coprime r d :=
              hr.coprime_iff_not_dvd.mpr hr_not_d
            exact hcop_rd.dvd_of_dvd_mul_left hre
          have hq_le_r : q ≤ r := Nat.minFac_le_of_dvd hr.two_le hr_dvd_ed
          have hq_ne_r : q ≠ r := fun hqr => hr_not (hqr ▸ dvd_mul_left q d)
          have hq_lt_r : q < r := lt_of_le_of_ne hq_le_r hq_ne_r
          rcases hp.dvd_mul.mp hpdq with hpd | hpq
          · exact lt_trans (hd_pref p hp hpd q hq_pr hqe hq_not_dvd_d) hq_lt_r
          · have hpeq : p = q := ((Nat.dvd_prime hq_pr).mp hpq).resolve_left hp.ne_one
            rwa [hpeq]
        have hdq_le_d : d * q ≤ d := Finset.le_max' _ _ hdq_pref
        have : d * 1 < d * q := Nat.mul_lt_mul_of_pos_left hq_pr.one_lt hd1
        omega
      have hdiv_lt_q : E₀ / d < q := Nat.div_lt_of_lt_mul hE_lt_dq
      have hq_lt_z : q < z := he_ltz q hq_pr hqe
      have hdz : E₀ / z < d := by
        have hlt_mul : E₀ < d * z := lt_trans hE_lt_dq (Nat.mul_lt_mul_of_pos_left hq_lt_z hd1)
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_mul)
      have hd_odd : d % 2 = 1 := by
        rcases hde with ⟨c, hc⟩
        by_contra h0; have hd0 : d % 2 = 0 := by omega
        have : e % 2 = 0 := by rw [hc, Nat.mul_mod, hd0]; simp
        omega
      have hq_odd : q % 2 = 1 := by
        rcases hqe with ⟨c, hc⟩
        by_contra h0; have hq0 : q % 2 = 0 := by omega
        have : e % 2 = 0 := by rw [hc, Nat.mul_mod, hq0]; simp
        omega
      have hd_sq : Squarefree d := he_sq.squarefree_of_dvd hde
      have hd_sm : d ∈ smoothShortOddModuli z E₀ := by
        unfold smoothShortOddModuli
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leE⟩, hd_odd, hd_sq,
          fun p hp hpd => he_ltz p hp (dvd_trans hpd hde)⟩
      have hdq_cp : (d, q) ∈ regimeIICrossingPairs z E₀ := by
        rw [mem_regimeIICrossingPairs_iff]
        refine ⟨hd_sm, hdz, ?_⟩
        unfold oddPrimesIoo regimeIIPrefixCutoff
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨max_lt hmp_lt_q hdiv_lt_q, hq_lt_z⟩,
          hq_pr, hq_odd⟩
      let e'' := (e / d) / q
      have hmul_qe'' : q * e'' = e / d := Nat.mul_div_cancel' hq_dvd_ed
      have he_eq : d * q * e'' = e := by
        calc d * q * e'' = d * (q * e'') := by ring
          _ = d * (e / d) := by rw [hmul_qe'']
          _ = e := hmul_de
      have he''_dvd_ed : e'' ∣ (e / d) := ⟨q, by rw [mul_comm]; exact hmul_qe''.symm⟩
      have he''_dvd_e : e'' ∣ e := dvd_trans he''_dvd_ed ⟨d, by rw [mul_comm]; exact hmul_de.symm⟩
      have he''_dvd_k : e'' ∣ k := dvd_trans he''_dvd_e hek
      have he''_gt_q : ∀ p : ℕ, Nat.Prime p → p ∣ e'' → q < p := by
        intro p hp hpe''
        have hped : p ∣ (e / d) := dvd_trans hpe'' he''_dvd_ed
        have hql : q ≤ p := Nat.minFac_le_of_dvd hp.two_le hped
        have hqne : q ≠ p := by
          intro hqp
          subst hqp
          have hqq : q * q ∣ e := by
            rcases hpe'' with ⟨c, hc⟩
            refine ⟨d * c, ?_⟩
            calc e = d * (e / d) := hmul_de.symm
              _ = d * (q * (q * c)) := by rw [← hmul_qe'', hc]
              _ = (q * q) * (d * c) := by ring
          exact hq_pr.ne_one (Nat.isUnit_iff.mp (he_sq q hqq))
        exact lt_of_le_of_ne hql hqne
      rcases roughAbovePart_props hq_pr.two_le hk with ⟨hr1, _, _, _, he''_rough_iff⟩
      have he''_mem : e'' ∈ smoothOddSqfreeDivisors z (roughAbovePart q k) := by
        unfold smoothOddSqfreeDivisors
        refine Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(he''_rough_iff e'' he''_gt_q).mpr he''_dvd_k, by omega⟩,
            ?_, he_sq.squarefree_of_dvd he''_dvd_e,
            fun p hp hpe'' => he_ltz p hp (dvd_trans hpe'' he''_dvd_e)⟩
        rcases he''_dvd_e with ⟨c, hc⟩
        by_contra h0; have he0 : e'' % 2 = 0 := by omega
        have : e % 2 = 0 := by rw [hc, Nat.mul_mod, he0]; simp
        omega
      dsimp [T_all]
      exact Finset.mem_biUnion.mpr
        ⟨(d, q), Finset.mem_filter.mpr ⟨hdq_cp, dvd_trans hdq_dvd_e hek⟩,
          Finset.mem_image.mpr ⟨e'', he''_mem, rfl⟩⟩
    · -- Injectivity via `e = d * q * e''`:
      intro e₁ he₁ e₂ he₂ heq
      dsimp at heq
      rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨hdq_eq, he''_eq⟩
      rcases Prod.mk.injEq _ _ _ _ ▸ hdq_eq with ⟨hd_eq, hq_eq⟩
      have he₁_1 : 1 ≤ e₁ := by have := (Finset.mem_filter.mp he₁).2; omega
      have he₂_1 : 1 ≤ e₂ := by have := (Finset.mem_filter.mp he₂).2; omega
      let d₁ := (prefixShortDivisors E₀ e₁).max' ⟨1, one_mem_prefixShortDivisors hE₀ he₁_1⟩
      let d₂ := (prefixShortDivisors E₀ e₂).max' ⟨1, one_mem_prefixShortDivisors hE₀ he₂_1⟩
      have hd₁_dvd : d₁ ∣ e₁ := Nat.dvd_of_mem_divisors
        (mem_prefixShortDivisors_iff.mp (Finset.max'_mem _ ⟨1, one_mem_prefixShortDivisors hE₀ he₁_1⟩)).1
      have hd₂_dvd : d₂ ∣ e₂ := Nat.dvd_of_mem_divisors
        (mem_prefixShortDivisors_iff.mp (Finset.max'_mem _ ⟨1, one_mem_prefixShortDivisors hE₀ he₂_1⟩)).1
      have hm₁ : d₁ * (e₁ / d₁) = e₁ := Nat.mul_div_cancel' hd₁_dvd
      have hm₂ : d₂ * (e₂ / d₂) = e₂ := Nat.mul_div_cancel' hd₂_dvd
      have hq₁ : (e₁ / d₁).minFac * ((e₁ / d₁) / (e₁ / d₁).minFac) = e₁ / d₁ :=
        Nat.mul_div_cancel' (Nat.minFac_dvd _)
      have hq₂ : (e₂ / d₂).minFac * ((e₂ / d₂) / (e₂ / d₂).minFac) = e₂ / d₂ :=
        Nat.mul_div_cancel' (Nat.minFac_dvd _)
      change d₁ = d₂ at hd_eq
      change (e₁ / d₁).minFac = (e₂ / d₂).minFac at hq_eq
      change (e₁ / d₁) / (e₁ / d₁).minFac = (e₂ / d₂) / (e₂ / d₂).minFac at he''_eq
      calc e₁ = d₁ * ((e₁ / d₁).minFac * ((e₁ / d₁) / (e₁ / d₁).minFac)) := by rw [hq₁, hm₁]
        _ = d₂ * ((e₂ / d₂).minFac * ((e₂ / d₂) / (e₂ / d₂).minFac)) := by
              rw [he''_eq, hq_eq, hd_eq]
        _ = e₂ := by rw [hq₂, hm₂]
    · -- Surjectivity: given `((d, q), e'') ∈ T_all`, `e := d * q * e''` maps back to `((d, q), e'')`:
      rintro ⟨⟨d, q⟩, e''⟩ ht
      dsimp [T_all] at ht
      rcases Finset.mem_biUnion.mp ht with ⟨⟨d', q'⟩, hdq_mem, himg⟩
      rcases Finset.mem_image.mp himg with ⟨e₃, he''_mem, hpair_eq⟩
      have hd'_eq : d' = d := congrArg (fun x => x.1.1) hpair_eq
      have hq'_eq : q' = q := congrArg (fun x => x.1.2) hpair_eq
      have he₃_eq : e₃ = e'' := congrArg (fun x => x.2) hpair_eq
      rw [hd'_eq, hq'_eq] at hdq_mem
      rw [hq'_eq, he₃_eq] at he''_mem
      rcases Finset.mem_filter.mp hdq_mem with ⟨hdq_cp, hdq_dvd_k⟩
      dsimp at hdq_dvd_k he''_mem
      rcases mem_regimeIICrossingPairs_modulus_bounds hdq_cp with
        ⟨hd1, hdE, _, hq_pr, _, hmp_lt_q, hqz, hcop_dq, hsq_dq, hodd_dq, hE_lt_dq, _⟩
      rcases roughAbovePart_props hq_pr.two_le hk with ⟨hr1, _, _, hpr_rough, he''_rough_iff⟩
      unfold smoothOddSqfreeDivisors at he''_mem
      rcases Finset.mem_filter.mp he''_mem with ⟨he''_div_r, he''_odd, he''_sq, he''_ltz⟩
      have he''_dvd_r : e'' ∣ roughAbovePart q k := Nat.dvd_of_mem_divisors he''_div_r
      have he''1 : 1 ≤ e'' := Nat.pos_of_mem_divisors he''_div_r
      have he''_gt_q : ∀ p : ℕ, Nat.Prime p → p ∣ e'' → q < p :=
        fun p hp hpe => ((hpr_rough p hp).mp (dvd_trans hpe he''_dvd_r)).1
      have he''_dvd_k : e'' ∣ k := (he''_rough_iff e'' he''_gt_q).mp he''_dvd_r
      have hcop_dq_e'' : Nat.Coprime (d * q) e'' := by
        refine Nat.coprime_of_dvd fun p hp hpdq hpe'' => ?_
        have hqp : q < p := he''_gt_q p hp hpe''
        rcases hp.dvd_mul.mp hpdq with hpd | hpq
        · have := le_maxPrimeFac_of_prime_dvd hd1 hp hpd; omega
        · have := ((Nat.dvd_prime hq_pr).mp hpq).resolve_left hp.ne_one; omega
      let e := d * q * e''
      have he_dvd_k : e ∣ k := hcop_dq_e''.mul_dvd_of_dvd_of_dvd hdq_dvd_k he''_dvd_k
      have he_sq : Squarefree e := (Nat.squarefree_mul hcop_dq_e'').mpr ⟨hsq_dq, he''_sq⟩
      have he_odd : e % 2 = 1 := by dsimp [e]; rw [Nat.mul_mod, hodd_dq, he''_odd]
      have he_ltz : ∀ p : ℕ, Nat.Prime p → p ∣ e → p < z := by
        intro p hp hpe
        rcases hp.dvd_mul.mp hpe with hpdq | hpe''
        · rcases hp.dvd_mul.mp hpdq with hpd | hpq
          · have := le_maxPrimeFac_of_prime_dvd hd1 hp hpd; omega
          · have := ((Nat.dvd_prime hq_pr).mp hpq).resolve_left hp.ne_one; omega
        · exact he''_ltz p hp hpe''
      have he_gtE : E₀ < e := by
        have : d * q * 1 ≤ d * q * e'' := Nat.mul_le_mul_left (d * q) he''1
        dsimp [e]; omega
      have he_mem : e ∈ S_hi :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he_dvd_k, by omega⟩,
            he_odd, he_sq, he_ltz⟩, he_gtE⟩
      refine ⟨e, he_mem, ?_⟩
      -- Show `(prefixShortDivisors E₀ e).max' = d`:
      have hd_in_pref : d ∈ prefixShortDivisors E₀ e := by
        rw [mem_prefixShortDivisors_iff]
        refine ⟨Nat.mem_divisors.mpr ⟨⟨q * e'', by dsimp [e]; ring⟩, by omega⟩, hdE, ?_⟩
        intro p hp hpd r hr hre hr_not_d
        have hp_lt_q : p < q := lt_of_le_of_lt (le_maxPrimeFac_of_prime_dvd hd1 hp hpd) hmp_lt_q
        rcases hr.dvd_mul.mp hre with hrdq | hre''
        · rcases hr.dvd_mul.mp hrdq with hrd | hrq
          · exact absurd hrd hr_not_d
          · have hreq : r = q := ((Nat.dvd_prime hq_pr).mp hrq).resolve_left hr.ne_one
            rwa [hreq]
        · exact lt_trans hp_lt_q (he''_gt_q r hr hre'')
      have hpref_le_d : ∀ d' ∈ prefixShortDivisors E₀ e, d' ≤ d := by
        intro d' hd'
        rcases mem_prefixShortDivisors_iff.mp hd' with ⟨hd'_div, hd'_leE, hd'_pref⟩
        have hd'_dvd_e : d' ∣ e := Nat.dvd_of_mem_divisors hd'_div
        have hd'_sq : Squarefree d' := he_sq.squarefree_of_dvd hd'_dvd_e
        -- First note `¬ (q ∣ d')`, otherwise every prime of `d` would also divide `d'`, giving `d * q ∣ d' ≤ E₀`:
        have hq_not_d' : ¬ (q ∣ d') := by
          intro hqd'
          have hd_dvd_d' : d ∣ d' := by
            refine (Nat.dvd_iff_prime_pow_dvd_dvd d' d).mpr fun p k hp hpk => ?_
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simp
            have hk1 : k = 1 := by
              by_contra hgt1
              have h2 : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
              have hpp : p * p ∣ d := by rw [← sq]; exact dvd_trans h2 hpk
              exact hp.ne_one (Nat.isUnit_iff.mp ((hsq_dq.squarefree_of_dvd (dvd_mul_right d q)) p hpp))
            rw [hk1, pow_one] at hpk ⊢
            have hp_lt_q : p < q := lt_of_le_of_lt (le_maxPrimeFac_of_prime_dvd hd1 hp hpk) hmp_lt_q
            by_contra hp_not_d'
            have hq_lt_p := hd'_pref q hq_pr hqd' p hp
              (dvd_trans hpk ⟨q * e'', by dsimp [e]; ring⟩) hp_not_d'
            omega
          have hdq_dvd_d' : d * q ∣ d' := hcop_dq.mul_dvd_of_dvd_of_dvd hd_dvd_d' hqd'
          have hd'_1 : 1 ≤ d' := Nat.pos_of_mem_divisors hd'_div
          have : d * q ≤ d' := Nat.le_of_dvd hd'_1 hdq_dvd_d'
          omega
        -- Since `¬ (q ∣ d')` and `q ∣ e`, every prime `p ∣ d'` has `p < q`, so `p` cannot divide `q` or `e''`, hence `p ∣ d`:
        have hd'_dvd_d : d' ∣ d := by
          refine (Nat.dvd_iff_prime_pow_dvd_dvd d d').mpr fun p k hp hpk => ?_
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp
          have hk1 : k = 1 := by
            by_contra hgt1
            have h2 : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
            have hpp : p * p ∣ d' := by rw [← sq]; exact dvd_trans h2 hpk
            exact hp.ne_one (Nat.isUnit_iff.mp (hd'_sq p hpp))
          rw [hk1, pow_one] at hpk ⊢
          have hp_lt_q : p < q :=
            hd'_pref p hp hpk q hq_pr ⟨d * e'', by dsimp [e]; ring⟩ hq_not_d'
          have hpe : p ∣ e := dvd_trans hpk hd'_dvd_e
          rcases hp.dvd_mul.mp hpe with hpdq | hpe''
          · rcases hp.dvd_mul.mp hpdq with hpd | hpq
            · exact hpd
            · have := ((Nat.dvd_prime hq_pr).mp hpq).resolve_left hp.ne_one; omega
          · have := he''_gt_q p hp hpe''; omega
        exact Nat.le_of_dvd hd1 hd'_dvd_d
      have hmax_eq :
          (prefixShortDivisors E₀ e).max'
            ⟨1, one_mem_prefixShortDivisors hE₀ (by omega)⟩ = d :=
        le_antisymm
          (Finset.max'_le _ _ _ hpref_le_d)
          (Finset.le_max' _ d hd_in_pref)
      have hed_eq : e / d = q * e'' := by
        have : e = d * (q * e'') := by dsimp [e]; ring
        rw [this, Nat.mul_div_right _ hd1]
      have hqe''_ne1 : q * e'' ≠ 1 := by
        have h1 : q * 1 ≤ q * e'' := Nat.mul_le_mul_left q he''1
        have h2 : 1 < q := hq_pr.one_lt
        omega
      have hmin_eq : (q * e'').minFac = q := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd hq_pr.two_le (dvd_mul_right q e'')
        · have hpr_m : Nat.Prime (q * e'').minFac := Nat.minFac_prime hqe''_ne1
          have hdvd_m : (q * e'').minFac ∣ q * e'' := Nat.minFac_dvd _
          rcases hpr_m.dvd_mul.mp hdvd_m with hmq | hme''
          · have := ((Nat.dvd_prime hq_pr).mp hmq).resolve_left hpr_m.ne_one
            omega
          · exact (he''_gt_q _ hpr_m hme'').le
      have he''_div_eq : (q * e'') / q = e'' := Nat.mul_div_right _ hq_pr.pos
      dsimp
      rw [hmax_eq, hed_eq, hmin_eq, he''_div_eq]
    · -- Summand identity `moebius e = - moebius d * moebius e''`:
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_sm, hE_lt_e⟩
      rcases Finset.mem_filter.mp he_sm with ⟨he_div, _, he_sq, _⟩
      have he1 : 1 ≤ e := by omega
      let d := (prefixShortDivisors E₀ e).max' ⟨1, one_mem_prefixShortDivisors hE₀ he1⟩
      have hde : d ∣ e := Nat.dvd_of_mem_divisors
        (mem_prefixShortDivisors_iff.mp (Finset.max'_mem _ ⟨1, one_mem_prefixShortDivisors hE₀ he1⟩)).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hde he1
      have hmul_de : d * (e / d) = e := Nat.mul_div_cancel' hde
      have hd_leE : d ≤ E₀ :=
        (mem_prefixShortDivisors_iff.mp (Finset.max'_mem _ ⟨1, one_mem_prefixShortDivisors hE₀ he1⟩)).2.1
      have hed_gt1 : 1 < e / d := by
        by_contra h1; have : d * (e / d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
        omega
      let q := (e / d).minFac
      have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
      let e'' := (e / d) / q
      have hmul_qe'' : q * e'' = e / d := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      have he_eq : e = d * (q * e'') := by rw [hmul_qe'', hmul_de]
      have he''1 : 1 ≤ e'' := by
        rcases Nat.eq_zero_or_pos e'' with hz | hp
        · rw [hz, mul_zero] at hmul_qe''; omega
        · exact hp
      have hd_sq : Squarefree d := he_sq.squarefree_of_dvd hde
      have he''_sq : Squarefree e'' :=
        he_sq.squarefree_of_dvd ⟨d * q, by rw [he_eq]; ring⟩
      dsimp
      rw [← liouvilleSign_eq_moebius_of_squarefree he1 he_sq,
        ← liouvilleSign_eq_moebius_of_squarefree hd1 hd_sq,
        ← liouvilleSign_eq_moebius_of_squarefree he''1 he''_sq]
      conv_lhs => rw [he_eq]
      rw [liouvilleSign_mul (by omega) (by omega),
        liouvilleSign_mul hq_pr.ne_zero (by omega),
        liouvilleSign_prime hq_pr]
      ring
  rw [hbij_e]
  -- Step 3: Evaluate the inner `e''` sum over `smoothOddSqfreeDivisors z (roughAbovePart q k)`:
  have hdisj_T :
      ∀ dq₁ ∈ (regimeIICrossingPairs z E₀).filter (fun dq => dq.1 * dq.2 ∣ k),
      ∀ dq₂ ∈ (regimeIICrossingPairs z E₀).filter (fun dq => dq.1 * dq.2 ∣ k),
      dq₁ ≠ dq₂ →
        Disjoint
          ((smoothOddSqfreeDivisors z (roughAbovePart dq₁.2 k)).image (fun e'' => (dq₁, e'')))
          ((smoothOddSqfreeDivisors z (roughAbovePart dq₂.2 k)).image (fun e'' => (dq₂, e''))) := by
    intro dq₁ _ dq₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.injEq _ _ _ _ ▸ heq).1.symm
  dsimp [T_all]
  rw [Finset.sum_biUnion hdisj_T]
  have hinner_e'' :
      ∀ dq ∈ (regimeIICrossingPairs z E₀).filter (fun dq => dq.1 * dq.2 ∣ k),
        (∑ t ∈ (smoothOddSqfreeDivisors z (roughAbovePart dq.2 k)).image (fun e'' => (dq, e'')),
          -(ArithmeticFunction.moebius t.1.1 : ℤ) * (ArithmeticFunction.moebius t.2 : ℤ)) =
        if ∀ r ∈ oddPrimesIoo dq.2 z, ¬ (r ∣ k)
        then -(ArithmeticFunction.moebius dq.1 : ℤ)
        else 0 := by
    rintro ⟨d, q⟩ hdq
    have hq_pr : Nat.Prime q :=
      (mem_regimeIICrossingPairs_modulus_bounds (Finset.mem_filter.mp hdq).1).2.2.2.1
    have hinj : Set.InjOn (fun e'' : ℕ => ((d, q), e''))
        (smoothOddSqfreeDivisors z (roughAbovePart q k) : Set ℕ) :=
      fun _ _ _ _ h => (Prod.mk.injEq _ _ _ _ ▸ h).2
    rw [Finset.sum_image hinj]
    dsimp
    rw [← Finset.mul_sum]
    rcases roughAbovePart_props hq_pr.two_le hk with ⟨hr1, _, _, hpr_r, _⟩
    rw [sum_smoothOddSqfreeDivisors_moebius_eq_isOddRough z hr1]
    have hrough_iff :
        IsOddRough z (roughAbovePart q k) ↔ ∀ r ∈ oddPrimesIoo q z, ¬ (r ∣ k) := by
      unfold IsOddRough oddPrimesIoo
      constructor
      · intro h r hr_mem hrk
        rcases Finset.mem_filter.mp hr_mem with ⟨hIoo, hr_pr, hr_odd⟩
        rcases Finset.mem_Ioo.mp hIoo with ⟨hqr, hrz⟩
        have hr_div_r : r ∣ roughAbovePart q k := (hpr_r r hr_pr).mpr ⟨hqr, hrk⟩
        have := h r hr_pr (by omega) hr_div_r
        omega
      · intro h r hr_pr _ hr_div_r
        rcases (hpr_r r hr_pr).mp hr_div_r with ⟨hqr, hrk⟩
        by_contra hltz
        have hrz : r < z := by omega
        have hr_odd : r % 2 = 1 := by
          rcases hr_pr.eq_two_or_odd with rfl | ho
          · have := hq_pr.two_le; omega
          · exact ho
        have hr_mem : r ∈ (Finset.Ioo q z).filter (fun p => Nat.Prime p ∧ p % 2 = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hqr, hrz⟩, hr_pr, hr_odd⟩
        exact h r hr_mem hrk
    by_cases hall : ∀ r ∈ oddPrimesIoo q z, ¬ (r ∣ k)
    · have hor : IsOddRough z (roughAbovePart q k) := hrough_iff.mpr hall
      rw [if_true_eq _ hor, if_true_eq _ hall, mul_one]
    · have hor : ¬ IsOddRough z (roughAbovePart q k) := fun hr => hall (hrough_iff.mp hr)
      rw [if_false_eq _ hor, if_false_eq _ hall, mul_zero]
  rw [Finset.sum_congr rfl hinner_e'', Finset.sum_filter]
  -- Step 4: Group `(d, q)` by `d`, summing over the unique maximum prime `q ∈ oddPrimesIoo P_cut z` dividing `k`:
  unfold regimeIICrossingPairs
  let D_set := (smoothShortOddModuli z E₀).filter (fun d => E₀ / z < d)
  have hdisj_D :
      Set.PairwiseDisjoint (D_set : Set ℕ)
        (fun d => (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).image (fun q => (d, q))) := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.injEq _ _ _ _ ▸ heq).1.symm
  rw [Finset.sum_biUnion hdisj_D]
  have hmax_q_collapse :
      ∀ d ∈ D_set,
        (∑ dq ∈ (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).image (fun q => (d, q)),
          if dq.1 * dq.2 ∣ k then
            if ∀ r ∈ oddPrimesIoo dq.2 z, ¬ (r ∣ k)
            then -(ArithmeticFunction.moebius dq.1 : ℤ)
            else 0
          else 0) =
        -(if d ∣ k ∧ ((oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).filter (fun p => p ∣ k)).Nonempty
          then (ArithmeticFunction.moebius d : ℤ)
          else 0) := by
    intro d hd_mem
    have hinj : Set.InjOn (fun q : ℕ => (d, q))
        (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z : Set ℕ) :=
      fun _ _ _ _ h => (Prod.mk.injEq _ _ _ _ ▸ h).2
    rw [Finset.sum_image hinj]
    dsimp
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd_mem).1).1).1
    let P_div := (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).filter (fun p => p ∣ k)
    by_cases hdk_ne : d ∣ k ∧ P_div.Nonempty
    · rcases hdk_ne with ⟨hdk, hP_ne⟩
      have hpos_cond : d ∣ k ∧ P_div.Nonempty := ⟨hdk, hP_ne⟩
      rw [if_true_eq _ hpos_cond]
      let q_max := P_div.max' hP_ne
      have hqm_mem : q_max ∈ P_div := Finset.max'_mem P_div hP_ne
      rcases Finset.mem_filter.mp hqm_mem with ⟨hqm_Ioo, hqm_dvd⟩
      rw [Finset.sum_eq_single q_max]
      · have hmp_lt : maxPrimeFac d < q_max :=
          (max_lt_iff.mp (Finset.mem_Ioo.mp (Finset.mem_filter.mp hqm_Ioo).1).1).1
        have hq_pr : Nat.Prime q_max := (Finset.mem_filter.mp hqm_Ioo).2.1
        have hcop_dq : Nat.Coprime d q_max := by
          rw [Nat.coprime_comm]
          exact hq_pr.coprime_iff_not_dvd.mpr fun hqd =>
            not_le_of_gt hmp_lt (le_maxPrimeFac_of_prime_dvd hd1 hq_pr hqd)
        have hdqm_dvd : d * q_max ∣ k := hcop_dq.mul_dvd_of_dvd_of_dvd hdk hqm_dvd
        have hno_above : ∀ r ∈ oddPrimesIoo q_max z, ¬ (r ∣ k) := by
          intro r hr_mem hrk
          rcases Finset.mem_filter.mp hr_mem with ⟨hr_Ioo, hr_pr, hr_odd⟩
          rcases Finset.mem_Ioo.mp hr_Ioo with ⟨hq_lt_r, hrz⟩
          have hP_lt_q : regimeIIPrefixCutoff E₀ d < q_max :=
            (Finset.mem_Ioo.mp (Finset.mem_filter.mp hqm_Ioo).1).1
          have hr_in : r ∈ P_div :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt_trans hP_lt_q hq_lt_r, hrz⟩,
                hr_pr, hr_odd⟩, hrk⟩
          have := Finset.le_max' P_div r hr_in
          omega
        rw [if_true_eq _ hdqm_dvd, if_true_eq _ hno_above]
      · intro q hq_Ioo hq_ne
        by_cases hdq_k : d * q ∣ k
        · have hqk : q ∣ k := dvd_trans (dvd_mul_left q d) hdq_k
          have hq_in : q ∈ P_div := Finset.mem_filter.mpr ⟨hq_Ioo, hqk⟩
          have hq_lt_max : q < q_max :=
            lt_of_le_of_ne (Finset.le_max' P_div q hq_in) hq_ne
          have hqm_above : q_max ∈ oddPrimesIoo q z := by
            rcases Finset.mem_filter.mp hqm_Ioo with ⟨hIoo_m, hpr_m, hodd_m⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Ioo.mpr ⟨hq_lt_max, (Finset.mem_Ioo.mp hIoo_m).2⟩, hpr_m, hodd_m⟩
          have hnot_all : ¬ (∀ r ∈ oddPrimesIoo q z, ¬ (r ∣ k)) :=
            fun hall => hall q_max hqm_above hqm_dvd
          rw [if_true_eq _ hdq_k, if_false_eq _ hnot_all]
        · rw [if_false_eq _ hdq_k]
      · intro hnot; exact absurd hqm_Ioo hnot
    · rw [if_false_eq _ hdk_ne, neg_zero]
      refine Finset.sum_eq_zero fun q hq_Ioo => ?_
      by_cases hdq_k : d * q ∣ k
      · exfalso
        apply hdk_ne
        exact ⟨dvd_trans (dvd_mul_right d q) hdq_k,
          ⟨q, Finset.mem_filter.mpr ⟨hq_Ioo, dvd_trans (dvd_mul_left q d) hdq_k⟩⟩⟩
      · rw [if_false_eq _ hdq_k]
  rw [Finset.sum_congr rfl hmax_q_collapse, Finset.sum_neg_distrib]
  ring

/-- **Exact Crossing-Collar Buchstab Collapse of `oddHyperbolaRegimeII`**:
Partitions the nonempty prime set `(oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).filter (· ∣ k)` by
its unique minimum `q` (Buchstab first-crossing prime), collapsing `oddHyperbolaRegimeII z E₀ k`
onto short crossing moduli `E₀ < d * q < E₀ * z` **with zero error**. -/
theorem oddHyperbolaRegimeII_eq_crossingCollar_buchstab
    {E₀ k : ℕ} (z : ℕ) (hE₀ : 1 ≤ E₀) (hk : 1 ≤ k) :
    oddHyperbolaRegimeII z E₀ k =
      -liouvilleSign k *
        ∑ dq ∈ regimeIICrossingPairs z E₀,
          if dq.1 * dq.2 ∣ k ∧
            (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ dq.1) dq.2, ¬ (r ∣ k))
          then (ArithmeticFunction.moebius dq.1 : ℤ)
          else 0 := by
  classical
  rw [oddHyperbolaRegimeII_eq_prefixShortModulus_moebius z hE₀ hk]
  congr 1
  unfold regimeIICrossingPairs
  let D_set := (smoothShortOddModuli z E₀).filter (fun d => E₀ / z < d)
  have hdisj_D :
      Set.PairwiseDisjoint (D_set : Set ℕ)
        (fun d => (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).image (fun q => (d, q))) := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.injEq _ _ _ _ ▸ heq).1.symm
  rw [Finset.sum_biUnion hdisj_D]
  refine Finset.sum_congr rfl fun d hd_mem => ?_
  have hinj : Set.InjOn (fun q : ℕ => (d, q))
      (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z : Set ℕ) :=
    fun _ _ _ _ h => (Prod.mk.injEq _ _ _ _ ▸ h).2
  rw [Finset.sum_image hinj]
  dsimp
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd_mem).1).1).1
  let P_div := (oddPrimesIoo (regimeIIPrefixCutoff E₀ d) z).filter (fun p => p ∣ k)
  by_cases hdk_ne : d ∣ k ∧ P_div.Nonempty
  · rcases hdk_ne with ⟨hdk, hP_ne⟩
    have hpos_cond : d ∣ k ∧ P_div.Nonempty := ⟨hdk, hP_ne⟩
    rw [if_true_eq _ hpos_cond]
    let q_min := P_div.min' hP_ne
    have hqm_mem : q_min ∈ P_div := Finset.min'_mem P_div hP_ne
    rcases Finset.mem_filter.mp hqm_mem with ⟨hqm_Ioo, hqm_dvd⟩
    symm
    rw [Finset.sum_eq_single q_min]
    · have hmp_lt : maxPrimeFac d < q_min :=
        (max_lt_iff.mp (Finset.mem_Ioo.mp (Finset.mem_filter.mp hqm_Ioo).1).1).1
      have hq_pr : Nat.Prime q_min := (Finset.mem_filter.mp hqm_Ioo).2.1
      have hcop_dq : Nat.Coprime d q_min := by
        rw [Nat.coprime_comm]
        exact hq_pr.coprime_iff_not_dvd.mpr fun hqd =>
          not_le_of_gt hmp_lt (le_maxPrimeFac_of_prime_dvd hd1 hq_pr hqd)
      have hdqm_dvd : d * q_min ∣ k := hcop_dq.mul_dvd_of_dvd_of_dvd hdk hqm_dvd
      have hno_below : ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q_min, ¬ (r ∣ k) := by
        intro r hr_mem hrk
        rcases Finset.mem_filter.mp hr_mem with ⟨hr_Ioo, hr_pr, hr_odd⟩
        rcases Finset.mem_Ioo.mp hr_Ioo with ⟨hP_lt_r, hr_lt_q⟩
        have hq_lt_z : q_min < z := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hqm_Ioo).1).2
        have hr_in : r ∈ P_div :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hP_lt_r, lt_trans hr_lt_q hq_lt_z⟩,
              hr_pr, hr_odd⟩, hrk⟩
        have := Finset.min'_le P_div r hr_in
        omega
      have hboth : d * q_min ∣ k ∧ ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q_min, ¬ (r ∣ k) :=
        ⟨hdqm_dvd, hno_below⟩
      rw [if_true_eq _ hboth]
    · intro q hq_Ioo hq_ne
      by_cases hdq_k : d * q ∣ k
      · have hqk : q ∣ k := dvd_trans (dvd_mul_left q d) hdq_k
        have hq_in : q ∈ P_div := Finset.mem_filter.mpr ⟨hq_Ioo, hqk⟩
        have hmin_lt_q : q_min < q :=
          lt_of_le_of_ne (Finset.min'_le P_div q hq_in) hq_ne.symm
        have hqm_below : q_min ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q := by
          rcases Finset.mem_filter.mp hqm_Ioo with ⟨hIoo_m, hpr_m, hodd_m⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hIoo_m).1, hmin_lt_q⟩, hpr_m, hodd_m⟩
        have hnot_both :
            ¬ (d * q ∣ k ∧ ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ k)) :=
          fun hb => hb.2 q_min hqm_below hqm_dvd
        rw [if_false_eq _ hnot_both]
      · have hnot_both :
            ¬ (d * q ∣ k ∧ ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ k)) :=
          fun hb => hdq_k hb.1
        rw [if_false_eq _ hnot_both]
    · intro hnot; exact absurd hqm_Ioo hnot
  · rw [if_false_eq _ hdk_ne]
    symm
    refine Finset.sum_eq_zero fun q hq_Ioo => ?_
    by_cases hdq_k : d * q ∣ k
    · exfalso
      apply hdk_ne
      exact ⟨dvd_trans (dvd_mul_right d q) hdq_k,
        ⟨q, Finset.mem_filter.mpr ⟨hq_Ioo, dvd_trans (dvd_mul_left q d) hdq_k⟩⟩⟩
    · have hnot_both :
          ¬ (d * q ∣ k ∧ ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ k)) :=
        fun hb => hdq_k hb.1
      rw [if_false_eq _ hnot_both]

/-! ### Part 3: Exact Fubini Quotient Collapse of `oddRegimeIIVonMangoldtSum` & Sub-BV `< N^{37/100}` Bound -/

/-- Filtered quotient range `m` for a crossing-collar pair `(d, q)` on `(D, N]`. -/
def crossingCollarQuotients (E₀ D N d q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((N + 2) / (d * q))).filter fun m =>
    D + 2 < d * q * m ∧ d * q * m ≤ N + 2 ∧
      ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ m)

/-- **Exact Crossing-Collar Quotient Identity for `oddRegimeIIVonMangoldtSum`**:
For all `1 ≤ E₀` and `z D N : ℕ`, `oddRegimeIIVonMangoldtSum z E₀ D N` collapses **with zero error**
onto short crossing moduli `(d, q) ∈ regimeIICrossingPairs z E₀` (`E₀ < d * q < E₀ * z`) with pure
sign `+λ(m)` (since `-λ(d * q * m) * μ(d) = +λ(m)`). -/
theorem oddRegimeIIVonMangoldtSum_eq_crossingCollar_quotientSum
    {E₀ : ℕ} (z D N : ℕ) (hE₀ : 1 ≤ E₀) :
    oddRegimeIIVonMangoldtSum z E₀ D N =
      ∑ dq ∈ regimeIICrossingPairs z E₀,
        ∑ m ∈ crossingCollarQuotients E₀ D N dq.1 dq.2,
          (liouvilleSign m : ℝ) *
            ((ArithmeticFunction.vonMangoldt (dq.1 * dq.2 * m - 2) : ℝ) /
              Real.log ((dq.1 * dq.2 * m - 2 : ℕ) : ℝ)) := by
  classical
  unfold oddRegimeIIVonMangoldtSum
  have hpt : ∀ n ∈ Finset.Ioc D N,
      ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
          (oddHyperbolaRegimeII z E₀ (n + 2) : ℝ) =
        ∑ dq ∈ regimeIICrossingPairs z E₀,
          if dq.1 * dq.2 ∣ (n + 2) ∧
            (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ dq.1) dq.2, ¬ (r ∣ (n + 2)))
          then
            -((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
              (liouvilleSign (n + 2) : ℝ) * (ArithmeticFunction.moebius dq.1 : ℝ)
          else 0 := by
    intro n _
    rw [oddHyperbolaRegimeII_eq_crossingCollar_buchstab z hE₀ (by omega : 1 ≤ n + 2)]
    push_cast
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dq _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨d, q⟩ hdq => ?_
  dsimp
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
    ⟨hd1, _, _, hq_pr, _, _, _, _, hsq_dq, _, hE_lt_dq, _⟩
  have hd_sq : Squarefree d := hsq_dq.squarefree_of_dvd (dvd_mul_right d q)
  have hdq_pos : 1 ≤ d * q := by omega
  rw [← Finset.sum_filter]
  -- Bijection `m ↦ d * q * m - 2` from `crossingCollarQuotients E₀ D N d q`:
  symm
  refine Finset.sum_bij (fun m _ => d * q * m - 2) ?_ ?_ ?_ ?_
  · intro m hm
    unfold crossingCollarQuotients at hm
    rcases Finset.mem_filter.mp hm with ⟨_, hDlt, hNle, hno_r⟩
    have hsub : d * q * m - 2 + 2 = d * q * m := Nat.sub_add_cancel (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [hsub]; exact dvd_mul_right (d * q) m
    · intro r hr hr_dvd
      rw [hsub] at hr_dvd
      rcases Finset.mem_filter.mp hr with ⟨hr_Ioo, hr_pr, _⟩
      rcases Finset.mem_Ioo.mp hr_Ioo with ⟨hP_lt_r, hr_lt_q⟩
      have hmp_lt_r : maxPrimeFac d < r := (max_lt_iff.mp hP_lt_r).1
      have hcop_rd : Nat.Coprime r d :=
        hr_pr.coprime_iff_not_dvd.mpr fun hrd =>
          not_le_of_gt hmp_lt_r (le_maxPrimeFac_of_prime_dvd hd1 hr_pr hrd)
      have hcop_rq : Nat.Coprime r q :=
        hr_pr.coprime_iff_not_dvd.mpr fun hrq => by
          have := ((Nat.dvd_prime hq_pr).mp hrq).resolve_left hr_pr.ne_one
          omega
      have hcop_rdq : Nat.Coprime r (d * q) := hcop_rd.mul_right hcop_rq
      exact hno_r r hr (hcop_rdq.dvd_of_dvd_mul_left hr_dvd)
  · intro m₁ hm₁ m₂ hm₂ heq
    unfold crossingCollarQuotients at hm₁ hm₂
    have h1 : D + 2 < d * q * m₁ := (Finset.mem_filter.mp hm₁).2.1
    have h2 : D + 2 < d * q * m₂ := (Finset.mem_filter.mp hm₂).2.1
    have hmul_eq : d * q * m₁ = d * q * m₂ := by omega
    exact mul_left_cancel₀ (by omega : d * q ≠ 0) hmul_eq
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_Ioc, ⟨m, hnm⟩, hno_r⟩
    rcases Finset.mem_Ioc.mp hn_Ioc with ⟨hDn, hnN⟩
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp at hnm
      · exact hp
    have hm_hi : m ≤ (N + 2) / (d * q) :=
      (Nat.le_div_iff_mul_le hdq_pos).mpr (by rw [mul_comm, ← hnm]; omega)
    refine ⟨m, ?_, by omega⟩
    unfold crossingCollarQuotients
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_hi⟩, by omega, by omega, ?_⟩
    intro r hr hrm
    exact hno_r r hr (hnm ▸ dvd_mul_of_dvd_right hrm (d * q))
  · intro m hm
    unfold crossingCollarQuotients at hm
    rcases Finset.mem_filter.mp hm with ⟨hm_Icc, hDlt, _, _⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_Icc).1
    have hsub : d * q * m - 2 + 2 = d * (q * m) := by
      rw [Nat.sub_add_cancel (by omega), mul_assoc]
    rw [hsub]
    have hqm_ne : q * m ≠ 0 := Nat.mul_ne_zero hq_pr.ne_zero (by omega)
    have hliouv : liouvilleSign (d * (q * m)) = -(ArithmeticFunction.moebius d : ℤ) * liouvilleSign m := by
      rw [liouvilleSign_mul (by omega) hqm_ne,
        liouvilleSign_prime_mul hq_pr (by omega),
        liouvilleSign_eq_moebius_of_squarefree hd1 hd_sq]
      ring
    have hmu_sq : (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius d : ℝ) = 1 := by
      have hcast : ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((ArithmeticFunction.moebius d : ℤ) : ℝ) = 1 := by
        rw [← liouvilleSign_eq_moebius_of_squarefree hd1 hd_sq, ← sq]
        exact liouvilleSign_cast_sq d
      simpa using hcast
    have hliouv_r : (liouvilleSign (d * (q * m)) : ℝ) =
        -(ArithmeticFunction.moebius d : ℝ) * (liouvilleSign m : ℝ) := by
      exact_mod_cast hliouv
    rw [hliouv_r]
    calc
      (liouvilleSign m : ℝ) *
          ((ArithmeticFunction.vonMangoldt (d * q * m - 2) : ℝ) /
            Real.log ((d * q * m - 2 : ℕ) : ℝ))
          = ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius d : ℝ)) *
              (liouvilleSign m : ℝ) *
              ((ArithmeticFunction.vonMangoldt (d * q * m - 2) : ℝ) /
                Real.log ((d * q * m - 2 : ℕ) : ℝ)) := by
            rw [hmu_sq, one_mul]
      _ = -((ArithmeticFunction.vonMangoldt (d * q * m - 2) : ℝ) /
            Real.log ((d * q * m - 2 : ℕ) : ℝ)) *
            (-(ArithmeticFunction.moebius d : ℝ) * (liouvilleSign m : ℝ)) *
            (ArithmeticFunction.moebius d : ℝ) := by ring

/-- **Sub-BV Crossing-Collar Modulus Upper Bound (`d * q < N^{37/100} < N^{1/2}`)**:
At the sub-BV window `(θ_E, β) = (10/100, 27/100)`, **every** crossing-collar modulus `(d, q)` in
Regime II eventually satisfies `((d * q : ℕ) : ℝ) < (N : ℝ) ^ (37 / 100 : ℝ)`. -/
theorem eventually_subBV_crossingCollar_modulus_lt_rpow37 :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ dq ∈ regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
        ((dq.1 * dq.2 : ℕ) : ℝ) < (N : ℝ) ^ (37 / 100 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
  intro ⟨d, q⟩ hdq
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlt_nat : d * q < R_scale (10 / 100) N * ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ :=
    (mem_regimeIICrossingPairs_modulus_bounds hdq).2.2.2.2.2.2.2.2.2.2.2
  have hcast_lt : ((d * q : ℕ) : ℝ) <
      ((R_scale (10 / 100) N : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hlt_nat
  have hE_le : ((R_scale (10 / 100) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
    R_scale_cast_le_rpow (by norm_num) hN1
  have hz_le : ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  calc
    ((d * q : ℕ) : ℝ)
        < ((R_scale (10 / 100) N : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := hcast_lt
    _ ≤ (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) :=
          mul_le_mul hE_le hz_le (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (37 / 100 : ℝ) := by
          rw [← Real.rpow_add hN_pos]
          congr 1; norm_num

end TruthMines.TwinPrimeParityBarrier
