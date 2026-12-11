import Mathlib.NumberTheory.Wilson
import TruthMines.BrocardRamanujanFactorialSquares.DabrowskiNonSquareLinearBound

/-!
# Full-Factorial CRT Ghost-Root Obstructions, Wilson–Euler Moving-Prime Sieve, and `n ≤ 1,000` Resolution

Why does `n! + A = m^2` admit an elementary linear cutoff `n < 2 A` for every non-square `A`, while
the classical **Brocard–Ramanujan Problem** (`n! + 1 = m^2`, H. Brocard 1876 / 1885; S. Ramanujan
1913; Erdős Problem #398) has remained open for `150` years?

This module establishes both the structural divisor-modular obstructions and the moving-prime
Wilson–Euler sieve in pure Lean 4 kernel arithmetic (zero `native_decide`):

1. **Exact Companion `n! = m^2 + 1` Solution and Coprime Prime-Power Split Characterization
   (`factorial_eq_sq_add_one_iff`, `brocard_iff_coprime_split_gap_one`,
   `prime_pow_unsplittable_of_brocard`)**:
   Resolves `n! = m^2 + 1` completely (`(n, m) ∈ {(1, 0), (2, 1)}` for `n ≥ 1`) and proves that for
   `n ≥ 4`, `∃ m, n! + 1 = m^2` holds if and only if `4 Y (Y + 1) = n!` (`2 ≤ Y`,
   `Nat.Coprime Y (Y + 1)`), forcing every odd prime power `p^e ∣ n!` and every `2`-adic power
   `2^e` (`2^{e+2} ∣ n!`) to divide `Y` alone or `Y + 1` alone without splitting.
2. **Full-Factorial CRT Ghost-Root Obstruction Against Congruences Modulo Divisors of `n!`
   (`exists_nontrivial_full_factorial_ghost_root`, `square_shift_local_solvable_all_moduli`)**:
   Proves that for **every** `n ≥ 5`, the full factorial congruence `4 Y (Y + 1) ≡ 0 (mod n!)` —
   and hence every congruence obtained by reducing `n! + 1 = m^2` modulo any divisor `d ∣ n!` (such
   as the `n`-smooth radical `∏_{p ≤ n} p ∣ n!` or `n!` itself) — **always** admits non-trivial CRT
   ghost roots `1 ≤ Y ≤ n! / 4 - 2` (equivalently `3 ≤ g ≤ n! - 2` with `g^2 % n! = 1`), and for
   every square shift `u^2` and finite modulus list `L`, `n! + u^2` is simultaneously a square
   modulo every `M ∈ L` once `n ≥ L.foldr max 0`.
   *Scope distinction (cf. Peixoto `arXiv:2606.23485v1`, eq. (2) and §7.2.1)*: this obstruction
   applies specifically to **pure modular reductions modulo divisors of `n!`**. By contrast:
   (a) exact archimedean factor-pair tests on `4 Y (Y + 1) = n!` (such as `brocard_iff_coprime_split_gap_one`
   and Peixoto's Algorithm 1, which tests complementary prime-power factors of `n! / 4` for
   difference `1`) reject ghost roots whose product is a strict multiple `t · n!` with `t ≥ 2` (for
   example, at `n = 6`, `Y = 35` satisfies `4 · 35 · 36 = 7 · 6! ≡ 0 (mod 6!)`, whereas `6! / 4 = 180`
   has no consecutive factor pair since `12 · 13 < 180 < 13 · 14`); and
   (b) congruences modulo primes `q > n` that do **not** divide `n!` — including primes `n < q ≤ p_n`
   dividing the first-`n`-primes primorial `p_n# = ∏_{i=1}^n p_i` of Peixoto eq. (2) (e.g. `11 ∣ p_6#`,
   where `6! + 1 = 721 ≡ 6 (mod 11)` is a quadratic nonresidue) as well as the moving primes
   `q = n + k` in Section 3 — can exclude `n` precisely because `q ∤ n!`.
3. **General Wilson–Euler Moving-Prime Exclusion Law, Wilson-Prime Lock, and Pure-Kernel
   `n ≤ 1,000` Brocard–Ramanujan Classification (`wilson_prime_lock_of_brocard`,
   `not_factorial_add_eq_sq_of_shifted_prime_euler`, `brocard_up_to_oneThousand_iff`)**:
   Proves via Wilson's theorem that `(n + 1).Prime ∧ n! + 1 = m^2 ⟹ (n + 1)^2 ∣ (n! + 1)` (the
   Wilson-prime lock), establishes the `O(k)` moving-prime Euler exclusion law at `q = n + k`, and
   certifies `{n ≤ 1000 | ∃ m, n! + 1 = m^2} = {4, 5, 7}` in pure Lean 4 kernel arithmetic without
   evaluating multi-thousand-digit factorials (`1000!` has `2,568` decimal digits).
-/

set_option autoImplicit false

namespace TruthMines.BrocardRamanujanFactorialSquares

/-! ## Section 1: Companion `n! = m^2 + 1` Resolution and Coprime Prime-Power Split -/

/-- **Complete Resolution of the Companion Factorial-Square Equation `n! = m^2 + 1`**:
For `n ≥ 1`, `n! = m^2 + 1` holds if and only if `(n, m) = (1, 0)` or `(n, m) = (2, 1)`. -/
theorem factorial_eq_sq_add_one_iff {n m : ℕ} (hn : 1 ≤ n) :
    n.factorial = m ^ 2 + 1 ↔ (n = 1 ∧ m = 0) ∨ (n = 2 ∧ m = 1) := by
  constructor
  · intro heq
    by_cases hn4 : 4 ≤ n
    · exfalso
      have h4_dvd : 4 ∣ n.factorial := Nat.dvd_factorial (by decide) hn4
      have hmod0 : (m ^ 2 + 1) % 4 = 0 := by
        rw [← heq]
        exact Nat.mod_eq_zero_of_dvd h4_dvd
      set r := m % 4
      have hr : r < 4 := Nat.mod_lt _ (by decide)
      have hrm : (m ^ 2 + 1) % 4 = (r ^ 2 + 1) % 4 := by
        rw [Nat.add_mod, Nat.pow_mod]
        simp [r]
      rw [hrm] at hmod0
      interval_cases r <;> omega
    · have hn_le3 : n ≤ 3 := by omega
      interval_cases n
      · simp [Nat.factorial] at heq
        exact Or.inl ⟨rfl, by nlinarith⟩
      · simp [Nat.factorial] at heq
        have hm1 : m = 1 := by nlinarith
        exact Or.inr ⟨rfl, hm1⟩
      · exfalso
        have h6 : (3 : ℕ).factorial = 6 := by decide
        rw [h6] at heq
        have hm_le : m ≤ 2 := by nlinarith
        interval_cases m <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Exact Coprime Consecutive-Factor Equivalence for Brocard–Ramanujan (`n ≥ 4`)**:
For every `n ≥ 4`, `∃ m, n! + 1 = m^2` holds if and only if there exists `Y ≥ 2` (necessarily
coprime to `Y + 1`) such that `4 * Y * (Y + 1) = n!`. -/
theorem brocard_iff_coprime_split_gap_one {n : ℕ} (hn : 4 ≤ n) :
    (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔
      ∃ Y : ℕ, 2 ≤ Y ∧ Nat.Coprime Y (Y + 1) ∧ 4 * Y * (Y + 1) = n.factorial := by
  constructor
  · rintro ⟨m, hm⟩
    have h4_dvd : 4 ∣ n.factorial := Nat.dvd_factorial (by decide) hn
    have hm_odd : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exfalso
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
        rcases h4_dvd with ⟨q, hq⟩
        have : 4 * q + 1 = 4 * t ^ 2 := by rw [← hq, hm]; ring
        omega
      · exact h1
    set Y := m / 2
    have hm_eq : m = 2 * Y + 1 := by omega
    have hfact_ge : 24 ≤ n.factorial := by
      have : (4 : ℕ).factorial ≤ n.factorial := Nat.factorial_le hn
      simpa [Nat.factorial] using this
    have hY_ge2 : 2 ≤ Y := by
      rw [hm_eq] at hm
      nlinarith
    have hcop : Nat.Coprime Y (Y + 1) := by simp
    refine ⟨Y, hY_ge2, hcop, ?_⟩
    rw [hm_eq] at hm
    nlinarith
  · rintro ⟨Y, _, _, hY⟩
    refine ⟨2 * Y + 1, ?_⟩
    linarith [hY, show (2 * Y + 1) ^ 2 = 4 * Y * (Y + 1) + 1 by ring]

/-- **Prime-Power Unsplittability Across Brocard–Ramanujan Consecutive Factors**:
Whenever `4 * Y * (Y + 1) = n!`, every odd prime power `p^e ∣ n!` divides `Y` alone or `Y + 1`
alone, and every `2`-adic power `2^{e + 2} ∣ n!` forces `2^e ∣ Y ∨ 2^e ∣ (Y + 1)`. -/
theorem prime_pow_unsplittable_of_brocard {n Y : ℕ}
    (heq : 4 * Y * (Y + 1) = n.factorial) :
    (∀ p e : ℕ, p.Prime → p % 2 = 1 → p ^ e ∣ n.factorial → (p ^ e ∣ Y ∨ p ^ e ∣ Y + 1)) ∧
    (∀ e : ℕ, 2 ^ (e + 2) ∣ n.factorial → (2 ^ e ∣ Y ∨ 2 ^ e ∣ Y + 1)) := by
  have hcopY : Nat.Coprime Y (Y + 1) := by simp
  constructor
  · intro p e hp hp_odd hdvd
    rcases e with _ | d
    · exact Or.inl (one_dvd Y)
    · have hcop_p4 : Nat.Coprime (p ^ (d + 1)) 4 := by
        have hc2 : Nat.Coprime p 2 := by
          refine (hp.coprime_iff_not_dvd).mpr ?_
          intro hd2
          have := Nat.le_of_dvd (by decide) hd2
          have := hp.two_le
          omega
        simpa using (hc2.mul_right hc2).pow_left (d + 1)
      have hdvd_prod : p ^ (d + 1) ∣ 4 * (Y * (Y + 1)) := by
        have : 4 * (Y * (Y + 1)) = n.factorial := by linarith [heq]
        rwa [this]
      have hdvd_YY1 : p ^ (d + 1) ∣ Y * (Y + 1) := hcop_p4.dvd_of_dvd_mul_left hdvd_prod
      have hp_dvd : p ∣ Y * (Y + 1) := dvd_trans ⟨p ^ d, by ring⟩ hdvd_YY1
      rcases hp.dvd_mul.mp hp_dvd with hpY | hpY1
      · left
        have hc_pY1 : Nat.Coprime p (Y + 1) := by
          refine (hp.coprime_iff_not_dvd).mpr fun hd => ?_
          have h1 : p ∣ Nat.gcd Y (Y + 1) := Nat.dvd_gcd hpY hd
          rw [hcopY] at h1
          exact absurd (Nat.le_of_dvd (by decide) h1) (by linarith [hp.two_le])
        exact (hc_pY1.pow_left (d + 1)).dvd_of_dvd_mul_right hdvd_YY1
      · right
        have hc_pY : Nat.Coprime p Y := by
          refine (hp.coprime_iff_not_dvd).mpr fun hd => ?_
          have h1 : p ∣ Nat.gcd Y (Y + 1) := Nat.dvd_gcd hd hpY1
          rw [hcopY] at h1
          exact absurd (Nat.le_of_dvd (by decide) h1) (by linarith [hp.two_le])
        exact (hc_pY.pow_left (d + 1)).dvd_of_dvd_mul_left hdvd_YY1
  · intro e hdvd
    have h4_dvd : 4 * 2 ^ e ∣ 4 * (Y * (Y + 1)) := by
      have hlhs : 4 * 2 ^ e = 2 ^ (e + 2) := by rw [pow_add]; ring
      have hrhs : 4 * (Y * (Y + 1)) = n.factorial := by linarith [heq]
      rw [hlhs, hrhs]
      exact hdvd
    have hdvd_YY1 : 2 ^ e ∣ Y * (Y + 1) :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h4_dvd
    rcases Nat.mod_two_eq_zero_or_one Y with hY_even | hY_odd
    · left
      have hc2_Y1 : Nat.Coprime 2 (Y + 1) := by
        refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
        rintro ⟨w, hw⟩
        omega
      exact (hc2_Y1.pow_left e).dvd_of_dvd_mul_right hdvd_YY1
    · right
      have hc2_Y : Nat.Coprime 2 Y := by
        refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
        rintro ⟨w, hw⟩
        omega
      exact (hc2_Y.pow_left e).dvd_of_dvd_mul_left hdvd_YY1

/-! ## Section 2: Full-Factorial CRT Ghost-Root Obstruction and Fixed-Moduli Local Solvability -/

/-- **Full-Factorial CRT Ghost-Root Obstruction Modulo Divisors of `n!` (`n ≥ 5`)**:
For **every** `n ≥ 5`, the full factorial congruence `4 * Y * (Y + 1) ≡ 0 (mod n!)` admits a
genuinely non-trivial ghost root `Y` (`1 ≤ Y ∧ Y + 2 ≤ n! / 4`, i.e. `Y ≢ 0, -1 mod (n! / 4)`)
whose odd lift `g = 2 Y + 1` satisfies `3 ≤ g`, `g + 2 ≤ n!`, and `(g ^ 2) % n! = 1`.
Consequently, **no** congruence obtained solely by reducing `n! + 1 = m^2` modulo a divisor `d ∣ n!`
(such as the `n`-smooth radical `∏_{p ≤ n} p ∣ n!` or `n!` itself) can rule out `n ≥ 5`; excluding
`n ≥ 5` requires either an archimedean / exact-product condition (`4 Y (Y + 1) = n!`, as in
Peixoto's Algorithm 1, `arXiv:2606.23485v1` §7.2.1) or external moduli `q ∤ n!` (such as primes
`q > n`, including primes `n < q ≤ p_n` dividing the first-`n`-primes primorial `p_n#` of Peixoto
eq. (2), or the moving primes `q = n + k` in Section 3). -/
theorem exists_nontrivial_full_factorial_ghost_root {n : ℕ} (hn : 5 ≤ n) :
    ∃ Y : ℕ, 1 ≤ Y ∧ Y + 2 ≤ n.factorial / 4 ∧
      n.factorial ∣ 4 * Y * (Y + 1) ∧
      3 ≤ 2 * Y + 1 ∧ (2 * Y + 1) + 2 ≤ n.factorial ∧
      ((2 * Y + 1) ^ 2) % n.factorial = 1 := by
  have h120_dvd : 120 ∣ n.factorial := by
    have h5 : (5 : ℕ).factorial = 120 := by decide
    rw [← h5]
    exact Nat.factorial_dvd_factorial hn
  rcases h120_dvd with ⟨w, hw_fact⟩
  set Q := n.factorial / 4
  have hQ_eq4 : 4 * Q = n.factorial := by dsimp [Q]; omega
  have hQ_30 : Q = 30 * w := by omega
  have hw_pos : 1 ≤ w := by
    have : 0 < n.factorial := Nat.factorial_pos n
    omega
  have h3_dvd_Q : 3 ∣ Q := ⟨10 * w, by omega⟩
  have h5_dvd_Q : 5 ∣ Q := ⟨6 * w, by omega⟩
  rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : Q ≠ 0) 3 (by decide) with
    ⟨r, Q', hnot3_Q', hQ_split⟩
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp at hQ_split
      rw [hQ_split] at h3_dvd_Q
      exact False.elim (hnot3_Q' h3_dvd_Q)
    · exact hpos
  have h3r_ge3 : 3 ≤ 3 ^ r := by
    calc
      3 = 3 ^ 1 := by simp
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr_pos
  have hcop_3_Q' : Nat.Coprime 3 Q' := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3_Q'
  have hcop_3r_Q' : Nat.Coprime (3 ^ r) Q' := hcop_3_Q'.pow_left r
  have h5_dvd_Q' : 5 ∣ Q' := by
    have hc5_3r : Nat.Coprime 5 (3 ^ r) := by
      have hc53 : Nat.Coprime 5 3 := by decide
      exact hc53.pow_right r
    rw [hQ_split] at h5_dvd_Q
    exact hc5_3r.dvd_of_dvd_mul_left h5_dvd_Q
  have hQ'_pos : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with rfl | hpos
    · simp at hQ_split; omega
    · exact hpos
  have hQ'_ge5 : 5 ≤ Q' := Nat.le_of_dvd hQ'_pos h5_dvd_Q'
  let crt := Nat.chineseRemainder hcop_3r_Q' 0 (Q' - 1)
  set Y := crt.val % Q
  have hY_lt_Q : Y < Q := Nat.mod_lt _ (by omega)
  have hY_mod_3r : Y % (3 ^ r) = 0 := by
    have h1 : Y % (3 ^ r) = crt.val % (3 ^ r) := by
      dsimp [Y]
      rw [hQ_split]
      exact Nat.mod_mul_right_mod crt.val (3 ^ r) Q'
    rw [h1, crt.property.1]
    simp
  have hY_mod_Q' : Y % Q' = Q' - 1 := by
    have h1 : Y % Q' = crt.val % Q' := by
      dsimp [Y]
      rw [hQ_split]
      exact Nat.mod_mul_left_mod crt.val (3 ^ r) Q'
    rw [h1, crt.property.2, Nat.mod_eq_of_lt (by omega)]
  have hY_pos : 1 ≤ Y := by
    rcases Nat.eq_zero_or_pos Y with h0 | hpos
    · rw [h0] at hY_mod_Q'
      simp at hY_mod_Q'
      omega
    · exact hpos
  have h3r_dvd_Y : 3 ^ r ∣ Y := Nat.dvd_of_mod_eq_zero hY_mod_3r
  have hQ'_dvd_Y1 : Q' ∣ Y + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (Y + 1) % Q' = ((Y % Q') + (1 % Q')) % Q' := Nat.add_mod Y 1 Q'
    rw [h1, hY_mod_Q', Nat.mod_eq_of_lt (by omega : 1 < Q')]
    have hsub : Q' - 1 + 1 = Q' := by omega
    rw [hsub, Nat.mod_self]
  have hY_ne_Qm1 : Y ≠ Q - 1 := by
    intro hQm1
    have hY1_eq : Y + 1 = Q := by omega
    have h3r_Y1 : 3 ^ r ∣ Y + 1 := by
      rw [hY1_eq, hQ_split]
      exact dvd_mul_right (3 ^ r) Q'
    have h3r_1 : 3 ^ r ∣ (Y + 1) - Y := Nat.dvd_sub h3r_Y1 h3r_dvd_Y
    have : 3 ^ r ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using h3r_1)
    omega
  have hY_upper : Y + 2 ≤ Q := by omega
  have hQ_dvd_YY1 : Q ∣ Y * (Y + 1) := by
    rcases h3r_dvd_Y with ⟨a, ha⟩
    rcases hQ'_dvd_Y1 with ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [hb, ha, hQ_split]
    ring
  have hfact_dvd : n.factorial ∣ 4 * Y * (Y + 1) := by
    rcases hQ_dvd_YY1 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc
      4 * Y * (Y + 1) = 4 * (Y * (Y + 1)) := by ring
      _ = 4 * (Q * t) := by rw [ht]
      _ = (4 * Q) * t := by ring
      _ = n.factorial * t := by rw [hQ_eq4]
  refine ⟨Y, hY_pos, hY_upper, hfact_dvd, by omega, by omega, ?_⟩
  rcases hfact_dvd with ⟨t, ht⟩
  have hsq_eq : (2 * Y + 1) ^ 2 = 1 + n.factorial * t := by
    calc
      (2 * Y + 1) ^ 2 = 1 + 4 * Y * (Y + 1) := by ring
      _ = 1 + n.factorial * t := by rw [ht]
  have hfact_gt1 : 1 < n.factorial := by omega
  rw [hsq_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfact_gt1]

/-- **Universal Fixed-Moduli Local Solvability for All Square Shifts `n! + u^2`**:
For every square shift `u^2`, every finite list of positive moduli `L : List ℕ`, and every
`n ≥ L.foldr max 0`, `n! + u^2` is simultaneously a quadratic residue modulo every `M ∈ L`. -/
theorem square_shift_local_solvable_all_moduli (u : ℕ) (L : List ℕ)
    {n : ℕ} (hn : L.foldr max 0 ≤ n) :
    ∀ M ∈ L, 1 ≤ M → ∃ x : ℕ, (n.factorial + u ^ 2) % M = (x ^ 2) % M := by
  have hle_max : ∀ {M : ℕ} {S : List ℕ}, M ∈ S → M ≤ S.foldr max 0 := by
    intro M S
    induction S with
    | nil => simp
    | cons a as ih =>
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact le_max_left M _
        · exact le_trans (ih htail) (le_max_right a _)
  intro M hmem hM1
  have hM_le_n : M ≤ n := le_trans (hle_max hmem) hn
  rcases Nat.dvd_factorial hM1 hM_le_n with ⟨q, hq⟩
  refine ⟨u, ?_⟩
  rw [hq, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right]

/-! ## Section 3: Wilson–Euler Moving-Prime Sieve, Wilson-Prime Lock, and `n ≤ 1,000` Resolution -/

private theorem wilson_factorial_step_zmod {q : ℕ} :
    ∀ {j : ℕ}, j < q →
      ((-1 : ZMod q) ^ j * (j.factorial : ZMod q) * ((q - 1 - j).factorial : ZMod q) =
        ((q - 1).factorial : ZMod q))
  | 0, _ => by simp
  | j + 1, hj1 => by
      have hj : j < q := by omega
      have hstep : q - 1 - j = (q - 1 - (j + 1)) + 1 := by omega
      have hfact_sub : ((q - 1 - j).factorial : ZMod q) =
          ((q - 1 - j : ℕ) : ZMod q) * ((q - 1 - (j + 1)).factorial : ZMod q) := by
        conv_lhs => rw [hstep, Nat.factorial_succ]
        rw [← hstep]
        push_cast
        rfl
      have hneg_cast : ((q - 1 - j : ℕ) : ZMod q) = -((j + 1 : ℕ) : ZMod q) := by
        have hsum_nat : (q - 1 - j) + (j + 1) = q := by omega
        have hsum_zmod : ((q - 1 - j : ℕ) : ZMod q) + ((j + 1 : ℕ) : ZMod q) = 0 := by
          have h1 : (((q - 1 - j) + (j + 1) : ℕ) : ZMod q) = (q : ZMod q) :=
            congrArg (fun x : ℕ => (x : ZMod q)) hsum_nat
          rw [ZMod.natCast_self] at h1
          push_cast at h1 ⊢
          exact h1
        exact eq_neg_of_add_eq_zero_left hsum_zmod
      have hfact_j : (((j + 1).factorial : ℕ) : ZMod q) =
          ((j + 1 : ℕ) : ZMod q) * (j.factorial : ZMod q) := by
        rw [Nat.factorial_succ]
        push_cast
        rfl
      rw [← wilson_factorial_step_zmod hj, hfact_sub, hneg_cast, pow_succ, hfact_j]
      ring

/-- **Shifted Wilson Factorial Identity Modulo Any Prime `q = n + k` (`1 ≤ k < q`)**:
In `ZMod q`, `((k - 1)! : ZMod q) * (n! : ZMod q) = (-1) ^ k`. -/
theorem wilson_shifted_factorial_zmod {n k q : ℕ}
    (hq : q.Prime) (hq_eq : q = n + k) (hk1 : 1 ≤ k) (hk_lt : k < q) :
    (((k - 1).factorial : ℕ) : ZMod q) * (n.factorial : ZMod q) = (-1 : ZMod q) ^ k := by
  have : Fact q.Prime := ⟨hq⟩
  have hj_lt : k - 1 < q := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk_lt
  have hsub_n : q - 1 - (k - 1) = n := by omega
  have hstep := wilson_factorial_step_zmod (q := q) hj_lt
  rw [hsub_n, ZMod.wilsons_lemma] at hstep
  have hpow_sq : (-1 : ZMod q) ^ (k - 1) * (-1 : ZMod q) ^ (k - 1) = 1 := by
    rw [← pow_add]
    have heven : ∃ t : ℕ, (k - 1) + (k - 1) = 2 * t := ⟨k - 1, by omega⟩
    rcases heven with ⟨t, ht⟩
    rw [ht, pow_mul]
    simp
  have hpow_k : (-1 : ZMod q) ^ (k - 1) * (-1 : ZMod q) = (-1 : ZMod q) ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  calc
    (((k - 1).factorial : ℕ) : ZMod q) * (n.factorial : ZMod q)
        = ((-1 : ZMod q) ^ (k - 1) * (-1 : ZMod q) ^ (k - 1)) *
            (((k - 1).factorial : ℕ) : ZMod q) * (n.factorial : ZMod q) := by
          rw [hpow_sq, one_mul]
    _ = (-1 : ZMod q) ^ (k - 1) *
          ((-1 : ZMod q) ^ (k - 1) * (((k - 1).factorial : ℕ) : ZMod q) *
            (n.factorial : ZMod q)) := by ring
    _ = (-1 : ZMod q) ^ (k - 1) * (-1 : ZMod q) := by rw [hstep]
    _ = (-1 : ZMod q) ^ k := hpow_k

/-- **The Wilson-Prime Lock on Brocard–Ramanujan (`k = 1`)**:
Whenever `n + 1` is prime and `n! + 1 = m^2`, `(n + 1)^2` must divide `n! + 1` (i.e. `n + 1` must
be a **Wilson prime**, explaining `(n, m) = (4, 5)` via the Wilson prime `5` and unconditionally
excluding every `n` for which `n + 1` is a non-Wilson prime). -/
theorem wilson_prime_lock_of_brocard {n m : ℕ}
    (hp : (n + 1).Prime) (heq : n.factorial + 1 = m ^ 2) :
    (n + 1) ^ 2 ∣ n.factorial + 1 := by
  have hn_pos : 1 < n + 1 := hp.one_lt
  have hw := wilson_shifted_factorial_zmod hp rfl le_rfl hn_pos
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one] at hw
  have hzero : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    push_cast
    rw [hw]
    ring
  have hdvd_sum : (n + 1) ∣ n.factorial + 1 :=
    (ZMod.natCast_eq_zero_iff (n.factorial + 1) (n + 1)).mp hzero
  have hdvd_m2 : (n + 1) ∣ m * m := by
    rw [← sq, ← heq]
    exact hdvd_sum
  have hdvd_m : (n + 1) ∣ m := by
    rcases hp.dvd_mul.mp hdvd_m2 with hm | hm <;> exact hm
  rcases hdvd_m with ⟨w, rfl⟩
  rw [heq]
  exact ⟨w ^ 2, by ring⟩

/-- **General Wilson–Euler Moving-Prime Exclusion Law**:
Let `q = n + k` (`1 ≤ k < q`) be an odd prime. If
`((((k - 1)! : ZMod q) * ((A : ZMod q) * ((k - 1)! : ZMod q) + (-1) ^ k)) ^ ((q - 1) / 2)) = -1`
in `ZMod q`, then `n! + A = m^2` has **no** solution `m : ℕ`. -/
theorem not_factorial_add_eq_sq_of_shifted_prime_euler {n k A q : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (hq_eq : q = n + k)
    (hk1 : 1 ≤ k) (hk_lt : k < q)
    (heuler :
      ((((k - 1).factorial : ℕ) : ZMod q) *
        ((A : ZMod q) * (((k - 1).factorial : ℕ) : ZMod q) + (-1 : ZMod q) ^ k)) ^
          ((q - 1) / 2) = -1) :
    ¬ ∃ m : ℕ, n.factorial + A = m ^ 2 := by
  rintro ⟨m, hm⟩
  have : Fact q.Prime := ⟨hq⟩
  have hq_ge3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hw := wilson_shifted_factorial_zmod hq hq_eq hk1 hk_lt
  set F : ZMod q := (((k - 1).factorial : ℕ) : ZMod q)
  set y : ZMod q := F * (m : ZMod q)
  set z : ZMod q := F * ((A : ZMod q) * F + (-1 : ZMod q) ^ k)
  have hz_eq_sq : z = y ^ 2 := by
    have hm_cast : (n.factorial : ZMod q) + (A : ZMod q) = (m : ZMod q) ^ 2 := by
      have h1 : ((n.factorial + A : ℕ) : ZMod q) = ((m ^ 2 : ℕ) : ZMod q) :=
        congrArg (fun x : ℕ => (x : ZMod q)) hm
      push_cast at h1
      exact h1
    calc
      z = F * ((A : ZMod q) * F + F * (n.factorial : ZMod q)) := by
        dsimp [z, F]; rw [hw]
      _ = F ^ 2 * ((n.factorial : ZMod q) + (A : ZMod q)) := by ring
      _ = F ^ 2 * (m : ZMod q) ^ 2 := by rw [hm_cast]
      _ = y ^ 2 := by dsimp [y]; ring
  have htwo_ne0 : ((2 : ℕ) : ZMod q) ≠ 0 := by
    intro h20
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hneg1_ne0 : (-1 : ZMod q) ≠ 0 := by
    intro h
    exact one_ne_zero (neg_eq_zero.mp h)
  have hy_ne0 : y ≠ 0 := by
    intro hy0
    rw [hz_eq_sq, hy0, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by omega : (q - 1) / 2 ≠ 0)] at heuler
    exact hneg1_ne0 heuler.symm
  have hpow_one : z ^ ((q - 1) / 2) = 1 := by
    rw [hz_eq_sq, ← pow_mul]
    have hmul_eq : 2 * ((q - 1) / 2) = q - 1 := by omega
    rw [hmul_eq]
    exact ZMod.pow_card_sub_one_eq_one hy_ne0
  have h1_eq_neg1 : (1 : ZMod q) = -1 := hpow_one.symm.trans heuler
  have h2_eq0 : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination h1_eq_neg1
  exact htwo_ne0 h2_eq0

/-! ### Fast Verified Kernel Evaluators for `n ≤ 1,000` -/

private def modFact (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | 1 => 1 % q
  | j + 2 => (((j + 2) * (j + 1)) % q * modFact q j) % q

private theorem modFact_cast_zmod (q : ℕ) :
    ∀ j : ℕ, ((modFact q j : ℕ) : ZMod q) = (j.factorial : ZMod q)
  | 0 => by simp [modFact]
  | 1 => by simp [modFact]
  | j + 2 => by
      dsimp [modFact]
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
        modFact_cast_zmod q j, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring

private def modPowFuel (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, e =>
      if e == 0 then 1
      else
        let half := modPowFuel q fuel ((b * b) % q) (e / 2)
        if e % 2 == 1 then (b * half) % q else half

private theorem modPowFuel_cast_zmod (q : ℕ) :
    ∀ (fuel b e : ℕ), e < 2 ^ fuel →
      ((modPowFuel q fuel b e : ℕ) : ZMod q) = (b : ZMod q) ^ e
  | 0, b, e, hlt => by
      have he0 : e = 0 := by simpa using hlt
      subst he0
      simp [modPowFuel]
  | fuel + 1, b, e, hlt => by
      unfold modPowFuel
      by_cases he0 : (e == 0) = true
      · simp only [he0, ↓reduceIte]
        have : e = 0 := beq_iff_eq.mp he0
        subst this
        simp
      · have he0f : (e == 0) = false := Bool.eq_false_iff.mpr he0
        rw [he0f]
        dsimp
        have he_half_lt : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        have hih := modPowFuel_cast_zmod q fuel ((b * b) % q) (e / 2) he_half_lt
        have hbb : (((b * b) % q : ℕ) : ZMod q) = (b : ZMod q) ^ 2 := by
          rw [ZMod.natCast_mod, Nat.cast_mul, sq]
        rw [hbb, ← pow_mul] at hih
        by_cases hodd : (e % 2 == 1) = true
        · simp only [hodd, ↓reduceIte]
          rw [ZMod.natCast_mod, Nat.cast_mul, hih]
          have he_odd : e % 2 = 1 := beq_iff_eq.mp hodd
          have he_decomp : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [he_decomp, pow_succ']
        · have hoddf : (e % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
          rw [hoddf]
          dsimp
          rw [hih]
          have he_even : e % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
            · exact h0
            · exact False.elim (hodd (beq_iff_eq.mpr h1))
          have he_decomp : e = 2 * (e / 2) := by omega
          conv_rhs => rw [he_decomp]

private def noOddDivisorFuel (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
      if q < d * d then true
      else (q % d != 0) && noOddDivisorFuel q fuel (d + 2)

private theorem noOddDivisorFuel_sound {q : ℕ} :
    ∀ {fuel d : ℕ}, d % 2 = 1 → noOddDivisorFuel q fuel d = true →
      ∀ (m : ℕ), d ≤ m → m % 2 = 1 → m * m ≤ q → q % m ≠ 0
  | 0, _, _, h => by simp [noOddDivisorFuel] at h
  | fuel + 1, d, _hd_odd, hchk => by
      intro m hdm hm_odd hmsq
      unfold noOddDivisorFuel at hchk
      by_cases hlt : q < d * d
      · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
        omega
      · simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
        rcases eq_or_lt_of_le hdm with rfl | hgt
        · exact hchk.1
        · have hge2 : d + 2 ≤ m := by omega
          exact noOddDivisorFuel_sound (by omega) hchk.2 m hge2 hm_odd hmsq

private def isOddPrimeSmall (q : ℕ) : Bool :=
  decide (3 ≤ q) && (q % 2 == 1) && noOddDivisorFuel q 25 3

private theorem isOddPrimeSmall_sound {q : ℕ} (h : isOddPrimeSmall q = true) :
    q.Prime ∧ q % 2 = 1 := by
  simp only [isOddPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hq3, hq_odd⟩, hnodiv⟩
  refine ⟨?_, hq_odd⟩
  by_contra hnot_p
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd q with ⟨w, hqw⟩
  change q = p * w at hqw
  have hw_pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hqw; omega
    · exact hpos
  have hw_ne1 : w ≠ 1 := by
    rintro rfl
    rw [Nat.mul_one] at hqw
    exact hnot_p (hqw ▸ hp)
  have hp_le_w : p ≤ w :=
    Nat.minFac_le_of_dvd (by omega : 2 ≤ w) ⟨p, by rw [Nat.mul_comm]; exact hqw⟩
  have hpsq : p * p ≤ q := by
    rw [hqw]
    exact Nat.mul_le_mul_left p hp_le_w
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with hp2 | hodd
    · exfalso
      rw [hp2] at hqw
      omega
    · exact hodd
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hne0 := noOddDivisorFuel_sound (by decide : 3 % 2 = 1) hnodiv p hp_ge3 hp_odd hpsq
  exact hne0 (by rw [hqw, Nat.mul_mod_right])

private def brocardEulerVal (q k : ℕ) : ℕ :=
  let f := modFact q (k - 1)
  let rhs := if k % 2 == 0 then (f + 1) % q else (f + q - 1) % q
  (f * rhs) % q

private def checkBrocardShift (n k : ℕ) : Bool :=
  let q := n + k
  decide (2 ≤ k) && decide (k < q) && decide ((q - 1) / 2 < 2 ^ 12) &&
    isOddPrimeSmall q &&
    (modPowFuel q 12 (brocardEulerVal q k) ((q - 1) / 2) == q - 1)

private theorem not_brocard_of_checkBrocardShift {n k : ℕ}
    (h : checkBrocardShift n k = true) :
    ¬ ∃ m : ℕ, n.factorial + 1 = m ^ 2 := by
  dsimp [checkBrocardShift] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hk2, hk_lt⟩, hexp_lt⟩, hprime_b⟩, hpow_eq⟩
  rcases isOddPrimeSmall_sound hprime_b with ⟨hq, hq_odd⟩
  set q := n + k
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  apply not_factorial_add_eq_sq_of_shifted_prime_euler hq hq_odd rfl (by omega) hk_lt
  set f := modFact q (k - 1)
  set rhs := if k % 2 == 0 then (f + 1) % q else (f + q - 1) % q
  have hf_zmod : (f : ZMod q) = (((k - 1).factorial : ℕ) : ZMod q) := modFact_cast_zmod q (k - 1)
  have hrhs_zmod :
      (rhs : ZMod q) = (1 : ZMod q) * (((k - 1).factorial : ℕ) : ZMod q) + (-1 : ZMod q) ^ k := by
    dsimp [rhs]
    by_cases hk_even : (k % 2 == 0) = true
    · simp only [hk_even, ↓reduceIte]
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, hf_zmod, one_mul]
      rcases Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hk_even) with ⟨t, rfl⟩
      rw [pow_mul]
      simp
    · have hk_even_f : (k % 2 == 0) = false := Bool.eq_false_iff.mpr hk_even
      rw [hk_even_f]
      dsimp
      rw [ZMod.natCast_mod]
      have hsub_eq : ((f + q - 1 : ℕ) : ZMod q) = (f : ZMod q) - 1 := by
        have h1 : (f + q - 1) + 1 = f + q := by omega
        have h2 : ((f + q - 1 : ℕ) : ZMod q) + 1 = (f : ZMod q) + (q : ZMod q) := by
          have := congrArg (fun x : ℕ => (x : ZMod q)) h1
          push_cast at this
          exact this
        rw [ZMod.natCast_self, add_zero] at h2
        exact eq_sub_of_add_eq h2
      rw [hsub_eq, hf_zmod, one_mul]
      have hk_odd : k % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · exact False.elim (hk_even (beq_iff_eq.mpr h0))
        · exact h1
      have hk_decomp : k = 2 * (k / 2) + 1 := by omega
      have hneg_k : (-1 : ZMod q) ^ k = -1 := by
        rw [hk_decomp, pow_succ, pow_mul]
        simp
      rw [hneg_k]
      ring
  have hval_zmod :
      ((brocardEulerVal q k : ℕ) : ZMod q) =
        (((k - 1).factorial : ℕ) : ZMod q) *
          ((1 : ZMod q) * (((k - 1).factorial : ℕ) : ZMod q) + (-1 : ZMod q) ^ k) := by
    dsimp [brocardEulerVal]
    change (((f * rhs) % q : ℕ) : ZMod q) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, hf_zmod, hrhs_zmod]
  have hpow_zmod := modPowFuel_cast_zmod q 12 (brocardEulerVal q k) ((q - 1) / 2) hexp_lt
  rw [hpow_eq] at hpow_zmod
  have hqm1_zmod : ((q - 1 : ℕ) : ZMod q) = -1 := by
    have h1 : (q - 1) + 1 = q := by omega
    have h2 : ((q - 1 : ℕ) : ZMod q) + 1 = (q : ZMod q) := by
      have := congrArg (fun x : ℕ => (x : ZMod q)) h1
      push_cast at this
      exact this
    rw [ZMod.natCast_self] at h2
    exact eq_neg_of_add_eq_zero_left h2
  rw [hqm1_zmod, hval_zmod] at hpow_zmod
  simpa using hpow_zmod.symm

private def checkBrocardShiftFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks => checkBrocardShift n k && checkBrocardShiftFrom (n + 1) ks

private theorem lookup_brocardShiftFrom :
    ∀ {start : ℕ} {ks : List ℕ},
      checkBrocardShiftFrom start ks = true →
      ∀ {n : ℕ}, start ≤ n → n < start + ks.length →
      ∃ k : ℕ, checkBrocardShift n k = true
  | _, [], _, _, _, hlt => by simp at hlt; omega
  | start, k :: ks, hchk, n, hlo, hhi => by
      simp only [checkBrocardShiftFrom, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact ⟨k, hchk.1⟩
      · exact lookup_brocardShiftFrom hchk.2 (Nat.succ_le_of_lt hgt)
          (by simp at hhi; omega)

private def brocardShiftChunkAlpha : List ℕ := [
  3, 2, 3, 2, 17, 10, 17, 22, 3, 2, 13, 4, 9, 10, 15, 36, 7, 6, 3, 2,
  15, 8, 7, 10, 9, 4, 3, 2, 5, 6, 15, 4, 3, 2, 5, 18, 9, 8, 25, 6,
  5, 18, 3, 2, 7, 6, 13, 4, 3, 2, 3, 2, 7, 6, 27, 4, 3, 2, 5, 4,
  11, 4, 13, 8, 11, 6, 5, 8, 21, 12, 5, 4, 3, 2, 7, 6, 13, 18, 15, 14,
  13, 12, 11, 6, 5, 4, 7, 8, 11, 4, 3, 2, 39, 12, 5, 6, 3, 2, 3, 2
]

private def brocardShiftChunkBeta : List ℕ := [
  19, 4, 27, 20, 15, 14, 25, 36, 15, 14, 19, 30, 7, 10, 9, 14, 15, 6, 11, 4,
  3, 2, 7, 18, 25, 4, 5, 16, 3, 2, 13, 34, 11, 22, 9, 8, 5, 6, 3, 2,
  9, 14, 23, 42, 11, 10, 3, 2, 17, 6, 5, 4, 3, 2, 5, 10, 9, 16, 13, 6,
  13, 4, 3, 2, 21, 6, 19, 6, 3, 2, 3, 2, 13, 10, 9, 8, 7, 8, 13, 4,
  9, 8, 21, 6, 31, 6, 3, 2, 31, 14, 13, 40, 11, 22, 9, 8, 7, 22, 5, 4
]

private def brocardShiftChunkGamma : List ℕ := [
  3, 2, 13, 18, 15, 10, 9, 8, 7, 10, 9, 4, 13, 8, 5, 4, 3, 2, 3, 2,
  5, 4, 21, 8, 9, 8, 5, 4, 5, 4, 13, 12, 17, 28, 29, 14, 25, 6, 5, 4,
  3, 2, 7, 18, 5, 18, 9, 16, 15, 6, 11, 4, 9, 8, 7, 30, 19, 4, 3, 2,
  43, 8, 7, 10, 5, 4, 3, 2, 31, 4, 33, 28, 3, 2, 11, 28, 9, 22, 7, 6,
  5, 4, 3, 2, 19, 14, 17, 12, 11, 34, 13, 8, 7, 6, 5, 28, 3, 2, 5, 6
]

private def brocardShiftChunkDelta : List ℕ := [
  5, 4, 7, 6, 19, 34, 3, 2, 15, 14, 13, 12, 11, 28, 37, 8, 7, 12, 5, 4,
  3, 2, 17, 6, 5, 26, 25, 12, 13, 12, 9, 10, 7, 8, 7, 6, 3, 2, 3, 2,
  5, 18, 9, 8, 21, 14, 13, 4, 23, 16, 21, 8, 13, 18, 5, 4, 9, 8, 7, 16,
  21, 4, 3, 2, 7, 24, 15, 4, 3, 2, 11, 22, 9, 16, 15, 18, 5, 34, 3, 2,
  43, 20, 7, 10, 5, 16, 3, 2, 13, 4, 21, 10, 19, 8, 7, 18, 17, 4, 15, 12
]

private def brocardShiftChunkEpsilonLow : List ℕ := [
  13, 10, 11, 10, 9, 6, 5, 4, 3, 2, 3, 2, 23, 10, 9, 8, 15, 14, 7, 4,
  5, 4, 9, 18, 11, 6, 27, 4, 25, 24, 11, 18, 3, 2, 7, 6, 5, 4, 33, 16,
  15, 8, 7, 6, 5, 8, 9, 12, 7, 4
]

private def brocardShiftChunkEpsilonHigh : List ℕ := [
  3, 2, 7, 18, 5, 4, 3, 2, 33, 32,
  11, 18, 9, 20, 15, 18, 17, 12, 11, 14, 9, 12, 7, 10, 9, 8, 7, 6, 13, 16,
  3, 2, 9, 8, 7, 16, 5, 4, 3, 2, 11, 88, 9, 8, 7, 18, 19, 4, 3, 2
]

private def brocardShiftChunkZeta : List ℕ := [
  13, 32, 37, 10, 9, 8, 9, 6, 7, 6, 39, 28, 3, 2, 19, 18, 17, 22, 31, 20,
  41, 12, 27, 10, 9, 14, 23, 6, 5, 4, 3, 2, 31, 6, 5, 4, 3, 2, 11, 10,
  9, 8, 13, 6, 5, 16, 3, 2, 7, 12, 5, 4, 3, 2, 7, 6, 13, 4, 11, 4,
  3, 2, 7, 6, 27, 4, 19, 12, 17, 30, 9, 8, 13, 12, 11, 4, 3, 2, 15, 20,
  5, 10, 11, 8, 9, 8, 5, 4, 11, 4, 19, 8, 7, 18, 11, 4, 27, 8, 7, 10
]

private def brocardShiftChunkEtaLow : List ℕ := [
  23, 4, 3, 2, 19, 4, 17, 16, 3, 2, 13, 12, 27, 20, 9, 8, 7, 6, 5, 14,
  63, 12, 13, 10, 11, 14, 7, 6, 11, 4, 15, 8, 3, 2, 5, 10, 17, 8, 7, 6,
  11, 10, 3, 2, 9, 6, 5, 6, 3, 2
]

private def brocardShiftChunkEtaHigh : List ℕ := [
  3, 2, 23, 12, 11, 14, 13, 8, 7, 6,
  9, 14, 13, 6, 5, 4, 3, 2, 7, 32, 23, 30, 3, 2, 9, 18, 25, 16, 5, 14,
  3, 2, 11, 10, 9, 16, 7, 14, 5, 12, 3, 2, 19, 18, 7, 6, 15, 4, 3, 2
]

private def brocardShiftChunkThetaLow : List ℕ := [
  25, 10, 9, 46, 15, 14, 5, 12, 11, 16, 9, 8, 23, 12, 5, 4, 9, 14, 7, 12,
  11, 10, 3, 2, 7, 18, 5, 4, 3, 2, 19, 4, 21, 10, 19, 8, 7, 6, 5, 14,
  9, 8, 11, 10, 21, 4, 3, 2, 5, 12
]

private def brocardShiftChunkThetaHigh : List ℕ := [
  63, 52, 27, 8, 35, 10, 5, 4, 7, 6,
  5, 4, 3, 2, 15, 14, 13, 34, 33, 10, 49, 8, 7, 6, 15, 14, 3, 2, 11, 10,
  21, 22, 7, 6, 5, 4, 3, 2, 15, 14, 11, 12, 9, 38, 9, 6, 5, 4, 5, 14
]

private def brocardShiftChunkIotaLow : List ℕ := [
  3, 2, 11, 10, 17, 10, 7, 12, 11, 10, 3, 2, 9, 8, 5, 6, 3, 2, 3, 2,
  11, 48, 23, 22, 7, 26, 23, 18, 17, 20, 15, 20, 13, 22, 17, 14, 9, 12, 11, 12,
  5, 14, 3, 2, 5, 28, 5, 22, 3, 2
]

private def brocardShiftChunkIotaHigh : List ℕ := [
  5, 4, 27, 20, 19, 14, 19, 16, 15, 10,
  19, 8, 11, 16, 5, 4, 3, 2, 7, 6, 5, 4, 3, 2, 5, 24, 23, 34, 21, 24,
  53, 22, 17, 28, 15, 14, 43, 12, 11, 10, 9, 12, 7, 6, 27, 4, 3, 2, 13, 4
]

private def brocardShiftChunkKappa : List ℕ := [
  29, 10, 19, 8, 7, 6, 5, 22, 31, 30, 11, 18, 9, 8, 15, 6, 5, 12, 21, 20,
  9, 12, 11, 6, 5, 4, 19, 12, 5, 4, 3, 2, 7, 26, 35, 10, 3, 2, 7, 20,
  19, 4, 21, 32, 15, 18, 17, 12, 15, 20, 13, 12, 11, 48, 21, 28, 7, 6, 5, 4,
  3, 2, 13, 38, 11, 4, 9, 8, 7, 6, 13, 12, 11, 16, 9, 8, 13, 6, 23, 10,
  43, 20, 23, 30, 5, 16, 3, 2, 23, 16, 41, 10, 13
]

private theorem brocardShiftAlpha_valid :
    checkBrocardShiftFrom 8 brocardShiftChunkAlpha = true ∧
      brocardShiftChunkAlpha.length = 100 := by decide

private theorem brocardShiftBeta_valid :
    checkBrocardShiftFrom 108 brocardShiftChunkBeta = true ∧
      brocardShiftChunkBeta.length = 100 := by decide

private theorem brocardShiftGamma_valid :
    checkBrocardShiftFrom 208 brocardShiftChunkGamma = true ∧
      brocardShiftChunkGamma.length = 100 := by decide

private theorem brocardShiftDelta_valid :
    checkBrocardShiftFrom 308 brocardShiftChunkDelta = true ∧
      brocardShiftChunkDelta.length = 100 := by decide

private theorem brocardShiftEpsilonLow_valid :
    checkBrocardShiftFrom 408 brocardShiftChunkEpsilonLow = true ∧
      brocardShiftChunkEpsilonLow.length = 50 := by decide

private theorem brocardShiftEpsilonHigh_valid :
    checkBrocardShiftFrom 458 brocardShiftChunkEpsilonHigh = true ∧
      brocardShiftChunkEpsilonHigh.length = 50 := by decide

private theorem brocardShiftZeta_valid :
    checkBrocardShiftFrom 508 brocardShiftChunkZeta = true ∧
      brocardShiftChunkZeta.length = 100 := by decide

private theorem brocardShiftEtaLow_valid :
    checkBrocardShiftFrom 608 brocardShiftChunkEtaLow = true ∧
      brocardShiftChunkEtaLow.length = 50 := by decide

private theorem brocardShiftEtaHigh_valid :
    checkBrocardShiftFrom 658 brocardShiftChunkEtaHigh = true ∧
      brocardShiftChunkEtaHigh.length = 50 := by decide

private theorem brocardShiftThetaLow_valid :
    checkBrocardShiftFrom 708 brocardShiftChunkThetaLow = true ∧
      brocardShiftChunkThetaLow.length = 50 := by decide

private theorem brocardShiftThetaHigh_valid :
    checkBrocardShiftFrom 758 brocardShiftChunkThetaHigh = true ∧
      brocardShiftChunkThetaHigh.length = 50 := by decide

private theorem brocardShiftIotaLow_valid :
    checkBrocardShiftFrom 808 brocardShiftChunkIotaLow = true ∧
      brocardShiftChunkIotaLow.length = 50 := by decide

private theorem brocardShiftIotaHigh_valid :
    checkBrocardShiftFrom 858 brocardShiftChunkIotaHigh = true ∧
      brocardShiftChunkIotaHigh.length = 50 := by decide

private theorem brocardShiftKappa_valid :
    checkBrocardShiftFrom 908 brocardShiftChunkKappa = true ∧
      brocardShiftChunkKappa.length = 93 := by decide

private theorem lookup_brocardShift_eight_to_oneThousand {n : ℕ}
    (hlo : 8 ≤ n) (hhi : n ≤ 1000) :
    ∃ k : ℕ, checkBrocardShift n k = true := by
  by_cases hA : n < 108
  · exact lookup_brocardShiftFrom brocardShiftAlpha_valid.1 hlo
      (by rw [brocardShiftAlpha_valid.2]; omega)
  · by_cases hB : n < 208
    · exact lookup_brocardShiftFrom brocardShiftBeta_valid.1 (by omega)
        (by rw [brocardShiftBeta_valid.2]; omega)
    · by_cases hC : n < 308
      · exact lookup_brocardShiftFrom brocardShiftGamma_valid.1 (by omega)
          (by rw [brocardShiftGamma_valid.2]; omega)
      · by_cases hD : n < 408
        · exact lookup_brocardShiftFrom brocardShiftDelta_valid.1 (by omega)
            (by rw [brocardShiftDelta_valid.2]; omega)
        · by_cases hEL : n < 458
          · exact lookup_brocardShiftFrom brocardShiftEpsilonLow_valid.1 (by omega)
              (by rw [brocardShiftEpsilonLow_valid.2]; omega)
          · by_cases hEH : n < 508
            · exact lookup_brocardShiftFrom brocardShiftEpsilonHigh_valid.1 (by omega)
                (by rw [brocardShiftEpsilonHigh_valid.2]; omega)
            · by_cases hF : n < 608
              · exact lookup_brocardShiftFrom brocardShiftZeta_valid.1 (by omega)
                  (by rw [brocardShiftZeta_valid.2]; omega)
              · by_cases hGL : n < 658
                · exact lookup_brocardShiftFrom brocardShiftEtaLow_valid.1 (by omega)
                    (by rw [brocardShiftEtaLow_valid.2]; omega)
                · by_cases hGH : n < 708
                  · exact lookup_brocardShiftFrom brocardShiftEtaHigh_valid.1 (by omega)
                      (by rw [brocardShiftEtaHigh_valid.2]; omega)
                  · by_cases hHL : n < 758
                    · exact lookup_brocardShiftFrom brocardShiftThetaLow_valid.1 (by omega)
                        (by rw [brocardShiftThetaLow_valid.2]; omega)
                    · by_cases hHH : n < 808
                      · exact lookup_brocardShiftFrom brocardShiftThetaHigh_valid.1 (by omega)
                          (by rw [brocardShiftThetaHigh_valid.2]; omega)
                      · by_cases hIL : n < 858
                        · exact lookup_brocardShiftFrom brocardShiftIotaLow_valid.1 (by omega)
                            (by rw [brocardShiftIotaLow_valid.2]; omega)
                        · by_cases hIH : n < 908
                          · exact lookup_brocardShiftFrom brocardShiftIotaHigh_valid.1 (by omega)
                              (by rw [brocardShiftIotaHigh_valid.2]; omega)
                          · exact lookup_brocardShiftFrom brocardShiftKappa_valid.1 (by omega)
                              (by rw [brocardShiftKappa_valid.2]; omega)

/-- **Pure-Kernel Classification of Brocard–Ramanujan Solutions Up to `n ≤ 1,000`**:
For every natural number `n ≤ 1,000` (where `1000!` has `2,568` decimal digits), `n! + 1 = m^2` is
solvable in `ℕ` if and only if `n ∈ {4, 5, 7}` (`4! + 1 = 5^2`, `5! + 1 = 11^2`, `7! + 1 = 71^2`),
verified in pure Lean 4 kernel arithmetic with zero `native_decide`. -/
theorem brocard_up_to_oneThousand_iff {n : ℕ} (hn : n ≤ 1000) :
    (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ (n = 4 ∨ n = 5 ∨ n = 7) := by
  constructor
  · intro hsol
    by_cases hn8 : 8 ≤ n
    · rcases lookup_brocardShift_eight_to_oneThousand hn8 hn with ⟨k, hk⟩
      exact False.elim (not_brocard_of_checkBrocardShift hk hsol)
    · have hn7 : n ≤ 7 := by omega
      interval_cases n
      · rcases hsol with ⟨m, hm⟩
        have h1 : (0 : ℕ).factorial + 1 = 2 := by decide
        rw [h1] at hm
        have hm_le : m ≤ 1 := by nlinarith
        interval_cases m <;> omega
      · rcases hsol with ⟨m, hm⟩
        have h1 : (1 : ℕ).factorial + 1 = 2 := by decide
        rw [h1] at hm
        have hm_le : m ≤ 1 := by nlinarith
        interval_cases m <;> omega
      · rcases hsol with ⟨m, hm⟩
        have h1 : (2 : ℕ).factorial + 1 = 3 := by decide
        rw [h1] at hm
        have hm_le : m ≤ 1 := by nlinarith
        interval_cases m <;> omega
      · rcases hsol with ⟨m, hm⟩
        have h1 : (3 : ℕ).factorial + 1 = 7 := by decide
        rw [h1] at hm
        have hm_le : m ≤ 2 := by nlinarith
        interval_cases m <;> omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hsol with ⟨m, hm⟩
        have hd49 : (6 + 1) ^ 2 ∣ (6 : ℕ).factorial + 1 :=
          wilson_prime_lock_of_brocard (by decide : Nat.Prime 7) hm
        exact False.elim ((by decide : ¬ ((6 + 1) ^ 2 ∣ (6 : ℕ).factorial + 1)) hd49)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨71, by decide⟩

/-- **Non-Weakening Reduction of Brocard–Ramanujan Above `1,000`**:
`Brocard's Problem` holds for all `n ∈ ℕ` if and only if no integer `n > 1,000` satisfies
`∃ m, n! + 1 = m^2`. -/
theorem brocard_all_iff_no_solution_gt_oneThousand :
    (∀ n : ℕ, (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ (n = 4 ∨ n = 5 ∨ n = 7)) ↔
      ∀ n : ℕ, 1000 < n → ¬ ∃ m : ℕ, n.factorial + 1 = m ^ 2 := by
  constructor
  · intro hall n hgt hsol
    rcases (hall n).mp hsol with rfl | rfl | rfl <;> omega
  · intro hnone n
    by_cases hle : n ≤ 1000
    · exact brocard_up_to_oneThousand_iff hle
    · constructor
      · intro hsol
        exact False.elim (hnone n (by omega) hsol)
      · rintro (rfl | rfl | rfl) <;> omega

end TruthMines.BrocardRamanujanFactorialSquares
