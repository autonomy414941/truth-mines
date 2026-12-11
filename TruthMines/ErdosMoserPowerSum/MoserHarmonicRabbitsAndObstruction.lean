import Mathlib.FieldTheory.Finite.Basic
import TruthMines.ErdosMoserPowerSum.ParityAndOddExponentExclusion

/-!
# Clausen–Moser Prime Power-Sum Dichotomy, Base-Prime Exclusion, Moser's Harmonic Rabbits (`m - 1`, `m + 1`), and the `m = 43` Single-Rabbit Obstruction

This module formalizes the prime-modulus and `p`-adic core of Leo Moser's 1953 analysis
(*Scripta Math.* **19** (1953), 84–88; Pieter Moree, *arXiv:1011.2956*, 2010):

1. **Clausen–Moser Prime Power-Sum Dichotomy (`powerSum_zmod_prime_of_dvd`)**:
   - Proves for every prime `p` and `k ≥ 1` that
     `∑_{x ∈ ZMod p} x^k = -1` if `(p - 1) ∣ k` and `0` otherwise (`sum_zmod_pow_eq_ite`).
   - Deduces by residue-block decomposition that for every `y : ℕ` divisible by `p`,
     `(S_k(y) : ZMod p) = -((y / p : ℕ) : ZMod p)` if `(p - 1) ∣ k` and `0` otherwise.

2. **`p`-Adic Base-Prime Exclusion (`not_pred_prime_dvd_exp_of_prime_dvd_base`)**:
   - Proves via nilpotent first-order Taylor expansion (`τ^2 = 0 ⟹ (x + τ)^k = x^k + k x^{k - 1} τ`
     in `ZMod (p^{b + 1})`) that for every odd prime `p`, `k ≥ 2` with `(p - 1) ∣ k`, `b ≥ 1`, and
     `p ∤ v`, `p^b ∤ S_k(p^b v)`.
   - Consequently, in **every** nontrivial Erdős–Moser solution `(m, k) ≠ (3, 1)`, **no** prime
     divisor `p ∣ m` can satisfy `(p - 1) ∣ k`. In particular `2 ∤ m`, `3 ∤ m`, and
     `m % 24 = 11 ∨ m % 24 = 19`.

3. **Moser's First & Second Harmonic Rabbits (`moser_first_and_second_rabbits`)**:
   - **First Rabbit (`y = m - 1`)**: `S_k(m - 1) ≡ 1 (mod m - 1)` forces `m - 1` to be squarefree
     (`∀ p, Nat.Prime p → ¬ (p^2 ∣ m - 1)`), and every prime `p ∣ (m - 1)` satisfies
     `(p - 1) ∣ k` and `p ∣ ((m - 1) / p + 1)`.
   - **Second Rabbit (`y = m + 1`)**: `S_k(m + 1) = 2 m^k ≡ 2 (mod m + 1)` (since `k` is even)
     together with `m % 8 = 3` forces `(m + 1) / 2` to be squarefree
     (`∀ p, Nat.Prime p → ¬ (p^2 ∣ (m + 1) / 2)`), and every odd prime `p ∣ (m + 1)` satisfies
     `(p - 1) ∣ k` and `p ∣ ((m + 1) / p + 2)`.

4. **Machine-Checked Single-Rabbit Obstruction at `m = 43` (`moser_first_rabbit_obstruction_at_43`)**:
   - `m = 43` (`m - 1 = 42 = 2 · 3 · 7`, the third primary pseudoperfect number) is prime, satisfies
     `43 % 24 = 19`, has `m - 1 = 42` squarefree with `p ∣ (42 / p + 1)` for **every** prime
     `p ∣ 42` (`1 + 42/2 + 42/3 + 42/7 = 42`) and `(q - 1) ∤ 12` for its sole prime factor `q = 43`
     at exponent `k = 12` (whereas `(p - 1) ∣ 12` for every prime `p ∣ 42`)—showing that Moser's
     First Rabbit + base-prime / mod-24 filters **cannot** rule out `(m, k) = (43, 12)` on their
     own—while Moser's Second Rabbit at `p = 11 ∣ (43 + 1)` (`11 ∤ (44 / 11 + 2) = 6`) immediately
     eliminates `m = 43` for **all** `k`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ErdosMoserPowerSum

/-! ## Section 1: Clausen–Moser Prime Power-Sum Dichotomy and Block Sums -/

/-- For every prime `p` and `k ≥ 1`, `∑_{x ∈ ZMod p} x^k` equals `-1` when `(p - 1) ∣ k` and `0`
otherwise. -/
theorem sum_zmod_pow_eq_ite {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    (∑ x : ZMod p, x ^ k) = if p - 1 ∣ k then (-1 : ZMod p) else 0 := by
  have hk0 : k ≠ 0 := by omega
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => (x : ZMod p), Units.val_injective⟩
  have hmap : Finset.univ.map φ = Finset.univ \ ({0} : Finset (ZMod p)) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ]
    exact isUnit_iff_ne_zero
  have hsdiff :
      (∑ x : ZMod p, x ^ k) = ∑ x ∈ Finset.univ \ ({0} : Finset (ZMod p)), x ^ k := by
    rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ, Finset.sum_singleton,
      zero_pow hk0, add_zero]
  have hunits :
      ∑ x ∈ Finset.univ \ ({0} : Finset (ZMod p)), x ^ k =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k := by
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hsdiff, hunits, FiniteField.sum_pow_units (ZMod p) k, ZMod.card p]

private theorem sum_range_prime_zmod_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range p, ((j : ℕ) : ZMod p) ^ k) =
      if p - 1 ∣ k then (-1 : ZMod p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hbij :
      (∑ j ∈ Finset.range p, ((j : ℕ) : ZMod p) ^ k) = ∑ x : ZMod p, x ^ k := by
    refine Finset.sum_bij (fun j _ => ((j : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
    · intros
      exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha_lt : a < p := Finset.mem_range.1 ha
      have hb_lt : b < p := Finset.mem_range.1 hb
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
    · intro x _
      exact ⟨ZMod.val x, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intros
      rfl
  rw [hbij, sum_zmod_pow_eq_ite hk]

/-- **General Prime Block-Sum Congruence**:
For any prime `p`, `k ≥ 1`, and `y : ℕ` with `p ∣ y`,
`(S_k(y) : ZMod p) = -((y / p : ℕ) : ZMod p)` if `(p - 1) ∣ k` and `0` otherwise. -/
theorem powerSum_zmod_prime_of_dvd {p k y : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hdvd : p ∣ y) :
    ((powerSum k y : ℕ) : ZMod p) =
      if p - 1 ∣ k then -((y / p : ℕ) : ZMod p) else 0 := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.mul_div_cancel_left q hp.pos]
  induction q with
  | zero =>
    simp
  | succ n ih =>
    have hstep : p * (n + 1) = p * n + p := by ring
    rw [hstep, powerSum_eq_sum_range hk (p * n + p), Finset.sum_range_add,
      ← powerSum_eq_sum_range hk (p * n), Nat.cast_add, ih, Nat.cast_sum]
    have hblock :
        (∑ j ∈ Finset.range p, (((p * n + j : ℕ) ^ k : ℕ) : ZMod p)) =
        ∑ j ∈ Finset.range p, ((j : ℕ) : ZMod p) ^ k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hblock, sum_range_prime_zmod_pow hp hk]
    split_ifs
    · rw [Nat.cast_add, Nat.cast_one]
      ring
    · ring

/-! ## Section 2: `p`-Adic Base-Prime Exclusion (`p ∣ m ⟹ ¬ (p - 1 ∣ k)`) -/

private theorem add_pow_of_sq_eq_zero {R : Type*} [CommRing R] (x τ : R) (hτ : τ ^ 2 = 0) :
    ∀ k : ℕ, 1 ≤ k → (x + τ) ^ k = x ^ k + (k : R) * x ^ (k - 1) * τ := by
  intro k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨n, rfl⟩
  induction n with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul]
  | succ m ih =>
    have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
    have hsub1 : (1 + m) - 1 = m := by omega
    have hsub2 : ((1 + m) + 1) - 1 = m + 1 := by omega
    rw [h1, pow_succ (x + τ) (1 + m), ih (by omega), hsub1, hsub2]
    have hpow_m1 : x ^ (1 + m) = x ^ m * x := by
      rw [show 1 + m = m + 1 by omega, pow_succ]
    have hpow_m2 : x ^ ((1 + m) + 1) = x ^ m * x * x := by
      rw [show (1 + m) + 1 = m + 1 + 1 by omega, pow_succ, pow_succ]
    have hcast : (((1 + m) + 1 : ℕ) : R) = ((1 + m : ℕ) : R) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    have hkill : ((1 + m : ℕ) : R) * x ^ m * τ ^ 2 = 0 := by
      rw [hτ, mul_zero]
    rw [hpow_m2, hpow_m1, pow_succ x m, hcast]
    calc
      (x ^ m * x + ((1 + m : ℕ) : R) * x ^ m * τ) * (x + τ)
          = x ^ m * x * x + (((1 + m : ℕ) : R) + 1) * (x ^ m * x) * τ +
              ((1 + m : ℕ) : R) * x ^ m * τ ^ 2 := by ring
      _ = x ^ m * x * x + (((1 + m : ℕ) : R) + 1) * (x ^ m * x) * τ := by
            rw [hkill, add_zero]

private theorem sum_range_mul_blocks (f : ℕ → ℕ) (t : ℕ) :
    ∀ r : ℕ, (∑ x ∈ Finset.range (r * t), f x) =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range t, f (i * t + j) := by
  intro r
  induction r with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * t = n * t + t := by ring
    rw [hmul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **`p`-Adic Non-Divisibility for Odd Primes with `(p - 1) ∣ k`**:
For every odd prime `p`, `k ≥ 2` with `(p - 1) ∣ k`, and `v` with `p ∤ v`,
`p^b` does **not** divide `S_k(p^b * v)` for any `b ≥ 1`. -/
theorem odd_prime_pow_not_dvd_powerSum_of_pred_dvd {p k v : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p) (hk2 : 2 ≤ k)
    (hpk : p - 1 ∣ k) (hv : ¬ (p ∣ v)) :
    ∀ b : ℕ, 1 ≤ b → ¬ (p ^ b ∣ powerSum k (p ^ b * v)) := by
  intro b hb
  rcases Nat.exists_eq_add_of_le hb with ⟨n, rfl⟩
  induction n with
  | zero =>
    simp only [Nat.add_zero, pow_one]
    intro hdvd
    have hz : ((powerSum k (p * v) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    have hmod := powerSum_zmod_prime_of_dvd (p := p) (k := k) (y := p * v) hp (by omega) ⟨v, rfl⟩
    simp only [hpk, ↓reduceIte, Nat.mul_div_cancel_left v hp.pos] at hmod
    rw [hz] at hmod
    have hv0 : ((v : ℕ) : ZMod p) = 0 := neg_eq_zero.1 hmod.symm
    exact hv ((ZMod.natCast_eq_zero_iff v p).1 hv0)
  | succ m ih =>
    intro hdvd
    let b : ℕ := 1 + m
    have hb1 : 1 ≤ b := by omega
    have hexp : 1 + (m + 1) = b + 1 := by omega
    rw [hexp] at hdvd
    let t : ℕ := p ^ b * v
    have hpt : p ^ (b + 1) * v = p * t := by
      dsimp [t]
      rw [pow_succ']
      ring
    rw [hpt] at hdvd
    let M : ℕ := p ^ (b + 1)
    have hz : ((powerSum k (p * t) : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    have ht_sq_zero : ((t : ℕ) : ZMod M) ^ 2 = 0 := by
      have hdvd_sq : M ∣ t ^ 2 := by
        dsimp [M, t]
        have h2b : 2 * b = (b + 1) + (b - 1) := by omega
        refine ⟨p ^ (b - 1) * v ^ 2, ?_⟩
        have hp2 : (p ^ b * v) ^ 2 = p ^ (2 * b) * v ^ 2 := by ring
        rw [hp2, h2b, pow_add]
        ring
      have h0 : ((t ^ 2 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd_sq
      simpa [Nat.cast_pow] using h0
    have hsum_r_dvd : p ∣ ∑ i ∈ Finset.range p, i := by
      have h2s := two_mul_powerSum_one p
      rw [powerSum_eq_sum_range le_rfl p] at h2s
      simp only [pow_one] at h2s
      rcases hp_odd with ⟨u, hu⟩
      have hsub : p - 1 = 2 * u := by omega
      rw [hsub] at h2s
      have hcancel : (∑ i ∈ Finset.range p, i) = p * u := by
        have hrhs : p * (2 * u) = 2 * (p * u) := by ring
        omega
      exact ⟨u, hcancel⟩
    have ht_sum_zero : ((t : ℕ) : ZMod M) * (∑ i ∈ Finset.range p, ((i : ℕ) : ZMod M)) = 0 := by
      rcases hsum_r_dvd with ⟨u, hu⟩
      have hdvd_prod : M ∣ t * (∑ i ∈ Finset.range p, i) := by
        rw [hu]
        dsimp [M, t]
        refine ⟨v * u, ?_⟩
        rw [pow_succ]
        ring
      have h0 : ((t * ∑ i ∈ Finset.range p, i : ℕ) : ZMod M) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hdvd_prod
      simpa [Nat.cast_mul, Nat.cast_sum] using h0
    have hcast_eq :
        ((powerSum k (p * t) : ℕ) : ZMod M) = ((p * powerSum k t : ℕ) : ZMod M) := by
      rw [powerSum_eq_sum_range (by omega) (p * t), sum_range_mul_blocks (fun x => x ^ k) t p,
        powerSum_eq_sum_range (by omega) t]
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]
      rw [Finset.sum_comm]
      have hinner :
          ∀ j ∈ Finset.range t,
            (∑ i ∈ Finset.range p, (((i * t + j : ℕ) : ZMod M)) ^ k) =
              (p : ZMod M) * ((j : ℕ) : ZMod M) ^ k := by
        intro j _
        have hterm :
            ∀ i ∈ Finset.range p,
              (((i * t + j : ℕ) : ZMod M)) ^ k =
                ((j : ℕ) : ZMod M) ^ k +
                  (k : ZMod M) * ((j : ℕ) : ZMod M) ^ (k - 1) *
                    (((i : ℕ) : ZMod M) * ((t : ℕ) : ZMod M)) := by
          intro i _
          have hτ : (((i : ℕ) : ZMod M) * ((t : ℕ) : ZMod M)) ^ 2 = 0 := by
            rw [mul_pow, ht_sq_zero, mul_zero]
          have hadd :
              ((i * t + j : ℕ) : ZMod M) =
                ((j : ℕ) : ZMod M) + ((i : ℕ) : ZMod M) * ((t : ℕ) : ZMod M) := by
            simp [Nat.cast_add, Nat.cast_mul, add_comm]
          rw [hadd]
          exact add_pow_of_sq_eq_zero _ _ hτ k (by omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        have hlin_zero :
            (∑ x ∈ Finset.range p,
              (k : ZMod M) * ((j : ℕ) : ZMod M) ^ (k - 1) *
                (((x : ℕ) : ZMod M) * ((t : ℕ) : ZMod M))) = 0 := by
          have hpull :
              (∑ x ∈ Finset.range p,
                (k : ZMod M) * ((j : ℕ) : ZMod M) ^ (k - 1) *
                  (((x : ℕ) : ZMod M) * ((t : ℕ) : ZMod M))) =
              ((k : ZMod M) * ((j : ℕ) : ZMod M) ^ (k - 1)) *
                (((t : ℕ) : ZMod M) * ∑ x ∈ Finset.range p, ((x : ℕ) : ZMod M)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
          rw [hpull, ht_sum_zero, mul_zero]
        rw [hlin_zero, add_zero]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [hcast_eq] at hz
    have hdvd_p : p ^ (b + 1) ∣ p * powerSum k t := (ZMod.natCast_eq_zero_iff _ _).1 hz
    rcases hdvd_p with ⟨w, hw⟩
    have hdvd_b : p ^ b ∣ powerSum k t := ⟨w, by
      rw [pow_succ'] at hw
      exact Nat.mul_left_cancel hp.pos (by linarith)⟩
    exact ih (by omega) hdvd_b

private theorem exists_prime_pow_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) :
    ∀ m : ℕ, 1 ≤ m → ∃ b v : ℕ, ¬ (p ∣ v) ∧ m = p ^ b * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨u, rfl⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hu_pos : 1 ≤ u := by
        by_contra hu0
        have : u = 0 := by omega
        subst this
        omega
      have hu_lt : u < p * u := by nlinarith
      rcases ih u hu_lt hu_pos with ⟨b, v, hv, rfl⟩
      refine ⟨b + 1, v, hv, ?_⟩
      rw [pow_succ']
      ring
    · exact ⟨0, m, hpm, by simp⟩

/-- **Clausen–Moser Base-Prime Exclusion Theorem**:
In every nontrivial solution `(m, k) ≠ (3, 1)` of `S_k(m) = m^k`, **no** prime divisor `p ∣ m`
can satisfy `(p - 1) ∣ k`. Consequently `2 ∤ m`, `3 ∤ m`, and `m % 24 = 11 ∨ m % 24 = 19`. -/
theorem not_pred_prime_dvd_exp_of_prime_dvd_base {m k : ℕ}
    (hsol : ErdosMoserSolution m k) (hne : ¬ (m = 3 ∧ k = 1)) :
    (∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ (p - 1 ∣ k)) ∧
    ¬ (2 ∣ m) ∧
    ¬ (3 ∣ m) ∧
    (m % 24 = 11 ∨ m % 24 = 19) := by
  rcases nontrivial_erdosMoserSolution_even_exp_and_mod_eight hsol hne with
    ⟨hk_even, hk4, hm_odd, hm8, hm11⟩
  rcases hsol with ⟨hm1, hk1, hEq⟩
  have hmain : ∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ (p - 1 ∣ k) := by
    intro p hp hpm hpk
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hm_odd with ⟨u, hu⟩
      rcases hpm with ⟨w, hw⟩
      omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
    rcases exists_prime_pow_mul_not_dvd hp m hm1 with ⟨b, v, hv, rfl⟩
    have hb1 : 1 ≤ b := by
      by_contra hb0
      have : b = 0 := by omega
      subst this
      simp only [pow_zero, one_mul] at hpm
      exact hv hpm
    have hdvd_rhs : p ^ b ∣ (p ^ b * v) ^ k :=
      dvd_pow (dvd_mul_right (p ^ b) v) (by omega)
    rw [← hEq] at hdvd_rhs
    exact odd_prime_pow_not_dvd_powerSum_of_pred_dvd hp hp_odd (by omega) hpk hv b hb1 hdvd_rhs
  have hnot2 : ¬ (2 ∣ m) := fun h2 => hmain 2 Nat.prime_two h2 (one_dvd k)
  have hnot3 : ¬ (3 ∣ m) := by
    intro h3
    rcases hk_even with ⟨s, rfl⟩
    exact hmain 3 Nat.prime_three h3 ⟨s, by ring⟩
  have hm24 : m % 24 = 11 ∨ m % 24 = 19 := by
    have hm3 : m % 3 ≠ 0 := fun h0 => hnot3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  exact ⟨hmain, hnot2, hnot3, hm24⟩

/-! ## Section 3: Moser's First & Second Harmonic Rabbits (`y = m - 1` and `y = m + 1`) -/

/-- **Moser's First & Second Harmonic Rabbits**:
For every nontrivial solution `(m, k) ≠ (3, 1)` of `S_k(m) = m^k`:
1. **First Rabbit (`m - 1`)**: `m - 1` is squarefree (`∀ p, Nat.Prime p → ¬ (p^2 ∣ m - 1)`), and
   every prime `p ∣ (m - 1)` satisfies `(p - 1) ∣ k` and `p ∣ ((m - 1) / p + 1)`.
2. **Second Rabbit (`m + 1`)**: `(m + 1) / 2` is squarefree
   (`∀ p, Nat.Prime p → ¬ (p^2 ∣ (m + 1) / 2)`), and every odd prime `p ∣ (m + 1)` satisfies
   `(p - 1) ∣ k` and `p ∣ ((m + 1) / p + 2)`. -/
theorem moser_first_and_second_rabbits {m k : ℕ}
    (hsol : ErdosMoserSolution m k) (hne : ¬ (m = 3 ∧ k = 1)) :
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ m - 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ m - 1 → p - 1 ∣ k ∧ p ∣ (m - 1) / p + 1) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ (m + 1) / 2)) ∧
    (∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∣ m + 1 → p - 1 ∣ k ∧ p ∣ (m + 1) / p + 2) := by
  rcases nontrivial_erdosMoserSolution_even_exp_and_mod_eight hsol hne with
    ⟨hk_even, hk4, hm_odd, hm8, hm11⟩
  rcases hsol with ⟨hm1, hk1, hEq⟩
  -- First Rabbit (`y = m - 1`): `S_k(m - 1) + (m - 1)^k = S_k(m) = m^k = ((m - 1) + 1)^k`
  have hrabbit1 : ∀ p : ℕ, Nat.Prime p → p ∣ m - 1 →
      p - 1 ∣ k ∧ p ∣ (m - 1) / p + 1 ∧ ¬ (p ^ 2 ∣ m - 1) := by
    intro p hp hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    have hm_sub_add : (m - 1) + 1 = m := by omega
    have hrec := powerSum_succ hk1 (m - 1)
    rw [hm_sub_add, hEq] at hrec
    -- Cast `S_k(m) = S_k(m - 1) + (m - 1)^k` to `ZMod p` where `p ∣ m - 1`
    have hm1_z : ((m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hp_dvd
    have hm_z : ((m : ℕ) : ZMod p) = 1 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hm_sub_add
      rw [Nat.cast_add, hm1_z, zero_add, Nat.cast_one] at hc
      exact hc.symm
    have hps_z1 : ((powerSum k (m - 1) : ℕ) : ZMod p) = 1 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hrec
      rw [Nat.cast_pow, hm_z, one_pow, Nat.cast_add, Nat.cast_pow, hm1_z,
        zero_pow (by omega), add_zero] at hc
      exact hc.symm
    have hblock := powerSum_zmod_prime_of_dvd hp hk1 hp_dvd
    rw [hps_z1] at hblock
    have hpk : p - 1 ∣ k := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hblock
      exact one_ne_zero hblock
    simp only [hpk, ↓reduceIte] at hblock
    have hsum0 : (((m - 1) / p + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      calc
        (((m - 1) / p : ℕ) : ZMod p) + 1
            = (((m - 1) / p : ℕ) : ZMod p) + (-(((m - 1) / p : ℕ) : ZMod p)) := by rw [← hblock]
        _ = 0 := by ring
    have hdvd_quot1 : p ∣ (m - 1) / p + 1 := (ZMod.natCast_eq_zero_iff _ _).1 hsum0
    have hno_sq : ¬ (p ^ 2 ∣ m - 1) := by
      rintro ⟨u, hu⟩
      have hdiv_eq : (m - 1) / p = p * u := by
        have hmul : m - 1 = p * (p * u) := by
          rw [hu]
          ring
        rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
      rw [hdiv_eq] at hsum0
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one] at hsum0
      exact one_ne_zero hsum0
    exact ⟨hpk, hdvd_quot1, hno_sq⟩
  -- Second Rabbit (`y = m + 1`): `S_k(m + 1) = 2 * m^k`
  have hrabbit2 : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∣ m + 1 →
      p - 1 ∣ k ∧ p ∣ (m + 1) / p + 2 ∧ ¬ (p ^ 2 ∣ m + 1) := by
    intro p hp hp_ne2 hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    have hrec := powerSum_succ hk1 m
    rw [hEq] at hrec
    have h2mk : m ^ k + m ^ k = 2 * m ^ k := by ring
    rw [h2mk] at hrec
    have hm1_z : ((m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hp_dvd
    have hm_z : ((m : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_add, Nat.cast_one] at hm1_z
      exact eq_neg_of_add_eq_zero_left hm1_z
    rcases hk_even with ⟨s, hk_s⟩
    have hmk_z : ((m : ℕ) : ZMod p) ^ k = 1 := by
      have hk2s : k = 2 * s := by omega
      rw [hk2s, hm_z, pow_mul]
      have hsq : (-1 : ZMod p) ^ 2 = 1 := by ring
      rw [hsq, one_pow]
    have hps_z2 : ((powerSum k (m + 1) : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hrec
      rw [Nat.cast_mul, Nat.cast_pow, hmk_z, mul_one] at hc
      exact hc
    have h2_ne0 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h20
      have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h20
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hge2 := hp.two_le
      omega
    have hblock := powerSum_zmod_prime_of_dvd hp hk1 hp_dvd
    rw [hps_z2] at hblock
    have hpk : p - 1 ∣ k := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hblock
      exact h2_ne0 hblock
    simp only [hpk, ↓reduceIte] at hblock
    have hsum0 : (((m + 1) / p + 2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]
      calc
        (((m + 1) / p : ℕ) : ZMod p) + ((2 : ℕ) : ZMod p)
            = (((m + 1) / p : ℕ) : ZMod p) + (-(((m + 1) / p : ℕ) : ZMod p)) := by rw [← hblock]
        _ = 0 := by ring
    have hdvd_quot2 : p ∣ (m + 1) / p + 2 := (ZMod.natCast_eq_zero_iff _ _).1 hsum0
    have hno_sq : ¬ (p ^ 2 ∣ m + 1) := by
      rintro ⟨u, hu⟩
      have hdiv_eq : (m + 1) / p = p * u := by
        have hmul : m + 1 = p * (p * u) := by
          rw [hu]
          ring
        rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
      rw [hdiv_eq] at hsum0
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hsum0
      exact h2_ne0 hsum0
    exact ⟨hpk, hdvd_quot2, hno_sq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hsq
    have hp_dvd : p ∣ m - 1 := dvd_trans ⟨p, by ring⟩ hsq
    exact (hrabbit1 p hp hp_dvd).2.2 hsq
  · intro p hp hp_dvd
    rcases hrabbit1 p hp hp_dvd with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · intro p hp hsq
    by_cases hp2 : p = 2
    · subst hp2
      rcases hsq with ⟨u, hu⟩
      omega
    · have hdvd_m1 : p ^ 2 ∣ m + 1 := by
        have h2mul : 2 * ((m + 1) / 2) = m + 1 := by omega
        rw [← h2mul]
        exact dvd_mul_of_dvd_right hsq 2
      have hp_dvd : p ∣ m + 1 := dvd_trans ⟨p, by ring⟩ hdvd_m1
      exact (hrabbit2 p hp hp2 hp_dvd).2.2 hdvd_m1
  · intro p hp hp2 hp_dvd
    rcases hrabbit2 p hp hp2 hp_dvd with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩

/-! ## Section 4: Machine-Checked Single-Rabbit Obstruction at Primary Pseudoperfect `N = 42, m = 43` -/

/-- **Single-Rabbit Primary Pseudoperfect Obstruction at `(m, k) = (43, 12)`**:
`m = 43` (`m - 1 = 42 = 2 · 3 · 7`, the third primary pseudoperfect number) satisfies **every**
conclusion of the parity/mod-24 filter, the Clausen–Moser base-prime exclusion at `k = 12`, and
Moser's First Rabbit on `m - 1 = 42`:
- `Nat.Prime 43` and `43 % 24 = 19`;
- `42 = 2 * 3 * 7` is squarefree (`∀ p, Nat.Prime p → ¬ (p^2 ∣ 42)`) and primary pseudoperfect
  (`1 + 42 / 2 + 42 / 3 + 42 / 7 = 42`);
- for every prime `p ∣ 42`, `(p - 1) ∣ 12` and `p ∣ (42 / p + 1)`;
- for every prime `q ∣ 43`, `¬ (q - 1 ∣ 12)`;
yet Moser's Second Rabbit on `m + 1 = 44` fails at the prime `p = 11 ∣ 44`
(`¬ (11 ∣ 44 / 11 + 2)`), ruling out `ErdosMoserSolution 43 k` for **all** `k : ℕ`. -/
theorem moser_first_rabbit_obstruction_at_43 :
    Nat.Prime 43 ∧
    43 % 24 = 19 ∧
    1 + 42 / 2 + 42 / 3 + 42 / 7 = 42 ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ 42)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 42 → p - 1 ∣ 12 ∧ p ∣ 42 / p + 1) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ 43 → ¬ (q - 1 ∣ 12)) ∧
    (Nat.Prime 11 ∧ 11 ∣ 43 + 1 ∧ ¬ (11 ∣ (43 + 1) / 11 + 2)) ∧
    (∀ k : ℕ, ¬ ErdosMoserSolution 43 k) := by
  have hp43 : Nat.Prime 43 := by decide
  have hsq42 : ∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ 42) := by
    intro p hp hsq
    have hle : p ^ 2 ≤ 42 := Nat.le_of_dvd (by decide) hsq
    have hp_le6 : p ≤ 6 := by nlinarith
    have hp_ge2 := hp.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> revert hsq <;> decide
  have hrab1_42 : ∀ p : ℕ, Nat.Prime p → p ∣ 42 → p - 1 ∣ 12 ∧ p ∣ 42 / p + 1 := by
    intro p hp hpd
    have hp_le42 : p ≤ 42 := Nat.le_of_dvd (by decide) hpd
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 7 := by
      have h42 : 42 = 2 * (3 * 7) := by decide
      rw [h42] at hpd
      rcases hp.dvd_mul.1 hpd with h2 | h21
      · left
        have hle := Nat.le_of_dvd (by decide) h2
        have hge := hp.two_le
        omega
      · rcases hp.dvd_mul.1 h21 with h3 | h7
        · right; left
          have := (Nat.dvd_prime Nat.prime_three).1 h3
          rcases this with h1 | h3'
          · exact absurd h1 hp.ne_one
          · exact h3'
        · right; right
          have h7p : Nat.Prime 7 := by decide
          rcases (Nat.dvd_prime h7p).1 h7 with h1 | h7'
          · exact absurd h1 hp.ne_one
          · exact h7'
    rcases hp_cases with rfl | rfl | rfl <;> decide
  have hbase43 : ∀ q : ℕ, Nat.Prime q → q ∣ 43 → ¬ (q - 1 ∣ 12) := by
    intro q hq hqd
    rcases (Nat.dvd_prime hp43).1 hqd with h1 | rfl
    · exact absurd h1 hq.ne_one
    · decide
  have hnosol43 : ∀ k : ℕ, ¬ ErdosMoserSolution 43 k := by
    intro k hsol
    have hne : ¬ (43 = 3 ∧ k = 1) := by omega
    rcases moser_first_and_second_rabbits hsol hne with ⟨_, _, _, hr2⟩
    have h11 : Nat.Prime 11 := by decide
    rcases hr2 11 h11 (by decide) (by decide) with ⟨_, hdvd11⟩
    exact absurd hdvd11 (by decide)
  exact ⟨hp43, by decide, by decide, hsq42, hrab1_42, hbase43,
    ⟨by decide, by decide, by decide⟩, hnosol43⟩

end TruthMines.ErdosMoserPowerSum
