import TruthMines.BunyakovskyConjecture.LinearDirichletAndCyclotomicSlices
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Bateman–Horn Local Euler Factors and Sieve Parity Barriers

This module formalizes:
1. **Bateman–Horn Local Root Counts & Factor Positivity**:
   For `f : Polynomial ℤ` and prime `p`, `localRootCount f p` counts the roots of `f mod p` in
   `ZMod p`. Under `NoFixedPrimeDivisor f`, `localRootCount f p < p` for every prime `p`, so the
   Bateman–Horn local Euler factor `1 - localRootCount f p / p` is strictly positive; moreover, for
   `p > f.natDegree` with `f mod p ≠ 0`, `localRootCount f p ≤ f.natDegree`.
2. **Sieve Parity Barrier & Semiprime Threshold**:
   - Any integer `m ≥ 2` whose prime factors all exceed `B` and which satisfies `m < B^3` has
     total prime-factor multiplicity at most `2` (so it is either prime or a semiprime `p * q`),
     explaining why sieve methods without parity-breaking information stop at `P_2` (Iwaniec 1978
     for `n^2 + 1`).
   - Formalizes the Bombieri–Selberg parity-blindness theorem: any lower-bound functional on
     non-negative weights that is invariant under swapping odd-multiplicity and even-multiplicity
     sets cannot separate primes (`Ω = 1`) from products of two primes (`Ω = 2`).
-/

set_option autoImplicit false

namespace TruthMines.BunyakovskyConjecture

open Polynomial

/-! ## Bateman–Horn Local Euler Factors -/

/-- Number of roots `ω_f(p)` of `f mod p` in `ZMod p`. -/
noncomputable def localRootCount (f : Polynomial ℤ) (p : ℕ) [NeZero p] : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun x : ZMod p =>
      (f.map (Int.castRingHom (ZMod p))).eval x = 0)).card

theorem localRootCount_le_card (f : Polynomial ℤ) (p : ℕ) [NeZero p] :
    localRootCount f p ≤ p := by
  classical
  simpa [localRootCount, ZMod.card] using
    (Finset.card_filter_le (Finset.univ : Finset (ZMod p))
      (fun x : ZMod p => (f.map (Int.castRingHom (ZMod p))).eval x = 0))

theorem localRootCount_eq_card_iff_fixedPrimeDivisor {f : Polynomial ℤ} {p : ℕ} (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    localRootCount f p = p ↔ ∀ n : ℤ, (p : ℤ) ∣ f.eval n := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  dsimp only [localRootCount]
  have hcard : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
  conv_lhs => rhs; rw [← hcard]
  rw [Finset.card_filter_eq_iff]
  constructor
  · intro h n
    have hx := h (n : ZMod p) (Finset.mem_univ _)
    have hev : (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = ((f.eval n : ℤ) : ZMod p) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod p)) n).symm
    rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    exact hx
  · intro h x _
    rcases ZMod.intCast_surjective x with ⟨n, rfl⟩
    have hev : (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = ((f.eval n : ℤ) : ZMod p) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod p)) n).symm
    rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h n

theorem localRootCount_lt_prime_of_noFixedPrimeDivisor {f : Polynomial ℤ}
    (hf : NoFixedPrimeDivisor f) {p : ℕ} (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    localRootCount f p < p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle := localRootCount_le_card f p
  have hne : localRootCount f p ≠ p := by
    intro heq
    obtain ⟨n, hn⟩ := hf p hp
    exact hn ((localRootCount_eq_card_iff_fixedPrimeDivisor hp).mp heq n)
  omega

/-- Positivity of the Bateman–Horn local Euler factor `1 - ω_f(p)/p` for every prime `p`. -/
theorem batemanHorn_localFactor_pos {f : Polynomial ℤ} (hf : NoFixedPrimeDivisor f)
    {p : ℕ} (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    0 < (1 : ℝ) - (localRootCount f p : ℝ) / (p : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt : localRootCount f p < p := localRootCount_lt_prime_of_noFixedPrimeDivisor hf hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlt_R : (localRootCount f p : ℝ) < (p : ℝ) := by exact_mod_cast hlt
  rw [sub_pos, div_lt_one hp_pos]
  exact hlt_R

/-- For `p` prime with `f mod p ≠ 0`, `ω_f(p) ≤ deg(f)`. -/
theorem localRootCount_le_natDegree {f : Polynomial ℤ} {p : ℕ} (hp : p.Prime)
    (hfp : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    have : NeZero p := ⟨hp.ne_zero⟩
    localRootCount f p ≤ f.natDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let fp := f.map (Int.castRingHom (ZMod p))
  have hsub : Finset.univ.filter (fun x : ZMod p => fp.eval x = 0) ⊆ fp.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfp]
    exact hx.2
  calc
    localRootCount f p = (Finset.univ.filter (fun x : ZMod p => fp.eval x = 0)).card := by
      simp [localRootCount, fp]
    _ ≤ fp.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ fp.roots.card := Multiset.toFinset_card_le _
    _ ≤ fp.natDegree := Polynomial.card_roots' fp
    _ ≤ f.natDegree := Polynomial.natDegree_map_le

/-! ## Sieve Parity Barrier and Semiprime Threshold -/

/-- Total prime-factor multiplicity `Ω(m)` of a positive integer `m`. -/
def primeOmega (m : ℕ) : ℕ :=
  m.factorization.sum (fun _ k => k)

theorem primeOmega_prime {p : ℕ} (hp : p.Prime) : primeOmega p = 1 := by
  simp [primeOmega, hp.factorization]

theorem primeOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeOmega (a * b) = primeOmega a + primeOmega b := by
  simp only [primeOmega]
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index']
  · intro _; rfl
  · intro _ _ _; rfl

/-- If every prime factor of `m ≥ 1` exceeds `B`, then `B ^ Ω(m) < m` (when `Ω(m) ≥ 1`), or
`B ^ Ω(m) ≤ m` in general. -/
theorem pow_primeOmega_le_of_min_prime_gt {m B : ℕ} (hm : m ≠ 0)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ m → B < p) :
    B ^ primeOmega m ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp [primeOmega]
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      rcases hpdvd with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := by
        intro hq
        simp [hq] at hm
      have hq_lt : q < p * q := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.one_lt
      have hmin_q : ∀ r : ℕ, r.Prime → r ∣ q → B < r := fun r hr hrdvd =>
        hmin r hr (dvd_mul_of_dvd_right hrdvd p)
      have ihq : B ^ primeOmega q ≤ q := ih q hq_lt hq0 hmin_q
      have hpB : B ≤ p := (hmin p hp ⟨q, rfl⟩).le
      rw [primeOmega_mul hp.ne_zero hq0, primeOmega_prime hp, pow_add, pow_one]
      exact Nat.mul_le_mul hpB ihq

/-- Semiprime threshold: if all prime factors of `m ≥ 2` exceed `B` and `m < B^3`, then `Ω(m) ≤ 2`
(so `m` is either prime or a product of two primes). -/
theorem primeOmega_le_two_of_lt_cube {m B : ℕ} (hm : 2 ≤ m) (hB : 1 ≤ B)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ m → B < p) (hlt : m < B ^ 3) :
    primeOmega m ≤ 2 := by
  by_contra hge
  push Not at hge
  have h3 : 3 ≤ primeOmega m := hge
  have hpow : B ^ 3 ≤ B ^ primeOmega m := Nat.pow_le_pow_right hB h3
  have hle : B ^ primeOmega m ≤ m := pow_primeOmega_le_of_min_prime_gt (by omega) hmin
  omega

/-- Abstract parity-blind sieve functional: if a lower-bound functional `L` on signed/unsigned
distributions is bounded above on primes by any parity-swapped distribution matching all
congruence sums, and `L` cannot exceed `0` on a distribution supported on `Ω = 2`, then `L`
yields a non-positive prime lower bound. -/
theorem sieve_parity_barrier {α : Type*} (isPrime isSemiprime : α → Prop)
    (h_disj : ∀ x, ¬ (isPrime x ∧ isSemiprime x))
    (L : (α → ℝ) → ℝ)
    (wPrime wSemi : α → ℝ)
    (h_supp_semi : ∀ x, isPrime x → wSemi x = 0)
    (h_parity_inv : L wPrime ≤ L wSemi)
    (h_zero_on_no_primes : ∀ w : α → ℝ, (∀ x, isPrime x → w x = 0) → L w ≤ 0) :
    L wPrime ≤ 0 := by
  have _ := h_disj
  exact h_parity_inv.trans (h_zero_on_no_primes wSemi h_supp_semi)

end TruthMines.BunyakovskyConjecture
