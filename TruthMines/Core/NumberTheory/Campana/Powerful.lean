module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import TruthMines.Core.NumberTheory.ABC.Basic

/-!
# Canonical residual factorization and radical saving for `k`-full integers

For every `k ≥ 1`, every positive `k`-full integer `n` factors uniquely as `n = a * x ^ k`
(with `x > 0`), where every prime dividing the residual coefficient `a` has valuation strictly
between `k` and `2 * k`. Raising `ABC.radical n` to `index k = k * (k + 1)` saves one factor of
the residual coefficient: `coeff k n * ABC.radical n ^ (k * (k + 1)) ≤ n ^ (k + 1)`.
-/

open Finset
open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Campana

/-- Each prime dividing `n` occurs to exponent at least `k`. -/
def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → p ^ k ∣ n

/-- Prime valuations of `n` lie in `{0} ∪ (k, 2 * k)`. -/
def Residual (k n : ℕ) : Prop :=
  ∀ p : ℕ, n.factorization p = 0 ∨ k < n.factorization p ∧ n.factorization p < 2 * k

section Factorization

variable {k n a x p : ℕ}

lemma full_power (h : k ≤ n) (x : ℕ) : Full k (x ^ n) := by
  intro p hp hd
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _).trans (pow_dvd_pow x h)

lemma residual_one (k : ℕ) : Residual k 1 :=
  fun p => Or.inl (by simp)

lemma Residual.dvd (h : Residual k a) (ha : 0 < a) (hp : p.Prime) (hd : p ∣ a) :
    p ^ (k + 1) ∣ a := by
  rw [hp.pow_dvd_iff_le_factorization ha.ne']
  have := (hp.dvd_iff_one_le_factorization ha.ne').mp hd
  specialize h p
  omega

lemma Residual.full (h : Residual k a) (ha : 0 < a) (x : ℕ) : Full k (a * x ^ k) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hl | hr
  · exact dvd_mul_of_dvd_left
      ((pow_dvd_pow _ (by omega : k ≤ k + 1)).trans (h.dvd ha hp hl)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hr) _) _

lemma Full.remove (h : Full k n) (hp : p.Prime) (hd : p ∣ n)
    (he : n.factorization p = k ∨ 2 * k ≤ n.factorization p) (hn : 0 < n) :
    Full k (n / p ^ k) := by
  have hh := h p hp hd
  have hm := Nat.mul_div_cancel' hh
  intro q hq hq'
  by_cases e : q = p
  · subst q
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp
    rw [hm, ← pow_add, hp.pow_dvd_iff_le_factorization hn.ne']
    have hy : p ^ (k + 1) ∣ n := by
      rw [pow_succ, ← hm]
      exact mul_dvd_mul_left _ hq'
    have hh' := (hp.pow_dvd_iff_le_factorization hn.ne').mp hy
    omega
  · have hc := ((Nat.coprime_primes hq hp).mpr e).pow_left k |>.pow_right k
    exact hc.dvd_of_dvd_mul_left
      (by rw [hm]; exact h q hq (hq'.trans (Nat.div_dvd_of_dvd hh)))

theorem Full.factor (hk : 0 < k) (hn : 0 < n) (h : Full k n) :
    ∃ (a x : ℕ), 0 < a ∧ 0 < x ∧ Residual k a ∧ a * x ^ k = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : Residual k n
    · exact ⟨n, 1, hn, one_pos, hr, by simp⟩
    unfold Residual at hr
    push Not at hr
    obtain ⟨p, hp, he⟩ := hr
    have hpr : p.Prime := by
      by_contra ht
      exact hp (Nat.factorization_eq_zero_of_not_prime _ ht)
    have hd := (hpr.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
    have hu := h p hpr hd
    have hl := (hpr.pow_dvd_iff_le_factorization hn.ne').mp hu
    have hq := h.remove hpr hd (by omega) hn
    have ht := Nat.div_lt_self hn (one_lt_pow₀ hpr.one_lt hk.ne')
    have hv := Nat.pos_of_mul_pos_left
      (show 0 < p ^ k * (n / p ^ k) by rwa [Nat.mul_div_cancel' hu])
    obtain ⟨a, x, ha, hx, hb, hm⟩ := ih _ ht hv hq
    refine ⟨a, p * x, ha, Nat.mul_pos hpr.pos hx, hb, ?_⟩
    rw [mul_pow, mul_left_comm, hm, Nat.mul_div_cancel' hu]

end Factorization

section Canonical

variable {k n a x b y : ℕ}

lemma residue_inj (ha : a = 0 ∨ k < a ∧ a < 2 * k)
    (hb : b = 0 ∨ k < b ∧ b < 2 * k) (he : a % k = b % k) : a = b := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · rw [Nat.zero_mod, Nat.mod_eq_sub_mod hb.1.le, Nat.mod_eq_of_lt (by omega)] at he
    omega
  · rw [Nat.zero_mod, Nat.mod_eq_sub_mod ha.1.le, Nat.mod_eq_of_lt (by omega)] at he
    omega
  · rw [Nat.mod_eq_sub_mod ha.1.le, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod hb.1.le, Nat.mod_eq_of_lt (by omega)] at he
    omega

lemma residual_inj (hk : 0 < k) (ha : 0 < a) (hx : 0 < x) (hb : 0 < b) (hy : 0 < y)
    (hc : Residual k a) (hd : Residual k b) (he : a * x ^ k = b * y ^ k) :
    a = b ∧ x = y := by
  have hh : a = b := by
    apply Nat.eq_of_factorization_eq ha.ne' hb.ne'
    intro p
    have hu := congrArg (fun m => Nat.factorization m p % k) he
    simp only [Nat.factorization_mul ha.ne' (pow_ne_zero _ hx.ne'),
      Nat.factorization_mul hb.ne' (pow_ne_zero _ hy.ne'), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.add_mul_mod_self_left] at hu
    exact residue_inj (hc p) (hd p) hu
  subst b
  exact ⟨rfl, (Nat.pow_left_inj hk.ne').mp (Nat.eq_of_mul_eq_mul_left ha he)⟩

lemma canonical_exists (k n : ℕ) :
    ∃ (a x : ℕ), 0 < a ∧ 0 < x ∧ Residual k a ∧
      (0 < k → 0 < n → Full k n → a * x ^ k = n) := by
  by_cases h : 0 < k ∧ 0 < n ∧ Full k n
  · obtain ⟨a, x, ha, hx, hb, hm⟩ := h.2.2.factor h.1 h.2.1
    exact ⟨a, x, ha, hx, hb, fun _ _ _ => hm⟩
  exact ⟨1, 1, one_pos, one_pos, residual_one _, fun hk hn hh => (h ⟨hk, hn, hh⟩).elim⟩

/-- Canonical residual coefficient `a` in `n = a * x ^ k`. -/
def coeff (k n : ℕ) : ℕ := (canonical_exists k n).choose

/-- Canonical `k`-th root part `x` in `n = a * x ^ k`. -/
def root (k n : ℕ) : ℕ := (canonical_exists k n).choose_spec.choose

lemma coeff_pos (k n : ℕ) : 0 < coeff k n :=
  (canonical_exists k n).choose_spec.choose_spec.1

lemma root_pos (k n : ℕ) : 0 < root k n :=
  (canonical_exists k n).choose_spec.choose_spec.2.1

lemma coeff_residual (k n : ℕ) : Residual k (coeff k n) :=
  (canonical_exists k n).choose_spec.choose_spec.2.2.1

lemma decompose (hk : 0 < k) (hn : 0 < n) (h : Full k n) :
    coeff k n * root k n ^ k = n :=
  (canonical_exists k n).choose_spec.choose_spec.2.2.2 hk hn h

lemma identify (hk : 0 < k) (ha : 0 < a) (hx : 0 < x) (hr : Residual k a) :
    coeff k (a * x ^ k) = a ∧ root k (a * x ^ k) = x :=
  residual_inj hk (coeff_pos ..) (root_pos ..) ha hx (coeff_residual _ _) hr
    (decompose hk (Nat.mul_pos ha (pow_pos hx _)) (hr.full ha x))

end Canonical

section RadicalSaving

variable {k n I : ℕ}

/-- Radical-saving exponent `k * (k + 1)` for `k`-full residual coefficients. -/
def index (k : ℕ) : ℕ := k * (k + 1)

lemma index_pos (hk : 0 < k) : 0 < index k :=
  Nat.mul_pos hk (Nat.succ_pos _)

lemma radical_power {m n u : ℕ} (h : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ^ m ∣ u) :
    ABC.radical n ^ m ∣ u := by
  change (∏ p ∈ n.primeFactors, p) ^ m ∣ u
  rw [← prod_pow, ← Int.natCast_dvd_natCast, Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro p hp q hq hne
    have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
    exact ((hc.pow_right m).pow_left m).isCoprime
  · intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Int.natCast_dvd_natCast.mpr (h p hp hd)

lemma radical_saving (hk : 0 < k) (hn : 0 < n) (h : Full k n) :
    coeff k n * ABC.radical n ^ index k ≤ n ^ (k + 1) := by
  have he := decompose hk hn h
  have hm : ABC.radical n ^ (k + 1) ∣ coeff k n * root k n ^ (k + 1) := by
    refine radical_power fun p hp hd => ?_
    rw [← he] at hd
    rcases hp.dvd_mul.mp hd with ha | hx
    · exact dvd_mul_of_dvd_left ((coeff_residual k n).dvd (coeff_pos ..) hp ha) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hx) _) _
  have hh := Nat.le_of_dvd (Nat.mul_pos (coeff_pos ..) (pow_pos (root_pos ..) _)) hm
  rw [index, mul_comm k, pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh k)).trans_eq ?_
  conv_rhs => rw [← he]
  ring

lemma pad (hk : 0 < k) (hn : 0 < n) (h : Full k n) (hI : index k ≤ I) :
    (coeff k n * ABC.radical n ^ I) ^ k ≤ n ^ I := by
  have hp := radical_saving hk hn h
  have hr := Nat.le_of_dvd hn (radical_power h)
  calc
    _ = (coeff k n * ABC.radical n ^ index k) ^ k *
        (ABC.radical n ^ k) ^ (I - index k) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
        mul_comm (index k), ← Nat.mul_add, Nat.add_sub_of_le hI, mul_comm k]
    _ ≤ (n ^ (k + 1)) ^ k * n ^ (I - index k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left hr _)
    _ = _ := by
      rw [← pow_mul, mul_comm (k + 1), ← pow_add, ← index, Nat.add_sub_of_le hI]

lemma radical_triple_le (a b c : ℕ) :
    ABC.radical (a * b * c) ≤ ABC.radical a * ABC.radical b * ABC.radical c := by
  simp only [ABC.radical_eq]
  open UniqueFactorizationMonoid in
    exact Nat.le_of_dvd
      (Nat.mul_pos (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
        (Nat.radical_pos _))
      (radical_mul_dvd.trans (mul_dvd_mul_right radical_mul_dvd _))

end RadicalSaving

end TruthMines.Core.NumberTheory.Campana
