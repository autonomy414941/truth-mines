module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Tactic.Ring

/-!
# Power sums and the ideal Prouhet–Tarry–Escott constant

Indexing by `Fin n` permits repeated entries. We use the difference of the two
products, which agrees up to sign with the difference of the monic root polynomials.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

open Finset MvPolynomial

variable {n : ℕ}

/-- The difference between the sums of a test function on two lists. -/
def gap (a b : Fin n → ℤ) (f : ℤ → ℤ) : ℤ := (∑ i, f (a i)) - ∑ i, f (b i)

/-- The moments of positive order strictly below the list length agree. -/
def Moments (a b : Fin n → ℤ) : Prop :=
  ∀ j : ℕ, 0 < j → j < n → (∑ i, a i ^ j) = ∑ i, b i ^ j

/-- The signed constant, with the products taken in the order of the lists. -/
def constant (a b : Fin n → ℤ) : ℤ := (∏ i, a i) - ∏ i, b i

variable {a b : Fin n → ℤ}

lemma Moments.vanish (h : Moments a b) {j : ℕ} (hj : j < n) :
    gap a b (fun x => x ^ j) = 0 := by
  rcases j.eq_zero_or_pos with h0 | hp
  · simp [gap, h0]
  exact sub_eq_zero.mpr (h j hp hj)

private lemma lower_esymm (h : Moments a b) {k : ℕ} (hk : k < n) :
    eval a (esymm (Fin n) ℤ k) = eval b (esymm (Fin n) ℤ k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k.eq_zero_or_pos with h0 | hp
    · simp [h0]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne' : (k : ℤ) ≠ 0)
    have H (u : Fin n → ℤ) := congrArg (eval u) (mul_esymm_eq_sum (Fin n) ℤ k)
    simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at H
    rw [H a, H b]
    congr 1
    apply sum_congr rfl
    rintro ⟨i, j⟩ hij
    simp only [mem_filter, mem_antidiagonal] at hij
    have hs : eval a (psum (Fin n) ℤ j) = eval b (psum (Fin n) ℤ j) := by
      simpa [psum] using h j (by omega) (by omega)
    rw [ih i hij.2 (by omega), hs]

private lemma top_esymm (u : Fin n → ℤ) :
    eval u (esymm (Fin n) ℤ n) = ∏ i, u i := by
  have he : powersetCard n (univ : Finset (Fin n)) = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp [esymm, he]

/-- Newton's identities at the first unconstrained moment. -/
theorem Moments.next_gap (h : Moments a b) (hn : 0 < n) :
    gap a b (fun x => x ^ n) = (-1 : ℤ) ^ (n + 1) * n * constant a b := by
  have H (u : Fin n → ℤ) := congrArg (eval u) (psum_eq_mul_esymm_sub_sum (Fin n) ℤ n hn)
  simp only [map_sub, map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, top_esymm] at H
  have hs : (∑ p ∈ antidiagonal n with p.1 ∈ Set.Ioo 0 n,
      (-1 : ℤ) ^ p.1 * eval a (esymm (Fin n) ℤ p.1) * eval a (psum (Fin n) ℤ p.2)) =
      ∑ p ∈ antidiagonal n with p.1 ∈ Set.Ioo 0 n,
      (-1 : ℤ) ^ p.1 * eval b (esymm (Fin n) ℤ p.1) * eval b (psum (Fin n) ℤ p.2) := by
    apply sum_congr rfl
    rintro ⟨i, j⟩ hij
    simp only [mem_filter, mem_antidiagonal, Set.mem_Ioo] at hij
    have he : eval a (psum (Fin n) ℤ j) = eval b (psum (Fin n) ℤ j) := by
      simpa [psum] using h j (by omega) (by omega)
    rw [lower_esymm h hij.2.2, he]
  have he (u : Fin n → ℤ) : (∑ i, u i ^ n) = eval u (psum (Fin n) ℤ n) := by simp [psum]
  unfold gap constant
  rw [he a, he b, H a, H b, hs]
  ring

private lemma shift_power (h : Moments a b) (z : ℤ) {k : ℕ} (hk : k ≤ n) :
    gap a b (fun x => (x - z) ^ k) = gap a b (fun x => x ^ k) := by
  simp only [gap, sub_eq_add_neg, add_pow, sum_range_succ, Nat.choose_self, tsub_self, pow_zero,
    mul_one, Nat.cast_one, sum_add_distrib]
  have he : (∑ i, ∑ j ∈ range k, a i ^ j * (-z) ^ (k - j) * k.choose j) =
      ∑ i, ∑ j ∈ range k, b i ^ j * (-z) ^ (k - j) * k.choose j := by
    rw [sum_comm, sum_comm (s := univ) (t := range k) (f := fun i j =>
      b i ^ j * (-z) ^ (k - j) * k.choose j)]
    refine sum_congr rfl fun j hj => ?_
    have e := sub_eq_zero.mp (h.vanish (lt_of_lt_of_le (mem_range.mp hj) hk))
    simp only [← sum_mul, e]
  rw [he]
  ring

/-- The product difference is unchanged by a common translation. -/
theorem Moments.translate (h : Moments a b) (hn : 0 < n) (z : ℤ) :
    constant (fun i => a i - z) (fun i => b i - z) = constant a b := by
  have hm : Moments (fun i => a i - z) (fun i => b i - z) := by
    intro k _ hk
    exact sub_eq_zero.mp ((shift_power h z hk.le).trans (h.vanish hk))
  apply mul_left_cancel₀ (show (-1 : ℤ) ^ (n + 1) * n ≠ 0 from by
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.cast_ne_zero.mpr hn.ne'))
  rw [← hm.next_gap hn, ← h.next_gap hn]
  exact shift_power h z le_rfl

end TruthMines.ProuhetTarryEscottDivisibility
