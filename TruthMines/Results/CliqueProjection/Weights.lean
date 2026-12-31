module

public import TruthMines.Results.CliqueProjection.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

/-- Bernoulli's inequality with the denominators cleared. -/
lemma denom (q n : ℕ) (hn : n ≤ q) :
    (q + 1) ^ n * (q + 1 - n) ≤ q ^ n * (q + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n ≤ q := by omega
    have h : (q + 1) * (q + 1 - (n + 1)) ≤ (q + 1 - n) * q := by
      rw [show q + 1 - (n + 1) = q - n by omega, show q + 1 - n = (q - n) + 1 by omega]
      nlinarith [Nat.sub_le q n]
    rw [pow_succ, pow_succ, mul_assoc]
    calc
      _ ≤ (q + 1) ^ n * ((q + 1 - n) * q) := Nat.mul_le_mul_left _ h
      _ = ((q + 1) ^ n * (q + 1 - n)) * q := by ring
      _ ≤ (q ^ n * (q + 1)) * q := Nat.mul_le_mul_right _ (ih hn')
      _ = _ := by ring

lemma half_power {q n : ℕ} (hn : 2 * n = q) :
    (q + 1) ^ n < 2 * q ^ n := by
  have a := denom q n (by omega)
  have h : q + 1 < 2 * (q + 1 - n) := by omega
  have hq : 0 < q ^ n := by
    by_cases e : n = 0
    · simp [e]
    · exact pow_pos (show 0 < q by omega) _
  apply (Nat.mul_lt_mul_right (show 0 < q + 1 - n by omega)).mp
  exact lt_of_le_of_lt a (by nlinarith [Nat.mul_lt_mul_of_pos_left h hq])

lemma growth {k u h m : ℕ} (hk : 0 < k) (hu : 2 ≤ u) (hh : k * u ≤ h)
    (hm : m ≤ k * 2 ^ (u - 2)) :
    (2 ^ (u - 1)) ^ k * (2 ^ (u - 1) + 1) ^ m <
      2 ^ h * (2 ^ (u - 1)) ^ m := by
  let q : ℕ := 2 ^ (u - 1)
  let n : ℕ := 2 ^ (u - 2)
  have hq : 0 < q := by unfold q; positivity
  have two : 2 * n = q := by
    unfold q n
    rw [show u - 1 = (u - 2) + 1 by omega, pow_succ, mul_comm]
  have h₁ : (q + 1) ^ (k * n) < 2 ^ k * q ^ (k * n) := by
    rw [mul_comm k n, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left (half_power two) hk.ne'
  have h₂ : (q + 1) ^ m < 2 ^ k * q ^ m := by
    apply (Nat.mul_lt_mul_right (pow_pos hq (k * n - m))).mp
    calc
      _ ≤ (q + 1) ^ m * (q + 1) ^ (k * n - m) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (q + 1) ^ (k * n) := by rw [← pow_add, Nat.add_sub_of_le hm]
      _ < _ := h₁
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  have h₃ : q ^ k * 2 ^ k ≤ 2 ^ h := by
    unfold q
    rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ u), ← pow_mul, mul_comm u]
    exact Nat.pow_le_pow_right (by decide) hh
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₂ (pow_pos hq k))
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h₃)


variable {V : Type} {h k u : ℕ}

/-- Weight a signature S by q to the power of the number of unused
high vertices, including when there are fewer high vertices than slots. -/
lemma signature_count (A : Finset V) (f : Word h → Finset V) (q : ℕ)
    (hf : ∀ x, f x ⊆ A) (hk : ∀ x, (f x).card ≤ k)
    (hc : ∀ S : Finset V, (univ.filter (fun x => f x = S)).card ≤ q ^ (k - S.card)) :
    2 ^ h * q ^ A.card ≤ q ^ k * (q + 1) ^ A.card := by
  have hsum : ∑ S ∈ A.powerset, q ^ (A \ S).card = (q + 1) ^ A.card := by
    simpa [add_comm] using
      (prod_add (fun _ : V => (1 : ℕ)) (fun _ => q) A).symm
  have map : ∀ x ∈ (univ : Finset (Word h)), f x ∈ A.powerset :=
    fun x _ => mem_powerset.mpr (hf x)
  have count := sum_card_fiberwise_eq_card_filter univ A.powerset f
  rw [filter_true_of_mem map, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at count
  rw [← count, sum_mul, ← hsum, mul_sum]
  refine sum_le_sum fun S hS => ?_
  rcases (univ.filter (fun x => f x = S)).eq_empty_or_nonempty with e|⟨x, hx⟩
  · simp [e]
  have sk : S.card ≤ k := (mem_filter.mp hx).2 ▸ hk x
  have ha := card_sdiff_add_card_eq_card (mem_powerset.mp hS)
  refine le_trans (Nat.mul_le_mul_right _ (hc S)) (le_of_eq ?_)
  rw [← pow_add, ← pow_add, show k - S.card + A.card = k + (A \ S).card by omega]

lemma many_high (A : Finset V) (f : Word h → Finset V)
    (hk : 0 < k) (hu : 2 ≤ u) (hh : k * u ≤ h)
    (hf : ∀ x, f x ⊆ A) (hl : ∀ x, (f x).card ≤ k)
    (hc : ∀ S : Finset V, (univ.filter (fun x => f x = S)).card ≤
      (2 ^ (u - 1)) ^ (k - S.card)) :
    k * 2 ^ (u - 2) < A.card := by
  by_contra! hA
  exact (not_lt_of_ge (signature_count A f _ hf hl hc)) (growth hk hu hh hA)

end TruthMines.Results.CliqueProjection
