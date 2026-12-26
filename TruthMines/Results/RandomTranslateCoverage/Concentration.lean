module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded differences for finite uniform words

The proof exposes one letter at a time. We need an exponential moment
bound only when the change in the scaled observable is at most one.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators

variable {α : Type*} [Fintype α] [Nonempty α] {d : ℝ} {n : ℕ}

/-- A uniform upper bound for a one-coordinate change. -/
def ChangesBy (f : (Fin n → α) → ℝ) (c : ℝ) : Prop :=
  ∀ (i : Fin n) (x y : Fin n → α), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c

omit [Nonempty α] in
lemma expect_cons {K : Type*} [AddCommMonoid K] [Module ℚ≥0 K]
    (f : (Fin (n + 1) → α) → K) :
    𝔼 x, f x = 𝔼 a : α, 𝔼 y : Fin n → α, f (Fin.cons a y) := by
  let e := Fin.consEquiv (n := n) (fun _ => α)
  rw [← Fintype.expect_equiv e (fun x => f (e x)) f (fun _ => rfl),
    ← univ_product_univ, expect_product]
  rfl

theorem expect_word_sum {K : Type*} [Semifield K] [CharZero K] (f : α → K) (n : ℕ) :
    (𝔼 x : Fin n → α, ∑ i, f (x i)) = (n : K) * (𝔼 a, f a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expect_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, expect_add_distrib,
      Fintype.expect_const, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private lemma one_step_exp (f : α → ℝ) (hd : d ≤ 1) (hf : ∀ a b, |f a - f b| ≤ d) :
    𝔼 a, exp (f a - 𝔼 b, f b) ≤ exp (d ^ 2) := by
  let m := 𝔼 b, f b
  have hc (a : α) : |f a - m| ≤ d := by
    have := (abs_expect_le univ (fun b => f a - f b)).trans
      (expect_le univ_nonempty (fun b _ => hf a b))
    rwa [expect_sub_distrib, Fintype.expect_const] at this
  have he (a : α) : exp (f a - m) ≤ exp (d ^ 2) + (f a - m) := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hc a).trans hd))).2
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hc a) 2
    rw [sq_abs] at hs
    linarith only [h, hs, add_one_le_exp (d ^ 2)]
  have he' := expect_le_expect (s := univ) (fun a _ => he a)
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, Fintype.expect_const,
    show (𝔼 a, f a) - m = 0 from sub_self _, add_zero] at he'
  exact he'

omit [Fintype α] [Nonempty α] in
private lemma tail_changes {f : (Fin (n + 1) → α) → ℝ} (hf : ChangesBy f d) (a : α) :
    ChangesBy (fun y : Fin n → α => f (Fin.cons a y)) d := by
  intro i x y hxy
  apply hf i.succ
  intro j hj
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [hxy j (by simpa using hj)]

/-- Exponential moment bound at small scale. -/
theorem bounded_exp (f : (Fin n → α) → ℝ) (hd : d ≤ 1) (hf : ChangesBy f d) :
    𝔼 x, exp (f x - 𝔼 y, f y) ≤ exp (n * d ^ 2) := by
  induction n with
  | zero =>
    have he : f = fun _ => f default := funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [he, Fintype.expect_const, Fintype.expect_const, sub_self]
    simp
  | succ n ih =>
    let g (a : α) (y : Fin n → α) := f (Fin.cons a y)
    let m (a : α) := 𝔼 y, g a y
    have hm (a b : α) : |m a - m b| ≤ d := by
      unfold m
      rw [← expect_sub_distrib]
      refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
      intro y _
      apply hf 0
      intro i hi
      cases i using Fin.cases <;> simp_all only [ne_eq, not_true_eq_false, Fin.cons_succ]
    have hstep (a : α) :
        (𝔼 y, exp (g a y - 𝔼 b, m b)) ≤ exp (n * d ^ 2) * exp (m a - 𝔼 b, m b) := by
      have hh := mul_le_mul_of_nonneg_right (ih (g a) (tail_changes hf a))
        (exp_pos (m a - 𝔼 b, m b)).le
      rw [expect_mul] at hh
      simpa only [← exp_add, show ∀ y, g a y - (𝔼 z, g a z) + (m a - 𝔼 b, m b) =
        g a y - (𝔼 b, m b) from fun y => by change g a y - m a + _ = _; ring] using hh
    rw [expect_cons f, expect_cons]
    refine (expect_le_expect (s := univ) (fun a _ => hstep a)).trans ?_
    rw [← mul_expect, Nat.cast_succ, add_mul, one_mul, exp_add]
    exact mul_le_mul_of_nonneg_left (one_step_exp m hd hm) (exp_pos _).le

/-- Upper tail in counting form. The scale t may be chosen using an upper
bound on n so the same estimate applies to blocks of varying lengths. -/
theorem bounded_diff_count (f : (Fin n → α) → ℝ) {c t r : ℝ} (hf : ChangesBy f c)
    (ht : 0 ≤ t) (hd : t * c ≤ 1) (bad : Finset (Fin n → α))
    (hbad : ∀ x ∈ bad, r ≤ f x - 𝔼 y, f y) :
    (bad.card : ℝ) ≤ (Fintype.card α : ℝ) ^ n * exp (n * (t * c) ^ 2 - t * r) := by
  let g (x : Fin n → α) := t * f x
  have hg : ChangesBy g (t * c) := by
    intro i x y hxy
    rw [show g x - g y = t * (f x - f y) from (mul_sub _ _ _).symm, abs_mul,
      abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hf i x y hxy) ht
  have he := bounded_exp g hd hg
  have hcard : (0 : ℝ) < (univ : Finset (Fin n → α)).card := by
    exact_mod_cast card_pos.mpr univ_nonempty
  rw [expect_eq_sum_div_card, div_le_iff₀ hcard, card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm (exp _)] at he
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ he
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun _ _ _ => (exp_pos _).le))
  apply sum_le_sum
  intro x hx
  apply exp_le_exp.mpr
  unfold g
  rw [← mul_expect, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hbad x hx) ht

/-- A common tail estimate for all observables of at most m letters. -/
theorem bounded_diff_tail (f : (Fin n → α) → ℝ) {c r m : ℝ}
    (hf : ChangesBy f c) (hc : 0 < c) (hm : 0 < m) (hn : (n : ℝ) ≤ m)
    (hr : 0 ≤ r) (hr' : r ≤ 2 * m * c) (bad : Finset (Fin n → α))
    (hbad : ∀ x ∈ bad, r ≤ f x - 𝔼 y, f y) :
    (bad.card : ℝ) ≤ (Fintype.card α : ℝ) ^ n * exp (-(r ^ 2) / (4 * m * c ^ 2)) := by
  let t := r / (2 * m * c ^ 2)
  have ht : 0 ≤ t := by unfold t; positivity
  have hd : t * c ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hr' hc.le]
  apply (bounded_diff_count f hf ht hd bad hbad).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply (sub_le_sub (mul_le_mul_of_nonneg_right hn (sq_nonneg (t * c))) (le_refl (t * r))).trans
  apply le_of_eq
  unfold t
  field_simp
  ring

theorem two_sided_tail (f : (Fin n → α) → ℝ) {c r m : ℝ}
    (hf : ChangesBy f c) (hc : 0 < c) (hm : 0 < m) (hn : (n : ℝ) ≤ m)
    (hr : 0 ≤ r) (hr' : r ≤ 2 * m * c) (bad : Finset (Fin n → α))
    (hbad : ∀ x ∈ bad, r ≤ |f x - 𝔼 y, f y|) :
    (bad.card : ℝ) ≤ 2 * ((Fintype.card α : ℝ) ^ n * exp (-(r ^ 2) / (4 * m * c ^ 2))) := by
  classical
  let p (x : Fin n → α) := r ≤ f x - 𝔼 y, f y
  have hp := bounded_diff_tail f hf hc hm hn hr hr' (bad.filter p)
    (fun _ hx => (mem_filter.mp hx).2)
  have hg : ChangesBy (fun x => -f x) c := by
    intro i x y hxy
    rw [neg_sub_neg, abs_sub_comm]
    exact hf i x y hxy
  have hn' := bounded_diff_tail _ hg hc hm hn hr hr' (bad.filter fun x => ¬ p x)
    (fun x hx => by
      obtain ⟨hb, hu⟩ := mem_filter.mp hx
      rw [expect_neg_distrib, neg_sub_neg, ← neg_sub]
      exact (le_abs.mp (hbad x hb)).resolve_left hu)
  rw [← card_filter_add_card_filter_not (s := bad) p, Nat.cast_add, two_mul]
  exact add_le_add hp hn'

/-- Complex tests, with the center given explicitly by a finite sum. -/
theorem complex_diff_tail (f : (Fin n → α) → ℂ) {c r m : ℝ}
    (hf : ∀ (i : Fin n) (x y : Fin n → α), (∀ j, j ≠ i → x j = y j) → ‖f x - f y‖ ≤ c)
    (hc : 0 < c) (hm : 0 < m) (hn : (n : ℝ) ≤ m)
    (hr : 0 ≤ r) (hr' : r / 2 ≤ 2 * m * c) (bad : Finset (Fin n → α))
    (hbad : ∀ x ∈ bad, r ≤ ‖f x - 𝔼 y, f y‖) :
    (bad.card : ℝ) ≤ 4 * ((Fintype.card α : ℝ) ^ n * exp (-(r ^ 2) / (16 * m * c ^ 2))) := by
  classical
  have hre : ChangesBy (fun x => (f x).re) c := by
    intro i x y hxy
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hf i x y hxy)
  have him : ChangesBy (fun x => (f x).im) c := by
    intro i x y hxy
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hf i x y hxy)
  let p (x : Fin n → α) := r / 2 ≤ |(f x).re - 𝔼 y, (f y).re|
  have hp := two_sided_tail _ hre hc hm hn (by positivity) hr'
    (bad.filter p) (fun _ hx => (mem_filter.mp hx).2)
  have hi := two_sided_tail _ him hc hm hn (by positivity) hr' (bad.filter fun x => ¬ p x)
    (fun x hx => by
      obtain ⟨hb, hu⟩ := mem_filter.mp hx
      have h := (hbad x hb).trans (Complex.norm_le_abs_re_add_abs_im _)
      unfold p at hu
      simp only [Complex.sub_re, Complex.sub_im, expect_eq_sum_div_card,
        Complex.div_natCast_re, Complex.div_natCast_im, Complex.re_sum, Complex.im_sum] at h hu ⊢
      linarith)
  rw [← card_filter_add_card_filter_not (s := bad) p, Nat.cast_add]
  apply (add_le_add hp hi).trans_eq
  rw [show -(r / 2) ^ 2 / (4 * m * c ^ 2) = -(r ^ 2) / (16 * m * c ^ 2) by
    field_simp; ring]
  ring

end TruthMines.Results.RandomTranslateCoverage
