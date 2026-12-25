module

public import TruthMines.Results.PermutationArrays.MultiplierDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic selection of reciprocal multipliers

With m = 2^k, use a threshold proportional to 2m² − m. The linear term
absorbs the cumulative losses from the character estimates, retaining
a factor of four per step in the leading term.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.PermutationArrays.Reciprocal

private def scale (m : ℤ) := 2 * m ^ 2 - m

private lemma scale_ge {m : ℤ} (hm : 1 ≤ m) : m ^ 2 ≤ scale m := by
  unfold scale
  nlinarith

private lemma step {m Q s t : ℤ} (hm : 1 ≤ m) (hs : 0 ≤ s)
    (h : Q * scale (2 * m) ^ 3 ≤ s ^ 3)
    (hnext : (4 * m - 1) * s ≤ 16 * m * t) : Q * scale m ^ 3 ≤ t ^ 3 := by
  have hp := scale_ge hm
  have hr := scale_ge (by linarith : 1 ≤ 2 * m)
  have he : 16 * m * scale m ≤ (4 * m - 1) * scale (2 * m) := by
    unfold scale
    nlinarith
  have hz : 0 < scale (2 * m) := by nlinarith
  have hst : scale m * s ≤ scale (2 * m) * t := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * m)
    nlinarith only [mul_le_mul_of_nonneg_right he hs, mul_le_mul_of_nonneg_left hnext hz.le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < scale (2 * m) ^ 3)
  calc
    _ = scale m ^ 3 * (Q * scale (2 * m) ^ 3) := by ring
    _ ≤ scale m ^ 3 * s ^ 3 := mul_le_mul_of_nonneg_left h
      (pow_nonneg ((sq_nonneg _).trans hp) _)
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg ((sq_nonneg _).trans hp) hs) hst _

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F
local notation "q" => (Fintype.card F : ℤ)

private def ContainsClique (s : Finset F) (n : ℕ) : Prop :=
  ∃ t ⊆ s, t.card = n ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → χ (a - 4 * b) = -1

private lemma extend {a : F} {s : Finset F} {k : ℕ} (ha : a ∈ s)
    (h : ContainsClique (s.filter (adjacent a)) k) : ContainsClique s (k + 1) := by
  obtain ⟨t, htr, hk, hc⟩ := h
  have he (x : F) (hx : x ∈ t) : a ≠ x ∧ χ (x - 4 * a) = -1 ∧ χ (a - 4 * x) = -1 :=
    (mem_filter.mp (htr hx)).2
  have ha' : a ∉ t := fun ht => (he a ht).1 rfl
  refine ⟨insert a t, insert_subset ha (htr.trans (filter_subset _ _)), ?_, ?_⟩
  · rw [card_insert_of_notMem ha', hk]
  intro x hx y hy hxy
  rcases mem_insert.mp hx with rfl | hxt <;> rcases mem_insert.mp hy with rfl | hyt
  · exact (hxy rfl).elim
  · exact (he _ hyt).2.2
  · exact (he _ hxt).2.1
  · exact hc _ hxt _ hyt hxy

private lemma selection (ho : ringChar F ≠ 2) (h4 : (4 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (k : ℕ) (s : Finset F) (hs : ∀ a ∈ s, a ≠ 0)
    (h : 512 * q ^ 2 * scale (2 ^ k) ^ 3 ≤ (s.card : ℤ) ^ 3) :
    ContainsClique s (k + 2) := by
  induction k generalizing s with
  | zero =>
    have h' : 512 * (1 : ℤ) ^ 4 * q ^ 2 ≤ (s.card : ℤ) ^ 3 := by
      norm_num [scale] at h ⊢
      exact h
    obtain ⟨a, ha, hn⟩ := density ho h4 h3 s hs 1 le_rfl h'
    have hpos := card_pos.mpr (show s.Nonempty from ⟨a, ha⟩)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #{x ∈ s | adjacent a x} by omega)
    exact extend ha ⟨{x}, singleton_subset_iff.mpr hx, card_singleton _, by simp⟩
  | succ k ih =>
    let m : ℤ := 2 ^ k
    have hm : 1 ≤ m := one_le_pow₀ (by decide)
    have hd : 1 ≤ 2 * m := by linarith
    rw [pow_succ' (2 : ℤ) k, show (2 : ℤ) ^ k = m from rfl] at h
    have h' : 512 * (2 * m) ^ 4 * q ^ 2 ≤ (s.card : ℤ) ^ 3 := by
      apply le_trans _ h
      have hh : (2 * m) ^ 4 ≤ scale (2 * m) ^ 3 := by
        apply le_trans (pow_le_pow_right₀ hd (by decide : 4 ≤ 2 * 3))
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (scale_ge hd) _
      nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg q)]
    obtain ⟨a, ha, hn⟩ := density ho h4 h3 s hs (2 * m) hd h'
    let r := s.filter (adjacent a)
    have ht := step (Q := 512 * q ^ 2) (s := s.card) (t := r.card) hm
      (by positivity) h (by unfold r; linarith only [hn])
    exact extend ha (ih r (fun x hx => hs x (mem_filter.mp hx).1) ht)

private lemma char5_selection (ho : ringChar F ≠ 2) (h5 : (5 : F) = 0)
    {u : ℤ} (hu : 0 < u) (huq : u ^ 2 ≤ q) (k : ℕ) (s : Finset F)
    (h : 2 ^ k * (q + 4 * u) ≤ u * s.card + q + 3 * u) : ContainsClique s (k + 1) := by
  have hn {k : ℕ} {s : Finset F}
      (h : 2 ^ k * (q + 4 * u) ≤ u * s.card + q + 3 * u) : s.Nonempty := by
    apply card_pos.mp
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, Nat.cast_zero, mul_zero] at h
    have := le_mul_of_one_le_left (show 0 ≤ q + 4 * u by positivity)
      (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := k))
    linarith
  induction k generalizing s with
  | zero =>
    obtain ⟨a, ha⟩ := hn h
    exact ⟨{a}, singleton_subset_iff.mpr ha, card_singleton _, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha, ht⟩ := char5_density ho h5 s (hn h) hu huq
    apply extend ha
    rw [pow_succ] at h
    apply ih
    linarith only [h, ht]

private lemma squares_card (ho : ringChar F ≠ 2) :
    2 * (#{a : F | χ a = 1} : ℤ) = q - 1 := by
  have h (x : F) : (if χ x = 1 then (2 : ℤ) else 0) =
      1 + χ x - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [hx]
    rcases quadraticChar_dichotomy hx with he | he <;> simp [he, hx]
  have e := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_add_distrib,
    quadraticChar_sum_zero ho, card_univ] at e
  rw [show (univ.filter fun a : F => a = 0) = {0} by ext; simp] at e
  simpa [mul_comm] using e

private lemma initial {Q s m : ℤ} (hm : 1 ≤ m) (hq : 32768 * m ^ 6 ≤ Q)
    (hs : 2 * s = Q - 1) : 512 * Q ^ 2 * scale m ^ 3 ≤ s ^ 3 := by
  have hmq : 2 * m ≤ Q := by
    have he := pow_le_pow_right₀ hm (by decide : 1 ≤ 6)
    rw [pow_one] at he
    linarith
  have hpos : 0 < Q := by linarith
  have hz := (sq_nonneg _).trans (scale_ge hm)
  have hh : Q * scale m ≤ 4 * m ^ 2 * s := by
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_right hmq (by positivity : 0 ≤ m),
      congrArg (fun x => m ^ 2 * x) hs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Q)
  calc
    _ = 512 * (Q * scale m) ^ 3 := by ring
    _ ≤ 512 * (4 * m ^ 2 * s) ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hpos.le hz) hh _) (by decide)
    _ = 32768 * m ^ 6 * s ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (pow_nonneg (by omega) _)

private lemma of_clique {n : ℕ} (hd : χ (-3) = -1)
    (h : ContainsClique (univ.filter fun a : F => χ a = 1) n) :
    ∃ t : Finset F, t.card = n ∧ ∀ a ∈ t, ∀ b ∈ t, ¬IsSquare (a * (a - 4 * b)) := by
  obtain ⟨t, ht, hc, hp⟩ := h
  refine ⟨t, hc, fun a ha b hb => quadraticChar_neg_one_iff_not_isSquare.mp ?_⟩
  have h₁ := (mem_filter.mp (ht ha)).2
  rw [map_mul, h₁, one_mul]
  by_cases hab : a = b
  · rw [← hab, show a - 4 * a = -3 * a by ring, map_mul, hd, h₁, mul_one]
  exact hp a ha b hb hab

theorem multipliers (ho : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) (hd : χ (-3) = -1)
    (k : ℕ) (hq : 2 ^ (6 * k + 15) ≤ Fintype.card F) :
    ∃ t : Finset F, t.card = k + 2 ∧ ∀ a ∈ t, ∀ b ∈ t, ¬IsSquare (a * (a - 4 * b)) := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by ring]
    exact pow_ne_zero _ (Ring.two_ne_zero ho)
  have he : (32768 : ℤ) * (2 ^ k) ^ 6 ≤ q := by
    rw [← pow_mul, mul_comm k, mul_comm (32768 : ℤ), show (32768 : ℤ) = 2 ^ 15 by decide,
      ← pow_add]
    exact_mod_cast hq
  let s := univ.filter fun a : F => χ a = 1
  have hs : ∀ a ∈ s, a ≠ 0 := by
    intro a ha e
    simpa [e] using (mem_filter.mp ha).2
  exact of_clique hd (selection ho h4 h3 k s hs
    (initial (one_le_pow₀ (by decide)) he (squares_card ho)))

theorem char5_multipliers (ho : ringChar F ≠ 2) (h5 : (5 : F) = 0) (hd : χ (-3) = -1)
    (k : ℕ) (hq : (4 * 2 ^ k + 2) ^ 2 ≤ Fintype.card F) :
    ∃ t : Finset F, t.card = k + 2 ∧ ∀ a ∈ t, ∀ b ∈ t, ¬IsSquare (a * (a - 4 * b)) := by
  let u : ℤ := 4 * 2 ^ k + 2
  have hu : 0 < u := by unfold u; positivity
  have huq : u ^ 2 ≤ q := by unfold u; exact_mod_cast hq
  apply of_clique hd
  apply char5_selection ho h5 hu huq (k + 1)
  have he := congrArg (fun x => u * x) (squares_card ho)
  rw [pow_succ]
  unfold u at *
  nlinarith only [he, huq, hu]

end TruthMines.Results.PermutationArrays.Reciprocal
