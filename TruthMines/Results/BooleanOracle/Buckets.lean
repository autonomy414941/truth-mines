-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Walsh

/-!
# The Fourier tail under a partition into buckets

Average over all assignments outside a particular bucket. The squared
Fourier mass above degree d in that bucket then counts precisely the global
frequencies with more than d coordinates in the bucket. Pigeonholing among
the buckets avoids a separate estimate for the number of surviving bits.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch.Walsh
open Finset
open scoped BigOperators
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] {R : ℕ}

def tail (f : Cube A → ℝ) (d : ℕ) :=
  ∑ s, if d < (supp s).card then (hat f s)^2 else 0

lemma tail_le {f : Cube A → ℝ} (h : ∀ x, f x = 0 ∨ f x = 1) (d : ℕ) : tail f d ≤ 1 := by
  have h1 : tail f d ≤ ∑ s, (hat f s)^2 := by
    apply sum_le_sum
    intro s _
    split
    · exact le_rfl
    · exact sq_nonneg _
  rw [← parseval] at h1
  refine h1.trans ?_
  have he (x : Cube A) : (f x)^2 ≤ 1 := by rcases h x with he|he <;> simp [he]
  simpa only [Fintype.expect_const] using expect_le_expect (s := univ) (fun x _ ↦ he x)

lemma tail_zero {f : Cube A → ℝ} {d : ℕ} (h : Local d f) : tail f d = 0 := by
  apply sum_eq_zero
  intro s _
  split
  · rename_i hs
    rw [hat_vanish h hs, zero_pow (by decide : 2 ≠ 0)]
  · rfl

omit [DecidableEq A] in
lemma chi_sq (s x : Cube A) : (chi s x)^2 = 1 := by
  rw [sq, ← chi_xor]
  simp [chi,sign]

def cut (c : A → Color R) (b : Color R) (s : Cube A) : Cube A :=
  fun a ↦ if c a = b then s a else false

omit [DecidableEq A] in
lemma chi_fill (c : A → Color R) (b : Color R) (s y x : Cube A) :
    chi s (fill (sample b c y) x) =
      chi s y * chi (cut c b s) y * chi (cut c b s) x := by
  unfold chi
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  by_cases ha : c a = b
  · simp only [fill, sample, draw, cut, ha, ite_true, Option.getD_none]
    cases s a <;> cases y a <;> cases x a <;> norm_num [sign]
  · simp [fill, sample, draw, cut, ha, sign]

def part (c : A → Color R) (b : Color R) (f : Cube A → ℝ) (t : Cube A) :
    Cube A → ℝ := fun s ↦ if cut c b s = t then hat f s else 0

lemma hat_fill (c : A → Color R) (b : Color R) (f : Cube A → ℝ) (t y : Cube A) :
    hat (fun x ↦ f (fill (sample b c y) x)) t = synth (part c b f t) y * chi t y := by
  change (𝔼 x, f (fill (sample b c y) x) * chi t x) = _
  calc
    _ = 𝔼 x, synth (hat f) (fill (sample b c y) x) * chi t x := by
      simp only [inversion]
    _ = _ := by
      simp only [synth,sum_mul,expect_sum_comm]
      apply sum_congr rfl
      intro s _
      simp only [chi_fill, ← mul_assoc]
      have he := ortho (cut c b s) t
      let v := hat f s * chi s y * chi (cut c b s) y
      change (𝔼 x, v * chi (cut c b s) x * chi t x) = _
      simp only [mul_assoc v, ← mul_expect, he]
      by_cases hh : cut c b s = t
      · simp [part,v,hh]
      · simp [part,hh]

lemma square_fill (c : A → Color R) (b : Color R) (f : Cube A → ℝ) (t : Cube A) :
    (𝔼 y, (hat (fun x ↦ f (fill (sample b c y) x)) t)^2) =
      ∑ s, if cut c b s = t then (hat f s)^2 else 0 := by
  simp only [hat_fill,mul_pow,chi_sq,mul_one,synth_norm]
  apply sum_congr rfl
  intro s _
  unfold part
  split <;> simp

lemma tail_fill (c : A → Color R) (b : Color R) (f : Cube A → ℝ) (d : ℕ) :
    (𝔼 y, tail (fun x ↦ f (fill (sample b c y) x)) d) =
      ∑ s, if d < (supp (cut c b s)).card then (hat f s)^2 else 0 := by
  unfold tail
  rw [expect_sum_comm]
  calc
    _ = ∑ t, ∑ s, if cut c b s = t then
        (if d < (supp t).card then (hat f s)^2 else 0) else 0 := by
      apply sum_congr rfl
      intro t _
      by_cases ht : d < (supp t).card
      · simp only [ht,ite_true,square_fill]
      · simp [ht]
    _ = _ := by
      rw [sum_comm]
      simp

omit [DecidableEq A] in
lemma split_supp (c : A → Color R) (s : Cube A) :
    (∑ b, (supp (cut c b s)).card) = (supp s).card := by
  have he (s : Cube A) : (supp s).card = ∑ a, if s a then (1:ℕ) else 0 := by
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one, supp]
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hh (b : Color R) :
      (if cut c b s a then (1:ℕ) else 0) = if c a = b then (if s a then 1 else 0) else 0 := by
    by_cases h : c a = b <;> simp [cut,h]
  simp only [hh, sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq A] in
lemma large_bucket (c : A → Color R) (s : Cube A) (d : ℕ)
    (h : (2*R+1)*d < (supp s).card) : ∃ b, d < (supp (cut c b s)).card := by
  by_contra! he
  have hle := sum_le_card_nsmul univ _ d (fun b _ ↦ he b)
  rw [split_supp, card_univ, smul_eq_mul, Fintype.card_fin] at hle
  exact (not_le_of_gt h) hle

theorem bucket_bound (c : A → Color R) (f : Cube A → ℝ) (d : ℕ) :
    tail f ((2*R+1)*d) ≤ ∑ b, 𝔼 y, tail (fun x ↦ f (fill (sample b c y) x)) d := by
  simp only [tail_fill]
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  have hn (b : Color R) (_ : b ∈ univ) :
      0 ≤ (if d < (supp (cut c b s)).card then (hat f s)^2 else 0) := by
    split <;> positivity
  split
  · rename_i h
    obtain ⟨b,hb⟩ := large_bucket c s d h
    exact (le_of_eq (ite_eq_left hb).symm).trans (single_le_sum hn (mem_univ b))
  · exact sum_nonneg hn

end
end TruthMines.Results.BooleanOracle.Switch.Walsh
