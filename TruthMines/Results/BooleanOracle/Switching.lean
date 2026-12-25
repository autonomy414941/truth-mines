-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Weight

/-!
# A switching bound for a random bucket

Color the variables independently. Keep the variables of one specified
color free and assign unbiased independent bits to all the others. Except
with probability at most 2^(-w), every input to the restriction has a
certificate of size at most w.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch
open Finset
open scoped BigOperators
noncomputable section

abbrev Color (R : ℕ) := Fin (2*R+1)

def draw {R : ℕ} (b c : Color R) (u : Bool) : Option Bool :=
  if c = b then none else some u

variable {A : Type} [Fintype A] [DecidableEq A] {w R : ℕ} {f : Cube A → Bool}

def sample (b : Color R) (c : A → Color R) (y : Cube A) : Partial A :=
  fun a ↦ draw b (c a) (y a)

lemma single_count (b : Color R) (o : Option Bool) :
    (∑ c : Color R, ∑ u : Bool, if draw b c u = o then (1:ℕ) else 0) =
      2 * (if o ≠ none then R else 1) := by
  have hn : (∑ c : Color R, if c = b then (0:ℕ) else 1) = 2*R := by
    have h : (∑ c : Color R, if c = b then (1:ℕ) else 0) +
        (∑ c : Color R, if c = b then (0:ℕ) else 1) = 2*R+1 := by
      rw [← sum_add_distrib]
      have he (c : Color R) : (if c = b then (1:ℕ) else 0) + (if c = b then 0 else 1) = 1 :=
        by split <;> simp
      simp [he, Color]
    simp only [sum_ite_eq', mem_univ, ite_true] at h
    omega
  cases o with
  | none =>
    have he (c : Color R) : (∑ u : Bool, if draw b c u = none then (1:ℕ) else 0) =
        if c = b then 2 else 0 := by
      by_cases h : c = b <;> simp [draw, h]
    simp only [he]
    simp
  | some v =>
    have he (c : Color R) : (∑ u : Bool, if draw b c u = some v then (1:ℕ) else 0) =
        if c = b then 0 else 1 := by
      by_cases h : c = b <;> cases v <;> simp [draw, h]
    simp only [he,hn,ne_eq, reduceCtorEq, not_false_eq_true, ite_true]

lemma fiber_count (b : Color R) (ρ : Partial A) :
    (∑ c : A → Color R, ∑ y : Cube A, if sample b c y = ρ then (1:ℕ) else 0) =
      2^Fintype.card A * R^(fixed ρ).card := by
  let h (a : A) (i : Color R) (u : Bool) : ℕ := if draw b i u = ρ a then 1 else 0
  have he (c : A → Color R) (y : Cube A) :
      (if sample b c y = ρ then (1:ℕ) else 0) = ∏ a, h a (c a) (y a) := by
    simp only [h, prod_boole, mem_univ, forall_const, funext_iff, sample]
  calc
    _ = ∑ c : A → Color R, ∏ a, ∑ u : Bool, h a (c a) u := by
      apply sum_congr rfl
      intro c _
      rw [Fintype.prod_sum]
      exact sum_congr rfl (fun y _ ↦ he c y)
    _ = ∏ a, ∑ i : Color R, ∑ u : Bool, h a i u := by rw [Fintype.prod_sum]
    _ = _ := by
      simp only [h, single_count, prod_mul_distrib, prod_const, card_univ]
      rw [prod_ite, prod_const, prod_const, one_pow, mul_one]
      rfl

lemma weighted_sum (b : Color R) (g : Partial A → ℕ) :
    (∑ c : A → Color R, ∑ y : Cube A, g (sample b c y)) =
      2^Fintype.card A * ∑ ρ : Partial A, R^(fixed ρ).card * g ρ := by
  have he (c : A → Color R) (y : Cube A) : g (sample b c y) =
      ∑ ρ : Partial A, (if sample b c y = ρ then (1:ℕ) else 0) * g ρ := by
    simp [ite_mul]
  simp only [he]
  simp_rw [show ∀ c : A → Color R,
      (∑ y : Cube A, ∑ ρ : Partial A, (if sample b c y = ρ then (1:ℕ) else 0) * g ρ) =
      (∑ ρ : Partial A, ∑ y : Cube A, (if sample b c y = ρ then (1:ℕ) else 0) * g ρ) from
        fun _ ↦ sum_comm]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro ρ _
  simp only [← sum_mul, fiber_count, mul_assoc]

theorem switching (hf : PositiveQuery w f) (hr : price w ≤ R) (b : Color R) :
    (𝔼 c : A → Color R, 𝔼 y : Cube A, yes (difficult w f (sample b c y))) ≤ 1 / 2^w := by
  let g (ρ : Partial A) := if difficult w f ρ then (1:ℕ) else 0
  have he (ρ : Partial A) : yes (difficult w f ρ) = (g ρ : ℝ) := by
    unfold g yes
    split <;> simp
  have hcount : 2^w * (∑ c : A → Color R, ∑ y : Cube A, g (sample b c y)) ≤
      Fintype.card (A → Color R) * Fintype.card (Cube A) := by
    have htotal := weighted_sum b (fun _ : Partial A ↦ (1:ℕ))
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at htotal
    rw [weighted_sum, htotal, mul_left_comm]
    apply Nat.mul_le_mul_left
    simpa only [g, mul_ite, mul_one, mul_zero] using compression_bound hf hr
  simp only [he, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, ← sum_mul]
  have hc : 0 < (Fintype.card (A → Color R) : ℝ) := by positivity
  have hy : 0 < (Fintype.card (Cube A) : ℝ) := by positivity
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_comm, one_mul] using
    (show (2:ℝ)^w * (∑ c : A → Color R, ∑ y : Cube A, (g (sample b c y) : ℝ)) ≤
      (Fintype.card (A → Color R) : ℝ) * Fintype.card (Cube A) by exact_mod_cast hcount)

end
end TruthMines.Results.BooleanOracle.Switch
