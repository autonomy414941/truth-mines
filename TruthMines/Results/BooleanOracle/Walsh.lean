-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Local

/-!
# Elementary Fourier analysis of uniform bits

Both inputs and frequencies are Boolean vectors indexed by an arbitrary
finite type. The transform uses uniform expectations, so the inverse uses sums.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch.Walsh
open Finset
open scoped BigOperators
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

def sign (i b : Bool) : ℝ := if i && b then -1 else 1

def chi (s x : Cube A) : ℝ := ∏ a, sign (s a) (x a)

def hat (f : Cube A → ℝ) (s : Cube A) : ℝ := 𝔼 x, f x * chi s x

def synth (g : Cube A → ℝ) (x : Cube A) : ℝ := ∑ s, g s * chi s x

def supp (s : Cube A) : Finset A := univ.filter fun a ↦ s a

omit [DecidableEq A] in
lemma symmetric (s x : Cube A) : chi s x = chi x s := by
  apply prod_congr rfl
  intro a _
  simp [sign, Bool.and_comm]

lemma dot (s t : Cube A) :
    (∑ x, chi s x * chi t x) = if s = t then (Fintype.card (Cube A) : ℝ) else 0 := by
  have h (i j : Bool) : ∑ b : Bool, sign i b * sign j b = if i = j then 2 else 0 := by
    cases i <;> cases j <;> rw [Fintype.sum_bool] <;> norm_num [sign]
  calc
    _ = ∏ a, ∑ b : Bool, sign (s a) b * sign (t a) b := by
      rw [Fintype.prod_sum]
      simp only [chi,prod_mul_distrib]
    _ = _ := by
      simp only [h, Fintype.prod_ite_zero, prod_const, card_univ, ← funext_iff]
      simp [Cube]

lemma ortho (s t : Cube A) :
    (𝔼 x, chi s x * chi t x) = if s = t then (1:ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card,dot]
  split
  · exact div_self (by positivity)
  · exact zero_div _

theorem inversion (f : Cube A → ℝ) (x : Cube A) : synth (hat f) x = f x := by
  unfold synth hat
  simp only [expect_mul]
  rw [← expect_sum_comm]
  have he (y : Cube A) :
      (∑ s, f y * chi s y * chi s x) =
        f y * (if y = x then (Fintype.card (Cube A) : ℝ) else 0) := by
    rw [← dot, mul_sum]
    exact sum_congr rfl fun s _ ↦ by rw [symmetric s y, symmetric s x, mul_assoc]
  simp only [he, Fintype.expect_eq_sum_div_card, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  exact mul_div_cancel_right₀ _ (by positivity)

lemma synth_hat (g : Cube A → ℝ) (s : Cube A) : hat (synth g) s = g s := by
  unfold hat synth
  simp only [sum_mul, expect_sum_comm, mul_assoc, ← mul_expect, ortho]
  simp [mul_ite]

theorem parseval (f : Cube A → ℝ) : (𝔼 x, (f x)^2) = ∑ s, (hat f s)^2 := by
  calc
    _ = 𝔼 x, synth (hat f) x * f x := by simp only [inversion,sq]
    _ = ∑ s, hat f s * (𝔼 x, f x * chi s x) := by
      simp only [synth,sum_mul,expect_sum_comm,mul_expect]
      apply sum_congr rfl
      intro s _
      apply expect_congr rfl
      intro x _
      ring
    _ = _ := by simp only [sq,hat]

lemma synth_norm (g : Cube A → ℝ) : (𝔼 x, (synth g x)^2) = ∑ s, (g s)^2 := by
  rw [parseval]
  simp only [synth_hat]

def single (a : A) : Cube A := fun j ↦ decide (a = j)

def translate (y : Cube A) : Cube A ≃ Cube A where
  toFun x := fun a ↦ y a ^^ x a
  invFun x := fun a ↦ y a ^^ x a
  left_inv x := by funext a; simp
  right_inv x := by funext a; simp

omit [DecidableEq A] in
lemma chi_xor (s x y : Cube A) :
    chi s (fun a ↦ x a ^^ y a) = chi s x * chi s y := by
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  change sign (s a) (x a ^^ y a) = sign (s a) (x a) * sign (s a) (y a)
  cases s a <;> cases x a <;> cases y a <;> norm_num [sign]

lemma chi_single {a : A} {s : Cube A} (hs : a ∈ supp s) : chi s (single a) = -1 := by
  have he := (mem_filter.mp hs).2
  calc
    _ = ∏ j, if a = j then (-1:ℝ) else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases h : a = j
      · subst j; simp [single,sign,he]
      · simp [single,sign,h]
    _ = _ := Fintype.prod_ite_eq a (fun _ ↦ (-1:ℝ))

lemma hat_vanish {s : Cube A} {d : ℕ} {f : Cube A → ℝ}
    (hf : Local d f) (hs : d < (supp s).card) : hat f s = 0 := by
  induction hf with
  | atom f t ht h =>
    have hn : ¬ supp s ⊆ t := fun he ↦ (not_le_of_gt hs) ((card_le_card he).trans ht)
    obtain ⟨a,ha,hna⟩ := not_subset.mp hn
    let e := translate (single a)
    have he : hat f s = 𝔼 x, -(f x * chi s x) := by
      apply Fintype.expect_equiv e
      intro x
      have hfx : f x = f (e x) := by
        apply h
        intro j hj
        have hh : a ≠ j := fun h' ↦ hna (h' ▸ hj)
        simp [e,translate,single,hh]
      have hsx : chi s (e x) = -chi s x := by
        change chi s (fun j ↦ single a j ^^ x j) = _
        rw [chi_xor,chi_single ha,neg_one_mul]
      rw [hfx,hsx,mul_neg,neg_neg]
    rw [expect_neg_distrib] at he
    unfold hat at *
    linarith
  | add h g ih ig =>
    unfold hat at *
    simp only [add_mul, expect_add_distrib, ih, ig, zero_add]

end
end TruthMines.Results.BooleanOracle.Switch.Walsh
