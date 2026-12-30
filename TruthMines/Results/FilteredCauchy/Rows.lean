module

public import TruthMines.Results.FilteredCauchy.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

/-! Eliminating a column using two rows with different testing subspaces. -/

public section

namespace TruthMines.Results.FilteredCauchy

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ} {x y w : ℕ → K}


theorem pivot_identity (a b c d u p : K) (had : a+d ≠ 0) (hbd : b+d ≠ 0) :
    (a-b) * (u/(a+d) * (p*((d-c)/(b+d)))) =
      (a+c) * (u/(a+d) * p) - (b+c) * (u/(b+d) * p) := by
  field_simp
  ring

theorem pivot (h : Data n x y w) {i r j : ℕ} (hi : i < n) (hr : r < n) (hj : j < n) :
    (x r-x i) * coeff x y w (i+1) r j =
      (x r+y i) * coeff x y w i r j - (x i+y i) * coeff x y w i i j := by
  unfold coeff
  rw [prod_range_succ]
  exact pivot_identity _ _ _ _ _ _ (h.denominator r hr j hj) (h.denominator i hi j hj)

def evaluate (n : ℕ) (x y w : ℕ → K) (v : ℕ → V) (i r : ℕ) : V :=
  ∑ j ∈ range n, coeff x y w i r j • v j

theorem row_identity (h : Data n x y w) {i r : ℕ} (hi : i < n) (hr : r < n)
    (v : ℕ → V) (B : V →ₗ[K] V →ₗ[K] K) (z : V) :
    (x r-x i) * B (evaluate n x y w v (i+1) r) z =
      (x r+y i) * B (evaluate n x y w v i r) z -
        (x i+y i) * B (evaluate n x y w v i i) z := by
  simp only [evaluate, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← mul_assoc, pivot h hi hr (mem_range.mp hj), sub_mul, mul_assoc, mul_assoc]

def Tests (n : ℕ) (x y w : ℕ → K) (S : ℕ → Submodule K V)
    (B : V →ₗ[K] V →ₗ[K] K) (v : ℕ → V) (i : ℕ) : Prop :=
  ∀ r, i ≤ r → r < n → ∀ z ∈ S r, B (evaluate n x y w v i r) z = 0

theorem tests_step (h : Data n x y w) (S : ℕ → Submodule K V) (hS : Antitone S)
    (v : ℕ → V) (B : V →ₗ[K] V →ₗ[K] K) (i : ℕ) (hi : i < n) :
    Tests n x y w S B v i ↔
      (∀ z ∈ S i, B (transform n x y w v i) z = 0) ∧ Tests n x y w S B v (i+1) := by
  have he : transform n x y w v i = evaluate n x y w v i i := by simp [transform, hi, evaluate]
  rw [he]
  constructor
  · intro ht
    refine ⟨ht i le_rfl hi, ?_⟩
    intro r hir hr z hz
    have hlt : i < r := hir
    have hn : x r-x i ≠ 0 := sub_ne_zero.mpr (fun hh => hlt.ne' (h.left hr hi hh))
    have e := row_identity h hi hr v B z
    rw [ht r hlt.le hr z hz, ht i le_rfl hi z (hS hlt.le hz),
      mul_zero, mul_zero, sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hn
  · rintro ⟨hd, ht⟩ r hir hr z hz
    rcases eq_or_lt_of_le hir with hri | hri
    · subst r
      exact hd z hz
    · have e := row_identity h hi hr v B z
      rw [ht r hri hr z hz, hd z (hS hir hz), mul_zero, mul_zero, sub_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (h.denominator r hr i hi)

theorem tests_split (h : Data n x y w) (S : ℕ → Submodule K V) (hS : Antitone S)
    (v : ℕ → V) (B : V →ₗ[K] V →ₗ[K] K) (i : ℕ) (hi : i ≤ n) :
    Tests n x y w S B v i ↔
      ∀ j, i ≤ j → j < n → ∀ z ∈ S j, B (transform n x y w v j) z = 0 := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨fun _ j hj hjn => (hjn.not_ge hj).elim,
                   fun _ j hj hjn => (hjn.not_ge hj).elim⟩
  | of_succ i hi ih =>
    rw [tests_step h S hS v B i hi, ih]
    constructor
    · rintro ⟨he, ht⟩ j hij hj
      rcases eq_or_lt_of_le hij with heq | heq
      · subst j
        exact he
      · exact ht j heq hj
    · exact fun ht => ⟨ht i le_rfl hi, fun j hji => ht j (Nat.le_of_succ_le hji)⟩

theorem system_split (h : Data n x y w) (S : ℕ → Submodule K V) (hS : Antitone S)
    (v : ℕ → V) (B : V →ₗ[K] V →ₗ[K] K) :
    System n x y w S B v ↔ Separate n S B (transform n x y w v) := by
  have he := tests_split h S hS v B 0 (Nat.zero_le n)
  simpa [Tests, System, Separate, evaluate, coeff, map_sum, LinearMap.sum_apply] using he

end TruthMines.Results.FilteredCauchy
