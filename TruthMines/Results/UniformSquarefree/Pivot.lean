module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# An ultrametric interpolation ball

Among the interpolation nodes choose one minimizing the product of the
other distances. Throughout its nearest-neighbour ball, *all* the Lagrange
basis polynomials have norm at most one.
-/

@[expose] public section

open Finset Polynomial
noncomputable section
namespace UniformSquarefree

variable {p : ℕ} [Fact p.Prime] {s : Finset ℕ} {a b : ℕ} {x : ℚ}

def weight (p : ℕ) (s : Finset ℕ) (a : ℕ) :=
  ∏ i ∈ s.erase a, padicNorm p ((a : ℚ) - i)

lemma weight_pos : 0 < weight p s a := by
  apply prod_pos
  intro i hi
  exact lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero
    (sub_ne_zero.mpr (Nat.cast_injective.ne (mem_erase.mp hi).1.symm))).symm

lemma pivot (ha : a ∈ s) (hb : b ∈ s)
    (hx : ∀ i ∈ s, i ≠ a → padicNorm p (x - a) ≤ padicNorm p ((a : ℚ) - i)) :
    ∏ i ∈ s.erase b, padicNorm p (x - i) ≤ weight p s a := by
  have hh (i : ℕ) (hi : i ∈ s.erase a) :
      padicNorm p (x - i) ≤ padicNorm p ((a : ℚ) - i) := by
    obtain ⟨hne,h⟩ := mem_erase.mp hi
    calc padicNorm p (x - i)
      _ = padicNorm p (x - a + ((a : ℚ) - i)) := by rw [sub_add_sub_cancel]
      _ ≤ _ := padicNorm.nonarchimedean.trans (max_le (hx _ h hne) le_rfl)
  by_cases he : a = b
  · subst b
    exact prod_le_prod₀ (fun _ _ => padicNorm.nonneg _) hh
  have h₁ : a ∈ s.erase b := mem_erase.mpr ⟨he,ha⟩
  have h₂ : b ∈ s.erase a := mem_erase.mpr ⟨(Ne.symm he),hb⟩
  unfold weight
  rw [← prod_erase_mul _ _ h₁, ← prod_erase_mul _ _ h₂, erase_right_comm]
  exact mul_le_mul
    (prod_le_prod₀ (fun _ _ => padicNorm.nonneg _) fun i hi => hh i (mem_of_mem_erase hi))
    (hx b hb (Ne.symm he)) (padicNorm.nonneg _) (prod_nonneg fun _ _ => padicNorm.nonneg _)

lemma norm_product (s : Finset ℕ) (f : ℕ → ℚ) :
    padicNorm p (∏ i ∈ s, f i) = ∏ i ∈ s, padicNorm p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha,padicNorm.mul,ih]

lemma basis_bound (ha : a ∈ s) (hb : b ∈ s) (h : weight p s a ≤ weight p s b)
    (hx : ∀ i ∈ s, i ≠ a → padicNorm p (x - a) ≤ padicNorm p ((a : ℚ) - i)) :
    padicNorm p ((Lagrange.basis s (fun i : ℕ => (i : ℚ)) b).eval x) ≤ 1 := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C,
    eval_sub, eval_X, ← div_eq_inv_mul, norm_product, padicNorm.div,prod_div_distrib]
  exact (div_le_one₀ weight_pos).mpr ((pivot ha hb hx).trans h)

end UniformSquarefree
