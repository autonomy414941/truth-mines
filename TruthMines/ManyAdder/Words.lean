module

public import TruthMines.ManyAdder.Binomial
public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Tactic.LinearCombination

/-!
# Independent binary inputs and their coordinatewise integer sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.ManyAdder

open Finset Function Real
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Output (h n : ℕ) := Fin n → Count h
abbrev Inputs (h n : ℕ) := Fin h → Word n
abbrev Weights (h n : ℕ) := Fin h → Word n → ℝ

variable {h n : ℕ}

def count (b : Word h) : Count h :=
  ⟨(univ.filter (fun i ↦ b i)).card, Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

def output (u : Inputs h n) : Output h n :=
  fun j ↦ count (fun i ↦ u i j)

theorem output_val (u : Inputs h n) (j : Fin n) :
    (output u j).val = ∑ i, (u i j).toNat := by
  have he (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [he, sum_boole, Nat.cast_id, output, count]

/-- At each input tuple the weights multiply. The sum is over the entire
fiber, including different representations of the same integer sum. -/
def mass (p : Weights h n) (s : Output h n) : ℝ :=
  ∑ u : Inputs h n, if output u = s then ∏ i, p i (u i) else 0

def Valid (p : Weights h n) : Prop :=
  (∀ i x, 0 ≤ p i x) ∧ (∀ i, ∑ x, p i x = 1)

theorem mass_nonneg {p : Weights h n} (hp : Valid p) (s : Output h n) :
    0 ≤ mass p s := by
  exact sum_nonneg fun _ _ ↦ by
    split; exact prod_nonneg fun _ _ ↦ hp.1 _ _; exact le_rfl

theorem mass_total {p : Weights h n} (hp : Valid p) : ∑ s, mass p s = 1 := by
  unfold mass
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, ← Fintype.prod_sum p, hp.2, prod_const_one]

theorem mass_scale (p : Weights h n) (r : Fin h → ℝ) (s : Output h n) :
    mass (fun i x ↦ r i * p i x) s = (∏ i, r i) * mass p s := by
  simp only [mass, prod_mul_distrib, mul_sum, mul_ite, mul_zero]

/-- Split off the first coordinate in a sum over words. -/
theorem sum_cons {α : Type} [Fintype α] (f : (Fin (n+1) → α) → ℝ) :
    ∑ w, f w = ∑ b : α, ∑ u : Fin n → α, f (Fin.cons b u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ α)) f, Fintype.sum_prod_type]
  rfl

def join (b : Word h) (u : Inputs h n) : Inputs h (n+1) :=
  fun i ↦ Fin.cons (b i) (u i)

private def splitInputs (h n : ℕ) : Word h × Inputs h n ≃ Inputs h (n+1) where
  toFun z := join z.1 z.2
  invFun x := (fun i ↦ x i 0, fun i ↦ Fin.tail (x i))
  left_inv z := by simp [join]
  right_inv x := by funext i; exact Fin.cons_self_tail (x i)

theorem output_join (b : Word h) (u : Inputs h n) :
    output (join b u) = Fin.cons (count b) (output u) := by
  funext j
  cases j using Fin.cases <;> simp [output, join]

theorem mass_cons (p : Weights h (n+1)) (k : Count h) (s : Output h n) :
    mass p (Fin.cons k s) =
      ∑ b : Word h, ∑ u : Inputs h n,
        if count b = k ∧ output u = s then ∏ i, p i (Fin.cons (b i) (u i)) else 0 := by
  rw [mass, ← Equiv.sum_comp (splitInputs h n), Fintype.sum_prod_type]
  simp only [splitInputs, Equiv.coe_fn_mk, output_join, Fin.cons_inj]
  rfl

end TruthMines.ManyAdder
