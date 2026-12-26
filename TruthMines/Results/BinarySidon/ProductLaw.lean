module

public import TruthMines.Results.BinarySidon.Tensor
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Information variance of an independent Bernoulli word
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

variable {p : ℝ} {n : ℕ}

def law (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def prob (p : ℝ) {n : ℕ} (x : Word n) : ℝ := product (law p) x

theorem law_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : Bool) : 0 < law p b := by
  unfold law
  split
  · exact hp.1
  · exact sub_pos.mpr hp.2

theorem prob_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (x : Word n) : 0 < prob p x :=
  by unfold prob product; exact prod_pos fun _ _ ↦ law_pos hp _

theorem prob_shuffle (p : ℝ) (σ : Reorder n) (x : Word n) :
    prob p (shuffle σ x) = prob p x :=
  Equiv.prod_comp σ (fun i ↦ law p (x i))

theorem prob_cons (p : ℝ) (b : Bool) (x : Word n) :
    prob p (Fin.cons b x) = law p b * prob p x :=
  product_cons _ _ _

theorem prob_total (p : ℝ) (n : ℕ) : ∑ x : Word n, prob p x = 1 := by
  have he : ∑ b, law p b = 1 := by simp [law]
  simpa only [prob, product, he, prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ law p b)).symm

def centered (p : ℝ) {n : ℕ} (x : Word n) : ℝ := log (prob p x) + n * binEntropy p

def noise (p : ℝ) (b : Bool) : ℝ := log (law p b) + binEntropy p

def variance (p : ℝ) : ℝ := ∑ b, law p b * noise p b ^ 2

theorem noise_mean (p : ℝ) : ∑ b, law p b * noise p b = 0 := by
  simp [law, noise, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

theorem centered_cons (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : Bool) (x : Word n) :
    centered p (Fin.cons b x) = noise p b + centered p x := by
  rw [centered, prob_cons, log_mul (law_pos hp _).ne' (prob_pos hp _).ne', centered, noise]
  push_cast
  ring

theorem centered_mean (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∑ x : Word n, prob p x * centered p x = 0 := by
  induction n with
  | zero => simp [centered, prob, product]
  | succ n ih =>
    rw [Core.InformationTheory.BinaryAdder.sum_cons]
    have h (b : Bool) : ∑ x : Word n, prob p (Fin.cons b x) * centered p (Fin.cons b x) =
        law p b * noise p b := by
      simp only [prob_cons, centered_cons hp, mul_add, sum_add_distrib, mul_assoc,
        ← mul_sum, ← sum_mul, prob_total, ih]
      ring
    simp only [h, noise_mean]

theorem centered_square (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∑ x : Word n, prob p x * centered p x ^ 2 = n * variance p := by
  induction n with
  | zero => simp [centered, prob, product]
  | succ n ih =>
    rw [Core.InformationTheory.BinaryAdder.sum_cons]
    have h (b : Bool) :
        ∑ x : Word n, prob p (Fin.cons b x) * centered p (Fin.cons b x) ^ 2 =
        law p b * noise p b ^ 2 + law p b * (n * variance p) := by
      calc
        _ = law p b * noise p b ^ 2 * (∑ x : Word n, prob p x) +
            2 * law p b * noise p b * (∑ x : Word n, prob p x * centered p x) +
            law p b * (∑ x : Word n, prob p x * centered p x ^ 2) := by
              simp only [prob_cons, centered_cons hp, mul_sum, ← sum_add_distrib]
              exact sum_congr rfl fun x _ ↦ by ring
        _ = _ := by rw [prob_total, centered_mean hp, ih]; ring
    have he : ∑ b, law p b = 1 := by simp [law]
    simp only [h, sum_add_distrib, ← sum_mul, he]
    rw [← variance]
    push_cast
    ring

end TruthMines.Results.BinarySidon
