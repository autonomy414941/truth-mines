module

public import TruthMines.Core.InformationTheory.FiniteEntropy
public import TruthMines.IntegerAdder.Packing

/-!
# A noise experiment with at most one collision per distinct pair of shifts
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

variable {A Z Y : Type} [Fintype A] [Fintype Z] [Nonempty A]

/-- At each fixed noise value the output determines the input. Two distinct
noise values give at most one ordered pair of inputs with matching outputs. -/
structure Sparse (f : Z → A → Y) : Prop where
  inj : ∀ z, Injective (f z)
  unique : ∀ {z w}, z ≠ w → ∀ {a b c d}, f z a = f w b → f z c = f w d → (a,b) = (c,d)

def sample (A : Type) [Fintype A] [Nonempty A] (p : Law Z) : Law (Z × A) where
  w t := p.w t.1 * (Law.uniform A).w t.2
  nonneg t := mul_nonneg (p.nonneg _) ((Law.uniform A).nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, Law.total, mul_one]

theorem sample_mean (p : Law Z) (f : Z × A → ℝ) :
    (sample A p).mean f = p.mean (fun z ↦ (Law.uniform A).mean (fun a ↦ f (z,a))) := by
  simp only [Law.mean, sample, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem sample_swap (p : Law Z) (f : Z × A → ℝ) :
    (sample A p).mean f = (Law.uniform A).mean (fun a ↦ p.mean (fun z ↦ f (z,a))) := by
  rw [sample_mean]
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

variable {f : Z → A → Y}

def crossing (f : Z → A → Y) (z w : Z) : Finset (A × A) :=
  univ.filter fun t ↦ f z t.1 = f w t.2

omit [Nonempty A] [Fintype Z] in
theorem Sparse.crossing_bound (hf : Sparse f) (z w : Z) :
    ((crossing f z w).card : ℝ) ≤ 1 + if w = z then (Fintype.card A : ℝ) else 0 := by
  by_cases h : w = z
  · subst w
    have hc : (crossing f z z).card ≤ (univ : Finset A).card := by
      apply card_le_card_of_injOn Prod.fst (fun a _ ↦ mem_univ _)
      intro u hu v hv e
      exact Prod.ext e (((hf.inj z) (mem_filter.mp hu).2).symm.trans
        (e.trans ((hf.inj z) (mem_filter.mp hv).2)))
    rw [ite_eq_left rfl]
    rw [card_univ] at hc
    exact (Nat.cast_le.mpr hc).trans (by linarith)
  · have hc : (crossing f z w).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      exact hf.unique (Ne.symm h) (mem_filter.mp hu).2 (mem_filter.mp hv).2
    rw [ite_eq_right h, add_zero]
    exact_mod_cast hc

theorem cell_total (p : Law Z) (f : Z → A → Y) (z : Z) :
    ∑ a, (sample A p).cell (uncurry f) (f z a) =
      (∑ w, (crossing f z w).card * p.w w) / (Fintype.card A : ℝ) := by
  simp only [Law.cell, sum_filter, Fintype.sum_prod_type, sample, Law.uniform]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun w _ ↦ ?_
  have he : ∑ a, ∑ b, (if f w b = f z a then p.w w * (Fintype.card A : ℝ)⁻¹ else 0) =
      ∑ _t ∈ crossing f z w, p.w w * (Fintype.card A : ℝ)⁻¹ := by
    rw [crossing, sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
      by_cases hh : f w b = f z a
      · simp [hh]
      · simp [hh, Ne.symm hh]
  exact he.trans (by rw [sum_const, nsmul_eq_mul, ← mul_assoc])

theorem Sparse.cell_bound (hf : Sparse f) (p : Law Z) (z : Z) :
    ∑ a, (sample A p).cell (uncurry f) (f z a) ≤
      (1 + (Fintype.card A : ℝ) * p.w z) / (Fintype.card A : ℝ) := by
  rw [cell_total]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hf.crossing_bound z w)
    (p.nonneg w)).trans_eq ?_
  simp [add_mul, sum_add_distrib, ite_mul, p.total]

end TruthMines.SidonNoise
