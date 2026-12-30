module

public import TruthMines.Results.FractionalSpectrum.Pullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At parameter 1/2, a row of the kernel is the average indicator of
a random two-letter independent set containing its index. Products
of these sets have small preimages. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b : ℕ}

private def prob (y t : Y d) : ℝ := layer d y t / 2

private theorem prob_sum (hd : 0 < d) (y : Y d) : ∑ t, prob y t = 1 := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  unfold prob
  rw [← sum_div, Fintype.sum_prod_type]
  simp [layer, mul_div_cancel₀ _ h.ne', neighbors_row]

private theorem prob_pos (y t : Y d) : 0 ≤ prob y t :=
  div_nonneg (div_nonneg (neighbors_pos _ _) (Nat.cast_nonneg _)) (by norm_num)

private theorem prob_near {y t : Y d} (h : prob y t ≠ 0) : Near y.1 t.1 := by
  by_contra hn
  simp [prob,layer,neighbors, SimpleGraph.adjMatrix_apply,hn] at h

private theorem half_average (hd : 0 < d) (y z : Y d) :
    kernel d (1/2) y z = ∑ t, prob y t * (if z = y ∨ z = t then 1 else 0) := by
  by_cases e : z = y
  · subst z
    simp [kernel_diag, prob_sum hd]
  · simp [kernel, IdK, e, Ne.symm e, mul_ite, prob]
    ring

private def box (f : Input d a n → Output d b n) (x : Input d a n) (t : Word (Y d) n) :=
  univ.filter fun y => (f x).1 = (f y).1 ∧ ∀ i, (f y).2 i = (f x).2 i ∨ (f y).2 i = t i

private theorem box_size (hd : 3 ≤ d) {f : Input d a n → Output d b n} (hf : Reflects f)
    (x : Input d a n) (t : Word (Y d) n) (h : (∏ i, prob ((f x).2 i) (t i)) ≠ 0) :
    #(box f x t) ≤ (2*width d)^n := by
  apply preimage_bound hd hf
  intro y hy z hz
  obtain ⟨ey,qy⟩ := (mem_filter.mp hy).2
  obtain ⟨ez,qz⟩ := (mem_filter.mp hz).2
  refine ⟨ey.symm.trans ez, fun i => ?_⟩
  have p := prob_near (y := (f x).2 i) (t := t i)
    (fun e => h (prod_eq_zero (mem_univ i) e))
  rcases qy i with e|e <;> rcases qz i with k|k <;> rw [e,k]
  · exact .inl rfl
  · exact .inr p
  · exact .inr p.symm
  · exact .inl rfl

private theorem sample_average (hd : 0 < d) (f : Input d a n → Output d b n)
    (x y : Input d a n) :
    sample f (1/2) x y = ∑ t : Word (Y d) n, (∏ i, prob ((f x).2 i) (t i)) *
      (if y ∈ box f x t then 1 else 0) := by
  rw [sample_apply]
  by_cases e : (f x).1 = (f y).1
  · rw [ite_eq_left e]
    simp_rw [half_average hd, Fintype.prod_sum, prod_mul_distrib]
    apply sum_congr rfl
    intro t _
    simp [prod_boole, box, e]
  · simp [e, box]

private theorem count_mem {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) :
    (∑ i, if i ∈ s then (1 : ℝ) else 0) = #s := by
  rw [← sum_filter]
  simp

theorem half_row (hd : 3 ≤ d) {f : Input d a n → Output d b n} (hf : Reflects f)
    (x : Input d a n) : ∑ y, sample f (1/2) x y ≤ (2*(width d : ℝ))^n := by
  have hd' : 0 < d := by omega
  have h : ∑ t : Word (Y d) n, (∏ i, prob ((f x).2 i) (t i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Y d) (fun i z => prob ((f x).2 i) z)]
    simp [prob_sum hd']
  simp_rw [sample_average hd']
  rw [sum_comm]
  conv_rhs => rw [← one_mul ((2 * (width d : ℝ))^n), ← h, sum_mul]
  apply sum_le_sum
  intro t _
  rw [← mul_sum]
  rw [count_mem]
  by_cases p : (∏ i, prob ((f x).2 i) (t i)) = 0
  · rw [p, zero_mul, zero_mul]
  · apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => prob_pos _ _)
    exact_mod_cast box_size hd hf x t p

theorem output_bound (hd : 3 ≤ d) {f : Input d a n → Output d b n} (hf : Reflects f)
    {z : ℝ} (hz : 1/2 ≤ z) (hz' : z ≤ beta) :
    total (sample f z) ≤ vol d a n * (width d * rowWeight z)^n := by
  have h : total (sample f (1/2)) ≤ vol d a n * (2*(width d : ℝ))^n := by
    simpa only [total, vol, card_univ, nsmul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun x _ => half_row hd hf x)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^n)
  have hr := rowWeight_pos (by linarith : 0 ≤ z)
  refine (sample_order (by omega) f hz hz').trans
    ((mul_le_mul_of_nonneg_left h (pow_nonneg hr.le _)).trans (le_of_eq ?_))
  simp only [mul_pow]
  ring

end TruthMines.Results.FractionalSpectrum
