module

public import TruthMines.Results.SpinTransport.Words

/-!
# Block observables and continuity

`box n a p m l` is the sum of magnetizations of `l` successive translates of
the length `m` block starting at site `p+1`. Its change is the integrated
difference of the currents on two length-`l` intervals.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

def block (n : ℕ) (a : Axis) (p l : ℕ) := ∑ i ∈ range l, spin n a (p+i+1)

def box (n : ℕ) (a : Axis) (p m l : ℕ) := ∑ i ∈ range m, block n a (p+i) l

def flux (n : ℕ) (a : Axis) (p l : ℕ) := ∑ i ∈ range l, current n a (p+i)

variable {n p m l : ℕ}

theorem block_adj (n : ℕ) (a : Axis) (p l : ℕ) : (block n a p l)ᴴ = block n a p l := by
  simp [block, conjTranspose_sum, spin_adj]

theorem box_adj (n : ℕ) (a : Axis) (p m l : ℕ) : (box n a p m l)ᴴ = box n a p m l := by
  simp [box, conjTranspose_sum, block_adj]

theorem box_swap (n : ℕ) (a : Axis) (p m l : ℕ) : box n a p m l = box n a p l m := by
  unfold box block
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [show p+j+i = p+i+j by omega]

theorem block_rate (a : Axis) (h : p+l+1 < n) :
    rate (generator n) (block n a p l) = current n a p - current n a (p+l) := by
  unfold block
  rw [rate_sum]
  convert (sum_range_sub' (fun i => current n a (p+i)) l) using 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact continuity_eq a (by omega)

theorem box_rate (a : Axis) (h : p+m+l < n) :
    rate (generator n) (box n a p m l) = flux n a p l - flux n a (p+m) l := by
  rw [box_swap, box, rate_sum, flux, flux, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [block_rate a (by omega), show p+i+m = p+m+i by omega]

private lemma channel_size (a b : Axis) (hab : a ≠ b) (h : p+l < n) :
    size (∑ i ∈ range l, spin n a (p+i) * spin n b (p+i+1)) = Real.sqrt l := by
  have he := size_orth_unit (range l) (fun i => spin n a (p+i)*spin n b (p+i+1))
    (fun _ _ => two_size _ _ _ _ _) (by
      intro i hi j _ hij
      have := mem_range.mp hi
      rw [pair_two a b hab (by omega) (by omega), ite_eq_right (by omega)])
  rw [card_range] at he
  rw [← he, Real.sqrt_sq (size_nn _)]

theorem flux_size (a : Axis) (h : p+l < n) : size (flux n a p l) ≤ 2*Real.sqrt l := by
  have hn : a.succ ≠ a.pred := by cases a <;> decide
  unfold flux current
  rw [sum_sub_distrib, two_mul]
  exact (size_sub _ _).trans_eq (congrArg₂ (· + ·)
    (channel_size _ _ hn h) (channel_size _ _ (Ne.symm hn) h))

theorem box_rate_size (a : Axis) (h : p+m+l < n) :
    size (rate (generator n) (box n a p m l)) ≤ 4 * Real.sqrt l := by
  rw [box_rate a h]
  refine (size_sub _ _).trans ?_
  linarith [flux_size (p := p) (l := l) (n := n) a (by omega), flux_size a h]

theorem box_step_size (a : Axis) (h : p+m+l < n) {t : ℝ} (ht : 0 < t) :
    size (step (generator n) t (box n a p m l)) ≤ t * (4 * Real.sqrt l) :=
  (step_bound (generator_adj n) ht _).trans
    (mul_le_mul_of_nonneg_left (box_rate_size a h) ht.le)

end TruthMines.Results.SpinTransport
