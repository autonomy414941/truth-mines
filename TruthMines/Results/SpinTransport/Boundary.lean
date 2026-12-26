module

public import TruthMines.Results.SpinTransport.Blocks

/-!
# An almost-conserved ordered tensor

Inside the window the two continuity equations telescope. Only adjacent-site
contacts remain, and each contact is itself a difference of spins. Averaging the
window over its own length makes the boundary cost at most six in tracial norm,
uniformly even as the chain outside the window grows.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

def area (n p m : ℕ) := ∑ j ∈ range m, block n x p j * spin n y (p+j+1)

def charge (n p m : ℕ) := (m:ℝ)⁻¹ • ∑ a ∈ range m, area n (p+a) m

variable {n p m : ℕ}

private lemma block_succ (n : ℕ) (a : Axis) (p m : ℕ) :
    block n a p (m+1) = block n a p m + spin n a (p+m+1) :=
  sum_range_succ _ _

private lemma area_rate_aux (h : p+m+2 < n) :
    rate (generator n) (area n p (m+1)) =
      spin n z (p+1) - spin n z (p+m+1) +
        current n x p * block n y (p+1) m - block n x p m * current n y (p+m+1) := by
  induction m with
  | zero => simp [area, block, rate]
  | succ m ih =>
    rw [area, sum_range_succ]
    change rate _ (area n p (m+1) + _) = _
    rw [rate_add, ih (by omega), rate_mul, block_rate x (by omega),
      continuity_eq y (by omega), block_succ, block_succ]
    have hc : -current n x (p+m+1) * spin n y (p+m+1+1) +
        spin n x (p+m+1) * current n y (p+m+1) =
        spin n z (p+m+1) - spin n z (p+m+1+1) := contact x (by omega)
    rw [show p+1+m = p+m+1 by omega, show p+m.succ = p+m+1 by omega]
    simp only [sub_mul, mul_sub, mul_add, add_mul, neg_mul] at hc ⊢
    rw [← sub_eq_zero] at hc ⊢
    exact Eq.trans (by abel) hc

theorem area_rate (hm : 0 < m) (h : p+m+1 < n) :
    rate (generator n) (area n p m) =
      spin n z (p+1) - spin n z (p+m) +
        current n x p * block n y (p+1) (m-1) - block n x p (m-1) * current n y (p+m) := by
  cases m with
  | zero => omega
  | succ k => exact area_rate_aux h

private lemma grid_bound (m : ℕ) (f : ℕ → ℕ → Chain n)
    (hu : ∀ i j, size (f i j) = 1)
    (ho : ∀ i < m, ∀ j < m-1, ∀ k < m, ∀ l < m-1,
      i ≠ k ∨ j ≠ l → pair (f i j) (f k l) = 0) :
    size (∑ i ∈ range m, ∑ j ∈ range (m-1), f i j) ≤ m := by
  rw [← Finset.sum_product']
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_orth_unit _ _ (by intro a _; exact hu _ _) (by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl hn
    simp only [mem_product, mem_range] at hij hkl
    exact ho i hij.1 j hij.2 k hkl.1 l hkl.2 (by by_contra! h; exact hn (Prod.ext h.1 h.2))),
    card_product, card_range, card_range, Nat.cast_mul, sq]
  gcongr
  omega

private lemma left_words (a b : Axis) (h : p+2*m+1 < n) :
    size (∑ i ∈ range m, ∑ j ∈ range (m-1), spin n a (p+i) *
      spin n b (p+i+1) * spin n y (p+i+1+j+1)) ≤ m := by
  refine grid_bound _ _ (fun _ _ => three_size ..) ?_
  intro i hi j hj k hk l hl hn
  rcases lt_trichotomy i k with hlt | he | hgt
  · apply pair_three_left <;> omega
  · subst k
    rw [pair_three_last]
    apply spin_orth <;> omega
  · rw [pair_swap]
    apply pair_three_left <;> omega

private lemma right_words (a b : Axis) (h : p+2*m+1 < n) :
    size (∑ i ∈ range m, ∑ j ∈ range (m-1), spin n x (p+i+j+1) *
      spin n a (p+i+m) * spin n b (p+i+m+1)) ≤ m := by
  refine grid_bound _ _ (fun _ _ => three_size ..) ?_
  intro i hi j hj k hk l hl hn
  rcases lt_trichotomy i k with hlt | he | hgt
  · rw [pair_swap]
    apply pair_three_right <;> omega
  · subst k
    rw [pair_three_first]
    apply spin_orth <;> omega
  · apply pair_three_right <;> omega

private lemma left_border (h : p+2*m+1 < n) :
    size (∑ i ∈ range m, current n x (p+i) * block n y (p+i+1) (m-1)) ≤ 2*m := by
  simp only [current, block, sub_mul, mul_sum, sum_sub_distrib]
  rw [two_mul]
  exact (size_sub _ _).trans (add_le_add (left_words _ _ h) (left_words _ _ h))

private lemma right_border (h : p+2*m+1 < n) :
    size (∑ i ∈ range m, block n x (p+i) (m-1) * current n y (p+i+m)) ≤ 2*m := by
  simp only [current, block, mul_sub, sum_mul, sum_sub_distrib, ← Matrix.mul_assoc]
  rw [two_mul]
  exact (size_sub _ _).trans (add_le_add (right_words _ _ h) (right_words _ _ h))

theorem charge_rate (hm : 0 < m) (h : p+2*m+1 < n) :
    size (rate (generator n) (charge n p m)) ≤ 6 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [charge, rate_smul, rate_sum, size_smul, abs_of_pos (by positivity),
    inv_mul_le_iff₀ hm']
  rw [sum_congr rfl (fun i hi => area_rate (p := p+i) (n := n) hm
    (by have := mem_range.mp hi; omega))]
  simp only [sum_sub_distrib, sum_add_distrib]
  have hz (f : ℕ → ℕ) : size (∑ i ∈ range m, spin n z (f i)) ≤ m := by
    simpa using size_sum_le (range m) (fun i => spin n z (f i))
      (fun _ _ => (spin_size ..).le)
  refine (size_sub _ _).trans ((add_le_add (size_add _ _) (right_border h)).trans ?_)
  refine (add_le_add (add_le_add (size_sub _ _) (left_border h)) le_rfl).trans ?_
  linarith [hz (fun i => p+i+1), hz (fun i => p+i+m)]

end TruthMines.Results.SpinTransport
