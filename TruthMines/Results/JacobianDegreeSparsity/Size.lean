module

public import TruthMines.Results.JacobianDegreeSparsity.Cover


/-!
# Bounding the size of the explicit cover
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeSparsity

open Finset

variable {N g n i : ℕ}

/-- Largest divisor count up to N. -/
def peak (N : ℕ) := (Icc 1 N).sup fun d => d.divisors.card

theorem tau_le {d : ℕ} (hd : d ≤ N) : d.divisors.card ≤ peak N := by
  rcases d.eq_zero_or_pos with h|h
  · simp [h]
  exact le_sup (f := fun t : ℕ => t.divisors.card) (mem_Icc.mpr ⟨h,hd⟩)

theorem peak_pos (h : 0 < N) : 0 < peak N := by
  change 1 ≤ peak N
  simpa using tau_le (d := 1) (N := N) h

private theorem count_choices (hi : i < g) (hn : 0 < n) (he : N = g*n) :
    (choices g n i).card ≤ 2*peak N^2 := by
  have hN : i*n < N := (Nat.mul_lt_mul_of_pos_right hi hn).trans_eq he.symm
  have hN' : n*i < N := (Nat.mul_comm n i).trans_lt hN
  have hil : i ≤ N := (Nat.le_mul_of_pos_right i hn).trans hN.le
  unfold choices
  rw [two_mul,sq]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (card_biUnion_le_card_mul _ _ (peak N) ?_).trans
      (Nat.mul_le_mul_right _ (tau_le hN'.le))
    intro D hD
    have hu := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hD).2) (Nat.dvd_of_mem_divisors hD)
    exact card_image_le.trans (tau_le (by omega))
  refine (card_biUnion_le_card_mul _ _ (peak N) ?_).trans
    (Nat.mul_le_mul_right _ (tau_le hil))
  intro l _
  exact card_image_le.trans (tau_le (by omega))

private theorem count_block (hg : g ∈ N.divisors) :
    (insert g (candidates N g)).card ≤ 3*N.sqrt*peak N^2 := by
  have h := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hs := Nat.sqrt_pos.mpr h
  have hp := peak_pos h
  have ht := Nat.mul_pos hs (pow_pos hp 2)
  apply (card_insert_le _ _).trans
  rw [candidates]
  split_ifs with hl
  · have he : N = g*(N/g) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
    have hn := Nat.pos_of_mul_pos_left (he ▸ h : 0 < g*(N/g))
    have hu : (Icc 1 (g-1)).card ≤ N.sqrt := by rw [Nat.card_Icc]; omega
    have h₁ := card_biUnion_le_card_mul (Icc 1 (g-1)) (choices g (N/g))
      (2*peak N^2) (fun i hi =>
        count_choices (i := i) (g := g) (by have := mem_Icc.mp hi; omega) hn he)
    have h₂ := h₁.trans (Nat.mul_le_mul_right _ hu)
    nlinarith
  have hu : (Icc 1 N.sqrt).card = N.sqrt := by rw [Nat.card_Icc]; omega
  have h₁ : ((Icc 1 N.sqrt).image fun m => g*m).card ≤ N.sqrt := card_image_le.trans_eq hu
  have h₂ := Nat.le_mul_of_pos_right N.sqrt (pow_pos hp 2)
  nlinarith

/-- No asymptotics or field choices enter this bound for the finite cover. -/
theorem count_cover (h : 0 < N) : (cover N).card ≤ 4*N.sqrt*peak N^3 := by
  have hu := card_biUnion_le_card_mul N.divisors (fun g => insert g (candidates N g))
    (3*N.sqrt*peak N^2) (fun _ hg => count_block hg)
  have ht := hu.trans (Nat.mul_le_mul_right _ (tau_le (Nat.le_refl N)))
  apply (card_insert_le _ _).trans
  have hp := Nat.mul_pos (Nat.sqrt_pos.mpr h) (pow_pos (peak_pos h) 3)
  nlinarith

end TruthMines.JacobianDegreeSparsity
