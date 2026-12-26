module

public import TruthMines.Results.EulerianRotation.Timing

/-!
Multiplication by u permutes the nonzero residues. Reordering the
prices by residue turns the sum into a telescoping one.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.EulerianRotation

variable {n u d e : ℕ} [NeZero n] {s : ZMod n}

def arrival (n : ℕ) [NeZero n] (u d : ℕ) : ℤ :=
  ∑ i ∈ Ico 1 d, price u (residue n u i)

lemma arrival_step (n : ℕ) [NeZero n] (u : ℕ) (hd : 1 ≤ d) :
    arrival n u (d+1) = arrival n u d + price u (residue n u d) := by
  exact sum_Ico_succ_top hd _

lemma arrival_two (h : Parameters s u) : arrival n u 2 = 1 := by
  rw [arrival_step n u (d := 1) le_rfl,h.one]
  simp [arrival,price]

lemma arrival_le (n : ℕ) [NeZero n] (hu : 1 ≤ u) (he : e ≤ d) :
    arrival n u e ≤ arrival n u d := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw [mem_Ico] at *
    omega
  intro i _ _
  exact le_trans (by decide : (0:ℤ) ≤ 1) (price_pos hu _)

private lemma reorder (h : Parameters s u) :
    arrival n u n = ∑ D ∈ Ico 1 n, price u D := by
  have hi : Set.InjOn (residue n u) (Ico 1 n : Finset ℕ) := by
    intro i hi j hj
    exact h.inj (mem_Ico.mp hi).2 (mem_Ico.mp hj).2
  have he : (Ico 1 n).image (residue n u) = Ico 1 n := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hi).ge
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨h.positive hl hr,residue_lt ..⟩
  exact (sum_image (f := price u) hi).symm.trans (by rw [he])

private def total (u D : ℕ) : ℤ :=
  if D ≤ u then ((D:ℤ)-1)*(2*(u:ℤ)+2-D)
  else if D ≤ 2*u then (u:ℤ)^2+u-1+((D:ℤ)-1-u)*((D:ℤ)-u)
  else 2*((u:ℤ)+1)*((D:ℤ)-1-u)-(if D=2*u+1 then 2 else 3)

private lemma diff (hu : 1 ≤ u) (D : ℕ) :
    price u D = total u (D+1) - total u D := by
  have cases : D < u ∨ D = u ∨ (u < D ∧ D < 2*u) ∨ D = 2*u ∨
      D = 2*u+1 ∨ 2*u+1 < D := by omega
  rcases cases with h|rfl|⟨h,h'⟩|rfl|rfl|h <;>
    simp (disch := omega) only [price,total,ite_eq_left,ite_eq_right] <;> push_cast <;> ring

lemma arrival_full (h : Parameters s u) :
    arrival n u n = 2*((u:ℤ)+1)*((n:ℤ)-u-1)-3 := by
  have hu := h.pos
  have hn := h.size
  rw [reorder h,sum_congr rfl (fun D _ => diff hu D),sum_Ico_sub _ (by omega)]
  rw [show total u 1 = 0 by simp [total,hu],sub_zero]
  unfold total
  split_ifs <;> first | omega | ring

end TruthMines.Results.EulerianRotation
