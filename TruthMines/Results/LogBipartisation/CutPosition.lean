module

public import TruthMines.Results.LogBipartisation.Rings

/-!
# Choosing cut positions avoiding a prescribed set

Rows are indexed before identifying the two copies of the bottom cycle.
An offset on row p fixes the offsets on every row by scaling and rounding
down. Each selected site in rows j ≥ p can rule out at most one choice.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

structure Cut (m : ℕ) where
  pos : ℕ → ℕ
  bound : ∀ j, pos j < width m j
  refine : ∀ j, 3 * pos j ≤ pos (j+1) ∧ pos (j+1) ≤ 3 * pos j + 2

def Cut.marked {m : ℕ} (a : Cut m) (j i : ℕ) : Prop :=
  i = a.pos j ∨ i = a.pos j + width m j

private def offset (p b j : ℕ) :=
  if p ≤ j then 3^(j-p) * b else b / 3^(p-j)

private lemma scale {p j : ℕ} (m : ℕ) (h : p ≤ j) :
    width m j = width m p * 3^(j-p) := by
  rw [width, width, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private def radial {m p : ℕ} (b : ℕ) (hb : b < width m p) : Cut m where
  pos := offset p b
  bound := by
    intro j
    unfold offset
    split
    next h =>
      rw [scale m h, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
    next h =>
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← scale m (by omega)]
      exact hb
  refine := by
    intro j
    by_cases h : p ≤ j
    · simp only [offset, ite_eq_left h, ite_eq_left (show p ≤ j+1 by omega),
        show j+1-p = j-p+1 by omega, pow_succ', Nat.mul_assoc]
      omega
    · have h₁ : offset p b j = offset p b (j+1) / 3 := by
        have h₂ : offset p b (j+1) = b / 3^(p-(j+1)) := by
          unfold offset
          split
          next hj => rw [show j+1 = p by omega]; simp
          next => rfl
        rw [h₂, offset, ite_eq_right h, show p-j = p-(j+1)+1 by omega, pow_succ,
          Nat.div_div_eq_div_mul]
      omega

private def forbidden (m p : ℕ) (v : Site) :=
  (if v.2 < width m v.1 then v.2 else v.2 - width m v.1) / 3^(v.1-p)

private lemma forbidden_eq {m p b j i : ℕ} (hb : b < width m p) (hj : p ≤ j)
    (hi : (radial b hb).marked j i) : forbidden m p (site m j i) = b := by
  have ha := (radial b hb).bound j
  suffices hh : (if (site m j i).2 < width m j then (site m j i).2
      else (site m j i).2 - width m j) = (radial b hb).pos j by
    unfold forbidden
    rw [row, hh]
    change offset p b j / 3^(j-p) = b
    rw [offset, ite_eq_left hj, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  unfold Cut.marked at hi
  simp only [site]
  split_ifs <;> omega

lemma choose_cut {m p : ℕ} (W : Finset Site) (h : W.card < width m p) :
    ∃ a : Cut m, ∀ j i, site m j i ∈ W → a.marked j i → j < p := by
  have h₁ : ¬ range (width m p) ⊆ W.image (forbidden m p) := by
    intro hs
    have := (card_le_card hs).trans card_image_le
    rw [card_range] at this
    omega
  obtain ⟨b, hb, hno⟩ := not_subset.mp h₁
  refine ⟨radial b (mem_range.mp hb), ?_⟩
  intro j i hv hi
  by_contra! hj
  exact hno (mem_image.mpr ⟨_, hv, forbidden_eq _ hj hi⟩)

lemma missing_row {R : ℕ} (W : Finset Site) (hn : W.card < R) :
    ∃ h, 1 ≤ h ∧ h ≤ R ∧ ∀ v ∈ W, v.1 ≠ h := by
  have ha : ¬ Icc 1 R ⊆ W.image Prod.fst := by
    intro hs
    have := (card_le_card hs).trans card_image_le
    rw [Nat.card_Icc] at this
    omega
  obtain ⟨h, hh, hno⟩ := not_subset.mp ha
  exact ⟨h, (mem_Icc.mp hh).1, (mem_Icc.mp hh).2, fun v hv he =>
    hno (mem_image.mpr ⟨v, hv, he⟩)⟩

end Rings
end TruthMines.Results.LogBipartisation
