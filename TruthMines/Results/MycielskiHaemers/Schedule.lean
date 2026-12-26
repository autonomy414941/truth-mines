module

public import TruthMines.Results.MycielskiHaemers.Allocation
public import TruthMines.Results.MycielskiHaemers.Balance

/-! A block version of the construction in Csonka's Theorem 1.
After the copies of G stop, a block alternates between empty and
full, starting with empty. Extra blocks serve all odd heights. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open Use

variable {V : Type} {G : SimpleGraph V} {r a b : ℕ}

abbrev Node (r : ℕ) (V : Type) := Option (Fin (r+1) × V)

def level : Node r V → ℕ
  | none => r+1
  | some (i, _) => r - i.val

def label (v₀ : V) : Node r V → V
  | none => v₀
  | some (_, v) => v

theorem level_le (v : Node r V) : level v ≤ r+1 := by
  rcases v with _ | ⟨i, v⟩ <;> simp only [level] <;> omega

theorem level_adj {v w : Node r V} (h : (mycielski G r).Adj v w) :
    level v + 1 = level w ∨ level w + 1 = level v ∨ level v = 0 ∧ level w = 0 := by
  rcases v with _ | ⟨i, v⟩ <;> rcases w with _ | ⟨j, w⟩ <;>
    simp only [mycielski, level] at * <;> omega

theorem label_adj (v₀ : V) {v w : Node r V} (h : (mycielski G r).Adj v w)
    (hv : level v ≤ r) (hw : level w ≤ r) : G.Adj (label v₀ v) (label v₀ w) := by
  rcases v with _ | ⟨i, v⟩
  · simp [level] at hv
  rcases w with _ | ⟨j, w⟩
  · simp [level] at hw
  exact h.1

abbrev Batch (a b r : ℕ) :=
  Slot (width a b r) × Fin b ⊕ Fin (a * width a b r 0)

def schedule (v₀ : V) (v : Node r V) : Batch a b r → Use V
  | .inl s => if level v ≤ s.1.1.val then copy (label v₀ v)
    else if (level v - s.1.1.val)%2 = 0 then full else idle
  | .inr _ => if level v % 2 = 1 then full else idle

theorem schedule_fits (v₀ : V) {v w : Node r V} (h : (mycielski G r).Adj v w)
    (s : Batch a b r) : fits G (schedule v₀ v s) (schedule v₀ w s) := by
  have hh := level_adj h
  rcases s with ⟨⟨j,_⟩,_⟩ | _
  · simp only [schedule]
    split_ifs <;> simp only [fits] <;> first | exact label_adj v₀ h (by omega) (by omega) | omega
  · simp only [schedule]
    split_ifs <;> simp only [fits]
    omega

theorem schedule_total (a b : ℕ) (hab : a ≤ b) (v₀ : V) (v : Node r V) :
    ∑ i : Batch a b r, size a b (schedule v₀ v i) =
      Fintype.card (Slot (width a b r)) * a * b := by
  have primary (s : Slot (width a b r)) (t : Fin b) :
      size a b (schedule v₀ v (Sum.inl (s,t) : Batch a b r)) =
        allocation a b (level v) s.1.val := by
    simp only [allocation, schedule]
    split_ifs <;> rfl
  have extra (t : Fin (a * width a b r 0)) :
      size a b (schedule v₀ v (Sum.inr t : Batch a b r)) =
        if level v % 2 = 1 then b else 0 := by
    simp only [schedule]
    split_ifs <;> rfl
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [primary, extra, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fintype.sum_sigma]
  simp_rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← balance hab (level_le v), add_mul, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · split <;> simp

end TruthMines.Results.MycielskiHaemers
