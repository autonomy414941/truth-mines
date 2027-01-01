module

public import TruthMines.Core.Combinatorics.GraphConstructions
public import TruthMines.Core.Combinatorics.FractionalHaemers.Basic
public import Mathlib.Data.Matrix.Block
public import TruthMines.Results.MycielskiHaemers.Balance

/-! Block allocations and their schedules in Csonka's Theorem 1.
After the copies of G stop, a block alternates between empty and
full, starting with empty. Extra blocks serve all odd heights. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open TruthMines.Core.Combinatorics.FractionalHaemers Matrix

inductive Use (V : Type)
  | idle
  | full
  | copy (v : V)

namespace Use

variable {V A B : Type} {G : SimpleGraph V} {K : Type*} [Field K]

def fits (G : SimpleGraph V) : Use V → Use V → Prop
  | idle, _ | _, idle => True
  | copy v, copy w => G.Adj v w
  | _, _ => False

def size (a b : ℕ) : Use V → ℕ
  | idle => 0
  | full => b
  | copy _ => a

def Part (A B : Type) : Use V → Type
  | idle => Empty
  | full => B
  | copy _ => A

instance partFintype [Fintype A] [Fintype B] (u : Use V) : Fintype (Part A B u) := by
  cases u <;> simp only [Part] <;> infer_instance

instance partDecidable [DecidableEq A] [DecidableEq B] (u : Use V) :
    DecidableEq (Part A B u) := by
  cases u <;> simp only [Part] <;> infer_instance

theorem part_card [Fintype A] [Fintype B] (u : Use V) :
    Fintype.card (Part A B u) = size (Fintype.card A) (Fintype.card B) u := by
  cases u
  · exact Fintype.card_empty
  · rfl
  · rfl

variable [Fintype B] [DecidableEq A] [DecidableEq B] (R : Rep G K A B)

def col : (u : Use V) → Matrix B (Part A B u) K
  | idle => 0
  | full => (1 : Matrix B B K)
  | copy v => R.X v

def row : (u : Use V) → Matrix (Part A B u) B K
  | idle => 0
  | full => (1 : Matrix B B K)
  | copy v => R.Y v

theorem self (u : Use V) : row R u * col R u = 1 := by
  cases u with
  | idle => ext i; exact Empty.elim i
  | full => exact Matrix.one_mul (1 : Matrix B B K)
  | copy v => exact R.self v

theorem edge {u t : Use V} (h : fits G u t) : row R u * col R t = 0 := by
  cases u <;> cases t <;> simp only [fits] at h
  all_goals first | exact R.edge h | exact Matrix.zero_mul _ | exact Matrix.mul_zero _

include R in
/-- Assemble the copies using a separate identification of the demand
coordinates at each vertex. -/
theorem allocate [Fintype A] {I W : Type} [Fintype I] [DecidableEq I]
    (H : SimpleGraph W) (u : W → I → Use V) (d : ℕ)
    (compatible : ∀ {w v}, H.Adj w v → ∀ i, fits G (u w i) (u v i))
    (total : ∀ w, ∑ i, size (Fintype.card A) (Fintype.card B) (u w i) = d) :
    Nonempty (Rep H K (Fin d) (Σ _ : I, B)) := by
  let e (w : W) : Fin d ≃ Σ i, Part A B (u w i) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sigma,
      part_card, total])
  let X (w : W) := blockDiagonal' fun i => col R (u w i)
  let Y (w : W) := blockDiagonal' fun i => row R (u w i)
  refine ⟨⟨fun w => (X w).submatrix id (e w), fun w => (Y w).submatrix (e w) id,
    ?_, ?_⟩⟩
  · intro w
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    have hh : Y w * X w = 1 := by
      unfold Y X
      rw [← blockDiagonal'_mul]
      simp_rw [self]
      exact blockDiagonal'_one
    rw [hh, submatrix_one _ (e w).injective]
  · intro w v h
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id]
    unfold Y X
    rw [← blockDiagonal'_mul]
    simp_rw [fun i => edge R (compatible h i)]
    rw [show (blockDiagonal' fun i => (0 : Matrix (Part A B (u w i))
      (Part A B (u v i)) K)) = 0 from blockDiagonal'_zero]
    rfl

end Use

open TruthMines.Core.Combinatorics Use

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
