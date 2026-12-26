module

public import TruthMines.Results.MycielskiHaemers.Basic
public import Mathlib.Data.Matrix.Block

/-! Block allocations for the upper bound. In one copy of the input
ambient space, a vertex may take nothing, take the whole space, or
use the input representation at a specified label. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open Matrix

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
end TruthMines.Results.MycielskiHaemers
