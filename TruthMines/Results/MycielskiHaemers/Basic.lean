module

public import TruthMines.Results.MycielskiHaemers.Statement
public import TruthMines.Results.MycielskiHaemers.Split
import Mathlib.Tactic.Positivity

/-!
We use the factorized block-matrix definition of the complementary
fractional Haemers bound. Rows annihilate the columns of neighbors.
We index layers from the apex down, so that layer zero touches the
apex and layer r is the copy of the input graph in M_{r+1}.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers


variable {V : Type} {G : SimpleGraph V} {K : Type*} [Field K] {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]

theorem Rep.card_le [Nonempty V] (R : Rep G K A B) :
    Fintype.card A ≤ Fintype.card B := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := (Matrix.rank_mul_le_left (R.Y v) (R.X v)).trans (Matrix.rank_le_card_width _)
  rwa [R.self, Matrix.rank_one] at h

theorem costs_bdd : BddBelow (costs G K) := by
  refine ⟨0, ?_⟩
  rintro z ⟨A, B, _, _, _, _, _, rfl⟩
  positivity

theorem Rep.bound_le (R : Rep G K A B) (h : 0 < Fintype.card A) :
    bound G K ≤ (Fintype.card B : ℝ) / Fintype.card A :=
  csInf_le costs_bdd ⟨A, B, inferInstance, inferInstance, inferInstance, h, ⟨R⟩, rfl⟩

theorem costs_nonempty (G : SimpleGraph V) (K : Type*) [Field K] [Fintype V] :
    (costs G K).Nonempty := by
  let R : Rep G K Unit V := {
    X := fun v => Matrix.of fun w _ => if w = v then 1 else 0
    Y := fun v => Matrix.of fun _ w => if w = v then 1 else 0
    self := by
      intro v
      ext i j
      simp [Matrix.mul_apply]
    edge := by
      intro v w e
      ext i j
      simp [Matrix.mul_apply, e.symm.ne] }
  exact ⟨_, Unit, V, inferInstance, inferInstance, inferInstance, Fintype.card_pos, ⟨R⟩, rfl⟩

end TruthMines.Results.MycielskiHaemers
