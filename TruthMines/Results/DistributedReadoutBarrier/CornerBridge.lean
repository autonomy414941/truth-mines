module
public import TruthMines.Results.DistributedReadoutBarrier.CornerRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The endpoint interaction is rotated by the total angle and lives on the two endpoints. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

public theorem X_block (hs : Monotone S) (hd : 0 < d) (hx : bridge S d X)
    (h : i ≠ 0 ∨ j ≠ d) : P S d i * X * P S d j = 0 := by
  have he := single_block hd hx
  rcases h with hi | hj
  · have h0 : P S d i * X = 0 := by
      rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,P_mul hs,ite_eq_right hi,
        Matrix.zero_mul,Matrix.zero_mul]
    rw [h0,Matrix.zero_mul]
  · have h0 : X * P S d j = 0 := by
      rw [← he,Matrix.mul_assoc,P_mul hs,ite_eq_right hj.symm,Matrix.mul_zero]
    rw [Matrix.mul_assoc,h0,Matrix.mul_zero]

public theorem X_ends (hs : Monotone S) (hd : 0 < d) (hx : bridge S d X) :
    ends S d * X * ends S d = X := by
  rw [ends,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,single_block hd hx,
    X_block hs hd hx (Or.inr hd.ne),X_block hs hd hx (Or.inl hd.ne'),
    X_block hs hd hx (Or.inl hd.ne')]
  simp

public theorem on_ends (hs : Monotone S) (hd : 0 < d) (hx : bridge S d X) :
    ends S d * (X+Xᴴ) * ends S d = X+Xᴴ := by
  have he := congrArg Matrix.conjTranspose (X_ends hs hd hx)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ends_adj,← Matrix.mul_assoc] at he
  rw [Matrix.mul_add,Matrix.add_mul,X_ends hs hd hx,he]

private theorem X_turn (hs : Monotone S) (ha : angles d A B x θ φ ψ)
    (hx : bridge S d X) :
    both (turn S d θ φ) X = (↑(2 * (-cos ψ)):ℂ) • X := by
  have hd : 0 < d := by have := ha.1; omega
  apply by_layers S d
  intro i hi j hj
  rw [turn_block hs hi hj,Matrix.mul_smul,Matrix.smul_mul]
  by_cases he : i = 0 ∧ j = d
  · rw [he.1,he.2,end_cos ha]
  · rw [X_block hs hd hx (by omega),smul_zero,smul_zero]

public theorem both_bridge (hs : Monotone S) (ha : angles d A B x θ φ ψ)
    (hx : bridge S d X) :
    both (turn S d θ φ) (X+Xᴴ) = (↑(2 * (-cos ψ)):ℂ) • (X+Xᴴ) := by
  have he := congrArg Matrix.conjTranspose (X_turn hs ha hx)
  unfold both at he
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal,
    ← Matrix.mul_assoc] at he
  rw [both,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    add_add_add_comm,smul_add]
  exact congrArg₂ (· + ·) (X_turn hs ha hx) he

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
