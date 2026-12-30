module
public import TruthMines.Results.DistributedReadoutBarrier.CornerRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The alternating layer sign isolates all adjacent blocks of a Hermitian propagation term. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

public theorem both_common (hs : Monotone S) (ha : angles d A B x θ φ ψ)
    (hw : width C A) (hc : advances S d C) :
    both (turn S d θ φ) C - (2:ℂ) • C =
      (↑(-(1-cos θ)):ℂ) • (scaleOp S d x * (C - Z S d * C * Z S d) * scaleOp S d x) := by
  apply by_layers S d
  intro i hi j hj
  rw [Matrix.mul_sub,Matrix.sub_mul,turn_block hs hi hj,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,scaleOp,block_spectral hs hi hj,Matrix.mul_sub,
    Matrix.sub_mul,Z,block_spectral hs hi hj]
  have he : ∀ c : ℂ, ∀ W : Op α, W - c • W = (1-c) • W := by
    intro c W
    rw [sub_smul,one_smul]
  rw [he,← sub_smul,smul_smul,smul_smul]
  by_cases h : j ≤ i+1 ∧ i ≤ j+1
  · have eq := congrArg Complex.ofReal (coefficient ha hi hj h)
    push_cast at eq ⊢
    rw [eq]
    congr 1
    ring
  · rw [separated hs hw.1 hc hi hj (by omega),smul_zero,smul_zero]

private theorem end_action (hs : Monotone S) (hd : 0 < d) (i : ℕ) :
    P S d i * ends S d = if endpoint d i then P S d i else 0 := by
  rw [ends,Matrix.mul_add,P_mul hs,P_mul hs]
  by_cases h : i = 0
  · subst i
    simp [endpoint,hd.ne]
  by_cases h' : i = d
  · subst i
    simp [endpoint,hd.ne']
  simp [h,h',endpoint]

public theorem square (hs : Monotone S) (hd : 0 < d) (x : ℝ) :
    scaleOp S d x * scaleOp S d x + ((1-x^2 : ℝ):ℂ) • (ends S d * ends S d) = 1 := by
  apply same_blocks S d
  intro i hi
  rw [scaleOp,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,left hs hi,Matrix.smul_mul,
    left hs hi,← Matrix.mul_assoc,end_action hs hd,Matrix.mul_one,smul_smul]
  by_cases h : endpoint d i
  · rw [ite_eq_left h,end_action hs hd,ite_eq_left h,scale,ite_eq_left h,← add_smul]
    push_cast
    rw [show (x:ℂ)*x+(1-x^2) = 1 by ring,one_smul]
  · rw [ite_eq_right h,scale,ite_eq_right h,Matrix.zero_mul,smul_zero,add_zero]
    simp

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
