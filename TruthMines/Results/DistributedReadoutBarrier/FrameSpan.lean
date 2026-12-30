module
public import TruthMines.Results.DistributedReadoutBarrier.SourceProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The two orthogonal programs span the moving part of every reflection. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Frame

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Frame α β} {E : PortTests β} {q : ℕ}


variable {f g : Op β}

@[expose] public def support (M : Frame α β) : Op α :=
  ∑ b, ∑ y, M.B b y * (M.B b y)ᴴ

omit [DecidableEq α] in
public theorem supported (h : M.valid) (b : Bool) (y : Fin M.symbols) :
    M.support * M.B b y = M.B b y := by
  rw [support,Matrix.sum_mul,sum_eq_single b]
  · rw [Matrix.sum_mul,sum_eq_single y]
    · rw [Matrix.mul_assoc,h.gram,ite_eq_left ⟨rfl,rfl⟩, Matrix.mul_one]
    · intro z _ hz
      rw [Matrix.mul_assoc,h.gram,ite_eq_right (by simp [hz]),Matrix.mul_zero]
    · simp
  · intro c _ hc
    rw [Matrix.sum_mul]
    apply sum_eq_zero
    intro z _
    rw [Matrix.mul_assoc,h.gram,ite_eq_right (by simp [hc]),Matrix.mul_zero]
  · simp

omit [DecidableEq α] [Fintype α] [DecidableEq β] in
public theorem support_herm (M : Frame α β) : M.support.IsHermitian := by
  simp [Matrix.IsHermitian,support,Matrix.conjTranspose_mul,Matrix.conjTranspose_sum]

omit [DecidableEq α] in
public theorem support_idem (h : M.valid) : M.support * M.support = M.support := by
  conv_lhs => rhs; rw [support]
  simp only [Matrix.mul_sum,← Matrix.mul_assoc M.support,supported h]
  rfl

omit [DecidableEq α] [DecidableEq β] in
public theorem bessel (M : Frame α β) (x : α → ℂ) :
    energy M.support x = ∑ b, ∑ y, vectorNormSq ((M.B b y)ᴴ *ᵥ x) := by
  unfold support energy overlap
  simp only [Matrix.sum_mulVec, dotProduct_sum,Complex.re_sum,← norm_self,overlap,
    Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

public theorem inside (h : M.valid) (f : Op β) :
    M.support * M.reflection f = M.reflection f - (1 - M.support) := by
  have he (y : Fin M.symbols) : M.support * M.diff f y = M.diff f y := by
    rw [diff,Matrix.mul_sub, ← Matrix.mul_assoc M.support,supported h,supported h]
  rw [reflection,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum]
  simp only [← Matrix.mul_assoc M.support,he]
  abel

public theorem outside (h : M.valid) (f : Op β) :
    M.reflection f * (1-M.support) = 1-M.support := by
  have he := congrArg Matrix.conjTranspose (inside h f)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,M.support_herm.eq,(M.refl_herm _).eq] at he
  rw [Matrix.mul_sub,Matrix.mul_one,he, sub_sub_cancel]

omit [DecidableEq β] in
public theorem resolve {A B : Op α} (hout : A * (1-M.support) = B * (1-M.support))
    (hin : ∀ b y, A * M.B b y = B * M.B b y) :
    A = B := by
  have hc : A * M.support = B * M.support := by
    simp only [support, Matrix.mul_sum,← Matrix.mul_assoc A, ← Matrix.mul_assoc B, hin]
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_one,hc] at hout
  exact sub_left_inj.mp hout

public theorem inverse_side (h : M.valid) (hf : M.align f) (y : Fin M.symbols) :
    M.reflection f * M.B true y = M.B false y * fᴴ := by
  rw [← exchange_back h hf, Matrix.mul_assoc _ _ fᴴ, Matrix.mul_assoc (M.B true y),
    mul_eq_one_comm.mp hf.1,Matrix.mul_one]

end Frame

end
end TruthMines.Results.DistributedReadoutBarrier
