module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Corner
public import TruthMines.Results.DistributedReadoutBarrier.SpaceProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The orthogonal layers of an increasing family, with no choice of bases. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Interlace
variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

@[expose] public def cut (S : ℕ → ColSpace α) (d i : ℕ) : Op α :=
  if i = 0 then 0 else if i ≤ d then proj (S (i-1)) else 1

@[expose] public def P (S : ℕ → ColSpace α) (d i : ℕ) := cut S d (i+1) - cut S d i

public theorem cut_adj (S : ℕ → ColSpace α) (d i : ℕ) : (cut S d i)ᴴ = cut S d i := by
  unfold cut
  split_ifs <;> simp [(self _).eq]

public theorem P_adj (S : ℕ → ColSpace α) (d i : ℕ) : (P S d i)ᴴ = P S d i := by
  rw [P, Matrix.conjTranspose_sub,cut_adj,cut_adj]

public theorem cut_cut (hs : Monotone S) (h : i ≤ j) :
    cut S d i * cut S d j = cut S d i := by
  by_cases hi : i = 0
  · simp [cut,hi]
  by_cases hj : j ≤ d
  · simp only [cut,ite_eq_right hi,ite_eq_right (by omega : j ≠ 0),ite_eq_left hj,
      ite_eq_left (h.trans hj)]
    exact absorbs' (hs (Nat.sub_le_sub_right h _))
  simp [cut,hj,show j ≠ 0 by omega]

public theorem cut_cut' (hs : Monotone S) (h : i ≤ j) :
    cut S d j * cut S d i = cut S d i := by
  have he := congrArg Matrix.conjTranspose (cut_cut (d:=d) hs h)
  simpa only [Matrix.conjTranspose_mul,cut_adj] using he

public theorem P_all (S : ℕ → ColSpace α) (d : ℕ) : ∑ i ∈ range (d+1), P S d i = 1 := by
  unfold P
  rw [sum_range_sub]
  simp [cut]

public theorem P_low (hs : Monotone S) (h : i ≤ j) : P S d j * cut S d i = 0 := by
  rw [P,Matrix.sub_mul,cut_cut' hs (show i ≤ j+1 by omega),cut_cut' hs h,sub_self]

public theorem P_high (hs : Monotone S) (h : i < j) : P S d i * cut S d j = P S d i := by
  rw [P,Matrix.sub_mul,cut_cut hs (show i+1 ≤ j from h),cut_cut hs h.le]

public theorem P_mul (hs : Monotone S) (d i j : ℕ) :
    P S d i * P S d j = if i = j then P S d i else 0 := by
  conv_lhs => rhs; unfold P
  rw [Matrix.mul_sub]
  rcases lt_trichotomy i j with h|h|h
  · rw [P_high hs (show i < j+1 by omega), P_high hs h,sub_self,ite_eq_right h.ne]
  · subst j
    rw [P_high hs (Nat.lt_succ_self i), P_low hs le_rfl,sub_zero,ite_eq_left rfl]
  · rw [P_low hs (show j+1 ≤ i from h), P_low hs h.le,sub_self,ite_eq_right h.ne']

public theorem by_layers {L R : Op α} (S : ℕ → ColSpace α) (d : ℕ)
    (he : ∀ i ≤ d, ∀ j ≤ d, P S d i * L * P S d j = P S d i * R * P S d j) :
    L = R := by
  calc
    L = (∑ i ∈ range (d+1), P S d i) * L * (∑ j ∈ range (d+1), P S d j) := by
      rw [P_all,one_mul,mul_one]
    _ = (∑ i ∈ range (d+1), P S d i) * R * (∑ j ∈ range (d+1), P S d j) := by
      simp only [Matrix.sum_mul,Matrix.mul_sum]
      exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
        he i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = R := by rw [P_all,one_mul,mul_one]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
