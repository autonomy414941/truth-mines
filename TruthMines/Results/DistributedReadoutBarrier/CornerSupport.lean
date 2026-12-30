module
public import TruthMines.Results.DistributedReadoutBarrier.CornerLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Propagation has no blocks more than one layer apart. The bridge has just one block. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Interlace
variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

public theorem P_in (hs : Monotone S) (hi : i < d) (v : α → ℂ) :
    P S d i *ᵥ v ∈ S i := by
  have ht := P_high (d:=d) hs (Nat.lt_succ_self i)
  have he : proj (S i) * P S d i = P S d i := by
    have h := congrArg Matrix.conjTranspose ht
    rw [Matrix.conjTranspose_mul,cut_adj,P_adj,cut,ite_eq_right (Nat.succ_ne_zero _),
      ite_eq_left (show i+1 ≤ d from hi)] at h
    exact h
  have hp := projected (S i) (P S d i *ᵥ v)
  rwa [Matrix.mulVec_mulVec,he] at hp

public theorem P_kills (hs : Monotone S) (hi : i < j) (hj : j ≤ d)
    {v : α → ℂ} (hv : v ∈ S i) : P S d j *ᵥ v = 0 := by
  have ht := P_low (d:=d) hs (show i+1 ≤ j from hi)
  rw [cut,ite_eq_right (Nat.succ_ne_zero _), ite_eq_left (show i+1 ≤ d by omega),
    Nat.add_sub_cancel] at ht
  calc
    _ = P S d j *ᵥ (proj (S i) *ᵥ v) := by rw [fixes hv]
    _ = 0 := by rw [Matrix.mulVec_mulVec,ht,Matrix.zero_mulVec]

public theorem beyond (hs : Monotone S) (hc : advances S d C)
    (h : j+1 < i) (hi : i ≤ d) : P S d i * C * P S d j = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
  exact P_kills hs h hi (hc j (by omega) _ (P_in hs (by omega) v))

public theorem separated (hs : Monotone S) (hC : C.IsHermitian) (hc : advances S d C)
    (hi : i ≤ d) (hj : j ≤ d) (h : j+1 < i ∨ i+1 < j) :
    P S d i * C * P S d j = 0 := by
  rcases h with h | h
  · exact beyond hs hc h hi
  have he := congrArg Matrix.conjTranspose (beyond hs hc h hj)
  rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,P_adj,P_adj,hC.eq,
    Matrix.conjTranspose_zero,← Matrix.mul_assoc] at he

public theorem fixed_comm (hd : fixed S d D) (i : ℕ) : P S d i * D = D * P S d i := by
  have hc (j : ℕ) : cut S d j * D = D * cut S d j := by
    unfold cut
    split_ifs with h g
    · simp
    · exact (commutes hd.1 (hd.2 (j-1) (by omega))).symm
    · simp
  rw [P,Matrix.sub_mul,hc,hc,Matrix.mul_sub]

public theorem fixed_block (hs : Monotone S) (hd : fixed S d D) (h : i ≠ j) :
    P S d i * D * P S d j = 0 := by
  rw [fixed_comm hd,Matrix.mul_assoc,P_mul hs,ite_eq_right h,Matrix.mul_zero]

public theorem single_block (hd : 0 < d) (hx : bridge S d X) :
    P S d 0 * X * P S d d = X := by
  have h0 : P S d 0 * X = X := by
    rw [P]
    simp only [cut,ite_eq_right (by omega : 0+1 ≠ 0),ite_eq_left (show 0+1 ≤ d from hd),
      Nat.add_sub_cancel,ite_true,sub_zero]
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec,fixes (hx.1 _)]
  have hd' : X * proj (S (d-1)) = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec,hx.2 _ (projected _ _)]
  rw [h0,P]
  simp [cut,hd.ne',Matrix.mul_sub,hd']

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
