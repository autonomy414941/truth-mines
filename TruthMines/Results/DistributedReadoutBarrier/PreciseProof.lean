module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.CornerAccess
public import TruthMines.Results.DistributedReadoutBarrier.TwistCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The exact one-port factor in the energy comparison. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Corner Interlace

variable {α : Type} [Fintype α] [DecidableEq α] {M : Hidden α} {G H : Op α}

public theorem precise_pin (h : M.valid) (hp : M.pin G H) : pair (exactTurn M) G H 0 := by
  obtain ⟨D,X,hf,hx,rfl,rfl⟩ := pin_split h hp
  have hd : 2 ≤ M.q+1 := by have := h.1; omega
  have hz : width (0 : Op α) (0/2) := by
    refine ⟨by rw [Matrix.IsHermitian,Matrix.conjTranspose_zero],0,fun v => ?_⟩
    simp [energy,overlap]
  have hc : advances (level M ∅) (M.q+1) 0 := by simp [advances]
  have hw := corner_uniform (uniform_angles hd (le_refl (0:ℝ))) (grows M ∅) hz hc hf hx (Or.inl rfl)
  simpa only [exactTurn,zero_add,zero_div,zero_mul] using hw

public theorem gap_limit (d : ℕ) :
    Band.gap d ≤ (Real.pi/(2*d))^2 := by
  let a := Real.pi/(2*d)
  have he : 2*a=Real.pi/d := by dsimp [a]; ring
  have hid : Band.gap d = (Real.sin a)^2 := by
    rw [Band.gap,← he,Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq a]
  rw [hid]
  exact sq_le_sq.mpr Real.abs_sin_le_abs

public theorem precise_boundary_verified : Claim.precise_boundary := by
  intro α _ _ m M Y N checks h hv p hp hm
  let c i := if i ∈ checks then Band.gap (M.q+1) else 0
  have ht (i : Fin m) : pair (exactTurn M) (Y i) (N i) (c i) := by
    have hi := hv i
    by_cases hmem : i ∈ checks
    · rw [ite_eq_left hmem] at hi
      rw [← hi.1]
      simp only [c,ite_eq_left hmem]
      exact precise_probe h hi.2
    · rw [ite_eq_right hmem] at hi
      simp only [c,ite_eq_right hmem]
      exact precise_pin h hi
  have hcost : (∑ i,p i*c i) = (∑ i ∈ checks, p i) * Band.gap (M.q+1) := by
    simp only [c,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,sum_mul]
  have hu : (exactTurn M)ᴴ * exactTurn M = 1 := by
    unfold exactTurn
    apply turn_unitary (grows M ∅)
  have hu' := mul_eq_one_comm.mp hu
  have h1 := from_unitaries hp hu hu' (V:=(exactTurn M)ᴴ)
    (by rw [Matrix.conjTranspose_conjTranspose,hu']) (by rw [Matrix.conjTranspose_conjTranspose,hu])
    (fun i => (ht i).2.2.1)
  have h2 := from_unitaries hp hu hu' (V:=(exactTurn M)ᴴ)
    (by rw [Matrix.conjTranspose_conjTranspose,hu']) (by rw [Matrix.conjTranspose_conjTranspose,hu])
    (fun i => (ht i).2.2.2.1)
  rw [hcost] at h1 h2
  refine ⟨?_,h1,h2⟩
  have hb := sum_le_sum_of_subset_of_nonneg (subset_univ checks) (fun i _ _ => hp i)
  rw [hm] at hb
  apply le_trans (mul_le_of_le_one_left (Band.gap_nonneg _) hb)
  simpa only [Nat.cast_succ] using gap_limit (M.q+1)
end
end TruthMines.Results.DistributedReadoutBarrier
