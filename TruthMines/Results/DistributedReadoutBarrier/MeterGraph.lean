module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.MeterProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Per-term error accounting across arbitrary many changed players. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

variable {r m : ℕ} {H : ℕ → Fin m → Op α} {cost : ℕ → Fin m → ℝ}

public theorem accumulate (hs : ∀ j < r, ∃ U : Op α, U.IsHermitian ∧ U * U = 1 ∧
    ∀ i v, |energy (H (j+1) i) (U *ᵥ v) - energy (H j i) v| ≤ cost j i * vectorNormSq v) :
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i v,
      |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (∑ j ∈ range r, cost j i) * vectorNormSq v := by
  induction r with
  | zero =>
    refine ⟨1, by simp, by simp, ?_⟩
    intro i v
    simp
  | succ r ih =>
    obtain ⟨V,hV,hV',he⟩ := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    obtain ⟨U,hu,hsq,ht⟩ := hs r (Nat.lt_succ_self _)
    refine ⟨U * V,?_,?_,?_⟩
    · rw [Matrix.conjTranspose_mul, hu.eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ U U, hsq, mul_one, hV]
    · rw [Matrix.conjTranspose_mul, hu.eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ V Vᴴ, hV', mul_one, hsq]
    intro i v
    have en : vectorNormSq (V *ᵥ v) = vectorNormSq v := by
      rw [← norm_self, ← norm_self]
      unfold overlap
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hV, Matrix.one_mulVec]
    have step := ht i (V *ᵥ v)
    rw [en] at step
    rw [← Matrix.mulVec_mulVec, sum_range_succ, add_mul, add_comm (_ * vectorNormSq v)]
    exact (abs_sub_le _ (energy (H r i) (V *ᵥ v)) _).trans (add_le_add step (he i v))

private theorem across_players (hs : ∀ j < r, meterStep (H j) (H (j+1)) (cost j)) :
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i v,
      |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (∑ j ∈ range r, cost j i) * vectorNormSq v := by
  apply accumulate
  intro j hj
  obtain ⟨β,fb,db,R,hR,hh⟩ := hs j hj
  obtain ⟨U,_,hu,hsq,_,_,_,_,ht⟩ := meter_verified α β R hR
  exact ⟨U,hu,hsq,fun i => ht _ _ _ (hh i)⟩

public theorem meter_spectrum_verified : Claim.meter_spectrum := by
  intro α _ _ r m H cost ε hs heps
  obtain ⟨U,hU,hU',he⟩ := across_players hs
  have hcost (i : Fin m) (v : α → ℂ) :
      |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        ε * vectorNormSq v :=
    (he i v).trans (mul_le_mul_of_nonneg_right (heps i) (vnorm_nonneg _))
  refine ⟨U,hU,hU',hcost,?_⟩
  intro p hp hm v
  unfold program
  rw [energy_weighted, energy_weighted, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, p i * (ε * vectorNormSq v) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hcost i v) (hp i)
    _ = _ := by rw [← sum_mul, hm, one_mul]

end
end TruthMines.Results.DistributedReadoutBarrier
