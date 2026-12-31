module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.TransmissionMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One physical unitary for the whole graph, every weight distribution and all vectors. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


variable {k m r : ℕ} {H : ℕ → Fin m → Op α} {owner : Fin m → ℕ}

private theorem across_rows (hs : ∀ j < r, signStep (H j) (H (j+1)) k j owner) :
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i v,
      |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (∑ j ∈ range r, chargeAt k j (owner i)) * vectorNormSq v := by
  induction r with
  | zero =>
    refine ⟨1, by simp, by simp, ?_⟩
    intro i v
    simp
  | succ r ih =>
    obtain ⟨V,hV,hV',he⟩ := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    obtain ⟨β,fb,db,R,hR,hh⟩ := hs r (Nat.lt_succ_self _)
    refine ⟨R.unitary * V,?_,?_,?_⟩
    · rw [Matrix.conjTranspose_mul, (ChangeRow.herm hR).eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ R.unitary R.unitary, ChangeRow.involution hR, mul_one, hV]
    · rw [Matrix.conjTranspose_mul, (ChangeRow.herm hR).eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ V Vᴴ, hV', mul_one, ChangeRow.involution hR]
    intro i v
    have en : vectorNormSq (V *ᵥ v) = vectorNormSq v := by
      rw [← norm_self, ← norm_self]
      unfold overlap
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hV, Matrix.one_mulVec]
    have step := ChangeRow.term_change hR (row_charge R (hh i)) (V *ᵥ v)
    rw [en] at step
    rw [← Matrix.mulVec_mulVec, sum_range_succ, add_mul, add_comm (_ * vectorNormSq v)]
    exact (abs_sub_le _ (energy (H r i) (V *ᵥ v)) _).trans (add_le_add step (he i v))

private theorem cost_once (k r l : ℕ) :
    ∑ j ∈ range r, chargeAt k j l ≤ 1/(2:ℝ)^k := by
  simp only [chargeAt, sum_ite_eq', mem_range]
  split <;> simp

public theorem return_packets_verified : Claim.return_packets := by
  intro α _ _ r k m H owner hs
  obtain ⟨U,hU,hU',he⟩ := across_rows hs
  have hcost (i : Fin m) (v : α → ℂ) :
      |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (1/(2:ℝ)^k) * vectorNormSq v :=
    (he i v).trans (mul_le_mul_of_nonneg_right (cost_once _ _ _) (vnorm_nonneg _))
  refine ⟨U,hU,hU',hcost,?_⟩
  intro p hp hm v
  unfold program
  rw [energy_weighted, energy_weighted, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, p i * (1/(2:ℝ)^k * vectorNormSq v) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hcost i v) (hp i)
    _ = _ := by rw [← sum_mul, hm, one_mul]

end
end TruthMines.Results.DistributedReadoutBarrier
