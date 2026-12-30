module
public import TruthMines.Results.DistributedReadoutBarrier.SharpAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Conjugating by a physical reflection in the sharp comparison. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

namespace SharpAngle

variable {U : Op α} {δ : ℝ}

public theorem twice (hs : U * U = 1) (v : α → ℂ) : U *ᵥ U *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec]

public theorem iso (hu : U.IsHermitian) (hs : U * U = 1) (v : α → ℂ) :
    vectorNormSq (U *ᵥ v) = vectorNormSq v := by
  rw [← norm_self, ← norm_self]
  unfold overlap
  rw [Matrix.star_mulVec, hu.eq, ← Matrix.dotProduct_mulVec, twice hs]

public theorem conjugate_bound (hu : U.IsHermitian) (hs : U * U = 1) {L M : Op α} (hL : L.IsHermitian)
    (hl : L * L = L) (hM : M.IsHermitian) (hm : M * M = M) (hd : 0 ≤ δ)
    (close : ∀ u, L *ᵥ u = 0 → ∃ v, M *ᵥ v = 0 ∧
      vectorNormSq (U *ᵥ u - v) ≤ δ^2 * vectorNormSq u) (x : α → ℂ) :
    energy M (U *ᵥ x) ≤ energy L x + δ * vectorNormSq x := by
  let B := U * M * U
  have hh : B.IsHermitian := by
    unfold Matrix.IsHermitian B
    simp [Matrix.conjTranspose_mul,hu.eq,hM.eq, Matrix.mul_assoc]
  have hi : B * B = B := by
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U U,
      hs, mul_one, Matrix.mul_assoc U M M, hm]
  have he : energy M (U *ᵥ x) = energy B x := by
    unfold energy overlap B
    rw [Matrix.star_mulVec, hu.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [he]
  apply SharpAngle.compare hL hl hh hi hd _ x
  intro u hzero
  obtain ⟨v,hv,hc⟩ := close u hzero
  refine ⟨U *ᵥ v, ?_, ?_⟩
  · unfold B
    rw [← Matrix.mulVec_mulVec, twice hs, ← Matrix.mulVec_mulVec,
      hv, Matrix.mulVec_zero]
  · rw [← iso hu hs (_-_), Matrix.mulVec_sub, twice hs]
    exact hc

end SharpAngle

end
end TruthMines.Results.DistributedReadoutBarrier
