module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.FlagAccess
public import TruthMines.Results.DistributedReadoutBarrier.FlagDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Exact quantum sign extension on the unaffected ports and sharp uniform error. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Interlace

variable {β : Type} [Fintype β] [DecidableEq β]

public theorem diff_projector {L T : ColSpace β} (h : L ≤ T) :
    (proj T - proj L).IsHermitian ∧ (proj T - proj L) * (proj T - proj L) =
      proj T - proj L := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (self T).eq, (self L).eq]
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, absorbs le_rfl,absorbs' h,
      absorbs h, absorbs le_rfl, sub_self, sub_zero]

omit [DecidableEq β] in
public theorem diff_bound {U V B : Op β} {a : ℝ}
    (he : (U-V)ᴴ * (U-V) = (↑(a^2):ℂ) • B)
    (hb : B.IsHermitian ∧ B*B=B) (x : β → ℂ) :
    vectorNormSq (U *ᵥ x - V *ᵥ x) ≤ a^2 * vectorNormSq x := by
  have hn := mul_le_mul_of_nonneg_left ((projection_effect hb.1 hb.2).2 x).2 (sq_nonneg a)
  rw [← Matrix.sub_mulVec,← norm_self]
  unfold energy overlap at hn
  unfold overlap
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,he,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact hn

public theorem interlace_verified : Claim.interlace := by
  intro β _ _ C h
  let n := C.q
  let S := level C ∅
  let U := phaseFlag S (n+1) (oddPhase n)
  have hs := grows C ∅
  have hn : 0 < n := h.1
  refine ⟨chord_bound _,U,permitted h (by simp [n]) (odd_begin n)
    (odd_end n) (odd_norm n), ?_⟩
  intro F hF
  refine ⟨phaseFlag (level C F) n (evenPhase n),permitted h (by unfold n; omega)
    (even_begin n) (even_end hn) (even_norm n),?_⟩
  apply diff_bound (flag_square hs (grows C F) (lower h F) (upper hF) hn)
  exact diff_projector (hs (Nat.zero_le _))

end
end TruthMines.Results.DistributedReadoutBarrier
