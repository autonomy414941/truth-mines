module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.ClockPath
public import TruthMines.Results.DistributedReadoutBarrier.ClockResistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A folded chain with an antiperiodic unpenalized boundary costs inverse-square energy. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Clock

private theorem endpoint_norm {α : Type} [Fintype α] [DecidableEq α]
    {B J : Op α} (hj : Jᴴ * J = 1) (hb : (1+J)*B = 1+J) (v : α → ℂ) :
    vectorNormSq (v + J *ᵥ v) ≤ 4 * vectorNormSq (B *ᵥ v) := by
  have he : v + J *ᵥ v = B *ᵥ v + J *ᵥ (B *ᵥ v) := by
    have h := congrArg (fun L : Op α => L *ᵥ v) hb.symm
    simpa only [← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.one_mulVec] using h
  have hu : vectorNormSq (J *ᵥ (B *ᵥ v)) = vectorNormSq (B *ᵥ v) := by
    rw [← norm_self,← norm_self (B *ᵥ v)]
    unfold overlap
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hj,Matrix.one_mulVec]
  rw [he]
  have h := vnorm_nonneg (B *ᵥ v - J *ᵥ (B *ᵥ v))
  simp only [← norm_self, overlap,star_add,add_dotProduct,dotProduct_add,Complex.add_re,
    star_sub,sub_dotProduct,dotProduct_sub,Complex.sub_re] at h hu ⊢
  linarith

public theorem clock_weights_verified : Claim.clock_weights := by
  intro d
  exact ⟨sum_arcsine d, ar_pos d, fun _ _ hd hw => bound hd hw⟩

public theorem clock_verified : Claim.clock := by
  intro d z p hd hw α _ _ B J hj hb x hx
  have hp := hw.pos (Nat.zero_le d)
  have hz := zero_lt_one.trans_le hw.1
  have hwalk : 0 ≤ walk d p x := by
    refine sum_nonneg fun i hi => div_nonneg (vnorm_nonneg _) ?_
    exact (resist_pos hw (mem_range.mp hi)).le
  have hcost : 0 ≤ cost d p B x :=
    div_nonneg (add_nonneg (mul_nonneg hp.le (vnorm_nonneg _)) hwalk) (by norm_num)
  have hbnd : vectorNormSq (x 0 + x d) / (4 / p 0) + walk d p x ≤ 3 * cost d p B x := by
    have he := endpoint_norm hj hb (x 0)
    rw [hx, cost,div_div_eq_mul_div]
    linarith [mul_le_mul_of_nonneg_right he hp.le]
  have hnorm (i : ℕ) (hi : i < d) :
      vectorNormSq (x i) ≤ 18*z*(d:ℝ)^2 * cost d p B x := by
    have hstep := path_bound x hi.le p hp (fun _ h => resist_pos hw h)
    have hprod := mul_le_mul (bound hd hw) hbnd
      (add_nonneg (div_nonneg (vnorm_nonneg _) (by positivity)) hwalk) (by positivity)
    linarith
  calc
    _ ≤ ∑ i ∈ range d, p i * (18*z*(d:ℝ)^2 * cost d p B x) := by
      refine sum_le_sum fun i hi => ?_
      have ht := mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (hnorm i ht) (hw.pos ht.le).le
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hw.mass_bound

end
end TruthMines.Results.DistributedReadoutBarrier
