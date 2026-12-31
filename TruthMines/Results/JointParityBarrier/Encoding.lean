module
public import TruthMines.Results.JointParityBarrier.SourceBits
public import TruthMines.Results.JointParityBarrier.PairCost
public import TruthMines.Results.JointParityBarrier.Statement.Ensemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Domination of the encoded orbit states by the complete encoded basis. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


variable {X : Wire n → E}

omit [CompleteSpace E] in
public theorem basisEncoding.unit (h : basisEncoding X) (s t r : Label n) :
    ‖encoded X s t r‖ = 1 := by
  have h₀ := h.2 (endpoint₀ s r) (endpoint₁ s t r) (by simp [endpoint₀, endpoint₁])
  have he : ⟪X (endpoint₀ s r), X (endpoint₁ s t r)⟫_ℝ = 0 := by
    rw [real_inner_eq_re_inner ℂ, h₀, map_zero]
  have hv : ‖encoded X s t r‖^2 = 1 := by
    rw [encoded, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, root_half, norm_add_sq_real, he,
      h.1, h.1]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hv.trans (one_pow 2).symm)

omit [CompleteSpace E] in
private theorem contract_pair (X : Wire n → E) (A : EndE) (s t r : Label n) :
    ‖A (encoded X s t r)‖^2 ≤ ‖A (X (endpoint₀ s r))‖^2 + ‖A (X (endpoint₁ s t r))‖^2 := by
  rw [encoded, ContinuousLinearMap.map_smul_of_tower, map_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, root_half,
    norm_add_sq_real]
  have h := sq_nonneg ‖A (X (endpoint₀ s r)) - A (X (endpoint₁ s t r))‖
  rw [norm_sub_sq_real] at h
  linarith only [h]

private theorem split_sum (f : Wire n → ℝ) (t : Label n) :
    ∑ i, f i = ∑ r, ((∑ d, f (r,d,false)) + ∑ d, f (toggle t r,d,true)) := by
  have h := toggle_sum t (fun u => ∑ d : Bool, f (u,d,true))
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib] at h ⊢
  linarith only [h]

omit [CompleteSpace E] in
public theorem encoded_dominated (X : Wire n → E) : dominated X (encoded X) := by
  intro s t _ A
  rw [split_sum (fun i => ‖A (X i)‖^2) t]
  refine sum_le_sum fun r _ => (contract_pair X A s t r).trans ?_
  exact add_le_add
    (single_le_sum (f := fun d => ‖A (X (r,d,false))‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (tag s r)))
    (single_le_sum (f := fun d => ‖A (X (toggle t r,d,true))‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (tag s r)))

omit [CompleteSpace E] in
public theorem basisEncoding.mass (h : basisEncoding X) :
    (Fintype.card (Wire n) : ℝ) * ((2:ℝ)^n)^2 ≤ 8 * totalMass (encoded X) := by
  have he : totalMass (encoded X) =
      (2:ℝ)^n * ∑ s : Label n, ∑ t : Label n, if bit s t = 1 then (1:ℝ) else 0 := by
    simp only [totalMass, h.unit, one_pow, sum_const, card_univ, label_card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_one, mul_sum, mul_ite, mul_zero]
  rw [he, even_count, wire_card]
  push_cast
  linarith only [sq_nonneg ((2:ℝ)^n)]

end
end TruthMines.Results.JointParityBarrier
