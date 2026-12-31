module
public import TruthMines.Results.JointParityBarrier.WordSwap
public import TruthMines.Results.JointParityBarrier.Projections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two anticommuting reference families force the signed score for the physical operators. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ I : Type} [DecidableEq σ] [Fintype σ] [Fintype I]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


variable {P Q A B : Label n → E →L[ℂ] E} {G : Grading E σ} {c : ℝ}

public theorem reflection.iso {W : EndE} (h : reflection W) (x : E) : ‖W x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, move h.1, ← mul_apply_eq_comp,
    h.2, one_apply_eq_self, real_inner_self_eq_norm_sq]

public theorem reflection.invert {W : EndE} (h : reflection W) (x : E) : W (W x) = x := by
  rw [← mul_apply_eq_comp, h.2, one_apply_eq_self]

private theorem Logical.exchange (h : Logical P Q A B) (ha : ∀ s, star (A s) = A s)
    (s t : Label n) (x y : E) :
    ⟪(P s * A s) x, (Q t * B t) y⟫_ℝ =
      bit s t * ⟪Q t x, A s (B t (P s y))⟫_ℝ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← move (h.second t).1,
    ← mul_apply_eq_comp, h.signs, smul_apply, real_inner_smul_left,
    mul_apply_eq_comp, move (h.first s).1, commute_at (h.qa t s), commute_at (h.pb s t), move (ha s)]

@[expose] public def average (C : Label n → E →L[ℂ] E) : EndE :=
  ((2:ℝ)^n)⁻¹ • ∑ s, C s

@[expose] public def correlation (P A : Label n → E →L[ℂ] E) : EndE :=
  average (fun s => P s * A s)

omit [CompleteSpace E] in
public theorem correlation_apply (P A : Label n → E →L[ℂ] E) (x : E) :
    correlation P A x = ((2:ℝ)^n)⁻¹ • ∑ s, (P s * A s) x := by
  rw [correlation, average, smul_apply, _root_.sum_apply]

public theorem Logical.cross (h : Logical P Q A B) (ha : ∀ s, star (A s) = A s)
    (hA : expands G false A k c) (hB : expands G true B k c)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ⟪correlation P A x, correlation Q B y⟫_ℝ ≤ 3^k * c^2 / Real.sqrt (2^n) := by
  have hp : ∀ s, ‖P s y‖ ≤ 1 := fun s => ((h.first s).iso _).trans_le hy
  have hq : ∀ t, ‖Q t x‖ ≤ 1 := fun t => ((h.second t).iso _).trans_le hx
  rw [correlation_apply, correlation_apply, real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp only [inner_sum, h.exchange ha]
  have hm : 0 < (2:ℝ)^n := by positivity
  have hs := Real.sqrt_pos.mpr hm
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA.swap_bound hB hp hq)
    (inv_nonneg.mpr hm.le)) (inv_nonneg.mpr hm.le)).trans_eq ?_
  rw [eq_div_iff hs.ne']
  calc
    _ = (3:ℝ)^k * c^2 * (((2:ℝ)^n)⁻¹ * (2:ℝ)^n) *
        (((2:ℝ)^n)⁻¹ * (Real.sqrt (2^n))^2) := by ring
    _ = _ := by rw [Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne', mul_one, mul_one]

end
end TruthMines.Results.JointParityBarrier
