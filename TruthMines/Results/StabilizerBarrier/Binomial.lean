module

public import TruthMines.Results.StabilizerBarrier.RowBound
public import TruthMines.Results.StabilizerBarrier.Centered
import Mathlib.Tactic.Ring

/-!
# Removing the affected terms and expanding the powers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

theorem diag_power (a : Ω → ℝ) (q : ℕ) (w : Vec Ω) (i : Ω) :
    (diag a ^ q) w i = (a i : ℂ)^q * w i := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ',Module.End.mul_apply,diag_apply,ih,pow_succ',mul_assoc]

def coeff (q r : ℕ) : ℂ := (-1)^r * q.choose r

theorem coeff_norm (q r : ℕ) : ‖coeff q r‖ = (q.choose r : ℝ) := by
  simp [coeff,norm_pow]

theorem expand_power (a d : Ω → ℝ) (q : ℕ) (w : Vec Ω) :
    ((diag a - diag d) ^ q) w = ∑ r ∈ range (q+1),
      coeff q r • (diag d ^ r) ((diag a ^ (q-r)) w) := by
  ext i
  rw [← diag_sub,diag_power,Complex.ofReal_sub,sub_eq_neg_add,add_pow,
    sum_mul,vec_sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [PiLp.smul_apply,smul_eq_mul,diag_power,diag_power,neg_pow,coeff]
  ring

namespace Model

variable (M : Model Ω l m) {T : Finset (Label l)} {v w : Vec Ω}
    {Y : Op Ω} {L : Label l → Op Ω} {g : ℕ}

theorem annihilate (h : M.frame.Split v T Y L) (hw : w ∈ M.frame.fixed v T)
    (E : ℝ) (q : ℕ) :
    ∑ r ∈ range (q+1), coeff q r • M.rows T L r ((M.centered E ^ (q-r)) w) = 0 := by
  apply PiLp.ext
  intro a
  let B := M.centered E - M.restrictedSum a
  have hc : Commute (M.frame.signed v a) B := M.remove_neighborhood _ _ _
  have hpass : M.frame.signed v a ((B^q) w) = (B^q) w := by
    rw [← Module.End.mul_apply,(hc.pow_right q).eq,Module.End.mul_apply,hw a a.property]
  have hz := h.kills _ a.property _ hpass
  unfold B centered restrictedSum at hz
  rw [expand_power,map_sum] at hz
  simp only [map_smul] at hz
  refine Eq.trans ?_ hz
  exact map_sum (PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : T => Vec Ω) a)
    (fun r => coeff q r • M.rows T L r ((M.centered E ^ (q-r)) w)) (range (q+1))

theorem off_estimate (h : M.frame.Split v T Y L) (hw : w ∈ M.frame.fixed v T)
    (hg : ∀ a ∈ T, (M.active a).card ≤ g) (E : ℝ) (q : ℕ) :
    ‖M.rows T L 0 ((M.centered E ^ q) w)‖ ≤
      ∑ r ∈ range q, (q.choose (r+1) : ℝ) * (Real.sqrt (g * (m : ℝ)) ^ (r+1) *
        ‖(M.centered E ^ (q-(r+1))) w‖) := by
  have he := M.annihilate h hw E q
  rw [sum_range_succ',tsub_zero,show coeff q 0 = 1 by simp [coeff],one_smul,add_comm] at he
  rw [eq_neg_of_add_eq_zero_left he,norm_neg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_smul,coeff_norm]
  exact mul_le_mul_of_nonneg_left (M.row_estimate h hg _ _) (Nat.cast_nonneg _)

end Model

end TruthMines.Results.StabilizerBarrier
