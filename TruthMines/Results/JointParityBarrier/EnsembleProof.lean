module
public import TruthMines.Results.JointParityBarrier.Statement
public import TruthMines.Results.JointParityBarrier.MomentProof
public import TruthMines.Results.JointParityBarrier.Statement.Ensemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Averaging the tangent lower bound over the conditional vectors. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

variable {I J : Type} [Fintype I] [Fintype J]
    {H : Label n → Label n → E →L[ℂ] E} {X : I → E} {Y : Label n → Label n → J → E} {a b : ℝ}

private theorem one_list (hs : sound H b) (hxy : dominated X Y) (hab : a ≤ b)
    (j : ℕ) (s t : Label n) :
    (1 + growth (b-a) (j+1)) * (if bit s t = 1 then ∑ i, ‖Y s t i‖^2 else 0) +
      slope (b-a) (j+1) * (a * (if bit s t = 1 then ∑ i, ‖Y s t i‖^2 else 0) -
        (if bit s t = 1 then ∑ i, ray (H s t) (Y s t i) else 0)) ≤
      ∑ i, 2 * (if bit s t = 1 then ‖test (H s t) b j (X i)‖^2 else 0) := by
  by_cases he : bit s t = 1
  · simp only [ite_eq_left he]
    rw [← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hxy s t he _) (by norm_num))
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => test_square_support (hs s t).1 hab j _
  · simp [he]

private theorem list_moment (hs : sound H b) (hxy : dominated X Y) (hab : a ≤ b)
    (he : totalCost H Y ≤ a * totalMass Y) (j : ℕ) :
    (1 + growth (b-a) (j+1)) * totalMass Y ≤ ∑ i, 2 * moment H b j (X i) := by
  refine (le_add_of_nonneg_right (mul_nonneg
    (slope_nonneg (sub_nonneg.mpr hab) (j+1)) (sub_nonneg.mpr he))).trans ?_
  simp only [totalMass, totalCost, moment, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_le_sum fun t _ => one_list hs hxy hab j s t

public theorem ensemble_verified : Claim.ensemble := by
  intro n k E _ _ _ I J _ _ H X Y c a b hc ha hab hb h hs hxy hx he j
  refine (list_moment hs hxy hab he j).trans ?_
  calc
    _ ≤ ∑ _i : I, (1 + budget k c (j+1) / Real.sqrt (2^n)) * ((2:ℝ)^n)^2 :=
      sum_le_sum fun i _ => square_moment_verified n k E H (X i) c b hc
        (ha.trans hab) hb h hs (hx i) j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end
end TruthMines.Results.JointParityBarrier
