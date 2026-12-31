module
public import TruthMines.Results.JointParityBarrier.Projections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A pointwise positive contribution on YES inputs and a uniform charge on NO inputs. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

variable {H : Label n → Label n → E →L[ℂ] E} {P Q : Label n → E →L[ℂ] E}
    {u : E} {b : ℝ}

private theorem one_pair (hs : sound H b) (hp : projectionPair H P Q)
    (hu : ‖u‖ = 1) (hb : 0 ≤ b) (j : ℕ) (s t : Label n) :
    (1 + 4^j * b) * (if bit s t = 1 then ‖P s (Q t u)‖^2 else 0) -
      4^j * (if bit s t = 1 then ray (H s t) (P s (Q t u)) else 0) - 1 ≤
      bit s t * (⟪P s u, test (H s t) b j (Q t u)⟫_ℂ).re := by
  obtain ⟨hA, hB, hC⟩ := hs s t
  rcases bit_cases s t with he|ho
  · obtain ⟨h₁, h₂, h₃⟩ := hp.2.2 s t he
    rw [ite_eq_left he, ite_eq_left he, he, one_mul, (hp.1 s).conditional (hp.2.1 t)
      h₁ (test_comm h₂ b j) (test_comm h₃ b j)]
    linarith only [test_tangent hA b j (P s (Q t u))]
  · have hr := (hp.1 s).reject (hp.2.1 t)
      (test_contract hA hb (hC ho) (fun v => (hB v).2) j) hu
    norm_num [ho]
    linarith only [hr]

public theorem mass_le_score (hs : sound H b) (hp : projectionPair H P Q)
    (hu : ‖u‖ = 1) (hb : 0 ≤ b) (j : ℕ) :
    (1 + 4^j * b) * yesMass P Q u - 4^j * yesCost H P Q u - ((2:ℝ)^n)^2 ≤
      score (fun s t => test (H s t) b j) (fun s => P s u) (fun t => Q t u) := by
  have hc : ((2:ℝ)^n)^2 = ∑ _ : Label n, ∑ _ : Label n, (1:ℝ) := by simp [sq]
  rw [hc]
  simp only [yesMass, yesCost, mul_sum, ← sum_sub_distrib, score]
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => one_pair hs hp hu hb j s t

public theorem score_lower {a q : ℝ} (hab : a ≤ b) (hs : sound H b) (hp : projectionPair H P Q)
    (hu : ‖u‖ = 1) (hb : 0 ≤ b)
    (hm : q * ((2:ℝ)^n)^2 ≤ yesMass P Q u)
    (hc : yesCost H P Q u ≤ a * yesMass P Q u) (j : ℕ) :
    (q * (1 + 4^j * (b-a)) - 1) * ((2:ℝ)^n)^2 ≤
      score (fun s t => test (H s t) b j) (fun s => P s u) (fun t => Q t u) := by
  have hn : 0 ≤ 1 + (4:ℝ)^j * (b-a) := by
    have := sub_nonneg.mpr hab
    positivity
  refine le_trans ?_ (mass_le_score hs hp hu hb j)
  linarith only [mul_le_mul_of_nonneg_left hm hn,
    mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 4^j by positivity)]

end
end TruthMines.Results.JointParityBarrier
