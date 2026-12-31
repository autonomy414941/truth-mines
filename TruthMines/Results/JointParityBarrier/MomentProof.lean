module
public import TruthMines.Results.JointParityBarrier.Statement
public import TruthMines.Results.JointParityBarrier.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One signed score controls the sum of positive square moments on all even pairs. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


variable {H : Label n → Label n → E →L[ℂ] E} {u : E} {b : ℝ}

private theorem one_moment (hs : sound H b) (hu : ‖u‖ = 1)
    (hb : 0 ≤ b) (j : ℕ) (s t : Label n) :
    2 * (if bit s t = 1 then ‖test (H s t) b j u‖^2 else 0) ≤
    1 + bit s t * ray (test (H s t) b (j+1)) u := by
  obtain ⟨hA, hB, hC⟩ := hs s t
  rcases bit_cases s t with he|ho
  · rw [ite_eq_left he, he, one_mul, test_double hA, hu]
    exact le_of_eq (by ring)
  · have h₁ := test_contract hA hb (hC ho) (fun x => (hB x).2) (j+1) u
    have h₂ : ray (test (H s t) b (j+1)) u ≤ 1 := by
      rw [ray_real]
      apply (real_inner_le_norm _ _).trans
      rw [hu, one_mul]
      exact h₁.trans hu.le
    rw [ite_eq_right (by rw [ho]; norm_num), ho]
    linarith only [h₂]

private theorem total_moment (hs : sound H b) (hu : ‖u‖ = 1) (hb : 0 ≤ b) (j : ℕ) :
    2 * moment H b j u ≤ ((2:ℝ)^n)^2 +
      score (fun s t => test (H s t) b (j+1)) (fun _ => u) (fun _ => u) := by
  have hN : ((2:ℝ)^n)^2 = ∑ _ : Label n, ∑ _ : Label n, (1:ℝ) := by simp [sq]
  rw [hN]
  simp only [moment, mul_sum, score, ← sum_add_distrib]
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => one_moment hs hu hb j s t

private theorem normalize_add {M : ℝ} (hM : 0 < M) (B : ℝ) :
    M^2 + Real.sqrt M * (B * M) = (1 + B / Real.sqrt M) * M^2 := by
  have hv := Real.sqrt_pos.mpr hM
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  congr 1
  rw [eq_div_iff hv.ne']
  calc
    _ = (Real.sqrt M)^2 * (B*M) := by ring
    _ = _ := by rw [Real.sq_sqrt hM.le]; ring

public theorem square_moment_verified : Claim.square_moment := by
  intro n k E _ _ _ H u c b hc hb hb' h hs hu j
  have ht := h.test_bound hc hb hb' (j+1)
  have hr := ht.score_le (budget_pos k hc (j+1)).le
    (X := fun _ => u) (Y := fun _ => u) (fun _ => hu.le) (fun _ => hu.le)
  calc
    _ ≤ _ := total_moment hs hu hb j
    _ ≤ _ := add_le_add le_rfl hr
    _ = _ := normalize_add (by positivity) _

end
end TruthMines.Results.JointParityBarrier
