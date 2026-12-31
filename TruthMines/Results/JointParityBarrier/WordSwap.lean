module
public import TruthMines.Results.JointParityBarrier.WordVectors
public import TruthMines.Results.JointParityBarrier.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Swapping the order in a signed product without paying for the number of terms. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ I : Type} [DecidableEq σ] [Fintype σ] [Fintype I]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


public theorem adjoint_real (B : EndE) (x y : E) :
    ⟪y, B x⟫_ℝ = ⟪x, (star B) y⟫_ℝ := by
  rw [real_inner_comm (star B y) x, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

variable {J : Type} [Fintype J] {G : Grading E σ}
    {D : Terms n E I σ} {R : Terms n E J σ} {c : ℝ}

private theorem one_swap (h : D.Bounded G false k c) (g : R.Bounded G true k c)
    (s t : Label n) (x y : E) (i : I) (j : J) :
    ⟪y, D.op i s (R.op j t x)⟫_ℝ =
      ∑ q, ⟪feature false (D.mark i s) q • D.op i s x,
        feature true (R.mark j t) q • star (R.op j t) y⟫_ℝ := by
  rw [← mul_apply_eq_comp, G.swap (h.words i s) (g.words j t), smul_apply,
    real_inner_smul_right, mul_apply_eq_comp, adjoint_real]
  simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sum_mul,
    mul_comm (feature true _ _) (feature false _ _), feature_pair]

private theorem word_swap (h : D.Bounded G false k c) (g : R.Bounded G true k c)
    (x y : Label n → E) (s t : Label n) :
    ⟪y t, D.value s (R.value t (x s))⟫_ℝ =
      ∑ q, ⟪D.vec false x q s, R.dual y q t⟫_ℝ := by
  simp only [Terms.value, _root_.sum_apply, map_sum, inner_sum, Terms.vec, Terms.dual, sum_inner]
  rw [sum_comm (s := (univ : Finset (σ → Fin 3)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset (σ → Fin 3)))]
  exact sum_congr rfl fun j _ => one_swap h g s t (x s) (y t) j i

public theorem expands.swap_bound {A B : Label n → E →L[ℂ] E}
    (h : expands G false A k c) (g : expands G true B k c)
    {x y : Label n → E} (hx : ∀ s, ‖x s‖ ≤ 1) (hy : ∀ t, ‖y t‖ ≤ 1) :
    ∑ s, ∑ t, bit s t * ⟪y t, A s (B t (x s))⟫_ℝ ≤
      Real.sqrt (2^n) * ((3^k * c^2) * 2^n) := by
  obtain ⟨ι, hi, L, hL, rfl⟩ := h
  obtain ⟨κ, hj, R, hR, rfl⟩ := g
  refine le_trans (le_of_eq ?_) (inner_estimate _ _ (by positivity) (hL.vec hx) (hR.dual hy))
  rw [sum_comm (s := (univ : Finset (σ → Fin 3)))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := (univ : Finset (σ → Fin 3)))]
  exact sum_congr rfl fun t _ => by rw [word_swap hL hR x y, mul_sum]

end
end TruthMines.Results.JointParityBarrier
