module

public import TruthMines.Results.FlatMarginal.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform finite averages and their scalar identities
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

theorem avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_sum (f : E → I → ℝ) :
    avg (fun a => ∑ i, f a i) = ∑ i, avg (fun a => f a i) := by
  unfold avg
  rw [sum_comm, mul_sum]

theorem avg_const [Nonempty E] (b : ℝ) : avg (fun _ : E => b) = b := by
  unfold avg
  rw [sum_const, nsmul_eq_mul, card_univ, inv_mul_cancel_left₀ (by positivity)]

theorem avg_mul (b : ℝ) (f : E → ℝ) :
    avg (fun a => b * f a) = b * avg f := by
  unfold avg
  rw [← mul_sum, mul_left_comm]

theorem avgC_re (u : I → ℂ) : RCLike.re (avgC u) =
    avg (fun i => RCLike.re (u i)) := by
  unfold avgC avg
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← map_sum]
  exact RCLike.re_ofReal_mul (K := ℂ) _ _

theorem eq_zero_of_avg_sq_zero [Nonempty E] (v : E → Vec R)
    (h : avg (fun a => ‖v a‖^2) = 0) (a : E) : v a = 0 := by
  unfold avg at h
  have he := (mul_eq_zero.mp h).resolve_left (by positivity)
  have hv := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp he a (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)

def meanOp (P : E → Op R) : Op R := (Fintype.card E : ℂ)⁻¹ • ∑ a, P a

theorem meanOp_apply (P : E → Op R) (x : Vec R) :
    meanOp P x = (Fintype.card E : ℂ)⁻¹ • ∑ a, P a x := by
  simp only [meanOp, LinearMap.smul_apply, LinearMap.sum_apply]

theorem meanOp_inner (P : E → Op R) (x y : Vec R) :
    ⟪x, meanOp P y⟫_ℂ = avgC (fun a => ⟪x, P a y⟫_ℂ) := by
  rw [meanOp_apply, inner_smul_right, inner_sum, avgC]

theorem meanOp_re (P : E → Op R) (x y : Vec R) :
    RCLike.re ⟪x, meanOp P y⟫_ℂ = avg (fun a => RCLike.re ⟪x, P a y⟫_ℂ) := by
  rw [meanOp_inner, avgC_re]


end TruthMines.Results.FlatMarginal
