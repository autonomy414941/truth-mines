module

public import TruthMines.Results.FlatMarginal.Statement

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

theorem avgC_re (u : I → ℂ) : RCLike.re (Finset.expect Finset.univ u) =
    Finset.expect Finset.univ (fun i => RCLike.re (u i)) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← map_sum]
  exact RCLike.re_ofReal_mul (K := ℂ) _ _

theorem eq_zero_of_avg_sq_zero [Nonempty E] (v : E → Vec R)
    (h : Finset.expect Finset.univ (fun a => ‖v a‖^2) = 0) (a : E) : v a = 0 := by
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.expect_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h a (mem_univ _)))


theorem meanOp_apply (P : E → Op R) (x : Vec R) :
    Finset.expect Finset.univ P x = (Fintype.card E : ℂ)⁻¹ • ∑ a, P a x := by
  simp only [Finset.expect, Finset.card_univ, ← NNRat.cast_smul_eq_nnqsmul ℂ,
    NNRat.cast_inv, NNRat.cast_natCast, LinearMap.smul_apply, LinearMap.sum_apply]

theorem meanOp_inner (P : E → Op R) (x y : Vec R) :
    ⟪x, Finset.expect Finset.univ P y⟫_ℂ = Finset.expect Finset.univ (fun a => ⟪x, P a y⟫_ℂ) := by
  rw [meanOp_apply, inner_smul_right, inner_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem meanOp_re (P : E → Op R) (x y : Vec R) :
    RCLike.re ⟪x, Finset.expect Finset.univ P y⟫_ℂ = Finset.expect Finset.univ (fun a => RCLike.re ⟪x, P a y⟫_ℂ) := by
  rw [meanOp_inner, avgC_re]


end TruthMines.Results.FlatMarginal
