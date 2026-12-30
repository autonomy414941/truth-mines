module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Roots
public import TruthMines.Results.DistributedReadoutBarrier.DistanceProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A uniform two-sided form bound controls the squared norm of a Hermitian operator. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace FormNorm

variable {α : Type} [Fintype α] {δ : ℝ} {A : Op α}

private theorem polar (hA : A.IsHermitian) (x y : α → ℂ) (t : ℝ) :
    energy A ((t:ℂ) • x + y) - energy A ((t:ℂ) • x - y) =
      4*t*(overlap y (A *ᵥ x)).re := by
  have he : (overlap x (A *ᵥ y)).re = (overlap y (A *ᵥ x)).re := by
    have h : star (overlap y (A *ᵥ x)) = overlap x (A *ᵥ y) := by
      unfold overlap
      have hs : star (star y ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ y := by
        simp [dotProduct,star_sum,star_mul]
      rw [hs,Matrix.star_mulVec,hA.eq,← Matrix.dotProduct_mulVec]
    rw [← h,Complex.star_def,Complex.conj_re]
  unfold energy overlap
  unfold overlap at he
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, star_add, star_sub,
    star_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [he]
  ring

private theorem pyth (x y : α → ℂ) (t : ℝ) :
    vectorNormSq ((t:ℂ) • x + y) + vectorNormSq ((t:ℂ) • x - y) =
      2*(t^2 * vectorNormSq x + vectorNormSq y) := by
  simp only [← norm_self,overlap,star_add,star_sub,star_smul,add_dotProduct, sub_dotProduct,
    dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul, smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.sub_re, Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

public theorem norm_bound (hA : A.IsHermitian) (hd : 0 < δ)
    (h : ∀ x, |energy A x| ≤ δ * vectorNormSq x) (x : α → ℂ) :
    vectorNormSq (A *ᵥ x) ≤ δ^2 * vectorNormSq x := by
  have hu := (abs_le.mp (h ((δ:ℂ) • x + A *ᵥ x))).2
  have hl := (abs_le.mp (h ((δ:ℂ) • x - A *ᵥ x))).1
  have hp := polar hA x (A *ᵥ x) δ
  rw [norm_self] at hp
  have hq := congrArg (δ * ·) (pyth x (A *ᵥ x) δ)
  apply le_of_mul_le_mul_left _ hd
  linarith

end FormNorm

end
end TruthMines.Results.DistributedReadoutBarrier
