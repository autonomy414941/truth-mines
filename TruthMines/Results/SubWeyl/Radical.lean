module

public import TruthMines.Results.SubWeyl.Statement.Integers
public import TruthMines.Results.SubWeyl.Powers
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant

/-!
# The two real embeddings of ℤ[√2]

The absolute norm will be computed as the product of the two
archimedean factors. We also use these maps to recognize equality.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Filter Topology Real Set

open QuadraticAlgebra

theorem unit_gt : 1 < u₀ := by unfold u₀; linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]

theorem unit_pos : 0 < u₀ := zero_lt_one.trans unit_gt

theorem unit_inv : u₀⁻¹ = √2-1 := by
  rw [inv_eq_of_mul_eq_one_right]
  unfold u₀
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def eval : R →+* ℝ where
  toFun := x₁
  map_zero' := by simp [x₁]
  map_one' := by simp [x₁]
  map_add' := by intro z w; simp [x₁]; ring
  map_mul' := by
    intro z w
    simp only [x₁,re_mul,im_mul]
    push_cast
    linear_combination -(z.im:ℝ)*w.im * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

@[simp] theorem eval_apply (z : R) : eval z = x₁ z := rfl

theorem x₁_star (z : R) : x₁ (star z) = x₂ z := by
  simp [x₁,x₂,sub_eq_add_neg]

theorem x₁_mul (z w : R) : x₁ (z*w) = x₁ z*x₁ w := map_mul eval _ _
theorem x₂_mul (z w : R) : x₂ (z*w) = x₂ z*x₂ w := by
  rw [← x₁_star,star_mul,x₁_mul,x₁_star,x₁_star,mul_comm]

theorem eval_inj : Function.Injective eval := by
  apply (injective_iff_map_eq_zero eval).mpr
  intro z hz
  by_contra hn
  have h : ((z.re,z.im) : Points) ≠ 0 := by
    intro he
    have hr := congrArg Prod.fst he
    have hi := congrArg Prod.snd he
    exact hn (QuadraticAlgebra.ext hr hi)
  exact line_ne irrational_sqrt_two h hz

theorem x₁_ne {z : R} (hz : z ≠ 0) : x₁ z ≠ 0 :=
  fun e => hz (eval_inj (e.trans (map_zero eval).symm))

theorem x₂_ne {z : R} (hz : z ≠ 0) : x₂ z ≠ 0 := by
  rw [← x₁_star]
  exact x₁_ne (by simpa using hz)

theorem prod_norm (z : R) : (z.norm : ℝ) = x₁ z*x₂ z := by
  simp only [x₁,x₂,norm_def]
  push_cast
  linear_combination (z.im:ℝ)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem norm_ne {z : R} (hz : z ≠ 0) : z.norm ≠ 0 := by
  have hn : (z.norm:ℝ) ≠ 0 := by rw [prod_norm]; exact mul_ne_zero (x₁_ne hz) (x₂_ne hz)
  exact_mod_cast hn

theorem domain : IsDomain R := Function.Injective.isDomain eval eval_inj

end TruthMines.Results.SubWeyl.DiscEight
