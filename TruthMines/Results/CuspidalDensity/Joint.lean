module

public import TruthMines.Results.CuspidalDensity.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Convolution of a sharp inverse and an independently shifted polynomial -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open scoped Classical

variable {q : Scale} {X N : ℝ} {s w : ℂ} {u v : ℕ → ℂ}

/-- The ordinary Dirichlet polynomial with a sharp cutoff. -/
def initial (q : Scale) (u v : ℕ → ℂ) (N : ℝ) (s : ℂ) : ℂ :=
  ∑ a ∈ q.box N, pairTerm q u v s a

theorem initial_differentiable (q : Scale) (u v : ℕ → ℂ) (N : ℝ) :
    Differentiable ℂ (initial q u v N) := by
  unfold initial pairTerm
  apply Differentiable.fun_sum
  intro a _
  fun_prop (disch := exact Or.inl (q.ne a))

def splits (q : Scale) (X N : ℝ) (a : Mode) : Finset (Mode × Mode) :=
  ((q.box X) ×ˢ (q.box N)).filter fun r => r.1 + r.2 = a

def joint (q : Scale) (X N : ℝ) (w : ℂ) (a : Mode) : ℂ :=
  (∑ r ∈ splits q X N a,
     ((mass r.1 * mass r.2 * sign r.1 : ℝ) : ℂ) * (q.size r.2 : ℂ) ^ (-w)) / (mass a : ℂ)

theorem joint_bound (q : Scale) (X N : ℝ) (hw : 0 ≤ w.re) (a : Mode) :
    ‖joint q X N w a‖ ≤ 2 ^ degree a := by
  have h := mode_mass_sum (1:ℝ) 1 a
  norm_num at h
  have hs : splits q X N a ⊆ antidiagonal a := by
    intro r hr
    exact mem_antidiagonal.mpr (mem_filter.mp hr).2
  rw [joint, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mass_pos a),
    div_le_iff₀ (mass_pos a), mul_comm, ← h]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun r _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sign, mul_one,
      abs_of_pos (mul_pos (mass_pos _) (mass_pos _)),
      norm_natCast_cpow_of_pos (q.size_pos _), neg_re]
    exact mul_le_of_le_one_right (mul_pos (mass_pos _) (mass_pos _)).le
      (Real.rpow_le_one_of_one_le_of_nonpos (q.one_le _) (by linarith))
  · exact fun r _ _ => (mul_pos (mass_pos _) (mass_pos _)).le

theorem joint_term (q : Scale) (u v : ℕ → ℂ) (X N : ℝ) (s w : ℂ) (a : Mode) :
    joint q X N w a * pairTerm q u v s a =
    ∑ r ∈ splits q X N a, ((sign r.1 : ℂ) * pairTerm q u v s r.1) *
        pairTerm q u v (s+w) r.2 := by
  have ha : (mass a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mass_pos a).ne'
  rw [joint, pairTerm, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ha,
    Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have he : r.1+r.2 = a := (mem_filter.mp hr).2
  rw [← he, monomial_add, monomial_add, map_mul, size_power, pairTerm, pairTerm,
      neg_add, cpow_add _ _ (q.ne r.2)]
  push_cast
  ring

theorem joint_product (q : Scale) (u v : ℕ → ℂ) (X N : ℝ) (s w : ℂ) :
    ∑ a ∈ q.box (X*N), joint q X N w a * pairTerm q u v s a =
      short q u v X s * initial q u v N (s+w) := by
  let S := q.box X ×ˢ q.box N
  let g := fun r : Mode × Mode => r.1+r.2
  have hm (r : Mode × Mode) (hr : r ∈ S) : g r ∈ q.box (X*N) := by
    obtain ⟨h1,h2⟩ := mem_product.mp hr
    rw [q.mem_box] at h1 h2
    unfold g
    rw [q.mem_box,q.mul,Nat.cast_mul]
    exact mul_le_mul h1 h2 (by positivity) ((q.size_cast _).le.trans h1)
  simp_rw [joint_term]
  unfold splits
  rw [sum_fiberwise_of_maps_to hm, sum_product, short, initial, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

end TruthMines.Results.CuspidalDensity
