module

public import TruthMines.Results.Estimation.Multiplication
public import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Euclidean estimation algebra

The Lie algebra acts on all smooth real functions on the state space.
The observations are scalar multiplication operators. The drift is the
Stratonovich form with unit state diffusion and unit observation noise,
as in Jiao, Kang and Shi, “Finite-dimensional filter with non-maximal
rank”, §2. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module
namespace TruthMines.Results.Estimation

variable {V : Type*} [Fintype V]

attribute [local instance high] lieRingSelfModule

theorem drift_mem {J : Type*} (L : Op V) (h : J → Smooth V) :
    L ∈ generated L h := LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)

variable [DecidableEq V]

omit [DecidableEq V] in
theorem product_lie (X Y Z : Op V) : ⁅X * Y, Z⁆ = X * ⁅Y, Z⁆ + ⁅X, Z⁆ * Y := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

omit [DecidableEq V] in
private theorem d2_lie (u : Space V) (a b : Smooth V) :
    ⁅⁅D u * D u, mult a⁆, mult b⁆ = (2 : ℝ) • mult (D u a * D u b) := by
  rw [product_lie, diff_mult, add_lie, product_lie, product_lie, mult_commute, diff_mult]
  rw [two_smul]
  apply LinearMap.ext; intro g
  simp [mul_comm, mul_left_comm]

omit [DecidableEq V] in
private theorem d1_lie (u : Space V) (g a b : Smooth V) :
    ⁅⁅mult g * D u, mult a⁆, mult b⁆ = 0 := by
  simp only [product_lie, diff_mult, mult_commute, zero_mul, mul_zero, add_zero]

theorem diffusion_euclidean (f : V → Smooth V) (q : Smooth V) : Euclidean (diffusion f q) := by
  intro a b
  simp only [diffusion, sub_lie, smul_lie, sum_lie, d2_lie, d1_lie, mult_commute, sub_zero,
    sum_const_zero, ← Finset.smul_sum, smul_smul]
  norm_num
  have he (s : Finset V) :
      ∑ i ∈ s, mult (D (unitVec i) a * D (unitVec i) b) =
        mult (∑ i ∈ s, D (unitVec i) a * D (unitVec i) b) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => rw [sum_insert hi, sum_insert hi, mult_add, ih]
  exact he univ

end TruthMines.Results.Estimation
