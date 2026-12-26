module

public import TruthMines.Results.MahlerPeriods.TraceHeight

/-!
# A denominator for all coordinates at once

Use one integral basis of the number field. Clearing denominators
before multiplication will keep the cost linear in a box of powers,
including when many distinct products occur in the box.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open scoped Classical Topology

open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

abbrev Axis (K : Type) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

def coord (x : K) (i : Axis K) : ℚ := (NumberField.integralBasis K).repr x i

theorem coord_trace (x : K) (i : Axis K) :
    coord x i = Algebra.trace ℚ K (x * (NumberField.integralBasis K).traceDual i) := by
  let b := NumberField.integralBasis K
  change b.repr x i = _
  rw [← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply]

def clear (x : K) : ℕ := ∏ i, (coord x i).den

theorem clear_pos (x : K) : 0 < clear x :=
  prod_pos fun _ _ => Rat.den_pos _

theorem integral_clear (x : K) : IsIntegral ℤ ((clear x : K) * x) := by
  have h : (clear x : K) * x =
      ∑ i, ((clear x : ℚ) * coord x i) • NumberField.integralBasis K i := by
    conv_lhs => rhs; rw [← (NumberField.integralBasis K).sum_repr x]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp [coord, Rat.smul_def, mul_assoc]
  rw [h]
  apply IsIntegral.sum
  intro i hi
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun j => (coord x j).den) hi
  rw [show clear x = _ from hk, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc,
    Rat.den_mul_eq_num, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast,
    NumberField.integralBasis_apply]
  exact ((isIntegral_natCast _).mul (isIntegral_intCast _)).mul
    (NumberField.RingOfIntegers.isIntegral_coe ((NumberField.RingOfIntegers.basis K) i))

theorem integral_coord (x : K) (d : ℕ) (h : IsIntegral ℤ ((d : K) * x)) (i : Axis K) :
    ∃ p : ℤ, (p : ℚ) = d * coord x i := by
  let a : 𝓞 K := ⟨_, h⟩
  refine ⟨(NumberField.RingOfIntegers.basis K).repr a i, ?_⟩
  have he := NumberField.integralBasis_repr_apply K a i
  refine he.symm.trans ?_
  change ((NumberField.integralBasis K).repr ((d : K) * x)) i = _
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  rfl

theorem rat_bounds (q : ℚ) :
    (q.den : ℝ) ≤ exp (height q) ∧ ‖q‖ ≤ exp (height q) := by
  rw [height_eq, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    exp_log (by have := q.den_pos; positivity), Nat.cast_max]
  refine ⟨le_max_right .., le_trans ?_ (le_max_left ..)⟩
  rw [← Rat.norm_cast_real, Rat.cast_def, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)

theorem coord_height (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (x : K) i, height (coord x i) ≤ H * (1 + height x) := by
  let D := Fintype.card (K →ₐ[ℚ] qbar)
  let A (i : Axis K) := height ((NumberField.integralBasis K).traceDual i)
  have hA (i : Axis K) : 0 ≤ A i := height_nonneg _
  have hB := sum_nonneg (s := univ) (fun i _ => hA i)
  have hc : 0 ≤ log D + D * ∑ i, A i :=
    add_nonneg (log_natCast_nonneg _) (by positivity)
  refine ⟨log D + D * ∑ i, A i + D, by positivity, fun x i => ?_⟩
  rw [coord_trace]
  refine (trace_bound _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((height_mul_le _ _).trans (add_le_add le_rfl
      (single_le_sum (f := A) (fun j _ => hA j) (mem_univ i)))) (Nat.cast_nonneg _))).trans ?_)
  change log D + D * (height x + ∑ j, A j) ≤ _
  nlinarith [height_nonneg x, mul_nonneg hc (height_nonneg x), (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

/-- Height budget for an element used as a factor, including a common
denominator for its coordinates. -/
def cost (x : K) : ℝ := height x + log (clear x : ℝ)

theorem height_le_cost (x : K) : height x ≤ cost x :=
  le_add_of_nonneg_right (log_natCast_nonneg _)

theorem cost_nonneg (x : K) : 0 ≤ cost x :=
  (height_nonneg x).trans (height_le_cost x)

theorem log_clear_le (x : K) : log (clear x : ℝ) ≤ cost x :=
  le_add_of_nonneg_left (height_nonneg x)

theorem cost_bound (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x : K, cost x ≤ H * (1 + height x) := by
  obtain ⟨C, hC, hc⟩ := coord_height K
  refine ⟨1 + Fintype.card (Axis K) * C, by positivity, fun x => ?_⟩
  rw [cost, clear, Nat.cast_prod, log_prod
    (fun i _ => by exact_mod_cast (coord x i).den_pos.ne' : ∀ i ∈ univ, ((coord x i).den : ℝ) ≠ 0)]
  have he : ∀ i : Axis K, log ((coord x i).den : ℝ) ≤ C * (1 + height x) := fun i =>
    (log_le_iff_le_exp (by exact_mod_cast (coord x i).den_pos)).mpr
      ((rat_bounds _).1.trans (exp_le_exp.mpr (hc _ _)))
  refine (add_le_add le_rfl (sum_le_sum (fun i _ => he i))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

end TruthMines.SparseSeries
