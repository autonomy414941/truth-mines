module

public import TruthMines.Results.ContinuedFractions.FourForms
public import TruthMines.Results.ContinuedFractions.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Repetitions moving out along a continued fraction

Distinct preceding letters bound the leading entry away from zero
after rescaling. Any fixed linear relation on the returns gives a
quadratic equation for the limit. The only possible identity is the
trace, and the intervening positive word has nonzero trace.
-/

public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter MahlerPeriods Core.Combinatorics.Words Matrix
  Core.NumberTheory.Transcendence.CurvePeriods
open scoped Topology

private theorem bound {v u z w α a r s t P R M : ℝ} (hp : 0 < P) (hr : P ≤ R) (hm : 0 ≤ M)
    (hv : P * R ≤ M * |v|) (hu : |u + α*v| ≤ 2*R*P⁻¹)
    (hz : |z - α*v| ≤ 2*P*R⁻¹) (hw : |w - α*u| ≤ 2*P*R⁻¹)
    (h : a*v + r*u + s*z + t*w = 0) :
    |a + (s-r)*α + (-t)*α^2| ≤ M * (|r + t*α| + |s| + |t|) * 2 * P⁻¹^2 := by
  let c := a + (s-r)*α + (-t)*α^2
  have hr' := hp.trans_le hr
  have hpr : 2*P*R⁻¹ ≤ 2*R*P⁻¹ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) (inv_anti₀ hp hr)
      (by positivity) (by positivity)
  have he : c*v = -((r + t*α)*(u + α*v) + s*(z - α*v) + t*(w - α*u)) := by
    unfold c
    linear_combination h
  have hc : |c*v| ≤ (|r + t*α| + |s| + |t|)*(2*R*P⁻¹) := by
    rw [he, abs_neg, add_mul _ |t|, add_mul _ |s|]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz.trans hpr) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hw.trans hpr) (abs_nonneg _)
  apply le_of_mul_le_mul_right _ (mul_pos hp hr')
  calc
    |c| * (P*R) ≤ |c| * (M * |v|) := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ = M * |c*v| := by rw [abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hm
    _ = _ := by field_simp

variable {b H : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ} {i j : ℕ → ℕ}

theorem Alphabet.Q_tends (hd : Alphabet d b) : Tendsto (Q d) atTop atTop := by
  simpa only [funext (Q_eq d)] using TruthMines.Core.NumberTheory.ContinuedFractions.Expansion.q_tends hd 0

theorem Expansion.no_moving [Sampling] (hx : Expansion d x) (hd : Alphabet d b)
    (hp : x 0 ∈ PeriodReal) (hq : Nonquadratic (x 0)) (hi : Tendsto i along atTop)
    (hr : ∀ᶠ n in along, i n ≤ j n ∧ j n ≤ H * window n ∧
      block d (window n) (i n) = block d (window n) (j n))
    (hne : ∀ᶠ n in along, d (i n-1) ≠ d (j n-1)) : False := by
  obtain ⟨a,r,s,t,hne',h⟩ := (TruthMines.ContinuedFractions.Expansion.return_relation hx) hd hp hr
  let C := (b+1 : ℝ)^3 * (|(r : ℝ) + t*x 0| + |(s : ℝ)| + |(t : ℝ)|) * 2
  let A := (a : ℝ) + ((s-r : ℚ) : ℝ)*x 0 + ((-t : ℚ) : ℝ)*x 0^2
  have he : ∀ᶠ n in along, |A| ≤ C * (Q d (i n))⁻¹^2 := by
    filter_upwards [hr, hne, h, hi.eventually (eventually_ge_atTop 2)] with n hrn hn hh hn'
    unfold A C
    push_cast
    exact bound ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) _) ((TruthMines.ContinuedFractions.Alphabet.Q_mono hd) hrn.1) (by positivity)
      ((TruthMines.ContinuedFractions.Alphabet.separated hd) hn' (hn'.trans hrn.1) hn) ((TruthMines.ContinuedFractions.Expansion.ret_upper hx) hd _ _)
      ((TruthMines.ContinuedFractions.Expansion.ret_lower hx) hd _ _ 1) ((TruthMines.ContinuedFractions.Expansion.ret_lower hx) hd _ _ 0) hh
  have ht := ((((TruthMines.ContinuedFractions.Alphabet.Q_tends hd).comp hi).inv_tendsto_atTop).pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  have ha : A = 0 := abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds ht he)
  obtain ⟨rfl,hs,ht'⟩ := hq _ _ _ ha
  have := sub_eq_zero.mp hs
  subst s
  have := neg_eq_zero.mp ht'
  subst t
  obtain ⟨n,hn,hn'⟩ := (h.and hr).exists
  have hv : (r : ℝ)*(ret d (i n) (j n)).trace = 0 := by
    rw [trace_fin_two, Int.cast_add, mul_add]
    simpa using hn
  have hrr : r = 0 := by
    exact_mod_cast (mul_eq_zero.mp hv).resolve_right (by exact_mod_cast (TruthMines.ContinuedFractions.Alphabet.ret_trace hd) hn'.1)
  simp [hrr] at hne'

end TruthMines.ContinuedFractions
