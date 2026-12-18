module

public import TruthMines.CircularTheta.Shift
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.CircularTheta

/-! ## Orthogonality and the two boundary moments -/

def moment (q : ℕ) (f : ℤ → ℝ) (i : ℤ) := ∑ k ∈ range q, f k * W q (i * k)

theorem moment_neg (q : ℕ) (f : ℤ → ℝ) (i : ℤ) : moment q f (-i) = moment q f i := by
  simp [moment]

theorem moment_congr {q : ℕ} (hq : 0 < q) (f : ℤ → ℝ) {i j : ℤ}
    (h : i ≡ j [ZMOD q]) : moment q f i = moment q f j := by
  apply sum_congr rfl
  intro k _
  rw [W_congr hq (h.mul_right (k : ℤ))]

theorem orthogonal {q : ℕ} (hq : 0 < q) (a b : ℤ) :
    ∑ k ∈ range q, 2 * W q (a*k) * W q (b*k) =
    (if (a+b) % q = 0 then (q : ℝ) else 0) +
    (if (a-b) % q = 0 then (q : ℝ) else 0) := by
  simp only [W_W, ← add_mul, ← sub_mul, sum_add_distrib, sum_W hq]

namespace Grid
variable (g : Grid)

def M : ℤ → ℝ := moment g.q g.μ

theorem M_neg (i : ℤ) : g.M (-i) = g.M i := moment_neg _ _ _

theorem M_congr {i j : ℤ} (h : i ≡ j [ZMOD g.q]) : g.M i = g.M j :=
  moment_congr g.hq _ h

theorem kernel_moment {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ (g.q : ℤ) - g.p)
    {j : ℕ} (hj : j < g.p) :
    moment g.q (g.kernel j) i = if i ≤ j then (g.q : ℝ) else 0 := by
  induction j with
  | zero =>
    simp only [moment, kernel, range_zero, sum_empty, add_zero, one_mul, sum_W g.hq]
    rw [Int.emod_eq_of_lt hi (by omega)]
    split_ifs <;> first | rfl | omega
  | succ j ih =>
    have h₁ : ((j+1 : ℤ) + i) % g.q ≠ 0 := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have h₂ : ((j+1 : ℤ) - i) % g.q = 0 ↔ (j+1 : ℤ) = i := by
      have hh : (j+1 : ℤ) - i ≡ 0 [ZMOD g.q] ↔ (j+1 : ℤ) ≡ i [ZMOD g.q] := by
        constructor
        · intro h; simpa using h.add_right i
        · intro h; simpa using h.sub_right i
      rw [Int.ModEq, Int.zero_emod] at hh
      rw [hh, Int.ModEq, Int.emod_eq_of_lt hi (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)]
    have he (k : ℤ) : g.kernel (j+1) k = g.kernel j k + 2 * W g.q ((j+1 : ℤ)*k) := by
      simp only [kernel, sum_range_succ, add_assoc]
    have hr : moment g.q (g.kernel (j+1)) i = moment g.q (g.kernel j) i +
        ∑ k ∈ range g.q, 2 * W g.q ((j+1 : ℤ)*k) * W g.q (i*k) := by
      simp only [moment, he, add_mul, sum_add_distrib]
    rw [hr, ih (by omega), orthogonal g.hq, ite_eq_right h₁, zero_add, if_congr h₂ rfl rfl]
    split_ifs <;> first | omega | simp

theorem M_formula {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ (g.q : ℤ) - g.p) :
    g.M i = (∑ j ∈ range g.p, if i ≤ j then g.d j else 0) / g.mass := by
  have he : g.M i =
      (∑ j ∈ range g.p, g.d j * moment g.q (g.kernel j) i) / (g.q * g.mass) := by
    unfold M moment μ raw
    simp only [div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc, mul_sum]
    rw [sum_comm]
  rw [he]
  have hr : (∑ j ∈ range g.p, g.d j * moment g.q (g.kernel j) i) =
      (g.q : ℝ) * (∑ j ∈ range g.p, if i ≤ j then g.d j else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [g.kernel_moment hi hi' (mem_range.mp hj)]
    split_ifs <;> ring
  rw [hr, mul_div_mul_left _ _ (by exact_mod_cast g.hq.ne')]

@[simp] theorem M_zero : g.M 0 = 1 := by
  have hs := g.sep
  rw [g.M_formula le_rfl (by omega)]
  simp only [Int.natCast_nonneg, ↓reduceIte]
  exact div_self g.mass_pos.ne'

theorem μ_sum : ∑ k ∈ range g.q, g.μ k = 1 := by simpa [M, moment] using g.M_zero

theorem M_vanish {i : ℤ} (hi : (g.p : ℤ) ≤ i) (hi' : i ≤ (g.q : ℤ) - g.p) :
    g.M i = 0 := by
  rw [g.M_formula (by omega) hi', sum_eq_zero, zero_div]
  intro j hj
  rw [mem_range] at hj
  exact ite_eq_right (by omega)

theorem M_nonneg (i : ℤ) : 0 ≤ g.M i := by
  have h {r : ℤ} (h₁ : 0 ≤ r) (h₂ : r ≤ (g.q : ℤ)-g.p) : 0 ≤ g.M r := by
    rw [g.M_formula h₁ h₂]
    apply div_nonneg _ g.mass_pos.le
    apply sum_nonneg
    intro j hj
    split_ifs
    · exact (g.d_pos (mem_range.mp hj)).le
    · exact le_rfl
  have hs := g.sep
  have hr := Int.emod_nonneg i g.hq'.ne'
  have hr' := Int.emod_lt_of_pos i g.hq'
  rw [← g.M_congr (Int.mod_modEq i g.q)]
  by_cases he : i % g.q ≤ (g.q : ℤ)-g.p
  · exact h hr he
  rw [← g.M_neg, g.M_congr (Int.add_modEq_left (n := (g.q : ℤ))).symm]
  exact h (by omega) (by omega)

theorem M_le (i : ℤ) : g.M i ≤ 1 := by
  rw [← g.μ_sum]
  unfold M moment
  apply sum_le_sum
  intro k _
  exact mul_le_of_le_one_right (g.μ_nonneg _) (W_le_one _ _)

theorem firstMoment : 1 - g.M 1 = 1 / g.mass := by
  have hs := g.sep
  have hp := g.hp
  rw [g.M_formula (by omega) (by omega)]
  conv_lhs => lhs; rw [← div_self g.mass_pos.ne']
  rw [← sub_div]
  congr 1
  unfold mass
  rw [← sum_sub_distrib, sum_eq_single_of_mem 0 (mem_range.mpr g.hp)]
  · simp
  intro j _ hj
  rw [ite_eq_left (by omega), sub_self]

theorem lastMoment :
    g.M (g.p - 1 : ℤ) = g.d (g.p-1) / g.mass := by
  have hs := g.sep
  have hp := g.hp
  rw [g.M_formula (by omega) (by omega),
      sum_eq_single_of_mem (g.p-1) (mem_range.mpr (by omega)), ite_eq_left (by omega)]
  intro j hj hn
  rw [mem_range] at hj
  exact ite_eq_right (by omega)

end Grid

end TruthMines.CircularTheta
