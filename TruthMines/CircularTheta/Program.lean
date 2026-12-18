module

public import TruthMines.CircularTheta.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.CircularTheta

/-!
## The theta linear program

Use Proposition 3.1, equation (7) of Bachoc, Pêcher and Thiéry
(arXiv:1103.0444), leaving opposite frequencies ungrouped. The
confusability graph on ℤ/q has edges at distances 1 through p−1.
-/

def Feasible (p q : ℕ) (f : ℤ → ℝ) : Prop :=
  (∀ k ∈ range q, 0 ≤ f k) ∧ (∑ k ∈ range q, f k) = 1 ∧
  ∀ j : ℤ, 0 < j → j < p → moment q f j = 0

def theta (p q : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ f, Feasible p q f ∧ x = (q : ℝ) * f 0}

namespace Grid
variable (g : Grid)

theorem twice_moment (a b : ℤ) :
    2 * moment g.q (fun k => g.M (a*k)) b =
    ∑ r ∈ range g.q, g.μ r * (
      (if (a*r+b) % g.q = 0 then (g.q : ℝ) else 0) +
      (if (a*r-b) % g.q = 0 then (g.q : ℝ) else 0)) := by
  unfold M moment
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← orthogonal g.hq, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_right_comm a (k : ℤ)]
  ring

theorem M_sum {a : ℤ} (ha : a = 1 ∨ a = g.p) :
    ∑ k ∈ range g.q, g.M (a*k) = (g.q : ℝ) * g.μ 0 := by
  have hh := g.twice_moment a 0
  simp only [add_zero, sub_zero] at hh
  rw [sum_eq_single_of_mem 0 (mem_range.mpr g.hq)] at hh
  · simp only [moment, zero_mul, W_zero, mul_one, Nat.cast_zero, mul_zero, Int.zero_emod, ↓reduceIte] at hh
    linarith
  intro k hk hn
  rw [mem_range] at hk
  have ht : a * k % g.q ≠ 0 := by
    intro he
    have hm : a * k ≡ 0 [ZMOD g.q] := by simp [Int.ModEq, he]
    have hi : (k : ℤ) ≡ 0 [ZMOD g.q] := by
      rcases ha with rfl|rfl
      · simpa using hm
      · simpa using (g.cancel' k).symm.trans (hm.mul_left g.u)
    have := modEq_small hi (by omega) (by omega) le_rfl g.hq'
    omega
  simp [ht]

theorem forward_zero {j : ℤ} (hj : 0 < j) (hj' : j < g.p) :
    moment g.q (fun k => g.M (g.p*k)) j = 0 := by
  have h := g.twice_moment g.p j
  rw [sum_eq_zero] at h
  · linarith
  intro r _
  have he : (g.p * r + j : ℤ) % g.q = 0 ∨ (g.p * r - j : ℤ) % g.q = 0 → g.μ r = 0 := by
    intro hh
    have hh' : g.raw r = 0 := by
      rcases hh with h|h
      · have ht : (g.p * r + j : ℤ) ≡ 0 [ZMOD g.q] := by simp [Int.ModEq,h]
        rw [← g.raw_neg]
        apply g.root hj hj'
        simpa [mul_neg] using (ht.neg.add_right j)
      · have ht : (g.p * r - j : ℤ) ≡ 0 [ZMOD g.q] := by simp [Int.ModEq,h]
        exact g.root hj hj' (by simpa using ht.add_right j)
    simp [μ,hh']
  by_cases hz : g.μ r = 0
  · rw [hz, zero_mul]
  have h₀ := not_or.mp (mt he hz)
  simp [h₀.1,h₀.2]

theorem M_admissible :
    Feasible g.p g.q (fun k => g.M (g.p*k) / (g.q * g.μ 0)) := by
  have hq : (0 : ℝ) < g.q := by exact_mod_cast g.hq
  have hz := mul_pos hq g.μ_zero_pos
  refine ⟨fun _ _ => div_nonneg (g.M_nonneg _) hz.le, ?_, ?_⟩
  · rw [← sum_div, g.M_sum (.inr rfl), div_self hz.ne']
  intro j hj hj'
  have := g.forward_zero hj hj'
  unfold moment at *
  simp only [div_mul_eq_mul_div, ← sum_div, this, zero_div]

theorem back_nonneg (i : ℤ) : 0 ≤ moment g.q g.M i := by
  have h := g.twice_moment 1 i
  simp only [one_mul] at h
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 2)
  rw [h]
  apply sum_nonneg
  intro j _
  apply mul_nonneg (g.μ_nonneg _)
  split_ifs <;> positivity

theorem program_bound {f : ℤ → ℝ} (hf : Feasible g.p g.q f) :
    g.μ 0 * (g.q * f 0) ≤ 1 := by
  have he : ∑ k ∈ range g.q, g.M k * moment g.q f k = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr g.hq)]
    · simp [moment, hf.2.1]
    intro k hk hn
    rw [mem_range] at hk
    by_cases h : k < g.p
    · rw [hf.2.2 _ (by omega) (by omega), mul_zero]
    by_cases hh : k ≤ g.q - g.p
    · rw [g.M_vanish (by omega) (by omega), zero_mul]
    have h' : (k : ℤ) ≡ -((g.q : ℤ) - k) [ZMOD g.q] := by
      simp [sub_eq_add_neg]
    rw [moment_congr g.hq f h', moment_neg, hf.2.2 _ (by omega) (by omega), mul_zero]
  have hs : ∑ j ∈ range g.q, f j * moment g.q g.M j = 1 := by
    rw [← he]
    unfold moment
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    rw [mul_comm (j : ℤ) (k : ℤ)]
    ring
  have h := single_le_sum (f := fun j : ℕ => f j * moment g.q g.M j)
    (fun j hj => mul_nonneg (hf.1 j hj) (g.back_nonneg j)) (mem_range.mpr g.hq)
  have ht := g.M_sum (.inl rfl)
  simp only [one_mul] at ht
  rw [hs] at h
  simp only [Nat.cast_zero, moment, zero_mul, W_zero, mul_one, ht] at h
  linarith

theorem theta_value : theta g.p g.q = 1 / g.μ 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨_, g.M_admissible, ?_⟩
    have hq : (0 : ℝ) < g.q := by exact_mod_cast g.hq
    have hp := g.μ_zero_pos
    rw [mul_zero, g.M_zero]
    field_simp
  rintro x ⟨f, hf, rfl⟩
  rw [le_div_iff₀ g.μ_zero_pos, mul_comm]
  exact g.program_bound hf

end Grid

end TruthMines.CircularTheta
