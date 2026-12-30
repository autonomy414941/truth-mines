module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Odds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Optimize a diagonal family of trial vectors. Both the individual cap and
the sum of the rejection odds follow from the same quadratic inequality. -/

open Finset

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {m e : α → ℝ} {B : ℝ}

@[expose] public def variational (m e : α → ℝ) (B : ℝ) : Prop :=
  ∀ g : α → ℝ, ∑ i, m i * ((g i)^2 * e i - (g i - 1)^2) ≤ B

public theorem mass_cap (h : variational m e B) (hm : ∀ i, 0 ≤ m i)
    (he : ∀ i, 0 ≤ e i) (hb : 0 ≤ B) (S : Finset α) (p y : ℝ)
    (hp : 0 < p) (hs : p ≤ ∑ i ∈ S, m i) (hy : ∀ i ∈ S, e i = y) :
    y ≤ B/p / (1 + B/p) := by
  classical
  let x := B/p
  have hx : 0 ≤ x := div_nonneg hb hp.le
  let g := fun i => if i ∈ S then 1 + x else 1
  let t := (1 + x)^2 * y - x^2
  have hl : (∑ i ∈ S, m i) * t ≤ B := by
    apply le_trans _ (h g)
    rw [sum_mul]
    apply le_trans (b := ∑ i ∈ S, m i * ((g i)^2 * e i - (g i - 1)^2))
    · apply le_of_eq
      apply sum_congr rfl
      intro i hi
      simp [g,t,hi,hy i hi,add_sub_cancel_left]
    · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ hi
      simpa [g,hi] using mul_nonneg (hm i) (he i)
  have htx : t ≤ x := by
    by_contra! bad
    have lt := mul_lt_mul_of_pos_left bad hp
    have eq : p * x = B := by unfold x; field_simp
    exact (lt_irrefl B) (eq.symm.trans_lt (lt.trans_le
      ((mul_le_mul_of_nonneg_right hs (hx.trans bad.le)).trans hl)))
  apply (le_div_iff₀ (show 0 < 1+x by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
  unfold t at htx
  linarith

public theorem odds_optimal (h : variational m e B) (hm : ∀ i, 0 ≤ m i)
    (he : ∀ i, 0 ≤ e i) (hb : 0 ≤ B) :
    (∀ i, 0 < m i → e i < 1) ∧ (∑ i, m i * (e i / (1-e i))) ≤ B := by
  classical
  have lt (i : α) (hi : 0 < m i) : e i < 1 := by
    have hl := mass_cap h hm he hb {i} (m i) (e i) hi (by simp) (by simp)
    exact hl.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  refine ⟨lt,?_⟩
  let g := fun i => (1-e i)⁻¹
  apply le_trans _ (h g)
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rcases (hm i).eq_or_lt with hz|hi
  · rw [← hz, zero_mul, zero_mul]
  · have hn : 1-e i ≠ 0 := (sub_pos.mpr (lt i hi)).ne'
    unfold g
    field_simp
    ring

end
end TruthMines.Results.DistributedReadoutBarrier
