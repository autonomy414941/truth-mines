module

public import TruthMines.Results.SparseSeries.Convergence

/-!
# A prefix of controlled height on the selected scales

Zero degree terms are charged one unit each. The prefix agrees on
the sampling filter with an algebraic sequence of linear height
everywhere, obtained by truncating the sequence of prefixes itself.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.Combinatorics.Words (Sampling along)
open scoped Classical Topology

open TruthMines.LacunarySeries (Small)

variable {K I : Type} [Field K] [NumberField K] [Fintype I] {α : I → K}
    {d : ℕ → ℕ} {u : ℕ → I → ℕ} {c : ℕ → K}

private theorem coefficient_bound (hd : Sparse d) (hc : Small d c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, height (c k) ≤ B * ↑(d k + 1) := by
  have ht : Tendsto (fun k => height (c k) / ↑(d k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => div_nonneg (height_nonneg _)
      (Nat.cast_nonneg _)) ?_ (show Tendsto _ _ _ from hc)
    filter_upwards [hd.grows.eventually (eventually_gt_atTop 0)] with k hk
    exact div_le_div_of_nonneg_left (height_nonneg _) (Nat.cast_pos.mpr hk)
      (Nat.cast_le.mpr (Nat.le_succ _))
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  refine ⟨B, (div_nonneg (height_nonneg _) (Nat.cast_nonneg _)).trans
    (hB (Set.mem_range_self 0)), fun k => ?_⟩
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mp (hB (Set.mem_range_self k))

private theorem sum_bound (α : I → K) (hd : Sparse (degrees u)) (hc : Small (degrees u) c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ b : Finset ℕ,
      height (∑ k ∈ b, entry α u c k) ≤ H * ∑ k ∈ b, ↑(degrees u k + 1) := by
  obtain ⟨B,hB,h⟩ := coefficient_bound hd hc
  let C := ∑ i, height (α i)
  have hC : 0 ≤ C := sum_nonneg fun _ _ => height_nonneg _
  refine ⟨1+B+C,by positivity,fun b => ?_⟩
  have he : log (#b : ℝ) ≤ ∑ _k ∈ b, (1 : ℝ) := by
    simpa using log_le_self (Nat.cast_nonneg (#b))
  refine (height_sum_le ..).trans ((add_le_add he le_rfl).trans ?_)
  rw [← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  refine (add_le_add le_rfl (height_mul_le ..)).trans ?_
  rw [add_mul, add_mul, one_mul, add_assoc]
  apply add_le_add (by norm_cast; omega)
  apply add_le_add (h k)
  refine (height_prod_le ..).trans ?_
  unfold C
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [height_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((le_weight (u k) i).trans (Nat.le_succ _))) (height_nonneg _)

variable [Sampling]

theorem generate (σ : K →ₐ[ℚ] ℂ) {a : ℕ → K} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ n in along, height (a n) ≤ B * n) :
    ∃ g, Generated g ∧ g =ᶠ[along] fun n => σ (a n) := by
  let y (n : ℕ) := if height (a n) ≤ B * n then a n else 0
  have hy : LinearHeight y := by
    refine ⟨B,hB,.of_forall fun n => ?_⟩
    unfold y
    split
    · assumption
    · rw [height_zero]
      positivity
  refine ⟨_,generated_of_linearHeight hy σ,?_⟩
  filter_upwards [h] with n hn
  simp only [y, ite_eq_left hn]

theorem prefix_generated (σ : K →ₐ[ℚ] ℂ) (α : I → K) {T : ℕ → ℕ} {M : ℝ}
    (hd : Sparse (degrees u)) (hc : Small (degrees u) c)
    (hw : Window (fun t => hd.pre (2^t)) (fun k => degrees u k + 1) T M)
    {A : ℕ} (hA : 0 < A) :
    ∃ g, Generated g ∧ g =ᶠ[along] fun n => σ (∑ k ∈ hd.pre (A*n), entry α u c k) := by
  obtain ⟨H,hH,h⟩ := sum_bound α hd hc
  have hm := hw.nonneg
  apply generate σ (B := H*(A^2*M)) (by positivity)
  filter_upwards [hw.early A hA, hw.fits A] with n he hn
  rw [mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left
    (he _ (hd.mono hn) fun _ hk => hd.mem_pre.mp hk) hH)

end TruthMines.SparseSeries
