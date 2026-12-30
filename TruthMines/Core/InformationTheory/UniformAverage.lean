module

public import TruthMines.Core.InformationTheory.UniformExpectation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One-sided weak law concentration

Uniform independent words satisfy the exponential-moment upper-tail estimate using
the finite expectation from `UniformExpectation`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.UniformAverage

open Finset Filter Real Topology

variable {α : Type} [Fintype α]

private theorem exp_moment [Nonempty α] (f : α → ℝ) (h : avg f < 0) :
    ∃ t : ℝ, 0 < t ∧ avg (fun a ↦ exp (t * f a)) < 1 := by
  let g (t : ℝ) := avg (fun a ↦ exp (t * f a))
  have hd : HasDerivAt g (avg f) 0 := by
    have d : HasDerivAt (∑ i, fun t : ℝ ↦ exp (t * f i)) (∑ i, f i) 0 := by
      apply HasDerivAt.sum
      intro i _
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (f i)).exp
    simpa [g, Fintype.expect_eq_sum_div_card, Finset.sum_apply] using d.div_const (Fintype.card α : ℝ)
  have he := (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds h)
  obtain ⟨t, ht, he⟩ := (Filter.Eventually.and (eventually_mem_nhdsWithin) he).exists
  have ht' : 0 < t := ht
  have hg : g 0 = 1 := by simp [g]
  simp only [zero_add, hg, smul_eq_mul] at he
  refine ⟨t, ht', ?_⟩
  change g t < 1
  by_contra! hh
  exact he.not_ge (mul_nonneg (by positivity) (sub_nonneg.mpr hh))

/-- Uniform i.i.d. words have vanishing upper-tail probability for any score exceeding its mean. -/
theorem typical [Nonempty α] (f : α → ℝ) {b ε : ℝ} (hb : avg f < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (fun w : Fin n → α ↦
      ind ((n : ℝ) * b < ∑ i, f (w i))) < ε := by
  obtain ⟨t, ht, hm⟩ := exp_moment (fun x ↦ f x - b)
    (by rw [avg_sub f (fun _ ↦ b), avg_const]; linarith)
  have hn := avg_nonneg (fun a ↦ (exp_pos (t * (f a - b))).le)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hn hm).eventually
    (gt_mem_nhds hε)] with n h
  refine lt_of_le_of_lt ?_ h
  rw [← avg_pi]
  apply avg_mono
  intro w
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold ind
  split
  · exact Real.one_le_exp_iff.mpr (mul_nonneg ht.le (by linarith))
  · exact (Real.exp_pos _).le

end TruthMines.Core.InformationTheory.UniformAverage
