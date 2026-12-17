module

public import TruthMines.Core.InformationTheory.DyadicLog
public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Tactic.LinearCombination

/-!
# Exponential bounds for weighted counts
-/

@[expose] public section

noncomputable section

namespace TruthMines.IntegerAdder

open Finset Function Real
open scoped Classical

variable {Ω I S : Type} [Fintype Ω]

theorem weighted_log (p f : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : 0 < ∑ a, p a)
    {u : ℝ} (hu : 0 < u) (hs : ∑ a, p a * exp (f a) ≤ u) :
    ∑ a, p a * f a ≤ (∑ a, p a) * (log u - log (∑ a, p a)) := by
  let t := ∑ a, p a
  have ht' : 0 < t := ht
  have e (a : Ω) : f a - (log u - log t) + 1 ≤ exp (f a) * (t / u) := by
    refine (add_one_le_exp _).trans_eq ?_
    rw [exp_sub,exp_sub,exp_log hu,exp_log ht',div_div_eq_mul_div,mul_div_assoc]
  have h := sum_le_sum (s := univ) (fun a _ ↦ mul_le_mul_of_nonneg_left (e a) (hp a))
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
    ← mul_assoc,← sum_mul] at h
  have hh := h.trans (mul_le_mul_of_nonneg_right hs (div_pos ht' hu).le)
  rw [mul_div_cancel₀ _ hu.ne'] at hh
  unfold t at hh
  linarith

theorem uniform_log [Nonempty Ω] (f : Ω → ℝ)
    {u : ℝ} (hu : 0 < u) (hs : ∑ a, exp (f a) ≤ u) :
    (Core.InformationTheory.Law.uniform Ω).mean f ≤ log u - log (Fintype.card Ω) := by
  have h := weighted_log (fun _ : Ω ↦ 1) f (fun _ ↦ zero_le_one)
    (by simp [Fintype.card_pos]) hu (by simpa using hs)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  change (∑ a, (Fintype.card Ω : ℝ)⁻¹ * f a) ≤ _
  rw [← mul_sum,inv_mul_le_iff₀ (by positivity)]
  exact h

variable [Fintype I] [Fintype S]

theorem pack (out : Ω → I → S) (hinj : Injective out) (w : I → S → ℝ)
    (hw : ∀ i c, 0 ≤ w i c) (u : I → ℝ) (hu : ∀ i, ∑ c, w i c ≤ u i) :
    ∑ a, ∏ i, w i (out a i) ≤ ∏ i, u i := by
  let g (v : I → S) := ∏ i, w i (v i)
  have he : ∑ a, ∏ i, w i (out a i) = ∑ v ∈ univ.image out, g v := by
    rw [sum_image hinj.injOn]
  rw [he]
  refine (sum_le_univ_sum_of_nonneg (fun v ↦ prod_nonneg (fun i _ ↦ hw i (v i)))).trans ?_
  unfold g
  rw [← Fintype.prod_sum w]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sum_nonneg (fun c _ ↦ hw i c)) (fun i _ ↦ hu i)

theorem pack_exp (out : Ω → I → S) (hinj : Injective out) (f : S → ℝ)
    {u : ℝ} (hu : ∑ c, exp (f c) ≤ u) :
    ∑ a, exp (∑ i, f (out a i)) ≤ u ^ Fintype.card I := by
  simpa only [exp_sum,prod_const,card_univ] using
    pack out hinj (fun _ c ↦ exp (f c)) (fun _ _ ↦ (exp_pos _).le) (fun _ ↦ u) (fun _ ↦ hu)

end TruthMines.IntegerAdder
