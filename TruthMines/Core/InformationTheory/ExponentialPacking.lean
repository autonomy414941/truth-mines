module

public import Mathlib.Tactic.LinearCombination
public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Exponential Log-Partition Packing and Oriented Coordinate Markings

Shared finite-length converse tools across multi-user adder, erasure, and Sidon-noise channels:

* `weighted_log`, `uniform_log`: weighted and uniform exponential log-partition (Gibbs) bounds
  bounding `∑ a, p a * f a` via `∑ a, p a * exp (f a) ≤ u`.
* `pack`, `pack_exp`: injective coordinatewise product and exponential packing bounds.
* `Mark`, `marked`, `markCount`, `markScale`, `markScale_nonneg`, `moment`: oriented coordinate
  markings (`Option Bool`), mark counts and weights, and single-coordinate product moment
  factorization over `I → J`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.ExponentialPacking

open Finset Function Real TruthMines.Core.InformationTheory
open scoped Classical

section Packing

variable {Ω I S : Type} [Fintype Ω]

/-- Weighted exponential log-partition inequality: if `p ≥ 0`, `∑ p > 0`, and
`∑ a, p a * exp (f a) ≤ u`, then `∑ a, p a * f a ≤ (∑ p) * (log u - log (∑ p))`. -/
theorem weighted_log (p f : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : 0 < ∑ a, p a)
    {u : ℝ} (hu : 0 < u) (hs : ∑ a, p a * exp (f a) ≤ u) :
    ∑ a, p a * f a ≤ (∑ a, p a) * (log u - log (∑ a, p a)) := by
  let t := ∑ a, p a
  have ht' : 0 < t := ht
  have e (a : Ω) : f a - (log u - log t) + 1 ≤ exp (f a) * (t / u) := by
    refine (add_one_le_exp _).trans_eq ?_
    rw [exp_sub, exp_sub, exp_log hu, exp_log ht', div_div_eq_mul_div, mul_div_assoc]
  have h := sum_le_sum (s := univ) (fun a _ ↦ mul_le_mul_of_nonneg_left (e a) (hp a))
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
    ← mul_assoc, ← sum_mul] at h
  have hh := h.trans (mul_le_mul_of_nonneg_right hs (div_pos ht' hu).le)
  rw [mul_div_cancel₀ _ hu.ne'] at hh
  unfold t at hh
  linarith

/-- Uniform specialization of `weighted_log` on a nonempty finite type `Ω`. -/
theorem uniform_log [Nonempty Ω] (f : Ω → ℝ)
    {u : ℝ} (hu : 0 < u) (hs : ∑ a, exp (f a) ≤ u) :
    (Law.uniform Ω).mean f ≤ log u - log (Fintype.card Ω) := by
  have h := weighted_log (fun _ : Ω ↦ 1) f (fun _ ↦ zero_le_one)
    (by simp [Fintype.card_pos]) hu (by simpa using hs)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  change (∑ a, (Fintype.card Ω : ℝ)⁻¹ * f a) ≤ _
  rw [← mul_sum, inv_mul_le_iff₀ (by positivity)]
  exact h

variable [Fintype I] [Fintype S]

/-- Injective product packing bound into `I → S`. -/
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

/-- Exponential specialization of `pack` for additive coordinate scores. -/
theorem pack_exp (out : Ω → I → S) (hinj : Injective out) (f : S → ℝ)
    {u : ℝ} (hu : ∑ c, exp (f c) ≤ u) :
    ∑ a, exp (∑ i, f (out a i)) ≤ u ^ Fintype.card I := by
  simpa only [exp_sum, prod_const, card_univ] using
    pack out hinj (fun _ c ↦ exp (f c)) (fun _ _ ↦ (exp_pos _).le) (fun _ ↦ u) (fun _ ↦ hu)

end Packing

section Markings

/-- Optional binary orientation mark on a coordinate (`none` = unmarked, `some b` = oriented). -/
abbrev Mark := Option Bool

/-- Indicator `1` on marked coordinates (`some _`) and `0` on `none`. -/
def marked : Mark → ℝ
  | none => 0
  | some _ => 1

/-- Total number of marked coordinates in `w : I → Mark` as a real weight. -/
def markCount {I : Type} [Fintype I] (w : I → Mark) : ℝ :=
  ∑ i, marked (w i)

/-- Multiplicative tilt weight `1` on `none` and `β` on `some _`. -/
def markScale (β : ℝ) : Mark → ℝ
  | none => 1
  | some _ => β

theorem markScale_nonneg {β : ℝ} (h : 0 ≤ β) (m : Mark) : 0 ≤ markScale β m := by
  cases m <;> simp [markScale, h]

/-- First-moment factorization for a product weight `w ↦ ∏ k, f k (w k)` at coordinate `i`. -/
theorem moment {I : Type} [Fintype I] {J : Type} [Fintype J]
    (f : I → J → ℝ) (g : J → ℝ) (h : I → ℝ)
    (e : ∀ i, ∑ j, f i j * g j = (∑ j, f i j) * h i) (i : I) :
    ∑ w : I → J, (∏ k, f k (w k)) * g (w i) = (∑ w : I → J, ∏ k, f k (w k)) * h i := by
  let f' (k : I) (j : J) := f k j * (if k = i then g j else 1)
  have he (w : I → J) : (∏ k, f k (w k)) * g (w i) = ∏ k, f' k (w k) := by
    simp only [f', prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have hs (k : I) : ∑ j, f' k j = (∑ j, f k j) * (if k = i then h k else 1) := by
    by_cases hk : k = i
    · simpa [f', hk] using e i
    · simp [f', hk]
  rw [sum_congr rfl (fun w _ ↦ he w), ← Fintype.prod_sum f', ← Fintype.prod_sum f]
  simp only [hs, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

end Markings

end TruthMines.Core.InformationTheory.ExponentialPacking
