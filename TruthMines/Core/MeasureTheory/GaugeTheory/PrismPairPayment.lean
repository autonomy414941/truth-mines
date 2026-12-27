module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismIncidenceBudget
public import TruthMines.Core.MeasureTheory.GaugeTheory.JointPrices113
import Mathlib.Tactic

/-!
# Lower subseries and paired spectator defects

Factor the generating series into matched logs P with P₀ = 1
and a positive residual. Interval division gives lower bounds on
the latter. A lower subseries of paired logs can use a different
set of prices from the unstructured residual. The final estimate
still charges every term at most once.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismPair

open Finset

/-- The unknown true coefficients lie between the recursively
computed endpoints. The lower endpoint is truncated at zero. -/
theorem residual (P R X Y lo hi : ℕ → ℝ) (N : ℕ)
    (hp : ∀ n ≤ N, 0 ≤ P n) (hr : ∀ n ≤ N, 0 ≤ R n)
    (hx : ∀ n ≤ N, X n ≤ R n + ∑ j ∈ range n, R j * P (n-j))
    (hy : ∀ n ≤ N, R n + ∑ j ∈ range n, R j * P (n-j) ≤ Y n)
    (hl : ∀ n ≤ N, lo n ≤ max 0 (X n - ∑ j ∈ range n, hi j * P (n-j)))
    (hu : ∀ n ≤ N, Y n - ∑ j ∈ range n, lo j * P (n-j) ≤ hi n) :
    ∀ n ≤ N, lo n ≤ R n ∧ R n ≤ hi n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have step (i : ℕ) (h : i ∈ range n) :
        lo i * P (n-i) ≤ R i * P (n-i) ∧ R i * P (n-i) ≤ hi i * P (n-i) := by
      have hi' := mem_range.mp h
      obtain ⟨l,u⟩ := ih i hi' (hi'.le.trans hn)
      have pos := hp (n-i) ((Nat.sub_le _ _).trans hn)
      exact ⟨mul_le_mul_of_nonneg_right l pos, mul_le_mul_of_nonneg_right u pos⟩
    constructor
    · refine (hl n hn).trans (max_le (hr n hn) ?_)
      have h := sum_le_sum (s := range n) fun i h => (step i h).2
      linarith only [hx n hn,h]
    · have h := sum_le_sum (s := range n) fun i h => (step i h).1
      linarith only [h,hy n hn,hu n hn]

/-- Replace an ordered log pair by its coefficient. Both sheet
choices are already in the counts. The 1/2! is retained even for
repeated words. -/
theorem pair_weight (x y v q : ℝ) (i j m n : ℕ) :
    (2*v^m*q^(4*i)/x) * (2*v^n*q^(4*j)/y) / 2 =
    2*v^(m+n)*q^(4*(i+j))/(x*y) := by
  rw [Nat.mul_add, pow_add, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Products of two signs, averaged over independent sign choices,
retain precisely the pairs with the same defect. -/
theorem pair_average {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (μ : Ω → ℝ) (χ : Ω → A → ℝ) (r s : A → ℝ)
    (h : ∀ i j, ∑ w, μ w * (χ w i * χ w j) = if i = j then 1 else 0) :
    ∑ w, μ w * ((∑ i, r i * χ w i) * ∑ j, s j * χ w j) = ∑ i, r i * s i := by
  have one (w : Ω) : μ w * ((∑ i, r i * χ w i) * ∑ j, s j * χ w j) =
      ∑ i, ∑ j, r i * s j * (μ w * (χ w i * χ w j)) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [one]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, h]
  simp

variable {ι : Type*} [Fintype ι]

/-- A mass bound X already includes the direct and paired subseries.
After removing both, apply the uniform discount by defect index
to at most the remaining mass. -/
theorem split (R lo A B P cost gain : ι → ℝ) {T X g d : ℝ}
    (ht : 0 ≤ T) (hlo : ∀ i, lo i ≤ R i)
    (hsub : ∀ i, A i + B i ≤ R i)
    (hgain : ∀ i, 0 ≤ gain i)
    (hcost : ∀ i, cost i ≤ (R i - A i - B i) * (P i * T - gain i))
    (htotal : ∑ i, R i * P i ≤ X)
    (hprices : d ≤ (∑ i, (A i + B i) * P i)*T - g) :
    d + ∑ i, cost i ≤ X*T - g - ∑ i, max 0 (lo i - A i - B i) * gain i := by
  have step (i : ι) : cost i + (A i + B i) * P i * T +
      max 0 (lo i - A i - B i) * gain i ≤ R i * P i * T := by
    have rem : max 0 (lo i - A i - B i) ≤ R i - A i - B i :=
      max_le (by linarith only [hsub i]) (by linarith only [hlo i])
    linarith only [hcost i, mul_le_mul_of_nonneg_right rem (hgain i)]
  have h := sum_le_sum (s := univ) fun i _ => step i
  simp only [sum_add_distrib, ← sum_mul] at h
  linarith only [hprices, h, mul_le_mul_of_nonneg_right htotal ht]

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismPair
