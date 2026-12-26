module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerScale
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection in the signed space of pole coefficients

The omitted coordinate is the unique pole carrying the opposite sign.
A time column has signed square −1/w and the spatial column is orthogonal
to it. The argument below keeps the time column in the projected norm.
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset
variable {ι : Type*} {s : Finset ι}

private theorem sumDiffSq (s : Finset ι) (a b : ℝ) (f g : ι → ℝ) :
    (∑ i ∈ s, (a*f i-b*g i)^2) =
      a^2*(∑ i ∈ s, f i^2) + b^2*(∑ i ∈ s, g i^2) -
        2*a*b*(∑ i ∈ s, f i*g i) := by
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem signedProjection (s : Finset ι) (a k : ι → ℝ) (a₀ k₀ w : ℝ)
    (hw : 0 < w) (ha : w*(a₀^2-∑ i ∈ s, a i^2)=1)
    (hk : ∑ i ∈ s, a i*k i = a₀*k₀) (F : ι → ℝ) :
    (∑ i ∈ s, F i*k i)^2 ≤ ((∑ i ∈ s, k i^2)-k₀^2) *
      ((∑ i ∈ s, F i^2)+w*(∑ i ∈ s, F i*a i)^2) := by
  have h₀ : a₀ ≠ 0 := by
    intro he
    have h := mul_nonneg hw.le (sum_nonneg (s := s) fun i _ => sq_nonneg (a i))
    rw [he] at ha
    nlinarith only [ha,h]
  let t := k₀/a₀
  let g := fun i => k i - t*a i
  let b := ∑ i ∈ s, F i*a i
  have ht : t*a₀=k₀ := div_mul_cancel₀ _ h₀
  have hnorm : w*((∑ i ∈ s, k i^2)-k₀^2) = w*(∑ i ∈ s, g i^2)+t^2 := by
    have h := sumDiffSq s t 1 a k
    simp only [one_mul, one_pow, hk] at h
    have e : (∑ i ∈ s, g i^2)=(∑ i ∈ s, (t*a i-k i)^2) :=
      sum_congr rfl fun i _ => sub_sq_comm _ _
    rw [e, h, ← ht]
    linear_combination t^2 * ha
  have hdot : (∑ i ∈ s, F i*k i)=(∑ i ∈ s, F i*g i) + t*b := by
    dsimp only [b,g]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hcs := sum_mul_sq_le_sq_mul_sq s F g
  have hnonneg := sum_nonneg (s := s) fun i _ => sq_nonneg (t*F i-w*b*g i)
  rw [sumDiffSq] at hnonneg
  apply le_of_mul_le_mul_left _ hw
  rw [← mul_assoc w, hnorm, hdot]
  change w*((∑ i ∈ s, F i*g i)+t*b)^2 ≤
    (w*(∑ i ∈ s, g i^2)+t^2)*((∑ i ∈ s, F i^2)+w*b^2)
  linarith only [mul_le_mul_of_nonneg_left hcs hw.le, hnonneg]

theorem signedCoordinate [DecidableEq ι] (s : Finset ι) (a k : ι → ℝ) (a₀ k₀ w : ℝ)
    (hw : 0 < w) (ha : w*(a₀^2-∑ i ∈ s, a i^2)=1)
    (hk : ∑ i ∈ s, a i*k i = a₀*k₀) {j : ι} (hj : j ∈ s) :
    k j ^ 2 ≤ ((∑ i ∈ s, k i^2)-k₀^2)*(1+w*a j^2) := by
  have h := signedProjection s a k a₀ k₀ w hw ha hk (fun i => if j=i then 1 else 0)
  simpa [ite_mul, ite_pow, hj] using h

theorem signedNonneg (s : Finset ι) (a k : ι → ℝ) (a₀ k₀ w : ℝ)
    (hw : 0 < w) (ha : w*(a₀^2-∑ i ∈ s, a i^2)=1)
    (hk : ∑ i ∈ s, a i*k i = a₀*k₀) :
    0 ≤ (∑ i ∈ s, k i^2)-k₀^2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq s a k
  rw [hk, mul_pow] at hcs
  have hp : 0 < a₀^2-∑ i ∈ s, a i^2 := pos_of_mul_pos_right (ha ▸ zero_lt_one) hw.le
  have hn := sum_nonneg (s := s) fun i _ => sq_nonneg (a i)
  have hp' : 0 < a₀^2 := by linarith
  apply nonneg_of_mul_nonneg_right _ hp'
  nlinarith only [hcs, mul_nonneg hp.le
    (sum_nonneg (s := s) fun i _ => sq_nonneg (k i))]

end TruthMines.Results.VacuumLens
