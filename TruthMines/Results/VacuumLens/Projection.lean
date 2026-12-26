module

public import TruthMines.Results.VacuumLens.Signed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate and mixed moments of a projected column
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

/-- The unweighted column left after the time projection. -/
theorem timeCoefficient {s : Finset ℝ} {a k : ℝ → ℝ} {a₀ k₀ E w N t K : ℝ}
    (hw : 0 < w) (ha : w*(a₀^2-∑ i ∈ s, a i^2)=1)
    (hk : ∑ i ∈ s, a i*k i = a₀*k₀)
    (ht : ∀ i ∈ s, 0 ≤ i ∧ i ≤ t)
    (hE : ∑ i ∈ s, i*a i^2 = E)
    (hK : ∑ i ∈ s, i*a i*k i = K)
    (hN : (∑ i ∈ s, k i^2)-k₀^2 ≤ N) :
    K^2 ≤ N* (E*(t+w*E)) := by
  have he : 0 ≤ E := hE ▸ sum_nonneg fun i hi => mul_nonneg (ht i hi).1 (sq_nonneg _)
  have h := signedProjection s a k a₀ k₀ w hw ha hk (fun i => i*a i)
  have hm : ∑ i ∈ s, i*a i*a i = E := by simpa only [sq, mul_assoc] using hE
  rw [hK,hm] at h
  have hs : (∑ i ∈ s, (i*a i)^2) ≤ t*E := by
    rw [← hE, mul_sum]
    refine sum_le_sum fun i hi => ?_
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ht i hi).2 (ht i hi).1) (sq_nonneg (a i))]
  refine h.trans (mul_le_mul hN (by linarith only [hs]) ?_ ?_)
  · exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · exact (signedNonneg s a k a₀ k₀ w hw ha hk).trans hN

/-- Estimate one entry without losing its correlation with a moment.
The test column is H times a coordinate vector minus a multiple of the
time moment. The last square is a two-dimensional Cauchy remainder. -/
theorem transverseEntry {s : Finset ℝ} {a k : ℝ → ℝ} {a₀ k₀ E w N t K : ℝ}
    (hw : 0 < w) (ha : w*(a₀^2-∑ i ∈ s, a i^2)=1)
    (hk : ∑ i ∈ s, a i*k i = a₀*k₀)
    (ht : ∀ i ∈ s, 0 ≤ i ∧ i ≤ t) (hts : t ∈ s) (htp : 0 < t)
    (hE : ∑ i ∈ s, i*a i^2 = E)
    (hK : ∑ i ∈ s, i*a i*k i = K)
    (hN : (∑ i ∈ s, k i^2)-k₀^2 ≤ N) (hn : 0 < N) :
    (k t^2 - N)*t*(t+w*E) ≤ w*K^2 := by
  let H := t+w*E
  have he : 0 ≤ E := hE ▸ sum_nonneg fun i hi => mul_nonneg (ht i hi).1 (sq_nonneg _)
  have hH : 0 < H := by unfold H; positivity
  let F : ℝ → ℝ := fun i => (if t=i then H else 0)-w*a t*(i*a i)
  have hkF : ∑ i ∈ s, F i*k i = H*k t-w*a t*K := by
    simp only [F, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, ite_eq_left hts]
    rw [← hK, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have haF : ∑ i ∈ s, F i*a i = t*a t := by
    calc
      _ = H*a t-w*a t*E := by
        simp only [F, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, ite_eq_left hts]
        rw [← hE, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by dsimp [H]; ring
  have hF : (∑ i ∈ s, F i^2) + w*(t*a t)^2 ≤ H^2-w*t*H*(a t)^2 := by
    have h : (∑ i ∈ s, F i^2) ≤ H^2-2*H*(w*a t*(t*a t))+(w*a t)^2*(t*E) := by
      simp only [F, sub_sq, sum_add_distrib, sum_sub_distrib,
        ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, ite_eq_left hts]
      refine add_le_add le_rfl ?_
      rw [← hE, mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ht i hi).2 (ht i hi).1) (sq_nonneg (a i))
      nlinarith only [mul_le_mul_of_nonneg_left hi' (sq_nonneg (w*a t))]
    dsimp [H] at h ⊢
    linarith only [h]
  have hc := signedProjection s a k a₀ k₀ w hw ha hk F
  rw [haF,hkF] at hc
  have hv := hc.trans (mul_le_mul hN hF
    (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hn.le)
  apply le_of_mul_le_mul_left _ (show 0 < N*H^2 by positivity)
  change N*H^2*((k t^2-N)*t*H) ≤ _
  have hp : 0 ≤ N*t*H+w*K^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hv hp, mul_nonneg hw.le
    (sq_nonneg (K*(H*k t-w*a t*K)-N*t*H*a t))]

end TruthMines.Results.VacuumLens
