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

/-- Keep the time moment as a general signed column. Its squared norm
is bounded by t E even if the central part is null. -/
theorem timeCoefficient {s : Finset ℝ} {a k m : ℝ → ℝ} {a₀ k₀ m₀ E w N t K : ℝ}
    (hw : 0 < w) (ha : w*(a₀^2-∑ i ∈ s, a i^2)=1)
    (hk : ∑ i ∈ s, a i*k i = a₀*k₀)
    (hE : (∑ i ∈ s, m i*a i)-m₀*a₀ = E)
    (hK : (∑ i ∈ s, m i*k i)-m₀*k₀ = K)
    (hm : (∑ i ∈ s, m i^2)-m₀^2 ≤ t*E)
    (hN : (∑ i ∈ s, k i^2)-k₀^2 ≤ N) :
    K^2 ≤ N* (E*(t+w*E)) := by
  obtain ⟨hn,h⟩ := signedTest s a k a₀ k₀ w hw ha hk m m₀
  rw [hK,hE] at h
  rw [hE] at hn
  exact h.trans (mul_le_mul hN (by linarith only [hm]) hn
    ((signedNonneg s a k a₀ k₀ w hw ha hk).trans hN))

/-- Estimate one entry without losing its correlation with a moment.
The test column is H times a coordinate vector minus a multiple of the
time moment. The last square is a two-dimensional Cauchy remainder. -/
theorem transverseEntry {s : Finset ℝ} {a k m : ℝ → ℝ} {a₀ k₀ m₀ E w N t K : ℝ}
    (hw : 0 < w) (ha : w*(a₀^2-∑ i ∈ s, a i^2)=1)
    (hk : ∑ i ∈ s, a i*k i = a₀*k₀)
    (hts : t ∈ s) (htp : 0 < t) (hmt : m t=t*a t) (he : 0 ≤ E)
    (hE : (∑ i ∈ s, m i*a i)-m₀*a₀ = E)
    (hK : (∑ i ∈ s, m i*k i)-m₀*k₀ = K)
    (hm : (∑ i ∈ s, m i^2)-m₀^2 ≤ t*E)
    (hN : (∑ i ∈ s, k i^2)-k₀^2 ≤ N) (hn : 0 < N) :
    (k t^2 - N)*t*(t+w*E) ≤ w*K^2 := by
  let H := t+w*E
  have hH : 0 < H := by unfold H; positivity
  let F : ℝ → ℝ := fun i => (if t=i then H else 0)-w*a t*m i
  let F₀ := -(w*a t*m₀)
  have htest (y : ℝ → ℝ) (y₀ : ℝ) :
      (∑ i ∈ s, F i*y i)-F₀*y₀ = H*y t-w*a t*((∑ i ∈ s, m i*y i)-m₀*y₀) := by
    simp only [F,F₀,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,ite_eq_left hts,
      mul_assoc,← mul_sum]
    ring
  have hkF : (∑ i ∈ s, F i*k i)-F₀*k₀ = H*k t-w*a t*K := by rw [htest,hK]
  have haF : (∑ i ∈ s, F i*a i)-F₀*a₀ = t*a t := by rw [htest,hE]; unfold H; ring
  have hF : (∑ i ∈ s, F i^2)-F₀^2 + w*(t*a t)^2 ≤ H^2-w*t*H*(a t)^2 := by
    have h : (∑ i ∈ s, F i^2)-F₀^2 =
        H^2-2*H*(w*a t*(t*a t))+(w*a t)^2*((∑ i ∈ s, m i^2)-m₀^2) := by
      simp only [F,F₀,sub_sq,sum_add_distrib,sum_sub_distrib,
        ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,ite_eq_left hts,hmt]
      rw [mul_sub,mul_sum]
      simp only [mul_pow]
      ring
    rw [h]
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (w*a t))]
  obtain ⟨hpos,hc⟩ := signedTest s a k a₀ k₀ w hw ha hk F F₀
  rw [haF,hkF] at hc
  rw [haF] at hpos
  have hv := hc.trans (mul_le_mul hN hF hpos hn.le)
  apply le_of_mul_le_mul_left _ (show 0 < N*H^2 by positivity)
  change N*H^2*((k t^2-N)*t*H) ≤ _
  have hp : 0 ≤ N*t*H+w*K^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hv hp, mul_nonneg hw.le
    (sq_nonneg (K*(H*k t-w*a t*K)-N*t*H*a t))]

end TruthMines.Results.VacuumLens
