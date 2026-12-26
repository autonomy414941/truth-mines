module

public import TruthMines.Results.VacuumLens.Closing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two possible neighbours of the outermost corner
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

theorem lowerSpin {N w t E u δ K c : ℝ}
    (hN : 0 < N) (hw : 0 < w) (ht : 0 < t) (hE : 0 ≤ E)
    (hd : 0 < δ) (hc : 0 < c) (hdef : c*(N*w) ≤ 1-N*u)
    (hu : t ≤ u*δ) (hl : δ ≤ N*(t+w*E))
    (hi : (δ-N*t)*(t+w*E) ≤ w*K^2) :
    c*δ^2 ≤ K^2 := by
  have h₁ : c*(N*w)*δ ≤ δ-N*t := by
    linarith only [mul_le_mul_of_nonneg_right hdef hd.le,mul_le_mul_of_nonneg_left hu hN.le]
  apply le_of_mul_le_mul_left _ hw
  calc
    w*(c*δ^2) = (c*w*δ)*δ := by ring
    _ ≤ (c*w*δ)*(N*(t+w*E)) := by gcongr
    _ = (c*(N*w)*δ)*(t+w*E) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ t+w*E)).trans hi

private theorem upperSpin {N w t E u δ K c : ℝ}
    (hN : 0 < N) (hw : 0 < w) (ht : 0 < t) (hE : 0 < E)
    (hd : 0 < δ) (hc : 0 < c) (hdef : c*(N*w)=1-N*u)
    (hu : t ≤ u*δ) (hl : δ ≤ N*(t+w*E))
    (hk : K^2 ≤ N*(E*(t+w*E))) :
    c*K^2 ≤ E^2 := by
  have h₁ : c*δ ≤ E := by
    apply le_of_mul_le_mul_left _ (show 0 < N*w by positivity)
    linarith only [congrArg (fun z => z*δ) hdef,
      mul_le_mul_of_nonneg_left hu hN.le, hl]
  have h₂ : c*N*(t+w*E) ≤ E := by
    have hu₀ : 0 ≤ u := (pos_of_mul_pos_left (ht.trans_le hu) hd.le).le
    have h' : c*t ≤ u*E := by
      linarith only [mul_le_mul_of_nonneg_left hu hc.le, mul_le_mul_of_nonneg_left h₁ hu₀]
    linarith only [mul_le_mul_of_nonneg_left h' hN.le,congrArg (fun z => z*E) hdef]
  linarith only [mul_le_mul_of_nonneg_left hk hc.le, mul_le_mul_of_nonneg_left h₂ hE.le]

/-- A second corner would produce incompatible bounds on the same spin.
The first two `lapse` inequalities compare that corner with the entire
opposite pole measure and vice versa. -/
theorem closeSecond {N w t E u δ K c T d L y : ℝ}
    (hN : 0 < N) (hw : 0 < w) (ht : 0 < t) (hE : 0 < E) (hy : 0 < y)
    (hd : 0 < d) (hT : 0 < T) (hδ : 0 < δ)
    (hscale : d ≤ c) (hwidth : T ≤ d^2) (hbudget : L+E+T ≤ 1)
    (hL : T ≤ d*L) (hdef : c*(N*w)=1-N*u)
    (hu : t ≤ u*δ) (hl : δ ≤ N*(t+w*E))
    (hk : K^2 ≤ N*(E*(t+w*E))) (hi : (δ-N*t)*(t+w*E) ≤ w*K^2)
    (hK : K^2 ≤ T^2) (lapse₁ : t*T ≤ δ^2*(t+y))
    (lapse₂ : E*y ≤ K^2*(t+y)) : False := by
  have hc := hd.trans_le hscale
  have low := lowerSpin hN hw ht hE.le hδ hc hdef.le hu hl hi
  have high := upperSpin hN hw ht hE hδ hc hdef hu hl hk
  let Z := Real.sqrt (K^2/c)
  have hz : 0 ≤ Z := Real.sqrt_nonneg _
  have heq : c*Z^2=K^2 := by
    rw [show Z^2 = K^2/c from Real.sq_sqrt (by positivity)]
    field_simp
  have hI : δ^2 ≤ Z^2 := le_of_mul_le_mul_left (heq.symm ▸ low) hc
  have hEZ : c*Z ≤ E := by
    have h : (c*Z)^2 ≤ E^2 := by rw [mul_pow, sq c, mul_assoc, heq]; exact high
    nlinarith only [h,hE,hz,hc]
  have hYZ : y ≤ Z*(t+y) := by
    have he : K^2 ≤ E*Z := by nlinarith only [heq, mul_le_mul_of_nonneg_right hEZ hz]
    apply le_of_mul_le_mul_left _ hE
    rw [← mul_assoc]
    exact lapse₂.trans (mul_le_mul_of_nonneg_right he (by positivity))
  refine closeEnergy hT hd hz hscale hwidth hbudget hL hEZ (heq.trans_le hK) ?_
  apply le_of_mul_le_mul_right _ (show 0 < t+y by positivity)
  linarith only [lapse₁,mul_le_mul_of_nonneg_right hI (show 0 ≤ t+y by positivity),
    mul_le_mul_of_nonneg_left hYZ hT.le]

/-- The adjacent horizon case uses the whole remaining time moment. -/
theorem closeAdjacent {N w E h K T r : ℝ}
    (hE : 0 < E) (hr' : r < 1) (hT : 0 < T)
    (hbound : (2-r)*T ≤ 1) (hsmall : E < K^2)
    (hK : K^2 ≤ T^2) (hk : K^2 ≤ N*(E*(h+w*E)))
    (hNh : N*h ≤ (1-r)*T) (hNw : N*w ≤ 1-r) : False := by
  have h₁ : 1 < N*(h+w*E) := by
    apply lt_of_mul_lt_mul_left _ hE.le
    linarith only [hsmall,hk]
  have h₂ : 1 < (1-r)*(T+T^2) := by
    linarith only [h₁,hNh, mul_le_mul_of_nonneg_right hNw hE.le,
      mul_le_mul_of_nonneg_left (hsmall.le.trans hK) (sub_nonneg.mpr hr'.le)]
  have h₃ := mul_le_mul_of_nonneg_right hbound hT.le
  have h₄ := mul_le_mul_of_nonneg_left h₂.le (show 0 ≤ 2-r by linarith)
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hr'.le),
    mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hr'.le),hbound,hT]

end TruthMines.Results.VacuumLens
