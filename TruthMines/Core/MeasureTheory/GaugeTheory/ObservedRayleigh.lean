module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedAction
import Mathlib.Tactic

/-!
# A sixth-power bound for the quadratic tests

Cauchy inequalities at three consecutive powers control every
continuous trial function, without an assumption of positive spectrum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem three_scalar {d t u v w l : ℝ}
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (ht : t^2 ≤ d*u) (h1 : u^2 ≤ d*v) (h2 : v^2 ≤ u*w) (h3 : w ≤ l^6*d) :
    t ≤ l*d := by
  have h4 : u^4 ≤ u * (l^2*d)^3 := by
    calc
      _ = (u^2)^2 := by ring
      _ ≤ (d*v)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
      _ = d^2*v^2 := mul_pow _ _ _
      _ ≤ d^2 * (u*(l^6*d)) := mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 hu)) (sq_nonneg _)
      _ = _ := by ring
  have hb : u ≤ l^2*d := by
    rcases hu.eq_or_lt with h|h
    · rw [← h]
      positivity
    · by_contra! hg
      have hm := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hg
        (mul_nonneg (sq_nonneg _) hd) (by decide : (3:ℕ) ≠ 0)) h
      linarith only [h4,hm]
  nlinarith only [ht, mul_le_mul_of_nonneg_left hb hd, mul_nonneg hl hd]

variable {K : Form X} {l : ℝ}

theorem moment_chain (h : Sym K) (f : C(X, ℝ)) :
    dot μ (act μ K f) (act μ K f) ^ 2 ≤
      dot μ f f * dot μ (act μ K (act μ K f)) (act μ K (act μ K f)) := by
  rw [← transpose μ h f (act μ K f)]
  exact dot_cs μ _ _

theorem rayleigh (h : Sym K) (hl : 0 ≤ l) (hb : sixth μ K ≤ l^6) (f : C(X, ℝ)) :
    dot μ f (act μ K f) ≤ l * dot μ f f := by
  apply three_scalar (dot_nn μ f) (dot_nn μ (act μ K f)) hl
    (dot_cs μ _ _) (moment_chain μ h f) (moment_chain μ h (act μ K f))
  exact (three_steps μ K f).trans (mul_le_mul_of_nonneg_right hb (dot_nn μ f))

theorem trial_le (h : Sym K) (hl : 0 ≤ l) (hb : sixth μ K ≤ l^6) :
    energy μ K 1 ≤ l := by
  have t := rayleigh μ h hl hb 1
  rwa [one_one, mul_one, ← evaluate] at t

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
