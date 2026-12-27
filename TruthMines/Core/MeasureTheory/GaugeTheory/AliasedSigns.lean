module

public import TruthMines.Core.MeasureTheory.GaugeTheory.AliasedDoublet
import Mathlib.Tactic

/-!
# The visible price after losing a sign

Bound the endpoint redraw with two equally weighted classes and
bounded posterior sign bias. The two entrance factors are charged
once, irrespective of the length of the interior slab.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

def share (p q u : ℝ) := ((p+q) + u*(p-q))/2

theorem share_range {p q d u : ℝ}
    (hq : 0 ≤ q) (hp : q ≤ p) (hu : |u| ≤ d) :
    (1-d)*((p+q)/2) ≤ share p q u ∧ share p q u ≤ (1+d)*((p+q)/2) := by
  have h := mul_nonneg ((abs_nonneg u).trans hu) hq
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  unfold share
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hp)]
  · linarith only [h,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hp)]

theorem visible_range {p q d u v l z : ℝ}
    (hq : 0 ≤ q) (hp : q ≤ p) (hu : |u| ≤ d)
    (hl : 0 ≤ l) (hld : 0.8 ≤ l*(1-d)) (hd : d ≤ 0.09)
    (hz : 0 ≤ z) (hc : z ≤ 0.00143)
    (h₁ : l*share p q u ≤ v)
    (h₂ : v ≤ (1+z^2)*share p q u + 2*z*share p q (-u)) :
    0.8*((p+q)/2) ≤ v ∧ v ≤ 1.095*((p+q)/2) := by
  have hj : 0 ≤ (p+q)/2 := by have := hq.trans hp; positivity
  have he := share_range hq hp hu
  have he' := (share_range hq hp (u := -u) (d := d) (by rwa [abs_neg])).2
  have hd' : 0 ≤ d := (abs_nonneg u).trans hu
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right hld hj) ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he.1 hl).trans h₁
  · have hc' : (1+z)^2 * (1+d) ≤ 1.095 := by
      calc
        _ ≤ (1+(0.00143:ℝ))^2 * (1+0.09) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            (by linarith) (by positivity) (by norm_num)
        _ ≤ _ := by norm_num
    linarith only [mul_le_mul_of_nonneg_right hc' hj, h₂,
      mul_le_mul_of_nonneg_left he.2 (show 0 ≤ 1+z^2 by positivity),
      mul_le_mul_of_nonneg_left he' (show 0 ≤ 2*z by positivity)]

open WilsonSlabExit

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {K : Form X} {P : Pair}

theorem Periods.visible {p q d l z : ℝ}
    (h : Periods μ K P) (ha : Sym K) (hb : Positive μ K)
    (hq : 0 ≤ q) (hp : q ≤ p) (hj : 0 < (p+q)/2)
    (hl : 0 ≤ l) (hld : 0.8 ≤ l*(1-d)) (hd : d ≤ 0.09)
    (hz : 0 ≤ z) (hc : z ≤ 0.00143)
    (he : ∀ x y, ∃ u, |u| ≤ d ∧ l*share p q u ≤ K (x,y) ∧
      K (x,y) ≤ (1+z^2)*share p q u + 2*z*share p q (-u)) :
    P.small^2 / P.big < (1+(0.004975:ℝ))^2 := by
  apply lt_of_le_of_lt (h.paired ha hb hj ?_) (by norm_num)
  intro x y
  obtain ⟨u,hu,h₁,h₂⟩ := he x y
  exact visible_range hq hp hu hl hld hd hz hc h₁ h₂

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
