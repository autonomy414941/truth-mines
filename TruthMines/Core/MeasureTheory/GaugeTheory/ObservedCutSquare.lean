module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCutExit
import Mathlib.Tactic

/-!
# Paying the row variance in ordinary square norm

The unobserved part of a row can be measured without a third
copy of the residual kernel. Self-consistency at the desired cubic
price gives the coefficient multiplying its ordinary square norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem self_bound {a b u v : ℝ} (hv : 0 ≤ v) (hb : 0 < b)
    (ha : a^3 ≤ v + 3*a*u) (hc : v + 3*b*u ≤ b^3) : a ≤ b := by
  by_contra! h
  have ha' := hb.trans h
  have ht := mul_le_mul_of_nonneg_left ha hb.le
  have hx := mul_le_mul_of_nonneg_left hc ha'.le
  have hq := mul_le_mul_of_nonneg_right h.le hv
  have hs := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hb.le (by decide : (2:ℕ) ≠ 0))
    (mul_pos ha' hb)
  linarith only [ht,hx,hq,hs]

namespace Cut

variable {μ} {K : Form X} (c : Cut μ K)

def square := hs μ μ (K - revForm c.right)

theorem price {t : ℝ} (h : Positive μ K) (ht : 0 ≤ t) (hs : sixth μ K ≤ t^6) :
    c.variance ≤ t*c.square := by
  unfold variance square DriftKernel.hs
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => h _)
    (finite (continuous_const.mul (continuousInt μ (by unfold Function.uncurry; fun_prop))))
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply]
  rw [evaluate]
  have hv := rayleigh μ c.sym ht hs (sectionAt K x - sectionAt (revForm c.right) x)
  simp only [sq]
  exact hv

theorem by_square {b : ℝ} (h : Positive μ K) (hb : 0 < b)
    (hc : cube μ c.visible + 3*b*c.square ≤ b^3) : cube μ K ≤ b^3 := by
  have hv : 0 ≤ cube μ c.visible := (c.positive_visible h).test c.both
  have hp : 0 ≤ cube μ K := h.test c.sym
  let t := (cube μ K)^((1:ℝ)/3)
  have ht : 0 ≤ t := Real.rpow_nonneg hp _
  have he : t^3 = cube μ K := by
    unfold t
    rw [← Real.rpow_mul_natCast hp]
    norm_num
  have hs : sixth μ K ≤ t^6 := by
    rw [show 6 = 3*2 by decide, pow_mul, he]
    exact positive_lower μ c.sym h
  have hh : t^3 ≤ cube μ c.visible + 3*t*c.square := by
    linarith only [he,(c.losses h).2,c.price h ht hs]
  rw [← he]
  exact pow_le_pow_left₀ ht (self_bound hv hb hh hc) _

def residualSquare (g : C(X, ℝ)) := (c.remove (fit μ K g)).square

theorem rest_square {g : C(X, ℝ)} {b : ℝ} (h : Positive μ K)
    (hg : c.Q g = g) (ha : 0 < energy μ c.visible g) (hb : 0 < b)
    (hc : cube μ (rest μ c.visible g) + 3*b*c.residualSquare g ≤ b^3) :
    cube μ (rest μ K g) ≤ b^3 := by
  rw [c.visible_energy,hg] at ha
  apply (c.remove (fit μ K g)).by_square (rest_positive μ c.sym h ha) hb
  rw [c.fit_cube hg]
  exact hc

end Cut


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
