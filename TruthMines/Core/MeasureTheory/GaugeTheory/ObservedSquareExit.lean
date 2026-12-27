module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCutRaw
import Mathlib.Tactic

/-!
# A square budget for recovery of the unobserved transfer

The input e prices one conditional row variance in ordinary L²,
normalized by the squared visible trial energy. The use of the
norm of the fitted response avoids an oblique-projection loss
in the final budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

open WilsonSlabExit JointSector BalancedSeam WilsonBallBridge.Geometry

theorem square_budget {a t x y e v w r : ℝ}
    (ha : 0 < a) (ht : a ≤ t) (he : 0 ≤ e) (hr : 0 < r) (hw : 0 ≤ w)
    (hv : v ≤ w*a^3) (hx : x ≤ e*a^2) (hy : a*y ≤ t*x)
    (h : w + 3*r*e ≤ r^3) : v + 3*(r*t)*y ≤ (r*t)^3 := by
  have ht' : 0 < t := ha.trans_le ht
  have hy' : y ≤ e*t^2 := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ ≤ t*x := hy
      _ ≤ t*(e*a^2) := mul_le_mul_of_nonneg_left hx ht'.le
      _ = e*t*a*a := by ring
      _ ≤ e*t*a*t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  calc
    _ ≤ w*t^3 + 3*(r*t)*(e*t^2) := add_le_add
      (hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht _) hw))
      (mul_le_mul_of_nonneg_left hy' (by positivity))
    _ = (w+3*r*e)*t^3 := by ring
    _ ≤ r^3*t^3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := (mul_pow _ _ _).symm

variable {μ} {K : Form X} {P : Pair} {g : C(X, ℝ)} {r w e z : ℝ}

theorem Cut.raw_ratio (c : Cut μ K) (h : Positive μ K) (hg : c.Q g = g)
    (hu : dot μ g g = 1) (ha : 0 < energy μ c.visible g)
    (hs : 0 ≤ cube μ K) (hl : 0 < sixth μ K)
    (he : 0 ≤ e) (hr : 0 < r) (hw : 0 ≤ w)
    (hv : cube μ (rest μ c.visible g) ≤ w * energy μ c.visible g ^ 3)
    (hx : c.square ≤ e * energy μ c.visible g ^ 2)
    (hz : w + 3*r*e ≤ r^3) :
    cube μ K ^ 2 / sixth μ K ≤ (1+r^3)^2 := by
  have ha' := ha
  rw [c.visible_energy,hg] at ha' hv hx
  have ht := trial_fit μ ha' hu
  have hb := square_budget ha' ht he hr hw hv hx (c.oblique hu ha') hz
  have hc := c.rest_square h hg ha (mul_pos hr (ha'.trans_le ht)) hb
  rw [mul_pow] at hc
  exact peeled_ratio μ c.sym h (rest_positive μ c.sym h ha') (pow_nonneg hr.le _) hl hs hc

theorem Periods.raw (hp : Periods μ K P) (c : Cut μ K)
    (h : Positive μ K) (hg : c.Q 1 = 1) (ha : 0 < energy μ c.visible 1)
    (he : 0 ≤ e) (hr : 0 < r) (hw : 0 ≤ w)
    (hv : cube μ (center μ c.visible) ≤ w * energy μ c.visible 1 ^ 3)
    (hx : c.square ≤ e * energy μ c.visible 1 ^ 2)
    (hc : w + 3*r*e ≤ r^3) (hz : 2*r^3 + z ≤ 0.00990) :
    Enough P z := by
  have hb := order (center_sym μ c.both) (rest_sym μ c.both 1) (rest_dominated μ ha)
  have hi : P.small^2/P.big ≤ (1+r^3)^2 := by
    rw [hp.short,hp.long]
    exact c.raw_ratio h hg (one_one μ) ha (hp.short ▸ P.s.le) (hp.long ▸ P.b) he hr hw
      (hb.trans hv) hx hc
  have lo : 1 ≤ P.small^2/P.big := by
    rw [le_div_iff₀ P.b, one_mul, hp.short, hp.long]
    exact positive_lower μ c.sym h
  have hu := Real.log_le_log (zero_lt_one.trans_le lo) hi
  rw [Real.log_pow] at hu
  norm_num at hu
  refine ⟨?_⟩
  rw [Pair.excess, abs_of_nonneg (Real.log_nonneg lo)]
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+r^3 by positivity),hu,hz]


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
