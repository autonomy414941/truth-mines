module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCutResidual
import Mathlib.Tactic

/-!
# From visible cubic prices to an aspect test on the original slab

An orthogonal observation and a unit trial fixed by it suffice.
Price the visible trial residual, then pay the conditional energy
of the hidden part of each row of the uncompressed residual.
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

variable {μ} {K : Form X} {P : Pair} {g : C(X, ℝ)} {r z : ℝ}

theorem Cut.ratio (c : Cut μ K) (h : Positive μ K) (hg : c.Q g = g)
    (hu : dot μ g g = 1) (ha : 0 < energy μ c.visible g)
    (hs : 0 ≤ cube μ K) (hl : 0 < sixth μ K) (hw : 0 ≤ r)
    (hv : cube μ (rest μ c.visible g) + 3*c.loss g ≤ r * energy μ c.visible g ^ 3) :
    cube μ K ^ 2 / sixth μ K ≤ (1+r)^2 := by
  rw [c.visible_energy, hg] at ha hv
  have hc := (c.residual hg h ha).2.trans hv
  have ht := trial_fit μ ha hu
  apply peeled_ratio μ c.sym h (rest_positive μ c.sym h ha) hw hl hs
  exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht 3) hw)

theorem Periods.observed (hp : Periods μ K P) (c : Cut μ K)
    (h : Positive μ K) (hg : c.Q g = g) (hu : dot μ g g = 1)
    (ha : 0 < energy μ c.visible g) (hw : 0 ≤ r)
    (hv : cube μ (rest μ c.visible g) + 3*c.loss g ≤ r * energy μ c.visible g ^ 3)
    (hz : 2*r + z ≤ 0.00990) : Enough P z := by
  have hi : P.small^2 / P.big ≤ (1+r)^2 := by
    rw [hp.short,hp.long]
    exact c.ratio h hg hu ha (hp.short ▸ P.s.le) (hp.long ▸ P.b) hw hv
  have lo : 1 ≤ P.small^2/P.big := by
    rw [le_div_iff₀ P.b, one_mul, hp.short, hp.long]
    exact positive_lower μ c.sym h
  have hr := Real.log_le_log (zero_lt_one.trans_le lo) hi
  rw [Real.log_pow] at hr
  norm_num at hr
  refine ⟨?_⟩
  rw [Pair.excess, abs_of_nonneg (Real.log_nonneg lo)]
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith),hr,hz]

theorem Periods.recovered (hp : Periods μ K P) (c : Cut μ K)
    (h : Positive μ K) (hg : c.Q 1 = 1)
    (ha : 0 < energy μ c.visible 1) (hw : 0 ≤ r)
    (hv : cube μ (center μ c.visible) + 3*c.loss 1 ≤ r * energy μ c.visible 1 ^ 3)
    (hz : 2*r + z ≤ 0.00990) : Enough P z := by
  have hb := order (center_sym μ c.both) (rest_sym μ c.both 1) (rest_dominated μ ha)
  exact hp.observed c h hg (one_one μ) ha hw
    ((add_le_add_left hb (3*c.loss 1)).trans hv) hz


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
