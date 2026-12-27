module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedSquareExit
import Mathlib.Tactic

/-!
# Recovering a hidden aspect from ten visible budgets

A visible budget can be used even if the two incident bonds
share one hidden state at each slice. The extra input is the
squared row deviation of the unaveraged positive transfer.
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

def Recovery (u : Budget) (d : ℝ) : Prop :=
  u.Valid ∧ 0 < u.entry.floor ∧ 0 ≤ d ∧
  u.gate + 3 * 0.1704 * d^2 ≤ 0.1704^3

variable {μ} {K : Form X} {P : Pair} {d : ℝ} {u : Budget}

structure Shared (μ : Measure X) [IsProbabilityMeasure μ] (K : Form X)
    (P : Pair) (c : Cut μ K) (u : Budget) (d : ℝ) : Prop where
  data : Periods μ K P
  positive : Positive μ K
  constants : c.Q 1 = 1
  trial : u.entry.floor ≤ energy μ c.visible 1
  visible : cube μ (center μ c.visible) ≤ u.full^3
  hidden : c.square ≤ d^2 * energy μ c.visible 1 ^ 2

namespace Shared

variable {c : Cut μ K} (s : Shared μ K P c u d)
include s

theorem enough (hr : Recovery u d) : Enough P 0.000004 := by
  obtain ⟨hv,ha,_,hb⟩ := hr
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,hc,_⟩ := hv
  have hg := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le s.trial _) hw)
  exact s.data.raw c s.positive s.constants (ha.trans_le s.trial) (sq_nonneg d)
    (by norm_num : (0:ℝ) < 0.1704) hw (s.visible.trans hg) s.hidden hb (by norm_num)

theorem test {N m : ℕ} [NeZero m] {β : ℝ}
    (hr : Recovery u d)
    (hm : Match (WilsonBallBridge.Geometry.triple.pair N β m) P 0.000004) :
    MatchedAspect.Test N β m :=
  (s.enough hr).test hm

theorem gates {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F G F' G' : Y → ℝ} {a b : ℝ} (hr : Recovery u d)
    (hf : Four ν F G F' G' (P.small^2) P.big) (ha : 0 < a) (hb : 0 < b) :
    |relative ν F G (gate F F' a) (gate G G' b)| + 0.000004/2 ≤ 0.00495 ∧
    |relative ν F G' (gate F F' a) (gate G' G b)| + 0.000004/2 ≤ 0.00495 :=
  (s.enough hr).gates hf ha hb

end Shared

theorem recover_mp112e1000 : Recovery mp112e1000 0.01424 := by
  refine ⟨mp112e1000_valid, ?_⟩
  norm_num [mp112e1000]

theorem recover_mp112e999 : Recovery mp112e999 0.00966 := by
  refine ⟨mp112e999_valid, ?_⟩
  norm_num [mp112e999]

theorem recover_mp112e998 : Recovery mp112e998 0.00537 := by
  refine ⟨mp112e998_valid, ?_⟩
  norm_num [mp112e998]

theorem recover_bu104e1000 : Recovery bu104e1000 0.03543 := by
  refine ⟨bu104e1000_valid, ?_⟩
  norm_num [bu104e1000]

theorem recover_bu104e990 : Recovery bu104e990 0.02882 := by
  refine ⟨bu104e990_valid, ?_⟩
  norm_num [bu104e990]

theorem recover_bu104e980 : Recovery bu104e980 0.02197 := by
  refine ⟨bu104e980_valid, ?_⟩
  norm_num [bu104e980]

theorem recover_bu104e970 : Recovery bu104e970 0.01176 := by
  refine ⟨bu104e970_valid, ?_⟩
  norm_num [bu104e970]

theorem recover_bu111e1000 : Recovery bu111e1000 0.05778 := by
  refine ⟨bu111e1000_valid, ?_⟩
  norm_num [bu111e1000]

theorem recover_bu111e920 : Recovery bu111e920 0.03015 := by
  refine ⟨bu111e920_valid, ?_⟩
  norm_num [bu111e920]

theorem recover_bu111e900 : Recovery bu111e900 0.01498 := by
  refine ⟨bu111e900_valid, ?_⟩
  norm_num [bu111e900]


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
