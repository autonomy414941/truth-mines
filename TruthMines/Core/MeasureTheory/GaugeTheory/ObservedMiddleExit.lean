module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedMiddle
import Mathlib.Tactic

/-!
# A boundary-independent exit for reflected pairs

Only the middle law is compared with the reference probability.
The common positive kernel determines both periods.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

open WilsonSlabExit

variable {μ} {P : Pair} {K W : Form X} {a u r z g : ℝ}
    {π ν : Measure X} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

theorem Periods.positive_enough (hp : Periods μ K P) (hk : Sym K) (hb : Positive μ K)
    (hw : 0 ≤ r) (h : cube μ (center μ K) ≤ r * energy μ K 1 ^ 3)
    (hz : 2*r + z ≤ 0.00990) : Enough P z := by
  have hi : P.small^2/P.big ≤ (1+r)^2 := by
    rw [hp.short, hp.long]
    exact comparison_upper μ hk hw (hb _) (hp.long ▸ P.b) (hp.short ▸ P.s.le) h
  have lo : 1 ≤ P.small^2/P.big := by
    rw [le_div_iff₀ P.b, one_mul, hp.short, hp.long]
    exact positive_lower μ hk hb
  have hu := Real.log_le_log (zero_lt_one.trans_le lo) hi
  rw [Real.log_pow] at hu
  norm_num at hu
  refine ⟨?_⟩
  rw [Pair.excess, abs_of_nonneg (Real.log_nonneg lo)]
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith),hu,hz]

theorem middle_trial (h : Sym W) (h0 : act ν W 1 = 1)
    (hl : ∀ f, a * dot ν f f ≤ dot π f f) (ha : 0 ≤ a) :
    a ≤ energy μ (join π W W) 1 := by
  have hg := base_positive μ ν h h0 1
  rw [energy_sub, trial_one, middle_energy μ ν h] at hg
  rw [middle_energy μ π h]
  exact (le_mul_of_one_le_right ha (sub_nonneg.mp hg)).trans (hl _)

theorem Periods.reflected (hp : Periods μ (join π W W) P) (h : Sym W)
    (h0 : act ν W 1 = 1)
    (hb : ∀ x y, |join ν W W (x,y)-1| ≤ r)
    (hu : 0 ≤ u) (upper : ∀ f, dot π f f ≤ u * dot ν f f)
    (hA : a ≤ energy μ (join π W W) 1)
    (hr : 0 ≤ r) (hg : 0 ≤ g) (ht : u*r ≤ g*a)
    (hz : 2*g^3 + z ≤ 0.00990) : Enough P z := by
  apply hp.positive_enough (middle_sym _ h) (middle_positive μ _ h) (pow_nonneg hg 3) _ hz
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hA hg)
  rw [← mul_pow]
  exact (price_middle h h0 upper hb hu).trans (pow_le_pow_left₀ (mul_nonneg hu hr) ht' 3)

theorem Periods.reflect170 (hp : Periods μ (join π W W) P) (h : Sym W)
    (h0 : act ν W 1 = 1) (hb : ∀ x y, |join ν W W (x,y)-1| ≤ r)
    (hu : 0 ≤ u) (upper : ∀ f, dot π f f ≤ u * dot ν f f)
    (ha : 0 ≤ a) (lower : ∀ f, a * dot ν f f ≤ dot π f f)
    (hr : 0 ≤ r) (ht : u*r ≤ 0.17*a) : Enough P 0.000074 := by
  exact hp.reflected h h0 hb hu upper (middle_trial h h0 lower ha) hr
    (by norm_num : (0:ℝ) ≤ 0.17) ht (by norm_num)

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
