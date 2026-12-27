module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedRefreshOrder
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonJointExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.JointPrices112
import Mathlib.Tactic

/-!
# From observed slabs to both integrated seam gates

The input prices are for the original spatial laws. The two
partition functions of the observed law are actual integrals.
The numerics control the logarithmic excess on both sides.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

open Finset WilsonSlabExit JointSector BalancedSeam WilsonBallBridge.Geometry

variable {μ} {P : Pair} {t z a r n : ℝ} {K J : Form X}
    {I : Type*} {s : Finset I} {w : I → ℝ}
    {Q : I → C(X, ℝ) → C(X, ℝ)} {A T B S : I → Form X}

structure Periods (μ : Measure X) [IsProbabilityMeasure μ] (K : Form X) (P : Pair) : Prop where
  short : P.small = cube μ K
  long : P.big = sixth μ K

theorem Periods.enough (hp : Periods μ K P) (hc : Close K J)
    (hk : Sym K) (hj : Sym J) (hb : Positive μ J)
    (hw : 0 ≤ r) (h : cube μ (center μ K) ≤ r * energy μ K 1 ^ 3)
    (hz : 2*r + 0.0000024 + z ≤ 0.00990) : Enough P z := by
  have hi : P.small^2 / P.big ≤ (1+r)^2 := by
    rw [hp.short, hp.long]
    exact comparison_upper μ hk hw (trial_nonneg μ hc.law) (hp.long ▸ P.b)
      (cube_nonneg μ hc.law) h
  have lo : (1-1152/10^9)^2 * P.big ≤ P.small^2 := by
    rw [hp.short, hp.long]
    exact comparison_lower μ hc hj hb
  exact ⟨(add_le_add_left (DriftGraph.reference hw hi lo) z).trans hz⟩

structure Experiment (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset I) (w : I → ℝ)
    (Q : I → C(X, ℝ) → C(X, ℝ)) (A T B S : I → Form X) (t : ℝ) (P : Pair) : Prop where
  weights : ∀ i ∈ s, 0 ≤ w i
  total : ∑ i ∈ s, w i = 1
  observation : ∀ i ∈ s, Observation μ (Q i) (A i) (T i) (B i) (S i)
  nonneg : 0 ≤ t
  le_one : t ≤ 1
  periods : Periods μ (refreshed μ t (mix s w S)) P

namespace Experiment

variable (e : Experiment μ s w Q A T B S t P)
include e

theorem enough (hw : 0 ≤ r)
    (h : t^6 * (∑ i ∈ s, w i * cube μ (center μ (A i))) ≤
      r * (∑ i ∈ s, w i * energy μ (T i) 1)^3)
    (hz : 2*r + 0.0000024 + z ≤ 0.00990) : Enough P z := by
  have hs := mix_sym w (s := s) (B := B) fun i hi => (e.observation i hi).symB
  refine e.periods.enough (refresh_close μ e.nonneg e.le_one
    (close_mix e.weights (fun i hi => (e.observation i hi).relative)))
    (refresh_sym μ t (mix_sym w fun i hi => (e.observation i hi).symS))
    (refresh_sym μ t hs) (refresh_pos μ t hs
      (mix_pos e.weights fun i hi => (e.observation i hi).major.weak.positive
        (e.observation i hi).positive)) hw ?_ hz
  rw [refresh_cube, refresh_mean, blend_mean e.observation]
  exact (mul_le_mul_of_nonneg_left (blend_cube e.weights e.total e.observation)
    (pow_nonneg e.nonneg 6)).trans h

theorem fixed (hw : 0 ≤ r) (ha : 0 ≤ a)
    (hv : ∀ i ∈ s, a ≤ energy μ (T i) 1)
    (hn : ∀ i ∈ s, cube μ (center μ (A i)) ≤ n^3)
    (hr : t^6 * n^3 ≤ r * a^3)
    (hz : 2*r + 0.0000024 + z ≤ 0.00990) : Enough P z := by
  have he : a ≤ ∑ i ∈ s, w i * energy μ (T i) 1 := by
    calc
      _ = ∑ i ∈ s, w i * a := by rw [← sum_mul, e.total, one_mul]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (e.weights i hi)
  have hm : ∑ i ∈ s, w i * cube μ (center μ (A i)) ≤ n^3 := by
    calc
      _ ≤ ∑ i ∈ s, w i * n^3 := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hn i hi) (e.weights i hi)
      _ = _ := by rw [← sum_mul, e.total, one_mul]
  exact e.enough hw ((mul_le_mul_of_nonneg_left hm (pow_nonneg e.nonneg _)).trans
    (hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha he _) hw))) hz

theorem priced {u : Budget} (hu : u.Valid)
    (hv : ∀ i ∈ s, u.entry.floor ≤ energy μ (T i) 1)
    (hn : ∀ i ∈ s, cube μ (center μ (A i)) ≤ u.full^3) :
    Enough P u.slack := by
  obtain ⟨_,_,_,_,_,hg,ha,_,_,_,hp,hz⟩ := hu
  have ht := pow_nonneg e.nonneg 6
  have he : t^6 ≤ 1 := pow_le_one₀ e.nonneg e.le_one
  exact e.fixed hg ha hv hn
    ((mul_le_mul_of_nonneg_left hp ht).trans (mul_le_of_le_one_left
      (mul_nonneg hg (pow_nonneg ha _)) he)) hz

theorem matched {u : Budget} {N m : ℕ} [NeZero m] {β : ℝ} (hu : u.Valid)
    (hv : ∀ i ∈ s, u.entry.floor ≤ energy μ (T i) 1)
    (hn : ∀ i ∈ s, cube μ (center μ (A i)) ≤ u.full^3)
    (hm : Match (WilsonBallBridge.Geometry.triple.pair N β m) P u.slack) :
    MatchedAspect.Test N β m :=
  (e.priced hu hv hn).test hm

theorem gates {u : Budget} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F G F' G' : Y → ℝ} {d d' : ℝ} (hu : u.Valid)
    (hv : ∀ i ∈ s, u.entry.floor ≤ energy μ (T i) 1)
    (hn : ∀ i ∈ s, cube μ (center μ (A i)) ≤ u.full^3)
    (hf : Four ν F G F' G' (P.small^2) P.big) (hd : 0 < d) (hd' : 0 < d') :
    |relative ν F G (gate F F' d) (gate G G' d')| + u.slack/2 ≤ 0.00495 ∧
    |relative ν F G' (gate F F' d) (gate G' G d')| + u.slack/2 ≤ 0.00495 :=
  (e.priced hu hv hn).gates hf hd hd'

end Experiment

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
