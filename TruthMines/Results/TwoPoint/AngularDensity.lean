module

public import TruthMines.Results.TwoPoint.Slopes
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Differentiating in the level and slope variables -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

theorem ae_regular (μ : Measure Plane) [IsFiniteMeasure μ] (m : ℝ) :
    ∀ᵐ b : ℝ, ∃ n : ℕ, regular μ m b n := by
  let ν := μ.map (level m)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume,
    ν.rnDeriv_lt_top volume] with b h hfin
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hfin.ne
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhdsWithin_iff.mp (h.eventually_lt_const hk)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*(k:ℝ)) ((ν univ).toReal/d))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  refine ⟨n,?_⟩
  intro r hr
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [← Measure.map_apply (continuous_level m).measurable isClosed_closedBall.measurableSet]
  change ν (closedBall b r) ≤ _
  by_cases he : (r:ℝ) < d
  · have hb : (r:ℝ) ∈ ball (0:ℝ) d := by
      rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr']
    have hv : ν (closedBall b r) / volume (closedBall b r) < k := hs ⟨hb,hr'⟩
    rw [Real.volume_closedBall] at hv
    refine ((ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp hv.le).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_lt_top ν univ).ne (by positivity)]
    exact ((div_lt_iff₀ hd).mp h₂).le.trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt he) (Nat.cast_nonneg _))

def width (i : ℕ) := 1/((i:ℝ)+1)

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_le (i : ℕ) : width i ≤ 1 := by
  unfold width
  rw [div_le_iff₀ (by positivity)]
  simp

def exceptional (G : Set ℝ) (m δ : ℝ) := Gᶜ ∩ closedBall m (2*δ)

def denseAt (G : Set ℝ) (m : ℝ) :=
  Tendsto (fun i => volume (exceptional G m (width i)) / ENNReal.ofReal (4*width i))
    atTop (𝓝 0)

theorem ae_dense {G : Set ℝ} (hg : MeasurableSet G) :
    ∀ᵐ m, m ∈ G → denseAt G m := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hg.compl]
    with m hm
  intro h
  rw [indicator_of_notMem (show m ∉ Gᶜ from not_not.mpr h)] at hm
  have hl : Tendsto (fun i => 2 * width i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i =>
      mul_pos (by norm_num) (width_pos i)⟩
    simpa [width] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  simpa only [denseAt, exceptional, Function.comp_def, Real.volume_closedBall,
    ← mul_assoc, show (2:ℝ)*2 = 4 by norm_num] using hm.comp hl

theorem ae_good_density (μ : Measure Plane) [SFinite μ] (he : MeasurableSet E)
    (hs : Sparse E) (K : ℝ) :
    ∀ᵐ m, ∀ᵐ p ∂μ, m ∈ good μ E K p → denseAt (good μ E K p) m := by
  have hg := measurable_good (μ := μ) he hs K
  have hd : MeasurableSet {z : Plane × ℝ | denseAt (good μ E K z.1) z.2} := by
    apply measurableSet_tendsto
    intro i
    apply Measurable.div_const
    have hh : MeasurableSet {w : (Plane × ℝ) × ℝ |
        w.2 ∉ good μ E K w.1.1 ∧ dist w.2 w.1.2 ≤ 2*width i} :=
      (hg.compl.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
        (measurableSet_le (show Measurable fun w : (Plane × ℝ) × ℝ =>
          dist w.2 w.1.2 by fun_prop) measurable_const)
    exact measurable_measure_prodMk_left hh
  apply (Measure.ae_ae_comm (p := fun p m => m ∈ good μ E K p → denseAt (good μ E K p) m)
    (show MeasurableSet _ by simp only [imp_iff_not_or]; exact hg.compl.union hd)).mp
  exact Eventually.of_forall fun p => ae_dense (hg.preimage (measurable_const.prodMk measurable_id))

theorem denseAt.small {G : Set ℝ} (h : denseAt G m) (hε : 0 < ε) :
    ∀ᶠ i in atTop, volume (exceptional G m (width i)) < ENNReal.ofReal (ε*width i) := by
  filter_upwards [h.eventually_lt_const (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < ε / 4))] with i hi
  have hw := width_pos i
  have h' := (ENNReal.div_lt_iff (.inl (by positivity))
    (.inl ENNReal.ofReal_ne_top)).mp hi
  rwa [← ENNReal.ofReal_mul (by positivity), show ε / 4 * (4*width i) = ε * width i by ring] at h'

end Projection

end TruthMines.Results.TwoPoint
