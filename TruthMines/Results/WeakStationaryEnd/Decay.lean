module

public import TruthMines.Results.WeakStationaryEnd.Scaled
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Decay in the flat, null-translation chart -/

structure End (g : Sym2Field4) (R a : ℝ) : Prop where
  stat : Stationary g {p | R < radius p}
  pos : 0 < R
  rate : 0 < a
  decay : ∀ᶠ t : ℝ in atTop, ∀ p : Vec4, exp t ≤ 2 * radius p →
    ∀ i j k l : Fin 4,
      |g p i j - flat 1 i j| ≤ exp (-a * t) ∧
      |exp t * pderiv4 k (fun q => g q i j) p| ≤ exp (-a * t) ∧
      |exp t ^ 2 * pderiv4 l (pderiv4 k (fun q => g q i j)) p| ≤ exp (-a * t)
  sign : ∀ p : Vec4, R < radius p → X g p < 0

variable {g : Sym2Field4} {a R b : ℝ}

lemma falloff_zero (ha : 0 < a) : Tendsto (fun t : ℝ => exp (-a*t)) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  simpa only [Function.comp_def, id_eq, neg_mul] using h

lemma shift_le_one (hb : 0 ≤ b) (hd : WeakDecay g b)
    (ht : ∀ p : Vec4, R < radius p → g p 0 0 < 0) : b ≤ 1 := by
  obtain ⟨a,ha,hd⟩ := hd
  by_contra! h
  have hp : 0 < b ^ 2 - 1 := by nlinarith
  obtain ⟨t, hs, he, hr⟩ := (hd.and (((falloff_zero ha).eventually (gt_mem_nhds hp)).and
    (tendsto_exp_atTop.eventually (eventually_gt_atTop R)))).exists
  let p := mkVec4 0 0 0 (exp t)
  have hu : exp t ≤ radius p := by
    have hv : exp t ≤ |p 3| := by simp [p, mkVec4]
    exact hv.trans ((le_max_right _ _).trans (le_max_right _ _))
  have h1 := ht p (hr.trans_le hu)
  have h2 := (hs p (by linarith [exp_pos t]) 0 0 0 0).1
  simp only [flat, ite_true] at h2
  linarith [(abs_le.mp h2).1]

lemma End.small (h : End g R a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℝ in atTop, ∀ p : Vec4, d ≤ 2 * radius p →
      ∀ r : ℝ, |r| ≤ 2*d → ∀ i j k l : Fin 4,
      |g p i j - flat 1 i j| < δ ∧
      |r * pderiv4 k (fun q => g q i j) p| < δ ∧
      |r ^ 2 * pderiv4 l (pderiv4 k (fun q => g q i j)) p| < δ := by
  have ht := tendsto_log_atTop.eventually h.decay
  have he := ((falloff_zero h.rate).comp tendsto_log_atTop).eventually
    (gt_mem_nhds (by positivity : 0 < δ/4))
  filter_upwards [ht, he, eventually_gt_atTop (0:ℝ)] with d hd he hp p hx r hr i j k l
  rw [exp_log hp] at hd
  obtain ⟨hm, h1, h2⟩ := hd p hx i j k l
  change exp (-a * log d) < δ/4 at he
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hp] at h1
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans_lt (by linarith)
  · rw [abs_mul, abs_of_pos (sq_pos_of_pos hp)] at h2
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hrr : r^2 ≤ (2*d)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2
    exact (mul_le_mul_of_nonneg_right hrr (abs_nonneg _)).trans_lt (by linarith)

variable {ι : Type*} {l : Filter ι} {s : Scale l}

structure Far (s : Scale l) : Prop where
  infinity : Tendsto (fun i => radius (s.p i)) l atTop
  size : ∀ᶠ i in l, |s.r i| ≤ 2 * radius (s.p i)

namespace End
variable (h : End g R a) (hs : Far s)

lemma inside (hs : Far s) (R : ℝ) : ∀ᶠ i in l, R < radius (s.p i) :=
  hs.infinity.eventually (eventually_gt_atTop R)

include h hs

theorem met (i j : Ix) : Jet s 0 (fun p => g p i j) (flat 1 i j) := by
  refine ⟨(inside hs R).mono fun _ hx => h.stat.metric hx i j, ?_, fun k => ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hs.infinity.eventually (h.small hδ), hs.size, inside hs 0] with u hu hr hp
    simp only [Real.dist_eq, pow_zero, one_mul]
    exact (hu (s.p u) (by linarith) (s.r u) hr i j 0 0).1
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hs.infinity.eventually (h.small hδ), hs.size, inside hs 0] with u hu hr hp
    simp only [Real.dist_eq, sub_zero, zero_add, pow_one]
    exact (hu (s.p u) (by linarith) (s.r u) hr i j k.succ 0).2.1

theorem lower (i : Ix) : Jet s 0 (α g i) (flat 1 i 0) := h.met hs i 0

theorem metricPart (i j : Ix) : Jet s 1 (pderiv4 i (α g j)) 0 := by
  refine ⟨(inside hs R).mono fun _ hx => h.stat.smoothPart hx i j, ?_, fun k => ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hs.infinity.eventually (h.small hδ), hs.size, inside hs 0] with u hu hr hp
    simp only [Real.dist_eq, sub_zero, pow_one]
    exact (hu (s.p u) (by linarith) (s.r u) hr j 0 i 0).2.1
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hs.infinity.eventually (h.small hδ), hs.size, inside hs 0] with u hu hr hp
    rw [Real.dist_eq, sub_zero]
    exact (hu (s.p u) (by linarith) (s.r u) hr j 0 i k.succ).2.2

theorem normJet : Jet s 0 (X g) 0 := by
  simpa [flat] using h.lower hs 0

theorem transJet : Jet s 0 (c g) 1 := by
  simpa [flat] using h.lower hs 3

end End
end TruthMines.Results.WeakStationaryEnd
