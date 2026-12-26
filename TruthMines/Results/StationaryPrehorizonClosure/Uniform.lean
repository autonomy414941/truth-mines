module

public import TruthMines.Results.StationaryPrehorizonClosure.PolarEquation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Simultaneous estimates through signed radius zero

First bound continuous functions on the single compact circle over the
limiting parameter. Shrinking once gives the same bounds for all nearby
parameters, all small radii and every angle. In particular the angular
derivative of the tangential drift vanishes at r = 0 and is uniformly O(r).
-/

namespace Disk
open Real

def radialA (D : Disk) (y : Domain) := along ex (D.coeffA y.1) y.2
def angleB (D : Disk) (y : Domain) := along ey (D.coeffB y.1) y.2
def mixedB (D : Disk) (y : Domain) := along ex (slice D.angleB y.1) y.2

def cost (D : Disk) (y : Domain) :=
  max (‖D.m y.1 y.2.1 y.2.2‖ + ‖sn y.2.2‖)
    (max ‖D.direction y.1 y.2.2‖ (max ‖D.radialA y‖ ‖D.mixedB y‖))

structure Good (D : Disk) (K M : ℝ) (x : Base) (r θ : ℝ) : Prop where
  tests : D.Tests K (D.polar x r θ)
  lower : 1/2 ≤ D.a x r θ
  upper : D.a x r θ ≤ 2
  multiplier : ‖D.m x r θ‖ + ‖sn θ‖ ≤ M
  dir : ‖D.direction x θ‖ ≤ M
  radial : ‖D.radialA (x,r,θ)‖ ≤ M
  mixed : ‖D.mixedB (x,r,θ)‖ ≤ M

def chart (z : (Base × ℝ) × ℝ) : Domain := (z.1.1,z.1.2,z.2)

theorem continuous_chart : Continuous chart := by unfold chart; fun_prop

theorem along_joint {f : Domain → ℝ} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (fun y : Domain => along v (slice f y.1) y.2) := by
  refine contDiff_iff_contDiffAt.mpr fun y =>
    smooth_sliced (f := f) (x := y.1) (w := y.2) ?_ v
  exact Eventually.of_forall fun _ => hf.contDiffAt

namespace Smooth
variable {D : Disk} (h : D.Smooth)
include h

theorem angle_smooth : ContDiff ℝ ∞ D.angleB :=
  along_joint h.smooth_b ey

theorem continuous_cost : Continuous D.cost := by
  have hs : Continuous (fun z : Domain => sn z.2.2) := by unfold sn; fun_prop
  have hm : Continuous (fun y : Domain => D.direction y.1 y.2.2) :=
    h.smooth_direction.continuous.comp (f := fun y : Domain => (y.1,y.2.2)) (by fun_prop)
  have hr : Continuous D.radialA := (along_joint h.smooth_a ex).continuous
  have hd : Continuous D.mixedB := (along_joint h.angle_smooth ex).continuous
  exact (h.smooth_m.continuous.norm.add hs.norm).max
    (hm.norm.max (hr.norm.max hd.norm))

theorem angle_zero (x : Base) (θ : ℝ) : D.angleB (x,0,θ) = 0 := by
  have he : (fun z => D.coeffB x (0,z)) = fun _ => (0 : ℝ) :=
    funext fun z => (h.initial x z).2
  have hd := has_y (h.smoothB x) 0 θ
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem near_angle {x : Base} {K M θ : ℝ}
    (ht : ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.Tests K y) (hm : D.cost (x,0,θ) < M) :
    ∀ᶠ z : (Base × ℝ) × ℝ in 𝓝 ((x,0),θ), D.Good K M z.1.1 z.1.2 z.2 := by
  have hc := continuous_chart.continuousAt (x := ((x,0),θ))
  have hp := (h.smooth_polar.continuous.comp continuous_chart).continuousAt
    (x := ((x,0),θ))
  have hT : ∀ᶠ z : (Base × ℝ) × ℝ in 𝓝 ((x,0),θ),
      D.Tests K (D.polar z.1.1 z.1.2 z.2) := by
    apply hp.eventually
    simpa [chart, polar_zero] using ht
  have ha := h.smooth_a.continuous.continuousAt.comp hc
  have hh : D.a x 0 θ ∈ Ioo (1/2 : ℝ) 2 := by rw [(h.initial x θ).1]; norm_num
  filter_upwards [hT, ha.eventually (isOpen_Ioo.mem_nhds hh),
    (h.continuous_cost.continuousAt.comp hc).eventually (gt_mem_nhds hm)]
    with z ht' ha' hb
  change D.cost (chart z) < M at hb
  simp only [cost, max_lt_iff, chart] at hb
  exact ⟨ht', ha'.1.le, ha'.2.le, hb.1.le, hb.2.1.le, hb.2.2.1.le, hb.2.2.2.le⟩

theorem uniform_good {x : Base} {K : ℝ}
    (ht : ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.Tests K y) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ b in 𝓝 x, ∀ r ∈ Icc 0 δ, ∀ θ ∈ Icc 0 (2*π), D.Good K M b r θ := by
  have hf : Continuous (fun θ : ℝ => D.cost (x,0,θ)) :=
    h.continuous_cost.comp (f := fun θ : ℝ => (x,0,θ)) (by fun_prop)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := 0) (b := 2*π)).bddAbove_image hf.continuousOn
  obtain ⟨M, hm⟩ := exists_gt (max 0 L)
  have he : ∀ᶠ u in 𝓝 (x,(0 : ℝ)), ∀ θ ∈ Icc 0 (2*π), D.Good K M u.1 u.2 θ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    exact h.near_angle ht ((hL (mem_image_of_mem _ hθ)).trans_lt
      ((le_max_right _ _).trans_lt hm))
  rw [nhds_prod_eq] at he
  obtain ⟨P,hP,r,hr,hg⟩ := Metric.eventually_prod_nhds_iff.mp he
  refine ⟨M, (le_max_left _ _).trans_lt hm, r/2, half_pos hr, ?_⟩
  filter_upwards [hP] with b hb
  intro s hs
  exact hg hb (x := s) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
                           exact hs.2.trans_lt (half_lt_self hr))

end Smooth
end Disk
end TruthMines.Results.StationaryPrehorizonClosure
