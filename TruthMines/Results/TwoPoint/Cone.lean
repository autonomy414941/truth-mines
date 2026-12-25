module

public import TruthMines.Results.TwoPoint.AngularDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # From angular density to a uniform conical estimate -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

/-- A cone with apex deleted, truncated in the horizontal coordinate. -/
def wedge (E : Set Plane) (p : Plane) (m δ r : ℝ) :=
  {q ∈ E | |level m q - level m p| < δ * |q.1-p.1| ∧ |q.1-p.1| ≤ r}

theorem wedge_delta (h : q ∈ wedge E p m δ r) :
    q.1 ≠ p.1 ∧ |direction p q - m| < δ := by
  have hn : q.1 ≠ p.1 := by
    intro he
    have hh := h.2.1
    rw [he, sub_self, abs_zero, mul_zero] at hh
    exact (abs_nonneg _).not_gt hh
  have hh := h.2.1
  rw [chord_eq hn, abs_mul] at hh
  exact ⟨hn,(mul_lt_mul_iff_left₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).mp hh⟩

theorem wedge_bad (h : q ∈ wedge E p m δ r) (μ : Measure Plane) (K : ℝ) :
    direction p q ∈ (good μ E K p)ᶜ ∩ ball m δ := by
  obtain ⟨hn,hs⟩ := wedge_delta h
  refine ⟨?_,by rwa [mem_ball, Real.dist_eq]⟩
  intro hg
  have he := hg.1.2 q h.1 ((level_eq hn).mpr rfl)
  exact hn (congr_arg Prod.fst he)

theorem angular_intervals {G : Set ℝ} (hg : m ∈ G) (hδ : 0 < δ)
    {U : Set ℝ} (hu : IsOpen U) (hU : exceptional G m δ ⊆ U) :
    ∀ s ∈ Gᶜ ∩ ball m δ, ∃ d : ℝ, (0 < d ∧ d ≤ δ ∧ ball s d ⊆ U) ∧
      ∃ a ∈ G, dist s a = d := by
  let V := U \ {m}
  have hv : IsOpen V := hu.sdiff isClosed_singleton
  have hm : m ∈ Vᶜ := fun h => h.2 rfl
  intro s hs
  have hs' : dist s m < δ := hs.2
  have hsv : s ∈ V := ⟨hU ⟨hs.1, mem_closedBall.mpr (by linarith)⟩, fun he => hs.1
    ((show s = m from he).symm ▸ hg)⟩
  obtain ⟨a,ha,he⟩ := hv.isClosed_compl.exists_infDist_eq_dist ⟨m,hm⟩ s
  have hle : dist s a ≤ δ := he ▸ (infDist_le_dist_of_mem hm).trans hs'.le
  have hag : a ∈ G := by
    by_contra hn
    have hd := dist_triangle a s m
    rw [dist_comm a s] at hd
    exact ha ⟨hU ⟨hn, mem_closedBall.mpr (by linarith)⟩,
      fun h => hn ((show a = m from h).symm ▸ hg)⟩
  refine ⟨dist s a,⟨dist_pos.mpr (fun h => ha (h ▸ hsv)),hle,?_⟩,a,hag,rfl⟩
  intro x hx
  by_contra hnu
  have hxc : x ∈ Vᶜ := fun h => hnu h.1
  have h := infDist_le_dist_of_mem (x := s) hxc
  rw [he, dist_comm s x] at h
  exact h.not_gt hx

theorem wedge_slice (hk : 0 ≤ K) (hr : 0 < r)
    {s a d : ℝ} (hd : 0 < d) (ha : a ∈ good μ E K p) (hsa : dist s a = d) :
    μ (wedge E p m δ r ∩ direction p ⁻¹' ball s (4*d)) ≤
      ENNReal.ofReal (5*K*r) * volume (ball s d) := by
  have hsub : wedge E p m δ r ∩ direction p ⁻¹' ball s (4*d) ⊆
      level a ⁻¹' closedBall (level a p) (5*d*r) := by
    intro q hq
    have h₁ : dist (direction p q) s < 4*d := hq.2
    have h₂ : |direction p q - a| ≤ 5*d := by
      rw [← Real.dist_eq]
      linarith [dist_triangle (direction p q) s a]
    rw [mem_preimage, mem_closedBall, Real.dist_eq, chord_eq (wedge_delta hq.1).1, abs_mul]
    exact mul_le_mul h₂ hq.1.2.2 (abs_nonneg _) (by positivity)
  refine (measure_mono hsub).trans ((ha.2.bound hk (by positivity)).trans ?_)
  rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity),
    show (2*K*(5*d*r)) = 5*K*r*(2*d) by ring]

theorem wedge_bound (hk : 0 ≤ K) (hr : 0 < r) (hδ : 0 < δ) (hg : m ∈ good μ E K p)
    (hs : volume (exceptional (good μ E K p) m δ) < ENNReal.ofReal (ε*δ)) :
    μ (wedge E p m δ r) ≤ ENNReal.ofReal (5*K*ε*δ*r) := by
  obtain ⟨U,hU,hu,hlt⟩ := Set.exists_isOpen_lt_of_lt _ _ hs
  choose! R hR ha using angular_intervals hg hδ hu hU
  have hh := interval_bound μ (wedge E p m δ r) (direction p) _ id R hR
    (fun q hq => ⟨_,wedge_bad hq μ K,rfl⟩)
    (M := ENNReal.ofReal (5*K*r)) (fun s hs => by
      obtain ⟨a,ha,he⟩ := ha s hs
      exact wedge_slice hk hr (hR s hs).1 ha he)
  refine (hh.trans (mul_le_mul_right hlt.le _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), show 5*K*r*(ε*δ) = 5*K*ε*δ*r by ring]

end Projection

end TruthMines.Results.TwoPoint
