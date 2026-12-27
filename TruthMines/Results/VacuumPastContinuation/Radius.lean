module

public import TruthMines.Results.VacuumPastContinuation.Margin
public import TruthMines.Results.VacuumPastContinuation.SmoothFlight
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A smoothing radius adapted to the exterior margin -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

def Near (S : Stage O) (x : Space) :=
  x ≠ 0 ∧ ‖x‖ ≤ 1 ∧ 16*S.K*‖x‖ ≤ S.T

def Stage.low (S : Stage O) (x : Space) := ‖x‖/(2*S.K)

theorem Near.low (h : Near S x) : S.low x ∈ Ioc (0 : ℝ) (S.T/2) := by
  have hx := norm_pos_iff.mpr h.1
  have hk := S.kpos
  unfold Stage.low
  refine ⟨by positivity,?_⟩
  have hl : ‖x‖ ≤ S.T/2 := by nlinarith [S.large,h.2.2]
  exact (div_le_self hx.le (by linarith [S.large])).trans hl

theorem Near.time (h : Near S x) : S.f x < S.T := by
  linarith [S.f_norm x,h.2.2,S.pos]

theorem Near.double (h : Near S x) : 2*S.low x ≤ S.f x := by
  have hk := S.kpos
  have he : 2*S.low x = ‖x‖/S.K := by unfold Stage.low; field_simp
  rw [he]
  exact (div_le_iff₀' hk).mpr (S.f_lower h.time)

namespace Margin

variable (W : Margin G)

def radius (x : Space) := (W.w (S.low x))^2
def center (x : Space) := S.M (W.radius x,x)
def graph (x : Space) := W.center x - W.w (W.center x)

theorem radius_pos (h : Near S x) : 0 < W.radius x :=
  pow_pos (W.pos _ h.low.1) _

theorem radius_le (h : Near S x) : 16*S.K*W.radius x ≤ W.w (S.low x) := by
  have hw := W.pos _ h.low.1
  unfold radius
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left hw.le (W.tiny h.low)

theorem center_compare (h : Near S x) :
    S.low x ≤ W.center x ∧ W.center x ≤ 4*S.K*‖x‖ := by
  have h₀ := W.radius_le h
  have h₁ := W.reduced h.low
  have h₂ := abs_le.mp (S.m_approx (W.radius_pos h) x)
  unfold center
  constructor
  · linarith [h.low.1,h.double,h₂.1]
  linarith [h.low.1,h.double,h₂.2,S.f_norm x]

theorem range (h : Near S x) : W.center x ∈ Ioc (0 : ℝ) (S.T/2) :=
  ⟨h.low.1.trans_le (W.center_compare h).1,by linarith [(W.center_compare h).2,h.2.2,S.pos]⟩

theorem radius_margin (h : Near S x) : 16*S.K*W.radius x ≤ W.w (W.center x) :=
  (W.radius_le h).trans (W.mono h.low.1 (W.center_compare h).1)

theorem approx (h : Near S x) : |S.f x - W.center x| ≤ W.w (W.center x)/4 := by
  rw [abs_sub_comm]
  refine (S.m_approx (W.radius_pos h) x).trans ?_
  have hk := S.kpos
  have hr := W.radius_pos h
  linarith [W.radius_margin h,show 0 < S.K*W.radius x by positivity]

theorem height (h : Near S x) : ‖x‖/(4*S.K) ≤ W.graph x ∧ W.graph x ≤ 4*S.K*‖x‖ := by
  have hk := S.kpos
  have hz := W.pos _ (W.range h).1
  have he : ‖x‖/(4*S.K) = S.low x/2 := by unfold Stage.low; field_simp; ring
  unfold graph
  rw [he]
  obtain ⟨h₁,h₂⟩ := W.center_compare h
  constructor <;> linarith [W.reduced (W.range h)]

theorem enclosed (h : Near S x) (ht : t ∈ Icc (W.graph x) S.T) : G.good t x := by
  have hu := W.range h
  have hp := W.pos _ hu.1
  have hm := W.reduced hu
  obtain ⟨h1,h2⟩ := abs_le.mp (W.approx h)
  by_cases hf : S.f x < t
  · exact G.here ⟨(S.f_nonneg x).trans_lt hf,ht.2⟩ (S.interior hf ht.2)
  have hs : W.center x + W.w (W.center x) ≤ S.T := by linarith [hu.2]
  have hd := S.interior (show S.f x < W.center x + W.w (W.center x) by linarith) hs
  apply (W.room _ hu).thick x hd
  have hle := ht.1
  unfold graph at hle
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
