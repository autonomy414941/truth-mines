module

public import TruthMines.Results.VacuumPastContinuation.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Optical distance in transported spatial labels -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

namespace Travel

/-- Squared norm for the time dependent optical metric. -/
structure Optics where
  F : ℝ → Space → Space → ℝ
  smooth : ∀ t : ℝ, 0 < t → ∀ x v : Space,
    ContDiffAt ℝ ∞ (fun p : ℝ × Space × Space => F p.1 p.2.1 p.2.2) (t,x,v)
  scale : ∀ t : ℝ, 0 < t → ∀ x v : Space, ∀ d : ℝ, F t x (d • v) = d^2 * F t x v
  combine : ∀ t : ℝ, 0 < t → ∀ x v w : Space,
    F t x v ≤ 1 → F t x w ≤ 1 →
    ∀ d e : ℝ, 0 ≤ d → 0 ≤ e → d+e ≤ 1 → F t x (d • v + e • w) ≤ d+e

variable (O : Optics)

theorem Optics.zero {s : ℝ} (hs : 0 < s) (x : Space) : O.F s x 0 = 0 := by
  simpa only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] using O.scale s hs x 0 0

def Run (a t : ℝ) (v : ℝ → Space) : Prop :=
  Control a t v ∧ ∀ s ∈ Icc a t, O.F s (walk a v s) (v s) ≤ 1

def Hits (a t : ℝ) (x : Space) : Prop :=
  ∃ v, Run O a t v ∧ walk a v t = x

def FromTip (t : ℝ) (x : Space) : Prop :=
  ∀ᶠ a in 𝓝[>] (0 : ℝ), Hits O a t x

/-- On a short terminal interval the time integral of the spatial Lipschitz
cost is small. The radius on which the estimate is valid can collapse at
any rate as the starting time tends to zero. -/
structure Stage (O : Optics) where
  T : ℝ
  pos : 0 < T
  K : ℝ
  large : 1 ≤ K
  cost : ℝ → ℝ
  cts : ContinuousOn cost (Ioc 0 T)
  nn : ∀ r ∈ Ioc (0 : ℝ) T, 0 ≤ cost r
  small : ∀ a t, 0 < a → a ≤ t → t ≤ T → 32 * K^3 * (∫ r in a..t, cost r) ≤ 1
  D : ℝ → Space → Prop
  past : ∀ a t v, 0 < a → t ≤ T → Run O a t v → D t (walk a v t)
  fast : ∀ r ∈ Ioc (0 : ℝ) T, ∀ x, D r x → ∀ v, O.F r x v ≤ 1 → ‖v‖ ≤ K
  slow : ∀ r ∈ Ioc (0 : ℝ) T, ∀ x, D r x → ∀ v, K * ‖v‖ ≤ 1 → O.F r x v ≤ 1
  collar : ∀ a, 0 < a → a ≤ T → ∃ δ : ℝ, 0 < δ ∧
    ∀ r ∈ Icc a T, ∀ x, D r x → ∀ y, ‖y-x‖ < δ → ∀ w : Space, ‖w‖ ≤ K →
      O.F r y w ≤ O.F r x w + cost r * ‖y-x‖

variable {O} (S : Stage O) {a s t : ℝ} {v : ℝ → Space} {x : Space}

theorem Stage.kpos : 0 < S.K := zero_lt_one.trans_le S.large

theorem Run.short (hv : Run O a t v) (hs : s ∈ Icc a t) : Run O a s v :=
  ⟨hv.1.short hs,fun r hr => hv.2 r ⟨hr.1,hr.2.trans hs.2⟩⟩

theorem Run.slow (hv : Run O a t v) (ha : 0 < a) (ht : t ≤ S.T) (s) (hs : s ∈ Icc a t) :
    ‖v s‖ ≤ S.K :=
  S.fast s ⟨ha.trans_le hs.1,hs.2.trans ht⟩ _ (S.past a s _ ha (hs.2.trans ht) (hv.short hs))
    _ (hv.2 s hs)

theorem Hits.le (h : Hits O a t x) : a ≤ t := h.choose_spec.1.1.le

theorem Hits.far (h : Hits O a t x) (ha : 0 < a) (ht : t ≤ S.T) :
    ‖x‖ ≤ S.K * (t-a) := by
  obtain ⟨v,hv,rfl⟩ := h
  exact hv.1.distance_zero (hv.slow S ha ht) (right_mem_Icc.mpr hv.1.le)

theorem FromTip.start (h : FromTip O t x) : ∃ a, 0 < a ∧ Hits O a t x := by
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  exact (hp.and h).exists

theorem FromTip.far (h : FromTip O t x) (ht : t ≤ S.T) : ‖x‖ < S.K * t := by
  obtain ⟨a,ha,h⟩ := h.start
  exact (h.far S ha ht).trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ ha) S.kpos)

theorem FromTip.mem (h : FromTip O t x) (ht : t ≤ S.T) : S.D t x := by
  obtain ⟨a,ha,v,hv,rfl⟩ := h.start
  exact S.past a t v ha ht hv

theorem idle {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) : Hits O a t 0 := by
  refine ⟨_, ⟨stationary ht, ?_⟩, stationary_pos _ _⟩
  intro s hs
  rw [O.zero (ha.trans_le hs.1)]
  exact zero_le_one

end Travel

end TruthMines.Results.VacuumPastContinuation
