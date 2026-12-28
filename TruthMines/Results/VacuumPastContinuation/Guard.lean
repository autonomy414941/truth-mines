module

public import TruthMines.Results.VacuumPastContinuation.TravelInequality
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control on finite time strips -/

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

variable {O : Optics} (S : Stage O) {a b t s : ℝ} {v : ℝ → Space} {x y e : Space}

/-- An admissible pointwise estimate may be transported a short distance
in time on compact strips, with no uniform strip width required. -/
structure Guard (S : Stage O) where
  good : ℝ → Space → Prop
  fast : ∀ t x, good t x → ∀ v, O.F t x v ≤ 1 → ‖v‖ ≤ S.K
  reach : ∀ a, 0 < a → a ≤ S.T → ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ Icc a S.T, ∀ x, S.D t x → ∀ s, |s-t| ≤ δ → good s x

theorem Guard.here {S : Stage O} (G : Guard S) (ht : t ∈ Ioc 0 S.T)
    (hx : S.D t x) : G.good t x := by
  obtain ⟨δ,hδ,h⟩ := G.reach t ht.1 ht.2
  exact h t (left_mem_Icc.mpr ht.2) x hx t (by simpa using hδ.le)

theorem Optics.lipschitz (O : Optics) {a b : ℝ} (ha : 0 < a) (X K : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    ∀ x : Space, ‖x‖ ≤ X → ∀ y : Space, ‖y‖ ≤ X → ∀ v : Space, ‖v‖ ≤ K →
      |O.F s x v - O.F t y v| ≤ L * max |s-t| ‖x-y‖ := by
  let Z := Metric.closedBall (0 : Space)
  let C := Icc a b ×ˢ (Z X ×ˢ Z K)
  let f (p : ℝ × Space × Space) := O.F p.1 p.2.1 p.2.2
  have hf : ContDiffOn ℝ 1 f C := by
    intro p hp
    exact ((O.smooth p.1 (ha.trans_le hp.1.1) p.2.1 p.2.2).of_le (by simp)).contDiffWithinAt
  have hv : Convex ℝ C := (convex_Icc a b).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have hc : IsCompact C := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨L,hL⟩ := hf.exists_lipschitzOnWith (by simp) hv hc
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro s hs t ht x hx y hy v h
  have h0 (r) (z : Space) (hz : ‖z‖ ≤ r) : z ∈ Z r := Metric.mem_closedBall.mpr (by simpa)
  have hh := hL.dist_le_mul (x := (s,x,v)) (y := (t,y,v)) ⟨hs,h0 X x hx,h0 K v h⟩
    ⟨ht,h0 X y hy,h0 K v h⟩
  rw [Real.dist_eq,Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,
    Real.dist_eq,dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (le_max_of_le_right (norm_nonneg _)))

end Travel

end TruthMines.Results.VacuumPastContinuation
