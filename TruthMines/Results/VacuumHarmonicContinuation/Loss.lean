module

public import TruthMines.Results.VacuumHarmonicContinuation.CausalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The loss rate used in the weighted energies -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

structure Data (g : Sym2Field4) (U : Set V) (R Λ : ℝ) (f : ℝ → ℝ)
    : Prop extends Patch g U R Λ where
  loss : Past.Rate (-R) f
  trace : ∀ p ∈ outer R, mag g 2 p ≤ 4 * (normalTrace g p + f (p 0))
  causal_gap : ∀ p ∈ outer R, ∀ v : Direction, causal (g p) v →
    mag g 2 p * v 0 ≤ gapK Λ * (slope v (logN g) p + f (p 0) * v 0)

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ : ℝ} {f : ℝ → ℝ}

theorem from_root (b : Patch g U R Λ) (h : integrated g R) :
    ∃ f, Data g U R Λ f := by
  obtain ⟨r,hr,hn,⟨C,hC⟩,hb⟩ := h
  have hk : 0 ≤ gapK Λ := le_trans (by norm_num) b.gap_big
  refine ⟨fun t => gapK Λ * r t, b, ⟨neg_neg_of_pos b.positive,continuousOn_const.mul hr,
    fun t ht => mul_nonneg hk (hn t ht),gapK Λ*C,?_⟩,?_,?_⟩
  · intro t ht
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC t ht) hk
  · exact fun p hp => b.gap_trace hp (hn _ ⟨hp.1,hp.2.1⟩) (hb p hp)
  exact fun p hp _ hv => b.gap_causal hp (hn _ ⟨hp.1,hp.2.1⟩) (hb p hp) hv

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
