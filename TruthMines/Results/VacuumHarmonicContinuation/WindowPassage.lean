module

public import TruthMines.Results.VacuumHarmonicContinuation.InnerRates
public import TruthMines.Results.VacuumCumulativeContinuation.Bridge
import TruthMines.Results.VacuumShrinkingEndContinuation.MaximalityTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the analytic estimate to the atlas and maximal development -/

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

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X}
  {R Λ : ℝ} {Φ : V → X}

theorem window_patch (h : cauchy P S₀) (hr : 0 < R) (hl : 2 ≤ Λ) (W : Window P S₀ R Λ Φ)
    (hm : Margin (form P Φ) R Λ)
    (hw : ∃ U : Set V, IsOpen U ∧ outer R ⊆ U ∧ U ⊆ W.chart.target ∧
      waveTime (form P Φ) U) : ∃ U, Patch (form P Φ) U R Λ := by
  obtain ⟨U,hu,hi,ht,hw⟩ := hw
  let W' := W.toCone h
  let O := windowAdmOpen4 W'
  have hg : Region (form P Φ) O := window_region _ W'
  have hs : U ∩ O ⊆ O := inter_subset_right
  refine ⟨U ∩ O,⟨hu.inter hg.domain,hg.vacuum.mono_set hs,
    fun i j => (hg.smooth i j).mono hs,fun i j => (hg.axes i j).mono hs,
    fun p hp => hg.ortho p hp.2⟩,fun p hp => hw p hp.1,hr,hl,?_,hm⟩
  exact fun p hp => ⟨hi hp,ht (hi hp),hm.positive p hp⟩

theorem Data.total_control {g : Sym2Field4} {U : Set V} {f : ℝ → ℝ}
    (b : Data g U R Λ f) (hc : Closes g R)
    (h : ∀ t ∈ times R, ContinuousOn (high g) (Icc (-R) t)) :
    ∃ M : ℝ, ∀ t ∈ times R, (∫ s in (-R)..t, high g s) ≤ M := by
  obtain ⟨C,hC⟩ := b.bounds
  obtain ⟨A,ha⟩ := b.uniform_scale hc
  let D := 8*Λ*C*A
  have hd : 0 ≤ D := by
    have := b.pos
    have := hC.pos
    have := zero_le_one.trans ha.1
    unfold D
    positivity
  exact ⟨D * (R^(-3/4+1:ℝ)/(-3/4+1)),fun t ht =>
    rate_integral ht hd (h t ht) (fun _ hs => hC.inner_high b.toPatch ha (in_times ht hs))⟩

theorem cumulative_bound {U : Set V} {f : ℝ → ℝ} {ε : ℝ}
    (h : cauchy P S₀) (W : Window P S₀ R Λ Φ)
    (b : Data (form P Φ) U R Λ f) (hc : Closes (form P Φ) R) (he : 0 < ε) :
    smallGrowth (form P Φ) R ε := by
  let D := asDevelopment P h
  have hd : form P Φ = D.pullbackMetric Φ := rfl
  rw [hd] at b hc
  have hv (t : ℝ) (ht : t ∈ times R) :
      ContinuousOn (high (D.pullbackMetric Φ)) (Icc (-R) t) :=
    VacuumCumulativeContinuation.high_cont (W.toCone h) ht
  obtain ⟨M,hM⟩ := b.total_control hc hv
  refine ⟨M,fun a hat => ?_⟩
  rw [peak_eq h]
  have ht : -a ∈ times R := ⟨neg_le_neg hat.2,neg_lt_zero.mpr hat.1⟩
  have hn := mul_nonneg he.le (Real.log_nonneg ((le_div_iff₀ hat.1).mpr
    (by simpa using hat.2 : 1*a ≤ R)))
  exact (hM _ ht).trans (le_add_of_nonneg_right hn)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
