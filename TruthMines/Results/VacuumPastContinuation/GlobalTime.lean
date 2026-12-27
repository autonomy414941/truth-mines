module

public import TruthMines.Results.VacuumPastContinuation.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict growth of the splitting time on causal segments -/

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
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.increasing {p q : X} (h : reaches P p q) : c p 0 < c q 0 := by
  obtain ⟨a,b,γ,hab,hγ,rfl,rfl⟩ := (reaches_iff P H.marked).mp h
  obtain ⟨⟨K,hK⟩,hv⟩ := compatible_chart_props_of_isFutureCausalSegment
    (asDevelopment P H.marked) ((compatible_iff P).mp H.ok) hγ le_rfl hab.le le_rfl
    (fun t _ => H.source (γ t))
  obtain ⟨hi,he⟩ := (lipschitzOnWith_spacetimePt4_ftc hab.le hK).2 0
  let f := deriv (fun s => c (γ s) 0)
  have hp : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < f t := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [hv] with t ht hm
    exact (H.oriented (c.map_source (H.source (γ t))) (ht hm).1).mp (ht hm).2
  have hn := hp.mono fun t ht => ht.le
  have hnz : (∫ t in Ioc a b, f t) ≠ 0 := by
    intro hz
    have hh := (integral_eq_zero_iff_of_nonneg_ae hn hi.1).mp hz
    have h0 : ∀ᵐ t ∂volume.restrict (Ioc a b), False := by
      filter_upwards [hp,hh] with t h₁ h₂ using h₁.ne' h₂
    have hvol : volume (Ioc a b) = 0 := by
      simpa [Measure.restrict_apply_univ] using ae_iff.mp h0
    rw [Real.volume_Ioc] at hvol
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol
  apply sub_pos.mp
  change 0 < (c ∘ γ) b 0 - (c ∘ γ) a 0
  rw [← he, intervalIntegral.integral_of_le hab.le]
  exact lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm hnz)

end Geometry

end TruthMines.Results.VacuumPastContinuation
