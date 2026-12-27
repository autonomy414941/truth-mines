module

public import TruthMines.Results.VacuumCumulativeContinuation.LateAnchor
public import TruthMines.Results.VacuumCumulativeContinuation.Anchor
public import TruthMines.Results.VacuumCumulativeContinuation.Tip
public import TruthMines.Results.VacuumCumulativeContinuation.OutflowCollar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # First moment continuation, including an exactly null lateral face -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

theorem collar_budget {Ψ : V → M} {L ε : ℝ}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (W' : ShrinkingVacuumEndWindow4 dev R L Ψ)
    (hh : ∀ t ∈ times R, windowDeformationMax4 dev Ψ t ≤ windowDeformationMax4 dev Φ t + 1)
    (hb : LogBudget (dev.pullbackMetric Φ) R ε) :
    LogBudget (dev.pullbackMetric Ψ) R ε := by
  obtain ⟨C,hc⟩ := hb
  refine ⟨C+R,fun t ht => ?_⟩
  let g := dev.pullbackMetric Φ
  let f := dev.pullbackMetric Ψ
  have h₁ : IntervalIntegrable (high f) volume (-R) t :=
    (high_cont W' ht).intervalIntegrable_of_Icc ht.1
  have h₂ : IntervalIntegrable (high g) volume (-R) t :=
    (high_cont W ht).intervalIntegrable_of_Icc ht.1
  have hi : spent f R t ≤ ∫ s in (-R)..t, high g s + 1 :=
    intervalIntegral.integral_mono_on ht.1 h₁ (h₂.add intervalIntegrable_const)
      (fun _ hs => hh _ (in_past ht hs))
  rw [intervalIntegral.integral_add h₂ intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at hi
  have he : spent f R t ≤ spent g R t + (t- -R)*1 := hi
  have ht' : spent g R t ≤ C+ε*Real.log (R/(-t)) := hc t ht
  change spent f R t ≤ _
  linarith only [he,ht',ht.2]

theorem make_anchor (hR : 0 < R) (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hb : LogBudget (dev.pullbackMetric Φ) R (threshold Λ)) :
    Nonempty (NormalGeodesicAnchorData4 dev R Λ Φ W) := by
  obtain ⟨C,hC,hg⟩ := normal_growth hΛ W hb
  obtain ⟨A,_,ha⟩ := top_three hR hΛ W hb
  refine anchor_of_bounds dev hR hΛ W (hC.trans (le_max_left C A))
    (fun u v hu huv hv => (hg u v hu huv hv).trans ?_) (late_anchor hR hΛ W hb)
    (fun t h₁ h₂ => (ha t ⟨h₁,h₂⟩).trans ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_nonneg hR.le (neg_nonneg.mpr hv.le)) _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (neg_nonneg.mpr h₂.le) _)

theorem endpoint [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hmax : IsMaximalVacuumDevelopment4 dev)
    (hR : 0 < R) (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hb : LogBudget (dev.pullbackMetric Φ) R (threshold (4*Λ))) :
    ∃ p : M, ∀ O ∈ 𝓝 p, ∃ a : ℝ, 0 < a ∧
      ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O := by
  obtain ⟨Ψ,⟨W'⟩,hh,hc⟩ := strict_collar dev hR hΛ W
  have hl : 2 ≤ 4*Λ := by linarith
  have hb' := collar_budget W W'.toShrinkingVacuumEndWindow4 hh hb
  obtain ⟨A⟩ := make_anchor hR hl W'.toShrinkingVacuumEndWindow4 hb'
  obtain ⟨p,hp⟩ := tip_of_anchor dev hmax hR hl W' A
  exact ⟨p,hc p hp⟩

end TruthMines.Results.VacuumCumulativeContinuation
