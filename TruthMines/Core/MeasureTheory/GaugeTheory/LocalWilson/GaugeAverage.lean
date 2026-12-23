module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Average
import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphHaar
import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarProbability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Projecting an insertion to a gauge-invariant future window

The response argument uses test functions before imposing gauge invariance.
We average over the full compact group of vertex changes and restrict to the
selected window. For observations already supported there, this is just the
gauge average. It intertwines the incident-weight integral at an interior edge.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson

open _root_.MeasureTheory
open scoped Matrix

variable {N : ℕ}

private def allSites (N : ℕ) : TopologicalSpace.PositiveCompacts (SiteZ4 → SUN N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

private def gauges (N : ℕ) : Measure (SiteZ4 → SUN N) :=
  Measure.haarMeasure (allSites N)

private instance (N : ℕ) : IsProbabilityMeasure (gauges N) := ⟨Measure.haarMeasure_self⟩
private instance (N : ℕ) : Measure.IsHaarMeasure (gauges N) :=
  Measure.isHaarMeasure_haarMeasure (allSites N)
private instance (N : ℕ) : Measure.IsMulRightInvariant (gauges N) :=
  CompactHarmonic.compactProbability_isMulRightInvariant _

private theorem gauge_joint :
    Continuous fun p : (SiteZ4 → SUN N) × LinkField (SUN N) => gaugeTransformZ4 p.1 p.2 :=
  CompactGraph.continuous_edgeAction Prod.fst (fun e : LinkZ4 => shiftSiteZ4 e.1 e.2)

private theorem gauge_mul (g h : SiteZ4 → SUN N) (u : LinkField (SUN N)) :
    gaugeTransformZ4 (g*h) u = gaugeTransformZ4 g (gaugeTransformZ4 h u) :=
  CompactGraph.edgeAction_mul Prod.fst (fun e : LinkZ4 => shiftSiteZ4 e.1 e.2) g h u

private def clip (b : ℕ) (u : LinkField (SUN N)) : LinkField (SUN N) :=
  fun a => if 0 ≤ a.1 0 ∧ a.1 0 ≤ b then u a else 1

private theorem continuous_clip (b : ℕ) : Continuous (clip (N := N) b) := by
  refine continuous_pi fun a => ?_
  unfold clip
  split
  · exact continuous_apply a
  · exact continuous_const

private theorem continuous_orbit (u : LinkField (SUN N)) :
    Continuous fun g => gaugeTransformZ4 g u :=
  gauge_joint.comp (continuous_id.prodMk continuous_const)

private theorem orbit_integrable (b : ℕ) (F : C(LinkField (SUN N), ℂ)) (u : LinkField (SUN N)) :
    Integrable (fun g => F (clip b (gaugeTransformZ4 g u))) (gauges N) :=
  (F.continuous.comp ((continuous_clip b).comp
    (continuous_orbit u))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A sup-norm contraction onto the gauge-invariant observables of [0,b]. -/
@[no_expose] def projectWindow (b : ℕ) : C(LinkField (SUN N), ℂ) →ₗ[ℂ] futureObservables (SUN N) where
  toFun F := by
    refine ⟨⟨fun u => ∫ g, F (clip b (gaugeTransformZ4 g u)) ∂gauges N, ?_⟩, ?_, b, ?_⟩
    · apply continuous_average
      exact F.continuous.comp ((continuous_clip b).comp (gauge_joint.comp continuous_swap))
    · intro h u
      simp only [ContinuousMap.coe_mk, ← gauge_mul]
      exact integral_mul_right_eq_self (fun g => F (clip b (gaugeTransformZ4 g u))) h
    · intro u v huv
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      apply congrArg F
      funext a
      simp only [clip]
      split
      · rename_i h
        simp only [gaugeTransformZ4, huv a h.1 h.2]
      · rfl
  map_add' F G := by
    apply Subtype.ext
    ext u
    exact integral_add (orbit_integrable b F u) (orbit_integrable b G u)
  map_smul' c F := by
    apply Subtype.ext
    ext u
    exact integral_smul c (fun g => F (clip b (gaugeTransformZ4 g u)))

theorem projectWindow_bound (b : ℕ) (F : C(LinkField (SUN N), ℂ)) :
    ‖(projectWindow b F).val‖ ≤ ‖F‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u => ?_
  have h := norm_integral_le_of_norm_le_const (μ := gauges N)
    (f := fun g => F (clip b (gaugeTransformZ4 g u)))
    (Filter.Eventually.of_forall fun _ => F.norm_coe_le_norm _)
  simpa only [probReal_univ, mul_one] using! h

private theorem projectWindow_apply {b : ℕ} {F : C(LinkField (SUN N), ℂ)}
    (hf : DependsOnWindow 0 b F) (u : LinkField (SUN N)) :
    (projectWindow b F).val u = ∫ g, F (gaugeTransformZ4 g u) ∂gauges N := by
  change (∫ g, F (clip b (gaugeTransformZ4 g u)) ∂gauges N) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => hf _ _ ?_)
  exact fun a ha ha' => ite_eq_left ⟨ha, ha'⟩

theorem projectWindow_fixed {b : ℕ} {F : futureObservables (SUN N)}
    (hf : DependsOnWindow 0 b F.val) : projectWindow b F.val = F := by
  apply Subtype.ext
  ext u
  rw [projectWindow_apply hf]
  have h : ∀ g u, F.val (gaugeTransformZ4 g u) = F.val u := F.property.1
  simp [h]

theorem projectWindow_later {b : ℕ} {F : C(LinkField (SUN N), ℂ)}
    (hf : DependsOnWindow 1 b F) : DependsOnWindow 1 b (projectWindow b F).val := by
  intro u v huv
  have h := hf.enlarge (show (0 : ℤ) ≤ 1 by decide) le_rfl
  rw [projectWindow_apply h, projectWindow_apply h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => hf _ _ ?_)
  intro a ha ha'
  simp only [gaugeTransformZ4, huv a ha ha']

namespace Edge

variable (e : Edge) (W : C(LinkField (SUN N), ℂ)) (hn : ∀ ω, W ω ≠ 0)

private theorem window_resample {b : ℕ} (hw : DependsOnWindow 0 b W)
    {F : C(LinkField (SUN N), ℂ)} (hf : DependsOnWindow 0 b F) :
    DependsOnWindow 0 b (e.resample W hn F) := by
  intro u v huv
  simp only [resample, ContinuousMap.coe_mk, hw u v huv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have h : ∀ a : LinkZ4, 0 ≤ a.1 0 → a.1 0 ≤ b →
      Function.update u e.upper z a = Function.update v e.upper z a := by
    intro a ha ha'
    by_cases he : a = e.upper
    · subst a
      simp
    · simp only [Function.update_of_ne he, huv a ha ha']
  exact congrArg₂ (· * ·) (hw _ _ h) (hf _ _ h)

private theorem gauge_update (g : SiteZ4 → SUN N) (u : LinkField (SUN N)) (z : SUN N) :
    Function.update (gaugeTransformZ4 g u) e.upper
      (g e.upper.1 * z * (g (shiftSiteZ4 e.upper.1 e.upper.2))⁻¹) =
      gaugeTransformZ4 g (Function.update u e.upper z) := by
  funext a
  by_cases he : a = e.upper
  · subst a
    simp [gaugeTransformZ4]
  · simp [gaugeTransformZ4, Function.update_of_ne he]

private theorem translated_resample (hg : GaugeInvariant W) (F : C(LinkField (SUN N), ℂ))
    (g : SiteZ4 → SUN N) (u : LinkField (SUN N)) :
    e.resample W hn F (gaugeTransformZ4 g u) =
      (W u)⁻¹ * ∫ v, W (Function.update u e.upper v) *
        F (gaugeTransformZ4 g (Function.update u e.upper v)) ∂sunHaar N := by
  unfold GaugeInvariant at hg
  simp only [resample, ContinuousMap.coe_mk, hg]
  congr 1
  conv_lhs =>
    rw [← integral_mul_right_eq_self _ (g (shiftSiteZ4 e.upper.1 e.upper.2))⁻¹,
      ← integral_mul_left_eq_self _ (g e.upper.1)]
  simp only [gauge_update, hg]

/-- The averaging in `projectWindow` commutes with the single-link operation
on functions already supported in the indicated window. -/
theorem projectWindow_resample {b : ℕ} (hw : DependsOnWindow 0 b W) (hg : GaugeInvariant W)
    {F : C(LinkField (SUN N), ℂ)} (hf : DependsOnWindow 0 b F) :
    (projectWindow b (e.resample W hn F)).val = e.resample W hn (projectWindow b F).val := by
  ext u
  rw [projectWindow_apply (e.window_resample W hn hw hf)]
  simp_rw [e.translated_resample W hn hg]
  simp only [resample, ContinuousMap.coe_mk, projectWindow_apply hf]
  rw [integral_const_mul]
  congr 1
  have hcont : Continuous fun p : (SiteZ4 → SUN N) × SUN N =>
      W (Function.update u e.upper p.2) *
        F (gaugeTransformZ4 p.1 (Function.update u e.upper p.2)) := by
    have hu : Continuous fun p : (SiteZ4 → SUN N) × SUN N => Function.update u e.upper p.2 :=
      (continuous_update (A := fun _ => SUN N) e.upper).comp
        ((continuous_const (y := u)).prodMk continuous_snd)
    exact (W.continuous.comp hu).mul (F.continuous.comp
      (gauge_joint.comp (continuous_fst.prodMk hu)))
  rw [integral_integral_swap (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul]

end Edge

end TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
