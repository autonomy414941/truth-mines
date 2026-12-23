module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.ProductMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.FutureObservables
public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Geometry

/-!
# Finite-range gauge-invariant observables are uniformly dense

For a compact gauge group, a continuous gauge-invariant observable on the infinite lattice is
a uniform limit of continuous gauge-invariant observables of finitely many links
(`exists_finite_range_futureObservable`). The approximants integrate the remaining links
against product Haar measure, which preserves gauge invariance exactly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory

/-- A function depending on each of two coordinate sets depends on their intersection. -/
theorem dependsOn_inter {ι X Y : Type*} {F : (ι → X) → Y} {s t : Set ι}
    (hs : DependsOn F s) (ht : DependsOn F t) : DependsOn F (s ∩ t) := by
  classical
  intro x y hxy
  calc
    F x = F (s.piecewise x y) := hs fun i hi => (Set.piecewise_eq_of_mem s x y hi).symm
    _ = F y := ht fun i hi => by
      by_cases his : i ∈ s
      · rw [Set.piecewise_eq_of_mem s x y his]
        exact hxy i ⟨his, hi⟩
      · exact Set.piecewise_eq_of_notMem s x y his

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν]

/-- Integrate all links outside `S` against the product of `ν`. -/
def localAverage (S : Finset LinkZ4) (F : LinkField G → ℂ) (u : LinkField G) : ℂ :=
  ∫ v, F (S.piecewise u v) ∂(Measure.infinitePi fun _ : LinkZ4 => ν)

omit [Group G] [IsTopologicalGroup G] in
theorem continuous_localAverage (S : Finset LinkZ4) {F : LinkField G → ℂ} (hF : Continuous F) :
    Continuous (localAverage ν S F) := by
  have hpw : Continuous fun p : LinkField G × LinkField G => S.piecewise p.1 p.2 := by
    refine continuous_pi fun e => ?_
    by_cases he : e ∈ S
    · simp only [Finset.piecewise_eq_of_mem S _ _ he]
      exact (continuous_apply e).comp continuous_fst
    · simp only [Finset.piecewise_eq_of_notMem S _ _ he]
      exact (continuous_apply e).comp continuous_snd
  have h := continuous_parametric_integral_of_continuous
    (μ := Measure.infinitePi fun _ : LinkZ4 => ν)
    (f := fun u v : LinkField G => F (S.piecewise u v)) (hF.comp hpw) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace.MetrizableSpace G] [BorelSpace G] [IsProbabilityMeasure ν] in
theorem dependsOn_localAverage (S : Finset LinkZ4) (F : LinkField G → ℂ) :
    DependsOn (localAverage ν S F) S := by
  intro u u' h
  have hpw (v : LinkField G) : S.piecewise u v = S.piecewise u' v := by
    funext e
    by_cases he : e ∈ S
    · rw [Finset.piecewise_eq_of_mem S _ _ he, Finset.piecewise_eq_of_mem S _ _ he]
      exact h e he
    · rw [Finset.piecewise_eq_of_notMem S _ _ he, Finset.piecewise_eq_of_notMem S _ _ he]
  simp only [localAverage, hpw]

/-- Averaging over the outer links with a bi-invariant law preserves gauge invariance. -/
theorem gaugeInvariant_localAverage [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (S : Finset LinkZ4) {F : LinkField G → ℂ} (hc : Continuous F) (hF : GaugeInvariant F) :
    GaugeInvariant (localAverage ν S F) := by
  intro g u
  let P := Measure.infinitePi fun _ : LinkZ4 => ν
  have hmap : P.map (gaugeTransformZ4 g) = P := by
    have h := Measure.infinitePi_map_pi (μ := fun _ : LinkZ4 => ν)
      (f := fun (e : LinkZ4) (a : G) => g e.1 * a * (g (shiftSiteZ4 e.1 e.2))⁻¹)
      (fun e => ((continuous_const.mul continuous_id).mul continuous_const).measurable)
    refine h.trans (congrArg Measure.infinitePi (funext fun e => ?_))
    have hcomp : (fun a : G => g e.1 * a * (g (shiftSiteZ4 e.1 e.2))⁻¹) =
        (fun a => a * (g (shiftSiteZ4 e.1 e.2))⁻¹) ∘ fun a => g e.1 * a := rfl
    rw [hcomp, ← Measure.map_map (continuous_mul_const _).measurable
      (continuous_const_mul _).measurable, map_mul_left_eq_self, map_mul_right_eq_self]
  have hgauge : Continuous (gaugeTransformZ4 g : LinkField G → LinkField G) :=
    continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const
  have hpw : Continuous fun v : LinkField G => S.piecewise (gaugeTransformZ4 g u) v := by
    refine continuous_pi fun e => ?_
    by_cases he : e ∈ S
    · simpa only [Finset.piecewise_eq_of_mem S _ _ he] using continuous_const
    · simpa only [Finset.piecewise_eq_of_notMem S _ _ he] using continuous_apply e
  have hcomm (v : LinkField G) : S.piecewise (gaugeTransformZ4 g u) (gaugeTransformZ4 g v) =
      gaugeTransformZ4 g (S.piecewise u v) := by
    funext e
    by_cases he : e ∈ S
    · simp only [gaugeTransformZ4, Finset.piecewise_eq_of_mem S _ _ he]
    · simp only [gaugeTransformZ4, Finset.piecewise_eq_of_notMem S _ _ he]
  change ∫ v, F (S.piecewise (gaugeTransformZ4 g u) v) ∂P = ∫ v, F (S.piecewise u v) ∂P
  calc
    _ = ∫ v, F (S.piecewise (gaugeTransformZ4 g u) v) ∂(P.map (gaugeTransformZ4 g)) := by rw [hmap]
    _ = ∫ v, F (S.piecewise (gaugeTransformZ4 g u) (gaugeTransformZ4 g v)) ∂P :=
      integral_map hgauge.aemeasurable (hc.comp hpw).aestronglyMeasurable
    _ = _ := by simp only [hcomm, hF g]

/-- **Uniform density of finite-range gauge-invariant observables.** Every continuous
gauge-invariant observable of a bounded positive time window is, up to any uniform error, a
gauge-invariant observable depending on finitely many links, all with nonnegative base time. -/
theorem exists_finite_range_futureObservable [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (F : futureObservables G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F' : futureObservables G,
      (∃ S : Finset LinkZ4, (∀ e ∈ S, 0 ≤ e.1 0) ∧ DependsOn F'.val S) ∧
        ∀ u, ‖F.val u - F'.val u‖ ≤ ε := by
  obtain ⟨S, hS⟩ := LocalWilson.finite_control F.val hε
  obtain ⟨hinv, b, hb⟩ := F.property
  have hwin : DependsOnWindow 0 b (localAverage ν S F.val) := by
    intro u v huv
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => hb _ _ fun e h0 h1 => ?_)
    by_cases he : e ∈ S
    · rw [Finset.piecewise_eq_of_mem S _ _ he, Finset.piecewise_eq_of_mem S _ _ he]
      exact huv e h0 h1
    · rw [Finset.piecewise_eq_of_notMem S _ _ he, Finset.piecewise_eq_of_notMem S _ _ he]
  let F' : futureObservables G :=
    ⟨⟨localAverage ν S F.val, continuous_localAverage ν S F.val.continuous⟩,
      gaugeInvariant_localAverage ν S F.val.continuous hinv, b, hwin⟩
  refine ⟨F', ⟨S.filter fun e => 0 ≤ e.1 0, fun e he => (Finset.mem_filter.mp he).2, ?_⟩,
    fun u => ?_⟩
  · have hpos : DependsOn (localAverage ν S F.val) {e : LinkZ4 | 0 ≤ e.1 0} :=
      fun u v huv => hwin u v fun e h0 _ => huv e h0
    refine (dependsOn_inter (dependsOn_localAverage ν S F.val) hpos).mono ?_
    rintro e ⟨h1, h2⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h1, h2⟩)
  · let P := Measure.infinitePi fun _ : LinkZ4 => ν
    have hpw : Continuous fun v : LinkField G => S.piecewise u v := by
      refine continuous_pi fun e => ?_
      by_cases he : e ∈ S
      · simpa only [Finset.piecewise_eq_of_mem S _ _ he] using continuous_const
      · simpa only [Finset.piecewise_eq_of_notMem S _ _ he] using continuous_apply e
    have hi : Integrable (fun v => F.val (S.piecewise u v)) P :=
      (F.val.continuous.comp hpw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : F.val u - F'.val u = ∫ v, (F.val u - F.val (S.piecewise u v)) ∂P := by
      rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
      rfl
    rw [hsub]
    refine (norm_integral_le_of_norm_le_const (C := ε)
      (Filter.Eventually.of_forall fun v => ?_)).trans (by simp)
    exact (hS u _ fun e he => (Finset.piecewise_eq_of_mem S _ _ he).symm).le

end TruthMines.Core.MeasureTheory.GaugeTheory
