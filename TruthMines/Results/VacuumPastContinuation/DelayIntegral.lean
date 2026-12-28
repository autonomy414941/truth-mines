module

public import TruthMines.Results.VacuumPastContinuation.LocalMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Integrability of the continuous majorant by a monotone change of variables -/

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
namespace Geometry

open scoped ENNReal

variable {f : ℝ → ℝ} (d : Delay f)

theorem Delay.mono : MonotoneOn d.u early := by
  have h (t) (ht : t ∈ early) := d.smooth _ (early_tail ht)
  exact monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    (fun _ ht => (h _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (h _ (interior_subset ht)).differentiableWithinAt)
    (fun _ ht => zero_le_one.trans (d.inc _ (early_tail (interior_subset ht))))

theorem Delay.shifted (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in early, g (d.u t)) ≤ ∫⁻ t in horizon, g t := by
  have hs : d.u '' early ⊆ horizon := (d.range.mono_left early_tail).image_subset
  refine le_trans ?_ (lintegral_mono_set hs)
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc
    (fun _ ht => (d.smooth _ (early_tail ht)).hasDerivAt.hasDerivWithinAt) d.mono]
  apply setLIntegral_mono' measurableSet_Ioc
  intro t ht
  have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv d.u t) := by
    simpa using ENNReal.ofReal_le_ofReal (d.inc _ (early_tail ht))
  exact le_mul_of_one_le_left (by simp) he

theorem Rising.majorant {g : ℝ → ℝ≥0∞} (hr : Rising f)
    (he : ∀ s ∈ horizon, ENNReal.ofReal (f s) = g s)
    (hn : ∀ s ∈ horizon, 0 ≤ f s) (hi : (∫⁻ s in horizon, g s) < ⊤) :
    ∃ A : ℝ → ℝ, ContinuousOn A horizon ∧ IntegrableOn A horizon ∧ ∀ t ∈ horizon, f t ≤ A t := by
  obtain ⟨w⟩ := hr.delay
  obtain ⟨A,hA,hL,hU⟩ := w.select hr
  refine ⟨A,hA,?_,hL⟩
  have h₁ : IntegrableOn A (Icc (1/4 : ℝ) 1) := (hA.mono
    (Icc_subset_Ioc_left (by norm_num : (0:ℝ)<1/4))).integrableOn_Icc
  rw [show horizon = early ∪ Icc (1/4 : ℝ) 1 from
    (Ioc_union_Icc_eq_Ioc (by norm_num) (by norm_num)).symm]
  refine integrableOn_union.mpr ⟨⟨(hA.mono early_horizon).aestronglyMeasurable
    measurableSet_Ioc,?_⟩,h₁⟩
  have hnn : 0 ≤ᵐ[volume.restrict early] A :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ ht =>
      (hn _ (early_horizon ht)).trans (hL _ (early_horizon ht)))
  apply (hasFiniteIntegral_iff_ofReal hnn).mpr
  have hb (t) (ht : t ∈ early) : ENNReal.ofReal (A t) ≤ g (w.u t) + ENNReal.ofReal 2 := by
    have hh := w.range (early_tail ht)
    refine (ENNReal.ofReal_le_ofReal (hU t ht)).trans_eq ?_
    rw [ENNReal.ofReal_add (hn _ hh) (by norm_num),he _ hh]
  apply (setLIntegral_mono' measurableSet_Ioc hb).trans_lt
  rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Ioc]
  exact ENNReal.add_lt_top.mpr ⟨(w.shifted g).trans_lt hi,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

end Geometry

end TruthMines.Results.VacuumPastContinuation
