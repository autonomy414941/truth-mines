module

public import TruthMines.Results.VacuumPastContinuation.EdgeDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformly bounded cumulative normal deformation on terminal intervals -/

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

open TruthMines.Results.VacuumCurvatureContinuation.Radial
open TruthMines.Results.VacuumCumulativeContinuation

namespace Edge

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c) {q : V}

def envelope (s : ℝ) := E.ceiling * (E.A s + 1)

theorem envelope_int : IntervalIntegrable E.envelope volume 0 1 :=
  (E.int.add (intervalIntegrable_const (c := (1 : ℝ)))).const_mul _

theorem envelope_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] E.envelope :=
  (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs =>
    mul_nonneg E.ceiling_nn (add_nonneg (E.nn s hs) zero_le_one))

theorem envelope_cont {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) E.R) :
    ContinuousOn (fun t => E.envelope (-t)) (Icc (-E.R) (-a)) := by
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-E.R) (-a)) (Ioc (0 : ℝ) 1) := by
    intro t ht
    exact ⟨ha.1.trans_le (by linarith [ht.2]),(neg_le.mp ht.1).trans E.short.le⟩
  exact continuousOn_const.mul ((E.cont.comp continuous_neg.continuousOn hm).add
    continuousOn_const)

theorem reverse_budget {a R : ℝ} {f g : ℝ → ℝ} (ha : a ∈ Ioc (0 : ℝ) R)
    (hr : R < 1) (hf : ContinuousOn f (Icc (-R) (-a)))
    (hg : ContinuousOn (fun t => g (-t)) (Icc (-R) (-a)))
    (h : ∀ t ∈ Icc (-R) (-a), f t ≤ g (-t))
    (hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] g) (hi : IntervalIntegrable g volume 0 1) :
    (∫ t in (-R)..(-a), f t) ≤ ∫ t in (0 : ℝ)..1, g t := by
  have ht := neg_le_neg ha.2
  refine (intervalIntegral.integral_mono_on ht (hf.intervalIntegrable_of_Icc ht)
    (hg.intervalIntegrable_of_Icc ht) h).trans ?_
  rw [intervalIntegral.integral_comp_neg g,neg_neg,neg_neg]
  exact intervalIntegral.integral_mono_interval ha.1.le ha.2 hr.le hn hi

theorem budget {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) E.R) :
    (∫ t in (-E.R)..(-a), high E.metric t) ≤ ∫ t in (0 : ℝ)..1, E.envelope t := by
  have ht : -a ∈ times E.R := ⟨neg_le_neg ha.2,neg_lt_zero.mpr ha.1⟩
  refine reverse_budget ha E.short ?_ (E.envelope_cont ha)
    (fun _ hs => E.slice_bound (in_past ht hs)) E.envelope_nn E.envelope_int
  have he : E.metric = (asDevelopment P E.slice.marked).pullbackMetric E.lift := rfl
  rw [he]
  exact high_cont (E.window.toCone E.slice.marked) ht

theorem growth {ε : ℝ} (he : 0 < ε) : smallGrowth E.metric E.R ε := by
  refine ⟨∫ t in (0 : ℝ)..1, E.envelope t, fun a ha => ?_⟩
  have h := Real.log_nonneg ((one_le_div ha.1).mpr ha.2)
  change (∫ t in (-E.R)..(-a), peak (form P E.lift) t) ≤ _
  rw [peak_eq E.slice.marked]
  exact (E.budget ha).trans (le_add_of_nonneg_right (mul_nonneg he.le h))

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
