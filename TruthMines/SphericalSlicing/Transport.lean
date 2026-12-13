module

public import TruthMines.SphericalSlicing.Gap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The dual one-Wasserstein distance

For a measurable observable with values in the closed unit ball we take
the supremum over ambient 1-Lipschitz tests. Pinning them at the origin
only fixes the additive constant.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E]

lemma unit_lipschitz_iff (f : E → ℝ) :
    LipschitzWith 1 f ↔ ∀ x y, |f x - f y| ≤ ‖x-y‖ := by
  simp only [lipschitzWith_iff_dist_le_mul, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]

abbrev Tests (E : Type*) [NormedAddCommGroup E] :=
  {f : C(E, ℝ) // f 0 = 0 ∧ LipschitzWith 1 f}

lemma tests_nonempty (E : Type*) [NormedAddCommGroup E] : Nonempty (Tests E) :=
  ⟨⟨0, rfl, (unit_lipschitz_iff _).mpr (by simp)⟩⟩

lemma test_bound (f : Tests E) (x : E) : |f.val x| ≤ ‖x‖ := by
  simpa only [f.property.1, sub_zero] using (unit_lipschitz_iff _).mp f.property.2 x 0

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Dual W₁ between the two laws of `X`, with the norm metric. -/
def transport (μ ν : Measure A) (X : A → E) :=
  ⨆ f : Tests E, |gap μ ν (fun x => f.val (X x))|

variable (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : A → E}

lemma bounded_tests (hx : ∀ x, ‖X x‖ ≤ 1) :
    BddAbove (range (fun f : Tests E => |gap μ ν (fun x => f.val (X x))|)) := by
  refine ⟨2*1, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact gap_bound μ ν (C := 1) (fun x => (test_bound f _).trans (hx x))

lemma le_transport (hx : ∀ x, ‖X x‖ ≤ 1) (f : Tests E) :
    |gap μ ν (fun x => f.val (X x))| ≤ transport μ ν X :=
  le_ciSup (bounded_tests μ ν hx) f

lemma transport_nonneg (hx : ∀ x, ‖X x‖ ≤ 1) : 0 ≤ transport μ ν X :=
  (abs_nonneg _).trans (le_transport μ ν hx (tests_nonempty E).some)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma transport_le {K : ℝ} (h : ∀ f : Tests E, |gap μ ν (fun x => f.val (X x))| ≤ K) :
    transport μ ν X ≤ K := by
  have := tests_nonempty E
  exact ciSup_le h

lemma transport_bound (hx : ∀ x, ‖X x‖ ≤ 1) : transport μ ν X ≤ 2 := by
  apply transport_le
  intro f
  simpa using gap_bound μ ν (C := 1) (fun x => (test_bound f _).trans (hx x))

lemma gap_le_transport (hx : ∀ x, ‖X x‖ ≤ 1) {f : E → ℝ} {K : ℝ} (hK : 0 < K)
    (hz : f 0 = 0) (hl : ∀ x y, |f x - f y| ≤ K * ‖x-y‖) :
    |gap μ ν (fun x => f (X x))| ≤ K * transport μ ν X := by
  have hh : LipschitzWith 1 (fun z => K⁻¹ * f z) := by
    refine (unit_lipschitz_iff _).mpr fun x y => ?_
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK]
    exact hl x y
  have H := le_transport μ ν hx ⟨⟨_, hh.continuous⟩, by simp [hz], hh⟩
  change |gap μ ν (fun x => K⁻¹ * f (X x))| ≤ _ at H
  rwa [gap_smul, abs_mul, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK] at H


variable [SecondCountableTopology E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

open TopologicalSpace

local instance : SecondCountableTopology (Tests E) :=
  secondCountableTopology_induced (Tests E) C(E, ℝ) Subtype.val

private lemma continuous_test (hm : Measurable X) (hx : ∀ x, ‖X x‖ ≤ 1) :
    Continuous (fun f : Tests E => ∫ x, f.val (X x) ∂μ) := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun f => (f.val.continuous.measurable.comp hm).aestronglyMeasurable)
    (fun f => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs]
    exact (test_bound f _).trans (hx x)
  · exact (continuous_eval_const (X x)).comp continuous_subtype_val

private lemma dense_transport (hm : Measurable X) (hx : ∀ x, ‖X x‖ ≤ 1)
    {d : ℕ → Tests E} (hd : DenseRange d) :
    transport μ ν X = ⨆ j, |gap μ ν (fun x => (d j).val (X x))| := by
  apply le_antisymm
  · have hb : BddAbove (range (fun j => |gap μ ν (fun x => (d j).val (X x))|)) :=
      (bounded_tests μ ν hx).mono (by rintro _ ⟨j,rfl⟩; exact ⟨d j, rfl⟩)
    apply transport_le
    intro f
    refine hd.induction_on (p := fun g => |gap μ ν (fun x => g.val (X x))| ≤ _) f
      (isClosed_le ?_ continuous_const) (fun j => le_ciSup hb j)
    exact ((continuous_test μ hm hx).sub (continuous_test ν hm hx)).abs
  · exact ciSup_le fun j => le_transport μ ν hx (d j)

/-- Joint measurability of a bounded family of observations suffices,
including for atomic source laws and discontinuous projections. -/
theorem measurable_transport {F : B → A → E} (hm : Measurable (Function.uncurry F))
    (hx : ∀ y x, ‖F y x‖ ≤ 1) : Measurable (fun y => transport μ ν (F y)) := by
  have := tests_nonempty E
  let d := denseSeq (Tests E)
  have he (y : B) := dense_transport μ ν (X := F y) (hm.comp measurable_prodMk_left)
    (hx y) (show DenseRange d from denseRange_denseSeq _)
  simp_rw [he, ← Real.norm_eq_abs]
  apply Measurable.iSup
  intro j
  exact (measurable_gap μ ν (F := fun y x => (d j).val (F y x))
    ((d j).val.continuous.measurable.comp hm)).norm

end TruthMines.SphericalSlicing
