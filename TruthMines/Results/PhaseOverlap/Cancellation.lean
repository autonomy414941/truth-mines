module

public import TruthMines.Results.PhaseOverlap.Slices
public import TruthMines.Results.PhaseOverlap.Plane
public import TruthMines.Results.PhaseOverlap.Views

/-!
# Phase views preserve the two signs almost everywhere

For the Jordan parts, reciprocal integrability of the negative part
alone suffices. The laws of the two signs are mutually singular in every
basis of almost every spanning plane. Domination on even a positive
measure set of views forces the negative part to vanish.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

open ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1
local notation "V" => (volume : Measure E)

variable {μ ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma joint_phase : Measurable (fun z : (E × E) × (sphere (0 : E) 1) =>
    phase z.1.1 z.1.2 z.2) := by unfold phase; fun_prop

/-- Every admissible fixed first coordinate works. -/
theorem anchored (hd : ProjectivelyDisjoint μ ν)
    (hi : ∀ᵐ x ∂V, reciprocal μ x < ∞) {h : E}
    (hh : ∀ᵐ a : S ∂μ, ⟪(a : E),h⟫ ≠ 0) :
    ∀ᵐ g ∂V, μ.map (phase h g) ⟂ₘ ν.map (phase h g) := by
  filter_upwards [one_sided (chart_disjoint hd hh), phase_singular hi hh] with g h₁ h₂
  rw [chart_linear, chart_linear] at h₁
  exact h₁ h₂

variable [Nontrivial E]

theorem typical_phase (hd : ProjectivelyDisjoint μ ν)
    (hi : ∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞) :
    ∀ᵐ p ∂(V).prod V, μ.map (phase p.1 p.2) ⟂ₘ ν.map (phase p.1 p.2) := by
  have ha := ambient_reciprocal hi
  apply (Measure.ae_prod_iff_ae_ae
    (p := fun p : E × E => μ.map (phase p.1 p.2) ⟂ₘ ν.map (phase p.1 p.2))
    (Kernel.measurableSet_mutuallySingular (views μ joint_phase) (views ν joint_phase))).mpr
  filter_upwards [ha] with h hh
  exact anchored hd ha (admissible hh)

/-- The exceptional set can be chosen independently of the coordinates
used to record the projective phase. -/
theorem no_cancellation (hd : ProjectivelyDisjoint μ ν)
    (hi : ∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞) :
    ∀ᵐ p ∂(V).prod V, ∀ e f : E, p.1 ∈ Submodule.span ℝ ({e,f} : Set E) →
      p.2 ∈ Submodule.span ℝ ({e,f} : Set E) →
        μ.map (planePhase e f) ⟂ₘ ν.map (planePhase e f) := by
  filter_upwards [typical_phase hd hi] with p hp
  exact singular_planePhase hp

/-- In Liu's phase question let μ be the negative and ν the positive
Jordan part. It suffices that the domination hold on a non-null
family of views, with arbitrary coordinate choices within each plane. -/
theorem positivity (hd : ProjectivelyDisjoint μ ν)
    (hi : ∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞)
    (hp : ∃ᶠ p in ae ((V).prod V), ∃ e f : E,
      p.1 ∈ Submodule.span ℝ ({e,f} : Set E) ∧ p.2 ∈ Submodule.span ℝ ({e,f} : Set E) ∧
        μ.map (planePhase e f) ≤ ν.map (planePhase e f)) : μ = 0 := by
  obtain ⟨_, ⟨e, f, h₁, h₂, h⟩, hs⟩ := (hp.and_eventually (no_cancellation hd hi)).exists
  apply (Measure.map_eq_zero_iff (measurable_planePhase e f).aemeasurable).mp
  exact (Measure.MutuallySingular.self_iff _).mp ((hs e f h₁ h₂).mono le_rfl h)

end TruthMines.PhaseOverlap
