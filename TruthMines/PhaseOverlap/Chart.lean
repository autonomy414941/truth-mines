module

public import TruthMines.PhaseOverlap.Singular
public import TruthMines.ReciprocalCapacity.Sphere

/-!
# Projective directions in an affine chart

Represent a projective point by either unit vector a. For a fixed h,
the representative a / ⟪a,h⟫ lies on a fixed affine hyperplane. Projective
separation of two measures therefore gives separation of their chart
measures whenever the first measure gives zero mass to the excluded
hyperplane.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

open ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

/-- A Borel separator depending only on the unoriented projective point. -/
def ProjectivelyDisjoint (μ ν : Measure (sphere (0 : E) 1)) : Prop :=
  ∃ D : Set E, MeasurableSet D ∧ (∀ x : E, ∀ c : ℝ, c ≠ 0 → (c • x ∈ D ↔ x ∈ D)) ∧
    (∀ᵐ a : S ∂μ, (a : E) ∉ D) ∧ (∀ᵐ a : S ∂ν, (a : E) ∈ D)

def chart (h : E) (a : S) : E := ⟪(a : E),h⟫⁻¹ • (a : E)

def phase (h g : E) (a : S) : ℝ := ⟪(a : E),g⟫ / ⟪(a : E),h⟫

lemma measurable_phase (h g : E) : Measurable (phase h g) := by unfold phase; fun_prop

variable [FiniteDimensional ℝ E]

lemma measurable_chart (h : E) : Measurable (chart h) := by unfold chart; fun_prop

variable {μ ν : Measure (sphere (0 : E) 1)} {h : E}

lemma chart_linear (μ : Measure (sphere (0 : E) 1)) (h g : E) :
    (μ.map (chart h)).map (slice linear g) = μ.map (phase h g) := by
  rw [Measure.map_map (measurable_slice linear_measurable g) (measurable_chart h)]
  congr 1
  ext a
  simp only [Function.comp_apply, slice, linear, chart, phase, real_inner_smul_left,
    div_eq_mul_inv, mul_comm]

lemma chart_disjoint (hd : ProjectivelyDisjoint μ ν)
    (hh : ∀ᵐ a : S ∂μ, ⟪(a : E),h⟫ ≠ 0) : μ.map (chart h) ⟂ₘ ν.map (chart h) := by
  obtain ⟨D, hm, hs, hμ, hν⟩ := hd
  let T := insert (0 : E) D
  have ht : MeasurableSet T := hm.insert _
  have hx : ∀ᵐ a : S ∂μ, chart h a ∉ T := by
    filter_upwards [hμ, hh] with a ha hp
    have hu : (a : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; exact one_ne_zero)
    exact fun hb => (mem_insert_iff.mp hb).elim
      (smul_ne_zero (inv_ne_zero hp) hu) (fun h' => ha ((hs _ _ (inv_ne_zero hp)).mp h'))
  have hy : ∀ᵐ a : S ∂ν, chart h a ∈ T := by
    filter_upwards [hν] with a ha
    by_cases hp : ⟪(a : E),h⟫ = 0
    · simp [chart, hp, T]
    exact mem_insert_of_mem _ ((hs _ _ (inv_ne_zero hp)).mpr ha)
  refine ⟨T, ht, ?_, ?_⟩
  · rw [Measure.map_apply (measurable_chart _) ht]
    simpa [ae_iff, preimage] using hx
  rw [Measure.map_apply (measurable_chart _) ht.compl]
  exact ae_iff.mp hy

omit [FiniteDimensional ℝ E] in
lemma admissible (hi : reciprocal μ h < ∞) : ∀ᵐ a : S ∂μ, ⟪(a : E),h⟫ ≠ 0 := by
  have hm := (ReciprocalCapacity.measurable_gap h).ennreal_ofReal.inv
  filter_upwards [ae_lt_top hm hi.ne] with a ha
  intro hv
  simp [ReciprocalCapacity.gap, hv] at ha

end TruthMines.PhaseOverlap
