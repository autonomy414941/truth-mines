module

public import TruthMines.Results.ReciprocalCapacity.Comparison
public import TruthMines.Results.ReciprocalCapacity.ClusterCriterion

/-!
# A capacity characterization in every positive dimension

The exceptional sets on the sphere and in the punctured unit ball
correspond by homogeneity. The support bound on the shadow potential
lets one dilation of the exceptional cone handle the entire ambient space.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "V" => (volume : Measure E)
local notation "S" => sphere (0 : E) 1
local notation "d" => Module.finrank ℝ E

variable (μ : Measure (sphere (0 : E) 1))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma reciprocal_smul {t : ℝ} (ht : 0 < t) (x : E) :
    reciprocal μ (t • x) < ∞ ↔ reciprocal μ x < ∞ := by
  have he (a : S) : gap (t • x) a = t * gap x a := by
    rw [gap, real_inner_smul_right, abs_mul, abs_of_pos ht, gap]
  constructor
  · exact inverse_compare ht (fun a => (he a).le)
  · apply inverse_compare (inv_pos.mpr ht)
    intro a
    rw [he, inv_mul_cancel_left₀ ht.ne']

variable [IsFiniteMeasure μ]

lemma measurable_reciprocal : Measurable (reciprocal μ) := by
  have hc : Continuous (fun p : E × S => gap p.1 p.2) := by unfold gap; fun_prop
  exact hc.measurable.ennreal_ofReal.inv.lintegral_prod_right'

private def exceptional : Set S := {a | ¬ reciprocal μ (a : E) < ∞}

private def cone : Set E := Ioo (0 : ℝ) 1 • (Subtype.val '' exceptional μ)

private lemma sphere_exceptional :
    (V).toSphere {a : S | ¬ reciprocal μ (a : E) < ∞} = (d : ℝ≥0∞) * V (cone μ) := by
  apply Measure.toSphere_apply'
  exact (measurableSet_lt ((measurable_reciprocal μ).comp measurable_subtype_coe)
    measurable_const).compl

private lemma potential_exceptional :
    {x | ¬ potential d (shadow μ) x < ∞} ⊆ {0} ∪ (8 : ℝ) • cone μ := by
  intro x hx
  by_cases hz : x = 0
  · exact Or.inl hz
  have hn := norm_pos_iff.mpr hz
  have hb : ‖x‖ < 7 := by
    by_contra! h
    exact hx ((shadow_vanish μ h).trans_lt ENNReal.zero_lt_top)
  let a : S := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])⟩
  have ha : a ∈ exceptional μ := by
    intro hi
    exact hx (potential_finite μ ((reciprocal_smul μ (inv_pos.mpr hn) x).mp hi))
  refine Or.inr ⟨(‖x‖ / 8) • (a : E), ⟨‖x‖ / 8, ⟨by positivity, by linarith⟩, _,
    ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
  change (8 : ℝ) • (‖x‖ / 8) • ‖x‖⁻¹ • x = x
  rw [smul_smul, smul_smul, show 8 * (‖x‖ / 8) = ‖x‖ by ring, mul_inv_cancel₀ hn.ne',
    one_smul]

private lemma cone_exceptional :
    cone μ ⊆ {x | ¬ potential d (shadow μ) x < ∞} := by
  rintro _ ⟨t, ht, _, ⟨a, ha, rfl⟩, rfl⟩ hi
  have hb : ‖t • (a : E)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, unit_norm a, mul_one]
    exact ht.2
  exact ha ((reciprocal_smul μ ht.1 _).mp (reciprocal_finite μ hb hi))

variable [Nontrivial E]

theorem reciprocal_iff_potential :
    (∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞) ↔
      (∀ᵐ x ∂V, potential d (shadow μ) x < ∞) := by
  rw [ae_iff, sphere_exceptional, ae_iff]
  constructor
  · intro h
    have hd : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hz := (mul_eq_zero.mp h).resolve_left hd
    apply measure_mono_null (potential_exceptional μ)
    apply measure_union_null (measure_singleton (0 : E))
    rw [Measure.addHaar_smul, hz, mul_zero]
  · intro h
    rw [measure_mono_null (cone_exceptional μ) h, mul_zero]

/-- The intrinsic capacity criterion for the reciprocal integral. -/
theorem reciprocal_iff_capacity :
    (∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞) ↔ Capacity (shadow μ) V :=
  (reciprocal_iff_potential μ).trans (finite_iff_capacity euclidean_regular (shadow_support μ))

/-- The equivalent countable covering criterion. -/
theorem reciprocal_iff_coverable :
    (∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞) ↔ Coverable d (shadow μ) :=
  (reciprocal_iff_capacity μ).trans (capacity_iff_coverable euclidean_regular)

/-- A single compact partition of the superposition of orthogonal
projections, with finite entropy and summable d-th powers of diameters. -/
theorem reciprocal_iff_clustered :
    (∀ᵐ a : S ∂(V).toSphere, reciprocal μ (a : E) < ∞) ↔
      Clustered d (shadow μ) V := by
  apply (reciprocal_iff_coverable μ).trans
  apply coverable_iff_clustered Module.finrank_pos euclidean_regular
    (A := V (ball 0 1)) measure_ball_lt_top
  intro x b hb
  rw [Measure.addHaar_ball_of_pos _ _ hb, ENNReal.ofReal_pow hb.le, mul_comm]

end TruthMines.ReciprocalCapacity
