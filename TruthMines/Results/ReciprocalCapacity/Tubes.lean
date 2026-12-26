module

public import TruthMines.Results.ReciprocalCapacity.Euclidean

/-!
# Comparing tubes and moving balls

Adjoin a real coordinate along the normal. Two inclusions in this
product space give both volume estimates without any choice of frame
on the varying hyperplanes.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "V" => (volume : Measure E)
local notation "V₂" => (Measure.prod (volume : Measure E) (volume : Measure ℝ))

private def cylinder (A : Set E) (a : E) (r : ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ ball ⟪a,p.1⟫ r}

private def sweep (a x : E) (R r : ℝ) : Set (E × ℝ) :=
  {p | p.2 ∈ ball 0 R ∧ p.1 ∈ ball (x + p.2 • a) r}

private lemma cylinder_measure {A : Set E} (hA : MeasurableSet A) (a : E) (r : ℝ) :
    V₂ (cylinder A a r) = ENNReal.ofReal (2*r) * V A := by
  have hm : MeasurableSet (cylinder A a r) :=
    (measurable_fst hA).inter
      (isOpen_lt (show Continuous (fun p : E × ℝ => dist p.2 ⟪a,p.1⟫) by fun_prop)
        continuous_const).measurableSet
  rw [Measure.prod_apply hm, ← setLIntegral_const, ← lintegral_indicator hA]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ A
  · have he : Prod.mk z ⁻¹' cylinder A a r = ball ⟪a,z⟫ r := by
      ext t; simp [cylinder,hz]
    rw [he, Real.volume_ball, indicator_of_mem hz]
  · have he : Prod.mk z ⁻¹' cylinder A a r = ∅ := by
      ext t; simp [cylinder,hz]
    rw [he, measure_empty, indicator_of_notMem hz]

private lemma sweep_measure (a x : E) (R r : ℝ) :
    V₂ (sweep a x R r) = ENNReal.ofReal (2*R) * V (ball 0 r) := by
  have hm : MeasurableSet (sweep a x R r) :=
    (measurable_snd measurableSet_ball).inter
      (isOpen_lt (show Continuous (fun p : E × ℝ => dist p.1 (x + p.2 • a)) by fun_prop)
        continuous_const).measurableSet
  rw [Measure.prod_apply_symm hm, ← Real.volume_ball 0 R, mul_comm, ← setLIntegral_const,
    ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ ball 0 R
  · have he : (fun z => (z,t)) ⁻¹' sweep a x R r = ball (x + t • a) r := by
      ext z; simp only [sweep, mem_preimage, mem_ofPred_eq, ht, true_and]
    rw [he, Measure.addHaar_ball_center, indicator_of_mem ht]
  · have he : (fun z => (z,t)) ⁻¹' sweep a x R r = ∅ := by
      ext z; simp only [sweep, mem_preimage, mem_ofPred_eq, ht, false_and, mem_empty_iff_false]
    rw [he, measure_empty, indicator_of_notMem ht]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma upper_inclusion {a : E} (ha : ‖a‖ = 1) (x : E) {r : ℝ} (hr : r ≤ 1) :
    cylinder (tube a x r) a r ⊆ sweep a x 4 (2*r) := by
  rintro ⟨z,t⟩ ⟨⟨hz,hz'⟩,ht⟩
  change dist (project a z) x < r at hz
  change dist z 0 < 3 at hz'
  rw [dist_zero_right] at hz'
  change dist t ⟪a,z⟫ < r at ht
  change dist t 0 < 4 ∧ dist z (x + t • a) < 2 * r
  constructor
  · have hb := unit_inner ha z
    rw [← Real.norm_eq_abs, ← dist_zero_right] at hb
    linarith [dist_triangle t ⟪a,z⟫ 0]
  · have he : z - (x + t • a) = project a z - x + (⟪a,z⟫ - t) • a := by
      rw [project, sub_smul]; abel
    rw [dist_eq_norm, he]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul, ha, mul_one, ← dist_eq_norm, ← dist_eq_norm, dist_comm ⟪a,z⟫]
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lower_inclusion {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ < 1)
    {r : ℝ} (hr : r ≤ 1) (h : 4 * |⟪a,x⟫| < r) :
    sweep a x 1 (1/4*r) ⊆ cylinder (tube a x r) a r := by
  rintro ⟨z,t⟩ ⟨ht,hz⟩
  change dist t 0 < 1 at ht
  change dist z (x + t • a) < 1/4*r at hz
  rw [dist_zero_right] at ht
  rw [dist_eq_norm] at hz
  have hb : ‖t - ⟪a,z⟫‖ < r / 2 := by
    have hu := unit_inner ha (z - (x + t • a))
    rw [inner_sub_right,inner_add_right,real_inner_smul_right, real_inner_self_eq_norm_sq,
      ha,one_pow,mul_one] at hu
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [le_abs_self ⟪a,x⟫, neg_le_abs ⟪a,x⟫,
      le_abs_self (⟪a,z⟫ - (⟪a,x⟫ + t)), neg_le_abs (⟪a,z⟫ - (⟪a,x⟫ + t))]
  change (dist (project a z) x < r ∧ dist z 0 < 3) ∧ dist t ⟪a,z⟫ < r
  refine ⟨⟨?_,?_⟩, by rw [dist_eq_norm]; linarith [norm_nonneg (t - ⟪a,z⟫)]⟩
  · have he : project a z - x = z - (x + t • a) + (t - ⟪a,z⟫) • a := by
      rw [project, sub_smul]; abel
    rw [dist_eq_norm, he]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,ha,mul_one]
    linarith [norm_nonneg (t - ⟪a,z⟫)]
  · have he := norm_add_le x (t • a)
    rw [norm_smul, ha, mul_one] at he
    rw [dist_zero_right]
    linarith [norm_sub_norm_le z (x + t • a)]

theorem tube_upper {a : E} (ha : ‖a‖ = 1) (x : E) {r : ℝ} (hr : r ≤ 1) :
    ENNReal.ofReal r * V (tube a x r) ≤ 4 * V (ball 0 (2*r)) := by
  have h := measure_mono (μ := V₂) (upper_inclusion ha x hr)
  rw [cylinder_measure (measurable_tube _ _ _), sweep_measure,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, mul_assoc, mul_assoc] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

theorem tube_lower {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ < 1)
    {r : ℝ} (hr : r ≤ 1) (h : 4 * |⟪a,x⟫| < r) :
    V (ball 0 (1/4*r)) ≤ ENNReal.ofReal r * V (tube a x r) := by
  have hi := measure_mono (μ := V₂) (lower_inclusion ha hx hr h)
  rw [cylinder_measure (measurable_tube _ _ _), sweep_measure, mul_one,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc] at hi
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hi

end TruthMines.ReciprocalCapacity
