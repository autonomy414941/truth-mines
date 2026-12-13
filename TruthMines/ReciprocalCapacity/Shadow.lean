module

public import TruthMines.ReciprocalCapacity.Tubes

/-!
# An intrinsic measure of the arrangement

Spread the mass of each normal across its orthogonal hyperplane by
orthogonally projecting a fixed ball. All the coverings in the criterion
will concern this single finite measure.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "V" => (volume : Measure E)
local notation "S" => sphere (0 : E) 1
local notation "d" => Module.finrank ℝ E

variable (μ : Measure (sphere (0 : E) 1))

/-- The superposition of orthogonal projections of volume on the radius-three ball. -/
def shadow : Measure E :=
  (μ.prod ((V).restrict (ball 0 3))).map (fun p => project (p.1 : E) p.2)

instance shadow_finite [IsFiniteMeasure μ] : IsFiniteMeasure (shadow μ) := by
  let : IsFiniteMeasure ((V).restrict (ball 0 3)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  unfold shadow
  infer_instance

lemma shadow_ball (x : E) (r : ℝ) :
    shadow μ (ball x r) = ∫⁻ a, V (tube (a : E) x r) ∂μ := by
  have hm : Measurable (fun p : S × E => project (p.1 : E) p.2) :=
    (show Continuous _ by unfold project; fun_prop).measurable
  rw [shadow, Measure.map_apply hm measurableSet_ball,
    Measure.prod_apply (hm measurableSet_ball)]
  refine lintegral_congr fun a => ?_
  exact Measure.restrict_apply ((hm measurableSet_ball).preimage
    (measurable_const.prodMk measurable_id))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma unit_norm (a : S) : ‖(a : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property

theorem shadow_vanish {x : E} (hx : 7 ≤ ‖x‖) : potential d (shadow μ) x = 0 := by
  have ht (a : S) (n : ℕ) : tube (a : E) x (radius n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    have h₁ : ‖z‖ < 3 := mem_ball_zero_iff.mp hz.2
    have h₂ : dist (project (a : E) z) x < radius n := hz.1
    have hp : ‖project (a : E) z‖ ≤ ‖z‖ + ‖⟪(a : E), z⟫ • (a : E)‖ := norm_sub_le _ _
    rw [norm_smul, unit_norm a, mul_one, Real.norm_eq_abs] at hp
    rw [dist_comm, dist_eq_norm] at h₂
    linarith [unit_inner (unit_norm a) z, norm_sub_norm_le x (project (a : E) z), radius_le_one n]
  simp [potential, shadow_ball, ht]

theorem shadow_support :
    V (Function.support (potential d (shadow μ))) < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t := ball (0 : E) 7) ?_) measure_ball_lt_top
  intro x hx
  exact mem_ball_zero_iff.mpr (lt_of_not_ge fun h => hx (shadow_vanish μ h))

end TruthMines.ReciprocalCapacity
