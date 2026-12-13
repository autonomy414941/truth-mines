module

public import TruthMines.PhaseOverlap.Plancherel
public import TruthMines.PhaseOverlap.Ratio

/-!
# Sharpness in every dimension

The direction of an isotropic Gaussian has phase density one for every
orthonormal frame. Hence both the mean-square estimate and the estimate
of the cancelled mass attain equality.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

open TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1
local notation "U" => cauchyMeasure 0 1

open scoped Classical in
def direction (a : S) (x : E) : S :=
  ⟨if x = 0 then (a : E) else NormedSpace.normalize x, by
    split
    · exact a.property
    next hx => rw [mem_sphere, dist_zero_right, NormedSpace.norm_normalize hx]⟩

omit [FiniteDimensional ℝ E] in
lemma direction_measurable (a : S) : Measurable (direction a) := by
  unfold direction NormedSpace.normalize
  exact Measurable.subtype_mk (Measurable.ite (measurableSet_singleton _) measurable_const
    (measurable_id.norm.inv.smul measurable_id))

/-- The fallback direction at zero is irrelevant in positive dimension. -/
def uniform (a : S) := (stdGaussian E).map (direction a)

instance (a : S) : IsProbabilityMeasure (uniform a) := by
  constructor
  rw [uniform, Measure.map_apply (direction_measurable _) .univ, preimage_univ, measure_univ]

lemma uniform_phase (hd : 0 < Module.finrank ℝ E) (a : S) {p : E × E} (hp : Good p) :
    (uniform a).map (phase p.1 p.2) = U := by
  let f (x : E) := (⟪p.1,x⟫,⟪p.2,x⟫)
  have he : (stdGaussian E).map f = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have hi := ReciprocalIsotropy.inner_indep hp.2.2
    unfold f
    rw [hi.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), ReciprocalIsotropy.map_inner,
      ReciprocalIsotropy.map_inner, hp.1, hp.2.1, one_pow, Real.toNNReal_one]
  rw [uniform, Measure.map_map (measurable_phase _ _) (direction_measurable _),
    ← ratio_law, ← he, Measure.map_map (by fun_prop) (by unfold f; fun_prop)]
  apply Measure.map_congr
  filter_upwards [gaussian_ne_zero hd] with x hx
  simp only [Function.comp_apply, phase, direction, hx, ite_false, NormedSpace.normalize,
    real_inner_smul_left, f, real_inner_comm x]
  rw [mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.mpr hx))]

theorem uniform_density (hd : 3 ≤ Module.finrank ℝ E) (a : S) :
    IsPhaseDensity (uniform a) (fun _ => 1) := by
  refine ⟨measurable_const, ?_⟩
  have h : ∀ᵐ p ∂law E, Good p := by
    have hm : MeasurableSet {p : E × E | Good p} := by
      unfold Good
      exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
        ((measurableSet_eq_fun (by fun_prop) measurable_const).inter
          (measurableSet_eq_fun (by fun_prop) measurable_const))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.finrank ℝ E = n+2 := ⟨Module.finrank ℝ E-2, by omega⟩
    exact (ae_map_iff measurable_gram.aemeasurable hm).mpr (ae_good hn)
  filter_upwards [h] with p hp
  rw [uniform_phase (by omega) a hp]
  exact withDensity_one.symm

theorem sharp (hd : 3 ≤ Module.finrank ℝ E) :
    ∃ μ : Measure (sphere (0 : E) 1), IsProbabilityMeasure μ ∧
      IsPhaseDensity μ (fun _ => 1) ∧ angularEnergy μ = 1 := by
  obtain ⟨x, hx⟩ := (gaussian_ne_zero (E := E) (by omega)).exists
  let a : S := ⟨NormedSpace.normalize x, by
    rw [mem_sphere, dist_zero_right, NormedSpace.norm_normalize hx]⟩
  have h := uniform_density hd a
  refine ⟨uniform a, inferInstance, h, ?_⟩
  rw [← phase_plancherel hd _ h]
  simp

end TruthMines.PhaseOverlap
