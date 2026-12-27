module

public import TruthMines.Results.SpherePackingArc.Normalize
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Energy measures

The primal measure uses off-diagonal weights. The Fourier-side measure
will be constructed separately from the full weighted square.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace SpherePackingArc

/-- The kernel defining the real Laplace transforms in the crossing identity. -/
def lap (m : ℕ) (t x : ℝ) : ℝ := Real.exp (-(m * t * x))

lemma continuous_lap (m : ℕ) (t : ℝ) : Continuous (lap m t) := by
  unfold lap
  fun_prop

variable {α : Type*} [MeasurableSpace α]

def imageMass (μ : Measure α) (f r : α → ℝ) : Measure ℝ :=
  (μ.withDensity fun a => ENNReal.ofReal (f a)).map r

lemma imageMass_support (μ : Measure α) (f : α → ℝ) {r : α → ℝ} (hr : Measurable r)
    {q : ℝ} (hq : ∀ a, r a < q → f a = 0) : imageMass μ f r (Iio q) = 0 := by
  rw [imageMass, Measure.map_apply hr measurableSet_Iio,
    withDensity_apply _ (hr measurableSet_Iio)]
  refine setLIntegral_eq_zero (hr measurableSet_Iio) ?_
  intro a ha
  exact (congrArg ENNReal.ofReal (hq a ha)).trans ENNReal.ofReal_zero

lemma imageMass_lap (μ : Measure α) {f r : α → ℝ} (hf : Measurable f)
    (h0 : ∀ a, 0 ≤ f a) (hr : Measurable r) (m : ℕ) (t : ℝ) :
    (∫ x, lap m t x ∂imageMass μ f r) = ∫ a, f a * lap m t (r a) ∂μ := by
  rw [imageMass, integral_map hr.aemeasurable (continuous_lap m t).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

def radialEnergy (m : ℕ) (x : E) : ℝ := π * ‖x‖ ^ 2 / m

lemma lap_radial {m : ℕ} (hm : 0 < m) (t : ℝ) (x : E) :
    lap m t (radialEnergy m x) = gauss t x := by
  unfold lap radialEnergy gauss
  congr 1
  field_simp

/-- The weighted discrete measure on the energies of distinct pairs. -/
lemma primal_measure {m : ℕ} (hm : 0 < m) (X : ι → E) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    {q : ℝ} (hsep : ∀ i j, i ≠ j → m * q ≤ π * ‖X i - X j‖ ^ 2) :
    ∃ μ : Measure ℝ, μ (Iio q) = 0 ∧ (∀ t : ℝ, Integrable (lap m t) μ) ∧
      ∀ t : ℝ, (∫ x, lap m t x ∂μ) = off X u t := by
  let : MeasurableSpace (ι × ι) := ⊤
  let : MeasurableSingletonClass (ι × ι) := ⟨fun _ => trivial⟩
  let r (a : ι × ι) := radialEnergy m (X a.1 - X a.2)
  let f (a : ι × ι) := mass u a.1 a.2
  have hf := measurable_of_countable f
  have hr := measurable_of_countable r
  refine ⟨imageMass Measure.count f r, imageMass_support _ _ hr ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ hij
    by_cases h : i = j
    · simp [f, mass, h]
    · exact False.elim (not_le.mpr hij ((le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr
        (by rw [mul_comm]; exact hsep i j h)))
  · intro t
    rw [imageMass, integrable_map_measure (continuous_lap m t).aestronglyMeasurable hr.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integrable_count_iff.mpr (hasSum_fintype _).summable
  · intro t
    rw [imageMass_lap _ hf (fun _ => mass_nonneg hu _ _) hr, integral_count,
      Fintype.sum_prod_type]
    simp only [f, r, lap_radial hm, off]

end SpherePackingArc
