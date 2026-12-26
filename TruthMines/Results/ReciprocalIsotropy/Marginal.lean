module

public import TruthMines.Results.ReciprocalIsotropy.Windows

/-!
# The scalar law

For comparison in the conditional identity, this recovers the scalar
Pillai–Meng law. The inverse squared norm has the same distribution as
the square of any one standard Gaussian projection.
-/

@[expose] public section

open MeasureTheory Set Real Finset ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "ν" => Measure.prod (stdGaussian E) (stdGaussian E)

lemma damp_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ damp h := by
  rcases hh.eq_or_lt with he|hp
  · simp [← he, damp]
  · exact (damp_pos hp).le

namespace Arrangement

variable (A : Arrangement ι E)

private lemma damp_moment (n : ℕ) :
    Integrable (fun x => damp (A.height x) * A.code x ^ n) γ ∧
    (∫ x, damp (A.height x) * A.code x ^ n ∂γ) = ∫ z, window n (A.score z) ∂ν := by
  have hI : Integrable (fun z => window n (A.score z)) ν :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop)
      (ReciprocalIsotropy.edge (n + 1)) (ae_of_all _ fun z => window_bound _ _)
  simpa only [one_mul] using A.transfer (D := fun _ => 1) (n := n) hI (by simp)

private lemma damp_int : Integrable (fun x => damp (A.height x)) γ := by
  simpa using (A.damp_moment 0).1

private lemma damp_eq [Nonempty ι] [Nonempty κ] (B : Arrangement κ E) :
    observed γ A.code (fun x => damp (A.height x)) =
      observed γ B.code (fun x => damp (B.height x)) := by
  refine observed_eq_of_moments A.measurable_code (ae_of_all _ A.code_mem) (by fun_prop)
    (fun x => damp_nonneg (by unfold height; positivity)) A.damp_int
    B.measurable_code (ae_of_all _ B.code_mem) (by fun_prop)
    (fun x => damp_nonneg (by unfold height; positivity)) B.damp_int ?_
  intro n
  rw [(A.damp_moment n).2, (B.damp_moment n).2]
  apply mul_left_cancel₀ pi_pos.ne'
  rw [A.score_law (measurable_window n) (window_bound n),
    B.score_law (measurable_window n) (window_bound n)]

private lemma decode_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, f (-log t) / damp (-log t) ∂observed γ A.code (fun x => damp (A.height x))) =
      ∫ x, f (A.height x) ∂γ := by
  rw [observed_integral A.measurable_code (by fun_prop)
    (fun x => damp_nonneg (by unfold height; positivity))
    (f := fun t => f (-log t) / damp (-log t)) (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [A.ae_regular] with x hx
  rw [A.decode, mul_div_cancel₀ _ (damp_pos (A.height_pos hx)).ne']

lemma height_distrib [Nonempty ι] [Nonempty κ] (B : Arrangement κ E) :
    (stdGaussian E).map A.height = (stdGaussian E).map B.height := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map A.measurable_height.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map B.measurable_height.aemeasurable f.continuous.aestronglyMeasurable,
    ← A.decode_integral f.continuous.measurable, ← B.decode_integral f.continuous.measurable,
    A.damp_eq B]

private def single (u : E) (hu : ‖u‖ = 1) : Arrangement Unit E where
  v _ := u
  unit _ := hu
  distinct i j h := (h (Subsingleton.elim _ _)).elim
  w _ := 1
  pos _ := one_pos
  mass := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma single_height {u : E} (hu : ‖u‖ = 1) (x : E) :
    (single u hu).height x = ⟪u, x⟫ ^ 2 := by
  simp [height, field, single, norm_smul, hu, Real.norm_eq_abs, sq_abs, inv_pow]

theorem height_law [Nonempty ι] {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map A.height = (stdGaussian E).map (fun x => ⟪u, x⟫ ^ 2) := by
  rw [A.height_distrib (single u hu), funext (single_height hu)]

end Arrangement

end TruthMines.ReciprocalIsotropy
