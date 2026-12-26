module

public import TruthMines.Results.ReciprocalIsotropy.Sphere
public import TruthMines.Results.ReciprocalIsotropy.FourIntegrable

/-!
# Fourth moments on independent quadruples

A product of two disjoint differences of cotangents has zero average at
each phase level. The two invariant area factors extract a product of four
reciprocals. Linear independence is used here for absolute integrability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Finset
open scoped RealInnerProductSpace
open ContinuousLinearMap (rotation)

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "ν" => Measure.prod (stdGaussian E) (stdGaussian E)

variable (A : Arrangement ι E)

/-- The fourth moment of normalized reciprocal projections against Hⁿ. -/
def fourth (n : ℕ) (i j k l : ι) :=
  ∫ x, A.eta i x * A.eta j x * (A.eta k x * A.eta l x) * A.height x ^ n ∂γ

lemma fourth_integrable (n : ℕ) (i j k l : ι) :
    Integrable (fun x => A.eta i x * A.eta j x * (A.eta k x * A.eta l x) *
      A.height x ^ n) γ := by
  obtain ⟨K, hK, h⟩ := A.eta_bound
  refine (A.height_moment n).bdd_mul (c := K*K * (K*K))
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [A.ae_regular] with x hx
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul (h x hx i) (h x hx j) (abs_nonneg _) hK.le)
    (mul_le_mul (h x hx k) (h x hx l) (abs_nonneg _) hK.le) (by positivity) (by positivity)

omit [BorelSpace E] in
lemma fourth_swap (n : ℕ) (i j k l : ι) : A.fourth n i j k l = A.fourth n j i k l := by
  unfold fourth
  simp_rw [mul_comm (A.eta i _) (A.eta j _)]

omit [BorelSpace E] in
lemma fourth_flip (n : ℕ) (i j k l : ι) : A.fourth n i j k l = A.fourth n i k j l := by
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

omit [BorelSpace E] in
lemma fourth_end (n : ℕ) (i j k l : ι) : A.fourth n i j k l = A.fourth n i j l k := by
  unfold fourth
  simp_rw [mul_comm (A.eta k _) (A.eta l _)]

variable [Nonempty ι] {i j k l : ι}

private lemma independent_average (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun z : E × E => ⟪A.v i, z.1⟫⁻¹ * ⟪A.v j, z.1⟫⁻¹ *
      ⟪A.v k, z.1⟫⁻¹ * ⟪A.v l, z.1⟫⁻¹ * g (A.score z)) ν) :
    (∫ z : E × E, ⟪A.v i, z.1⟫⁻¹ * ⟪A.v j, z.1⟫⁻¹ *
      ⟪A.v k, z.1⟫⁻¹ * ⟪A.v l, z.1⟫⁻¹ * g (A.score z) ∂ν) = 0 := by
  let d := fun z => (A.area i j z)⁻¹ * (A.area k l z)⁻¹
  let F := fun z => d z * ((A.ratio z i - A.ratio z j) * (A.ratio z k - A.ratio z l) *
    g (A.score z))
  have he : (fun z : E × E => ⟪A.v i, z.1⟫⁻¹ * ⟪A.v j, z.1⟫⁻¹ *
      ⟪A.v k, z.1⟫⁻¹ * ⟪A.v l, z.1⟫⁻¹ * g (A.score z)) =ᵐ[ν] F := by
    filter_upwards [A.ae_regular_pair] with z hz
    rw [mul_assoc (_ * _) ⟪A.v k, z.1⟫⁻¹, A.reciprocal_area hz hij,
      A.reciprocal_area hz hkl]
    unfold F d
    ring
  rw [integral_congr_ae he]
  apply (mul_eq_zero.mp (show π * _ = 0 from ?_)).resolve_left pi_pos.ne'
  rw [rotation_average (by unfold F d; fun_prop) (hi.congr he)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [A.ae_regular_pair] with z hz
  simp only [F, d, A.area_rot, A.score_rot hz.1, A.ratio_rot hz.1,
    intervalIntegral.integral_const_mul, angle_double A.pos hz.2 hik hil hjk hjl,
    mul_zero, Pi.zero_apply]

theorem fourth_independent (n : ℕ) (h : A.Triple i j k) (hl : A.v l ∉ A.space i j k) :
    A.fourth n i j k l = 0 := by
  have hil : i ≠ l := by rintro rfl; exact hl (Submodule.subset_span (by simp))
  have hjl : j ≠ l := by rintro rfl; exact hl (Submodule.subset_span (by simp))
  have hkl : k ≠ l := by rintro rfl; exact hl (Submodule.subset_span (by simp))
  let D := fun x => ⟪A.v i, x⟫⁻¹ * ⟪A.v j, x⟫⁻¹ * ⟪A.v k, x⟫⁻¹ * ⟪A.v l, x⟫⁻¹
  have he (x : E) : A.eta i x * A.eta j x * (A.eta k x * A.eta l x) * A.height x ^ n =
      D x * (A.height x ^ 2 * A.height x ^ n) := by
    rw [A.eta_mul, A.eta_mul]
    unfold D
    ring
  simp_rw [fourth, he]
  refine A.zero_test (D := D) (by unfold D; fun_prop) ?_ (f := fun t => t ^ 2 * t ^ n)
    (by fun_prop)
  intro m
  have hi := A.integrable_test (L := D) (by unfold D; fun_prop) (integrable_four h hl)
    (measurable_window m) (window_integrable m) (window_bound m)
  have ht := A.transfer (D := D) (n := m) hi (fun x _ => by simp only [integral_const_mul])
  exact ⟨ht.1, ht.2.trans (A.independent_average h.ne hkl h.rotate.rotate.ne.symm hil
    h.rotate.ne hjl (measurable_window m) hi)⟩

end TruthMines.ReciprocalIsotropy.Arrangement
