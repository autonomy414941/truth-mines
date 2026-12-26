module

public import TruthMines.Results.ReciprocalIsotropy.Radial
public import TruthMines.Results.ReciprocalIsotropy.Marginal
public import TruthMines.Results.ReciprocalIsotropy.Regression

/-!
# Conditional isotropy in Gaussian space and on the unit sphere

For the squared incidence cosine H and the normalized reciprocal coordinates Z,
the matrix ZZᵀ has conditional expectation I given H. There can be arbitrarily
many more coordinates than the dimension. The identities hold against every
measurable test integrable under the scalar law.
-/

@[expose] public section

open MeasureTheory Set Real Finset ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "σ" => surface E

variable (A : Arrangement ι E)

theorem ae_surface_regular : ∀ᵐ x ∂σ, A.Regular x :=
  ae_all_iff.mpr fun i => ae_surface_inner (A.ne_zero i)

lemma ae_surface_height : ∀ᵐ x ∂σ, A.height x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [A.ae_surface_regular, ae_surface_norm] with x hx hn
  exact ⟨(A.height_pos hx).le, (A.height_bound hx).trans_eq (by rw [hn, one_pow])⟩

lemma height_moment (n : ℕ) : Integrable (fun x => A.height x ^ n) γ := by
  refine (integrable_norm_power (E := E) (2 * n)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [A.ae_regular] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (A.height_pos hx).le _), pow_mul]
  exact pow_le_pow_left₀ (A.height_pos hx).le (A.height_bound hx) n

theorem surface_height_law [Nonempty ι] {u : E} (hu : ‖u‖ = 1) :
    (surface E).map A.height = (surface E).map (fun x => ⟪u, x⟫ ^ 2) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hk : ∀ᵐ x ∂σ, ⟪u, x⟫ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_surface_norm] with x hx
    refine ⟨sq_nonneg _, ?_⟩
    rw [sq_le_one_iff_abs_le_one]
    exact (abs_real_inner_le_norm u x).trans_eq (by simp [hu, hx])
  have hm (n : ℕ) : (∫ x, A.height x ^ n ∂σ) = ∫ x, (⟪u, x⟫ ^ 2) ^ n ∂σ := by
    refine homogeneous_eq hn (n := 2 * n) (by fun_prop) (by fun_prop) ?_ ?_ ?_
    · intro x r _
      rw [A.height_smul, mul_pow, pow_mul]
    · intro x r _
      rw [real_inner_smul_right, mul_pow, mul_pow, pow_mul]
    · rw [← integral_map (f := fun t : ℝ => t ^ n) A.measurable_height.aemeasurable (by fun_prop),
        A.height_law hu, integral_map (by fun_prop) (by fun_prop)]
  have he := observed_eq_of_moments (μ := σ) (ν := σ) A.measurable_height A.ae_surface_height
    (D := fun _ => 1) measurable_const (fun _ => zero_le_one) (integrable_const _)
    (J := fun x => ⟪u, x⟫ ^ 2) (by fun_prop) hk
    (B := fun _ => 1) measurable_const (fun _ => zero_le_one) (integrable_const _)
    (by simpa only [one_mul] using hm)
  simpa [observed] using he

/-- Reciprocal coordinates normalized to have unit conditional second moments. -/
def Z (i : ι) (x : E) := √(A.w i) * A.eta i x

@[fun_prop] lemma measurable_Z (i : ι) : Measurable (A.Z i) := by unfold Z; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Z_smul (i : ι) (x : E) {r : ℝ} (hr : 0 < r) : A.Z i (r • x) = A.Z i x := by
  rw [Z, eta, real_inner_smul_right, A.field_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), mul_inv, mul_div_mul_left _ _ (inv_ne_zero hr.ne')]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Z_bound (i : ι) : ∃ K : ℝ, ∀ x, A.Regular x → ‖A.Z i x‖ ≤ K := by
  obtain ⟨K, -, h⟩ := A.eta_bound
  refine ⟨‖√(A.w i)‖ * K, fun x hx => ?_⟩
  rw [Z, norm_mul]
  exact mul_le_mul_of_nonneg_left (h x hx i) (norm_nonneg _)

lemma Z_integrable {μ : Measure E} (hμ : ∀ᵐ x ∂μ, A.Regular x) (i j : ι)
    {f : ℝ → ℝ} (hi : Integrable (fun x => f (A.height x)) μ) :
    Integrable (fun x => A.Z i x * A.Z j x * f (A.height x)) μ := by
  obtain ⟨a, ha⟩ := A.Z_bound i
  obtain ⟨b, hb⟩ := A.Z_bound j
  refine hi.bdd_mul (c := a * b) (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [hμ] with x hx
  rw [norm_mul]
  exact mul_le_mul (ha x hx) (hb x hx) (norm_nonneg _) ((norm_nonneg _).trans (ha x hx))

variable [Nonempty ι] [DecidableEq ι]

theorem gaussian_isotropy (i j : ι) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f (A.height x)) γ) :
    (∫ x, A.Z i x * A.Z j x * f (A.height x) ∂γ) =
      (if i = j then 1 else 0) * ∫ x, f (A.height x) ∂γ := by
  have h (x : E) : A.Z i x * A.Z j x =
      (√(A.w i) * √(A.w j)) * (A.eta i x * A.eta j x) := by unfold Z; ring
  simp_rw [h, mul_assoc (√(A.w i) * √(A.w j)), integral_const_mul]
  by_cases hij : i = j
  · subst j
    rw [A.diagonal i hf hi, Real.mul_self_sqrt (A.pos i).le,
      mul_inv_cancel_left₀ (A.pos i).ne', ite_eq_left rfl, one_mul]
  · rw [A.off_diagonal hij hf, mul_zero, ite_eq_right hij, zero_mul]

theorem surface_isotropy (i j : ι) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f (A.height x)) σ) :
    (∫ x, A.Z i x * A.Z j x * f (A.height x) ∂σ) =
      (if i = j then 1 else 0) * ∫ x, f (A.height x) ∂σ := by
  let c : ℝ := if i = j then 1 else 0
  let D := fun x => A.Z i x * A.Z j x - c
  have hD : Measurable D := by unfold D; fun_prop
  have hZ : Integrable (fun x => A.Z i x * A.Z j x) σ := by
    simpa using A.Z_integrable A.ae_surface_regular i j (f := fun _ => 1) (integrable_const _)
  have hI : Integrable D σ := hZ.sub (integrable_const c)
  have hm (n : ℕ) : (∫ x, D x * A.height x ^ n ∂σ) = 0 := by
    refine homogeneous_zero (A.ne_zero i) (n := 2 * n) (by fun_prop) ?_ ?_
    · intro x r hr
      simp only [D, A.Z_smul _ _ hr, A.height_smul, mul_pow, pow_mul]
      ring
    · have h := A.height_moment n
      simp only [D, sub_mul]
      rw [integral_sub (A.Z_integrable A.ae_regular i j (f := fun t => t ^ n) h)
        (h.const_mul c), integral_const_mul, A.gaussian_isotropy i j
          (f := fun t => t ^ n) (by fun_prop) h, sub_self]
  have h := weighted_zero_of_moments A.measurable_height A.ae_surface_height hD hI hm hf
  simp only [D, sub_mul] at h
  rw [integral_sub (A.Z_integrable A.ae_surface_regular i j hi) (hi.const_mul c),
    integral_const_mul] at h
  exact sub_eq_zero.mp h

end TruthMines.ReciprocalIsotropy.Arrangement
