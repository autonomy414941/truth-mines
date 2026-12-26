module

public import TruthMines.Results.ReciprocalIsotropy.Covariance

/-!
# Exact weighted variances in arbitrary dimension

For both Gaussian and uniform angular input, the integral of the
square of a normalized off-diagonal form against Hⁿ is the integral
of Hⁿ times 2(2n+1)/(n+1) times the geometric defect. The array can
be any symmetric real array with zero diagonal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E) (Q : ι → ι → ℝ)

lemma interaction_smul (x : E) {r : ℝ} (hr : 0 < r) :
    A.interaction Q (r • x) = A.interaction Q x := by
  have he (i : ι) : A.eta i (r • x) = A.eta i x := by
    rw [eta, real_inner_smul_right, A.field_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), mul_inv, mul_div_mul_left _ _ (inv_ne_zero hr.ne')]
    rfl
  simp [interaction, he]

lemma interaction_bound : ∃ K : ℝ, ∀ x, A.Regular x → |A.interaction Q x| ≤ K := by
  obtain ⟨K, hK, h⟩ := A.eta_bound
  refine ⟨∑ i, ∑ j, |A.edge Q i j| * (K * K), fun x hx => ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h x hx i) (h x hx j) (abs_nonneg _) hK.le)
    (abs_nonneg _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "σ" => surface E

@[fun_prop] lemma measurable_interaction : Measurable (A.interaction Q) := by
  unfold interaction
  fun_prop

lemma integrable_interaction_sq {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, A.Regular x) : Integrable (fun x => A.interaction Q x ^ 2) μ := by
  obtain ⟨K, hK⟩ := A.interaction_bound Q
  refine (integrable_const (μ := μ) (K ^ 2)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (abs_le.mp (hK x hx)).1 (abs_le.mp (hK x hx)).2

private lemma moment_expand (n : ℕ) :
    (∫ x, A.interaction Q x ^ 2 * A.height x ^ n ∂γ) =
      ∑ i, ∑ j, A.edge Q i j * (∑ k, ∑ l, A.edge Q k l * A.fourth n k l i j) := by
  let f i j k l x := A.edge Q i j * (A.edge Q k l *
    (A.eta k x * A.eta l x * (A.eta i x * A.eta j x) * A.height x ^ n))
  have hi (i j k l : ι) : Integrable (f i j k l) γ :=
    ((A.fourth_integrable n k l i j).const_mul _).const_mul _
  have he (x : E) : A.interaction Q x ^ 2 * A.height x ^ n =
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l x := by
    simp only [interaction, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold f; ring
  simp_rw [he]
  have h1 (i j k : ι) : Integrable (fun x => ∑ l, f i j k l x) γ :=
    integrable_finsetSum _ fun l _ => hi i j k l
  have h2 (i j : ι) : Integrable (fun x => ∑ k, ∑ l, f i j k l x) γ :=
    integrable_finsetSum _ fun k _ => h1 i j k
  have h3 (i : ι) : Integrable (fun x => ∑ j, ∑ k, ∑ l, f i j k l x) γ :=
    integrable_finsetSum _ fun j _ => h2 i j
  rw [integral_finsetSum _ (fun i _ => h3 i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h2 i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => h1 i j k), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => hi i j k l), mul_sum]
  exact sum_congr rfl fun l _ => by unfold f fourth; rw [integral_const_mul, integral_const_mul]

variable [Nonempty ι] {Q}

theorem gaussian_variance (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0) (n : ℕ) :
    (∫ x, A.interaction Q x ^ 2 * A.height x ^ n ∂γ) =
      4 * factor n * A.defect Q * ∫ x, A.height x ^ n ∂γ := by
  rw [A.moment_expand, A.covariance_sum n hs hd, alpha]
  ring

theorem surface_variance (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0) (n : ℕ) :
    (∫ x, A.interaction Q x ^ 2 * A.height x ^ n ∂σ) =
      4 * factor n * A.defect Q * ∫ x, A.height x ^ n ∂σ := by
  rw [← integral_const_mul]
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine homogeneous_eq (A.ne_zero i) (n := 2 * n) (by fun_prop) (by fun_prop) ?_ ?_ ?_
  · intro x r hr
    rw [A.interaction_smul Q x hr, A.height_smul, mul_pow, pow_mul]
    ring
  · intro x r hr
    rw [A.height_smul, mul_pow, pow_mul]
    ring
  · rw [integral_const_mul, A.gaussian_variance hs hd]

end TruthMines.ReciprocalIsotropy.Arrangement
