module

public import TruthMines.Results.Quantization.Hessian
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Variation into an unused dimension
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
theorem span_bound (c : ι → E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range c)) ≤ Fintype.card ι := by
  classical
  have H := finrank_span_le_card (R := ℝ) (Set.range c)
  rw [Set.toFinset_card] at H
  exact H.trans (Fintype.card_range_le c)

variable [FiniteDimensional ℝ E]

omit [DecidableEq ι] in
theorem spare (c : ι → E) (hd : Fintype.card ι < Module.finrank ℝ E) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ i, ⟪c i,e⟫ = 0 := by
  let S := Submodule.span ℝ (Set.range c)
  have ht : S ≠ ⊤ := by
    intro he
    have H : Module.finrank ℝ S < Module.finrank ℝ E := (span_bound c).trans_lt hd
    rw [he, finrank_top] at H
    exact (lt_irrefl _ H)
  obtain ⟨u, hu, hn⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt (Submodule.orthogonal_eq_bot_iff (K := S)).mp ht)
  refine ⟨‖u‖⁻¹ • u, ?_, fun i => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  rw [real_inner_smul_right, (Submodule.mem_orthogonal S u).mp hu (c i)
    (Submodule.subset_span (Set.mem_range_self i)), mul_zero]

variable [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem square_mean (e : E) : (∫ x, ⟪e,x⟫^2 ∂γ) = ‖e‖^2 := by
  have h : AEMeasurable (fun x => ⟪e,x⟫) γ := by fun_prop
  have he := covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := γ)) e e
  have hz : (∫ x, ⟪e,x⟫ ∂γ) = 0 := integral_strongDual_stdGaussian (innerSL ℝ e)
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    covariance_self h, variance_eq_integral h, hz] at he
  simpa using he.symm

theorem square_int (e : E) : Integrable (fun x => ⟪e,x⟫^2) γ := by
  have h : MemLp (fun x => ⟪e,x⟫) 2 γ :=
    ((IsGaussian.hasGaussianLaw_id (μ := γ)).map_fun (innerSL ℝ e)).memLp_two
  simpa only [Pi.mul_apply, sq] using! (h.integrable_mul h)

theorem independent_square (r : ℝ) (c : ι → E) {e : E} (he : ‖e‖ = 1)
    (ho : ∀ i, ⟪c i,e⟫ = 0) (i j : ι) :
    (∫ x, ⟪e,x⟫^2 * tie (score r c x) i j ∂γ) = edge r c i j := by
  let A : E →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi fun _ => innerSL ℝ e
  let B : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i => innerSL ℝ (c i)
  have H := HasGaussianLaw.indepFun_of_covariance_eval (P := γ)
    (X := fun (_ : Unit) x => ⟪e,x⟫) (Y := fun i x => ⟪c i,x⟫)
    ((IsGaussian.hasGaussianLaw_id (μ := γ)).map_fun (A.prod B)) (fun _ k => by
      rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
        innerSL_apply_apply, real_inner_comm, ho])
  have K : IndepFun (fun x => ⟪e,x⟫^2) (fun x => tie (score r c x) i j) γ :=
    H.comp (φ := fun (z : Unit → ℝ) => z () ^ 2)
      (ψ := fun (z : ι → ℝ) => tie (fun k => z k - r*‖c k‖^2/2) i j) (by fun_prop) (by fun_prop)
  rw [K.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop),
    square_mean, he, one_pow, one_mul]
  rfl

theorem vertical_term (r : ℝ) (c : ι → E) {e : E} (he : ‖e‖ = 1)
    (ho : ∀ i, ⟪c i,e⟫ = 0) (a : ι → ℝ) (i : ι) :
    (∫ x, acceleration r c (fun j => a j • e) 0 i x ∂γ) =
      -(a i * (diag r c i * a i + ∑ j ∈ others i, edge r c i j * a j)) := by
  let f (x : E) := win (score r c x) i
  let g (j : ι) (x : E) := ⟪e,x⟫^2 * tie (score r c x) i j
  have hf : Integrable f γ := ((win_weight ..).comp (continuous_score ..)).integ
  have hg (j : ι) : Integrable (g j) γ := (square_int e).mul_bdd
    ((tie_weight i j).comp (continuous_score r c)).cont.aestronglyMeasurable
    (ae_of_all _ fun _ => (tie_weight ..).norm_le _)
  have hu (x : E) : acceleration r c (fun j => a j • e) 0 i x =
      -(r * (a i)^2) * f x + ∑ j ∈ others i, (a i * (a i-a j)) * g j x := by
    simp only [acceleration, moved_zero, speed, real_inner_smul_left, real_inner_smul_right,
      ho, mul_zero, zero_mul, sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, f, g]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (j : ι) (_ : j ∈ others i) :=
    (hg j).const_mul (a i * (a i-a j))
  simp_rw [hu]
  rw [integral_add (hf.const_mul _) (integrable_finsetSum _ hi), integral_const_mul,
    integral_finsetSum _ hi]
  have hk (j : ι) : (∫ x, g j x ∂γ) = edge r c i j := independent_square r c he ho i j
  have hv (j : ι) : a i * (a i - a j) * edge r c i j =
      (a i)^2 * edge r c i j - a i * (edge r c i j * a j) := by ring
  simp only [integral_const_mul, hk, diag, degree, hv, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change -(r * a i^2) * prob r c i + _ = _
  ring

end TruthMines.Results.Quantization
