module

public import TruthMines.ReciprocalIsotropy.Differentiation
public import TruthMines.ReciprocalIsotropy.Fourth

/-!
# Varying one weight

Add t to a single weight and renormalize. Differentiating the second
moments gives linear equations for contractions of the fourth moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (A : Arrangement ι E)

section Perturbation
variable [DecidableEq ι] (k : ι) (t : ℝ) (ht : 0 < A.w k + t) (ht' : 0 < 1 + t)

private def move : Arrangement ι E where
  v := A.v
  unit := A.unit
  distinct := A.distinct
  w i := (A.w i + if k = i then t else 0) / (1 + t)
  pos i := div_pos (by
    split_ifs with h
    · exact h ▸ ht
    · simpa using A.pos i) ht'
  mass := by rw [← sum_div, sum_add_distrib, A.mass]; simp [ht'.ne']

private lemma move_field (x : E) :
    (A.move k t ht ht').field x =
      (1 + t)⁻¹ • (A.field x + (t * ⟪A.v k, x⟫⁻¹) • A.v k) := by
  simp only [field, move, div_eq_mul_inv,
    mul_comm _ (1 + t)⁻¹, mul_smul, ← smul_sum]
  congr 1
  simp [add_smul, sum_add_distrib, ite_smul]

private lemma move_height {x : E} (hx : A.Regular x) :
    (A.move k t ht ht').height x = (1 + t) ^ 2 * A.height x /
      denom (A.coeff k x) (A.eta k x) t := by
  have hn := norm_ne_zero_iff.mpr (A.field_ne hx)
  have he : ‖A.field x + (t * ⟪A.v k, x⟫⁻¹) • A.v k‖ ^ 2 =
      ‖A.field x‖ ^ 2 * denom (A.coeff k x) (A.eta k x) t := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (A.v k),
      norm_smul, A.unit, mul_one, Real.norm_eq_abs, sq_abs]
    unfold denom coeff eta height
    field_simp
  rw [height, A.move_field k t ht ht', norm_smul, mul_pow, he, Real.norm_eq_abs, sq_abs,
    inv_pow, mul_inv, mul_inv, inv_inv, height, div_eq_mul_inv, mul_assoc]

private lemma move_eta (i j : ι) (n : ℕ) {x : E} (hx : A.Regular x) :
    let B := A.move k t ht ht'
    A.eta i x * A.eta j x * A.height x ^ n / denom (A.coeff k x) (A.eta k x) t ^ (n + 1) =
      B.eta i x * B.eta j x * B.height x ^ n / (1 + t) ^ (2 * n + 2) := by
  dsimp only
  rw [A.eta_mul, eta_mul, A.move_height k t ht ht' hx, pow_add _ (2 * n), pow_mul, pow_succ,
    div_pow, mul_pow]
  change _ = ⟪A.v i, x⟫⁻¹ * ⟪A.v j, x⟫⁻¹ * _ * _ / _
  have hn := ht'.ne'
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

end Perturbation

variable [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

private lemma move_average {i j k : ι} (h : i ≠ j ∨ i ≠ k) (n : ℕ)
    (t : ℝ) (ht : 0 < A.w k + t) (ht' : 0 < 1 + t) :
    (∫ x, A.eta i x * A.eta j x * A.height x ^ n /
      denom (A.coeff k x) (A.eta k x) t ^ (n + 1) ∂γ) =
      (∫ x, A.eta i x * A.eta j x * A.height x ^ n ∂γ) / (1 + t) ^ (2 * n + 1) := by
  classical
  let B := A.move k t ht ht'
  have he : (∫ x, B.eta i x * B.eta j x * B.height x ^ n ∂γ) =
      (1 + t) * (∫ x, A.eta i x * A.eta j x * A.height x ^ n ∂γ) := by
    by_cases hij : i = j
    · subst j
      have hw : B.w i = A.w i / (1+t) := by
        simp [B, move, Ne.symm (h.resolve_left (not_not.mpr rfl))]
      have hh : (∫ x, B.height x ^ n ∂γ) = ∫ x, A.height x ^ n ∂γ := by
        rw [← integral_map (f := fun t : ℝ => t ^ n) B.measurable_height.aemeasurable
          (by fun_prop), B.height_distrib A, integral_map (by fun_prop) (by fun_prop)]
      rw [B.diagonal i (f := fun t => t ^ n) (by fun_prop) (B.height_moment n),
        A.diagonal i (f := fun t => t ^ n) (by fun_prop) (A.height_moment n), hw, hh, inv_div,
        div_eq_mul_inv, mul_assoc]
    · rw [B.off_diagonal hij (f := fun t => t ^ n) (by fun_prop),
        A.off_diagonal hij (f := fun t => t ^ n) (by fun_prop), mul_zero]
  refine Eq.trans (integral_congr_ae (A.ae_regular.mono fun _ hx =>
    A.move_eta k t ht ht' i j n hx)) ?_
  rw [integral_div, he, pow_succ _ (2*n+1), mul_comm _ (1+t), mul_div_mul_left _ _ ht'.ne']

omit [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coeff_bound (i : ι) {x : E} (hx : A.Regular x) :
    |A.coeff i x| ≤ |A.eta i x| := by
  have hn := norm_pos_iff.mpr (A.field_ne hx)
  have he : A.coeff i x = ⟪A.v i, A.field x⟫ / ‖A.field x‖ * A.eta i x := by
    unfold coeff eta height
    field_simp
  rw [he, abs_mul, abs_div, abs_norm]
  refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_iff₀ hn).mpr ?_)
  simpa only [A.unit] using abs_real_inner_le_norm (A.v i) (A.field x)

/-- Relative factor between the unweighted and defect-weighted H moments. -/
def factor (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))

private lemma vary {i j k : ι} (h : i ≠ j ∨ i ≠ k) (n : ℕ) :
    (∫ x, A.eta i x * A.eta j x * A.height x ^ n * A.coeff k x ∂γ) =
      factor n * ∫ x, A.eta i x * A.eta j x * A.height x ^ n ∂γ := by
  obtain ⟨K, _, hK⟩ := A.eta_bound
  let f := fun x => A.eta i x * A.eta j x * A.height x ^ n
  let C := ∫ x, f x ∂γ
  have hb : ∀ᵐ x ∂γ, |A.coeff k x| ≤ K ∧ |A.eta k x| ≤ K :=
    A.ae_regular.mono fun x hx => ⟨(A.coeff_bound k hx).trans (hK x hx k), hK x hx k⟩
  have hf : Integrable f γ := A.eta_integrable i j (f := fun t => t ^ n) (A.height_moment n)
  have h₁ := integral_variation n (f := f) (by unfold f; fun_prop) hf
    (A.measurable_coeff k) (A.measurable_eta k) hb
  have h₂ : HasDerivAt (fun t : ℝ => C / (1 + t) ^ (2*n+1))
      (-(2 * (n : ℝ) + 1) * C) 0 := by
    convert (hasDerivAt_const (0 : ℝ) C).div
      (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow (2*n+1)) (by simp) using 1
    simp [Pi.pow_apply]
    ring
  have he : (fun t => ∫ x, f x / denom (A.coeff k x) (A.eta k x) t ^ (n + 1) ∂γ)
      =ᶠ[𝓝 (0 : ℝ)] fun t => C / (1+t) ^ (2*n+1) := by
    filter_upwards [lt_mem_nhds (neg_neg_of_pos (A.pos k)), lt_mem_nhds (neg_neg_of_pos one_pos)]
      with t ht ht'
    exact A.move_average h n t (by linarith) (by linarith)
  have H := h₁.unique (h₂.congr_of_eventuallyEq he)
  change (∫ x, f x * A.coeff k x ∂γ) = factor n * C
  rw [factor, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

def contraction (n : ℕ) (i j k : ι) : E :=
  ∑ l, (A.w l * A.fourth n i j k l) • A.v l

def alpha (n : ℕ) := factor n * ∫ x, A.height x ^ n ∂γ

private lemma projection {i j k : ι} (h : i ≠ j ∨ i ≠ k) (n : ℕ) :
    ⟪A.v k, A.contraction n i j k⟫ =
      factor n * ∫ x, A.eta i x * A.eta j x * A.height x ^ n ∂γ := by
  rw [← A.vary h]
  let g := fun l x => A.eta i x * A.eta j x * (A.eta k x * A.eta l x) * A.height x ^ n
  have he (x : E) : A.eta i x * A.eta j x * A.height x ^ n * A.coeff k x =
      ∑ l, (A.w l * ⟪A.v k, A.v l⟫) * g l x := by
    rw [A.coeff_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold g; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => (A.fourth_integrable n i j k l).const_mul
    (A.w l * ⟪A.v k, A.v l⟫)), contraction, inner_sum]
  exact sum_congr rfl fun l _ => by
    rw [real_inner_smul_right, integral_const_mul]
    unfold fourth
    ring

lemma contraction_off (n : ℕ) {i j : ι} (h : i ≠ j) (k : ι) :
    ⟪A.v k, A.contraction n i j k⟫ = 0 := by
  rw [A.projection (Or.inl h), A.off_diagonal h (f := fun t => t ^ n) (by fun_prop), mul_zero]

lemma contraction_diag (n : ℕ) {i k : ι} (h : i ≠ k) :
    ⟪A.v k, A.contraction n i i k⟫ = A.alpha n / A.w i := by
  rw [A.projection (Or.inr h), A.diagonal i (f := fun t => t ^ n) (by fun_prop)
    (A.height_moment n), alpha, div_eq_mul_inv]
  ring

end TruthMines.ReciprocalIsotropy.Arrangement
