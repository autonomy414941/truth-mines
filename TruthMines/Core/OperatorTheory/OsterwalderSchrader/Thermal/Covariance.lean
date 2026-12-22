module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Remainder

/-!
# A periodic connected estimate from the thermal purity defect
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

theorem hasSum_spectral_weight (x : H) :
    HasSum (fun j => ‖⟪T.basis j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have hx : HasSum (fun j => ((‖⟪T.basis j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, x⟫_ℂ := by
    refine (T.basis.hasSum_inner_mul_inner x x).congr_fun fun j => ?_
    rw [← inner_conj_symm x (T.basis j), Complex.conj_mul', Complex.ofReal_pow]
  have he : (⟪x, x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, he] using Complex.reCLM.hasSum hx

theorem spectral_row_bound {i : T.Index} {b : ℝ} (hb : 0 ≤ b)
    (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i) (x : H) (n : ℕ) :
    ‖⟪x, (T.op ^ n) x⟫_ℂ‖ ≤
      T.value i ^ n * (‖⟪T.basis i, x⟫_ℂ‖ ^ 2 + b^n * ‖x‖ ^ 2) := by
  classical
  have hi := T.nonneg i
  have hx := ((hasSum_ite_eq i (‖⟪T.basis i, x⟫_ℂ‖^2)).add
    ((T.hasSum_spectral_weight x).mul_left (b^n))).mul_left (T.value i ^ n)
  refine (T.basis.hasSum_inner_mul_inner x ((T.op ^ n) x)).norm_le_of_bounded hx fun j => ?_
  rw [← T.self_pow, T.op_pow_basis, inner_smul_left, norm_mul, norm_mul,
    RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (T.nonneg _) _),
    norm_inner_symm x (T.basis j)]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, ← mul_assoc, mul_comm _ (T.value i ^ n), mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [ite_eq_right hj, zero_add]
    calc
      _ = T.value j ^ n * ‖⟪T.basis j, x⟫_ℂ‖^2 := by ring
      _ ≤ (b * T.value i) ^ n * ‖⟪T.basis j, x⟫_ℂ‖^2 := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.nonneg j) (hrest j hj) _) (sq_nonneg _)
      _ = _ := by rw [mul_pow]; ring

theorem selected_row_le {p w n : ℕ} (hn : 2*w+2*n < p)
    {b : ℝ} (hb : 0 ≤ b) {i : T.Index}
    (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i) (B : H →L[ℂ] H) :
    ‖T.row p w n B i‖ ≤ T.parallel p w B i + b^n * T.diagonal p w 0 B i := by
  have hp : 0 < p := by omega
  have hf := div_nonneg (pow_nonneg (T.nonneg i) (p-(2*w+n))) (T.pos p hp).le
  rw [row, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf]
  refine (mul_le_mul_of_nonneg_left (T.spectral_row_bound hb hrest _ n) hf).trans_eq ?_
  rw [← mul_assoc, div_mul_eq_mul_div, ← pow_add,
    show p-(2*w+n)+n = p-2*w by omega, parallel, diagonal_zero]
  ring

/-- Passage from one scalar purity defect to a bound on connected slab
correlators. No upper bound on the norm of the insertion is needed. -/
theorem covariance_bound {p w n : ℕ} (hw : 4*w < p) (hn : 2*w + 2*n < p)
    {b : ℝ} (hb : 0 ≤ b) (he : T.defect p ≤ b^p) (A : H →L[ℂ] H) :
    ‖T.covariance p w n A‖ ≤
      (T.defect p + b^n) * ‖T.covariance p w 0 A‖ +
      Real.sqrt (Real.sqrt (T.defect p * T.fourth p w A) *
        ‖T.covariance p w (2*n) A‖) := by
  have hp : 0 < p := by omega
  obtain ⟨i, -, hi⟩ := T.exists_heavy_mode hp
  have he' : 1 - T.mass p i ≤ T.defect p := hi.trans
    (mul_le_of_le_one_right (T.defect_nonneg hp) (T.mass_le_one hp i))
  let B := T.center p w A
  have hr : ‖T.row p w n B i‖ ≤ (T.defect p + b^n) * ‖T.covariance p w 0 A‖ := by
    refine (T.selected_row_le hn hb (i := i) (fun _ => T.suppress_other hp hb he hi) B).trans ?_
    rw [add_mul]
    refine add_le_add ((T.parallel_center_le (by omega : 2*w < p) A i).trans
      (mul_le_mul_of_nonneg_right he' (norm_nonneg _))) ?_
    exact mul_le_mul_of_nonneg_left (term_le_sum (T.hasSum_diagonal_zero p w (by omega) B)
      (T.diagonal_nonneg hp _ _ _) i) (pow_nonneg hb _)
  have huv := norm_add_le (T.row p w n B i) (T.pair p w n B - T.row p w n B i)
  rw [add_sub_cancel] at huv
  refine huv.trans (add_le_add hr ((T.omitted_pair_le hw hn B i).trans ?_))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right he' (norm_nonneg _))) (norm_nonneg _))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

