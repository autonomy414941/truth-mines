module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Insertion
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode

/-!
# Vacuum projection for centered thermal insertions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- Modal part of the zero-delay norm parallel to the designated input mode. -/
def parallel (p w : ℕ) (A : H →L[ℂ] H) (i : T.Index) : ℝ :=
  T.value i ^ (p-2*w) / T.Z p * ‖⟪T.basis i, A (T.basis i)⟫_ℂ‖ ^ 2

theorem parallel_le {p : ℕ} (hp : 0 < p) (w : ℕ) (A : H →L[ℂ] H) (i : T.Index) :
    T.parallel p w A i ≤ T.diagonal p w 0 A i := by
  rw [diagonal_zero, parallel]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    (div_nonneg (pow_nonneg (T.nonneg _) _) (T.pos _ hp).le)
  simpa only [T.basis.orthonormal.1 i, one_mul] using
    norm_inner_le_norm (𝕜 := ℂ) (T.basis i) (A (T.basis i))

theorem mean_term_sq {p w : ℕ} (hp : 2*w < p) (A : H →L[ℂ] H) (i : T.Index) :
    ‖((T.value i ^ (p-w) / T.Z p : ℝ) : ℂ) *
      ⟪T.basis i, A (T.basis i)⟫_ℂ‖ ^ 2 = T.mass p i * T.parallel p w A i := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (pow_nonneg (T.nonneg i) _) (T.pos p (by omega)).le),
    mul_pow, div_pow, mass, parallel, ← pow_mul, show (p - w) * 2 = p + (p-2*w) by omega,
    pow_add]
  ring

/-- A sharp centered trace estimate. Cauchy–Schwarz on the omitted modes
saves the selected mode's own diagonal contribution. -/
theorem parallel_center_le {p w : ℕ} (hp : 2*w < p) (A : H →L[ℂ] H) (i : T.Index) :
    T.parallel p w (T.center p w A) i ≤
      (1 - T.mass p i) * ‖T.covariance p w 0 A‖ := by
  classical
  have hpos : 0 < p := by omega
  have h := squared_trace_le (hasSum_ite_sub_hasSum (T.hasSum_center p w (by omega) A) i)
    (hasSum_ite_sub_hasSum (T.hasSum_mass hpos) i)
    (hasSum_ite_sub_hasSum (T.hasSum_diagonal_zero p w hp (T.center p w A)) i)
    (fun _ => by split; exact le_rfl; exact T.mass_nonneg hpos _)
    (fun _ => by split; exact le_rfl; exact T.diagonal_nonneg hpos _ _ _ _)
    (fun j => by
      by_cases he : j = i
      · simp [he]
      · simp only [ite_eq_right he, T.mean_term_sq hp]
        exact mul_le_mul_of_nonneg_left (T.parallel_le hpos _ _ _) (T.mass_nonneg hpos _))
  rw [zero_sub, norm_neg, T.mean_term_sq hp] at h
  have haux := mul_le_mul_of_nonneg_left
    (T.parallel_le hpos w (T.center p w A) i) (sub_nonneg.mpr (T.mass_le_one hpos i))
  unfold covariance
  linarith only [h, haux]

/-- Thermal vacuum dominance for a finite width insertion. For a top
mode `i`, the prefactor is exactly the partition function relative to
the vacuum minus one. No common operator norm bound is used. -/
theorem vacuum_mean_le {p w : ℕ} (hp : 2*w < p) (A : H →L[ℂ] H)
    (i : T.Index) (hi : 0 < T.value i) :
    ‖T.mean p w A - ⟪T.basis i, A (T.basis i)⟫_ℂ / (T.value i : ℂ)^w‖ ^ 2 ≤
      (T.Z p / T.value i ^ p - 1) * ‖T.covariance p w 0 A‖ := by
  have hz := T.pos p (by omega)
  have hc : (T.value i : ℂ) ^ w ≠ 0 := pow_ne_zero w (Complex.ofReal_ne_zero.mpr hi.ne')
  have eq : ⟪T.basis i, T.center p w A (T.basis i)⟫_ℂ =
      -(T.mean p w A - ⟪T.basis i, A (T.basis i)⟫_ℂ / (T.value i : ℂ)^w) *
        (T.value i : ℂ)^w := by
    simp only [center, sub_apply, smul_apply, T.op_pow_basis, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, T.basis.orthonormal.1 i,
      RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_pow]
    field_simp
    ring
  have h := T.parallel_center_le hp A i
  rw [parallel, eq, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hi.le, mul_pow] at h
  have ha : T.value i ^ (p - 2 * w) * (T.value i ^ w)^2 = T.value i ^ p := by
    rw [← pow_mul, ← pow_add, show p - 2 * w + w * 2 = p by omega]
  apply (mul_le_mul_iff_right₀ (show 0 < T.mass p i by
    unfold mass; positivity)).mp
  convert h using 1
  · rw [mass]
    linear_combination (norm := ring) -(‖T.mean p w A - ⟪T.basis i, A (T.basis i)⟫_ℂ /
      (T.value i : ℂ) ^ w‖ ^ 2 / T.Z p) * ha
  · rw [mass]
    field_simp

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
