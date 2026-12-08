import TruthMines.AlmostHadamardAmplification.FourierAndRealFactors

/-!
# Main Flagship Theorems: Almost-Hadamard Amplification

This file bundles the main theorems formalizing `experiments/almost-hadamard-amplification/README.md`:

1. **Universal order-four Hadamard characterization** (`isFlat_iff_forall_hadamard4_isLocalMax`,
   `isFlat_iff_forall_hadamard4_isLocalMax_one`, `isFlat_iff_forall_hadamard4_isLocalMin`):
   a complex unitary matrix `U ∈ U(n)` is flat if and only if `U ⊗ hadamard4 z` is a local
   maximizer of `E_p` on `U(4n)` for every `z` on the unit circle (when `0 < p < 2`, including
   `p = 1`), and likewise for local minimizers when `p > 2`.
2. **Cyclic Fourier amplification** (`isFlat_iff_eventually_fourier_isLocalMax`,
   `isFlat_iff_eventually_fourier_isLocalMin`):
   a unitary `U ∈ U(n)` is flat if and only if `U ⊗ fourierMatrix m` is eventually a local
   maximizer of `E_p` (`0 < p < 2`) or local minimizer (`p > 2`).
3. **Exact rational control witness** (`controlWitnessU`, `controlWitnessC`):
   for the nonflat `2 × 2` orthogonal rotation `[[3/5, 4/5], [-4/5, 3/5]]` and Hermitian tangent
   `C = [[0, i], [-i, 0]]`, tensoring with `hadamard4 (-1)` at phase `π/2` yields exact `E_1`
   curvature `14 / 15 > 0` (proving `U ⊗ hadamard4 (-1)` is not a local maximizer), while
   tensoring with `hadamard4 1` at phase `0` yields exact `E_1` curvature `-56 / 5`.
-/

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker
open TruthMines.Core

namespace TruthMines.AlmostHadamardAmplification

/-! ## Universal order-four Hadamard characterization -/

/-- Universal order-four characterization for `0 < p < 2`: a unitary matrix `U ∈ U(n)` is flat
if and only if `U ⊗ hadamard4 z` is a local maximizer of `E_p` on `U(4n)` for every `‖z‖ = 1`. -/
theorem isFlat_iff_forall_hadamard4_isLocalMax {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsFlat U ↔ ∀ z : ℂ, ‖z‖ = 1 → IsLocalMaxOnUnitary p (U ⊗ₖ hadamard4 z) := by
  constructor
  · intro hflat z hz
    exact flat_isLocalMaxOnUnitary hp0 hp2
      (kronecker_mem_unitaryGroup hU (hadamard4_mem_unitaryGroup hz))
      (hflat.kronecker (hadamard4_isFlat hz))
  · intro h
    by_contra hnonflat
    rcases nonflat_exists_hadamard4_not_isLocalMax hp0 hp2 hU hnonflat with ⟨z, hz, hnot⟩
    exact hnot (h z hz)

/-- Flagship `p = 1` specialization: a unitary matrix `U ∈ U(n)` is flat if and only if
`U ⊗ hadamard4 z` is a local maximizer of `E_1` on `U(4n)` for every `‖z‖ = 1`. -/
theorem isFlat_iff_forall_hadamard4_isLocalMax_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsFlat U ↔ ∀ z : ℂ, ‖z‖ = 1 → IsLocalMaxOnUnitary 1 (U ⊗ₖ hadamard4 z) :=
  isFlat_iff_forall_hadamard4_isLocalMax (by norm_num) (by norm_num) hU

/-- Universal order-four characterization for `p > 2`: a unitary matrix `U ∈ U(n)` is flat
if and only if `U ⊗ hadamard4 z` is a local minimizer of `E_p` on `U(4n)` for every `‖z‖ = 1`. -/
theorem isFlat_iff_forall_hadamard4_isLocalMin {n : ℕ} {p : ℝ} (hp2 : 2 < p)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsFlat U ↔ ∀ z : ℂ, ‖z‖ = 1 → IsLocalMinOnUnitary p (U ⊗ₖ hadamard4 z) := by
  constructor
  · intro hflat z hz
    exact flat_isLocalMinOnUnitary hp2
      (kronecker_mem_unitaryGroup hU (hadamard4_mem_unitaryGroup hz))
      (hflat.kronecker (hadamard4_isFlat hz))
  · intro h
    by_contra hnonflat
    rcases nonflat_exists_hadamard4_not_isLocalMin hp2 hU hnonflat with ⟨z, hz, hnot⟩
    exact hnot (h z hz)

/-! ## Cyclic Fourier characterizations -/

/-- Eventual cyclic Fourier characterization for `0 < p < 2`: a unitary `U ∈ U(n)` is flat if and
only if `U ⊗ fourierMatrix m` is a local maximizer of `E_p` for all sufficiently large `m`. -/
theorem isFlat_iff_eventually_fourier_isLocalMax {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsFlat U ↔ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → IsLocalMaxOnUnitary p (U ⊗ₖ fourierMatrix m) := by
  constructor
  · intro hflat
    refine ⟨1, fun m hm => ?_⟩
    exact flat_isLocalMaxOnUnitary hp0 hp2
      (kronecker_mem_unitaryGroup hU (fourierMatrix_mem_unitaryGroup (by omega)))
      (hflat.kronecker (fourierMatrix_isFlat m))
  · rintro ⟨M, hM⟩
    by_contra hnonflat
    rcases nonflat_fourier_eventually_not_isLocalMax hp0 hp2 hU hnonflat with ⟨M₀, hM₀⟩
    exact hM₀ (max M M₀) (le_max_right M M₀) (hM (max M M₀) (le_max_left M M₀))

/-- All-orders cyclic Fourier characterization for `0 < p < 2`. -/
theorem isFlat_iff_forall_fourier_isLocalMax {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsFlat U ↔ ∀ m : ℕ, 1 ≤ m → IsLocalMaxOnUnitary p (U ⊗ₖ fourierMatrix m) := by
  constructor
  · intro hflat m hm
    exact flat_isLocalMaxOnUnitary hp0 hp2
      (kronecker_mem_unitaryGroup hU (fourierMatrix_mem_unitaryGroup (by omega)))
      (hflat.kronecker (fourierMatrix_isFlat m))
  · intro h
    exact (isFlat_iff_eventually_fourier_isLocalMax hp0 hp2 hU).mpr ⟨1, h⟩

/-- Eventual cyclic Fourier characterization for `p > 2`: a unitary `U ∈ U(n)` is flat if and
only if `U ⊗ fourierMatrix m` is a local minimizer of `E_p` for all sufficiently large `m`. -/
theorem isFlat_iff_eventually_fourier_isLocalMin {n : ℕ} {p : ℝ} (hp2 : 2 < p)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsFlat U ↔ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → IsLocalMinOnUnitary p (U ⊗ₖ fourierMatrix m) := by
  constructor
  · intro hflat
    refine ⟨1, fun m hm => ?_⟩
    exact flat_isLocalMinOnUnitary hp2
      (kronecker_mem_unitaryGroup hU (fourierMatrix_mem_unitaryGroup (by omega)))
      (hflat.kronecker (fourierMatrix_isFlat m))
  · rintro ⟨M, hM⟩
    by_contra hnonflat
    rcases nonflat_fourier_eventually_not_isLocalMin hp2 hU hnonflat with ⟨M₀, hM₀⟩
    exact hM₀ (max M M₀) (le_max_right M M₀) (hM (max M M₀) (le_max_left M M₀))

/-- All-orders cyclic Fourier characterization for `p > 2`. -/
theorem isFlat_iff_forall_fourier_isLocalMin {n : ℕ} {p : ℝ} (hp2 : 2 < p)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsFlat U ↔ ∀ m : ℕ, 1 ≤ m → IsLocalMinOnUnitary p (U ⊗ₖ fourierMatrix m) := by
  constructor
  · intro hflat m hm
    exact flat_isLocalMinOnUnitary hp2
      (kronecker_mem_unitaryGroup hU (fourierMatrix_mem_unitaryGroup (by omega)))
      (hflat.kronecker (fourierMatrix_isFlat m))
  · intro h
    exact (isFlat_iff_eventually_fourier_isLocalMin hp2 hU).mpr ⟨1, h⟩

/-! ## Exact rational control witness (`14/15` vs `-56/5`) -/

section RationalControlWitness

/-- Exact nonflat `2 × 2` orthogonal control seed `[[3/5, 4/5], [-4/5, 3/5]]`. -/
noncomputable def controlWitnessU : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(3 / 5 : ℂ), (4 / 5 : ℂ)], ![(-4 / 5 : ℂ), (3 / 5 : ℂ)]]

/-- Exact Hermitian Pauli-`Y` seed tangent `[[0, i], [-i, 0]]`. -/
def controlWitnessC : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, Complex.I], ![-Complex.I, 0]]

theorem controlWitnessU_mem_unitaryGroup :
    controlWitnessU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change controlWitnessU * controlWitnessUᴴ = 1
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [controlWitnessU] <;>
    norm_num

theorem controlWitnessC_isHermitian : controlWitnessC.IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [controlWitnessC]

theorem controlWitnessC_mul_self : controlWitnessC * controlWitnessC = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [controlWitnessC]

private lemma norm_three_fifths : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by
  have h : (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

private lemma norm_four_fifths : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by
  have h : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

private lemma norm_neg_four_fifths : ‖(-4 / 5 : ℂ)‖ = 4 / 5 := by
  have h : (-4 / 5 : ℂ) = ((-4 / 5 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
  norm_num

theorem controlWitnessU_ne_zero (a b : Fin 2) : controlWitnessU a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp [controlWitnessU]

theorem controlWitnessU_not_isFlat : ¬ IsFlat controlWitnessU := by
  intro hflat
  have h00 := hflat.norm_sq 0 0
  simp only [controlWitnessU, Matrix.cons_val_zero, norm_three_fifths, Fintype.card_fin] at h00
  norm_num at h00

private lemma controlWitnessU_entryPhase_00 : entryPhase controlWitnessU 0 0 = 1 := by
  rw [entryPhase_apply_of_ne_zero (controlWitnessU_ne_zero 0 0)]
  simp only [controlWitnessU, Matrix.cons_val_zero, norm_three_fifths]
  push_cast
  norm_num

private lemma controlWitnessU_entryPhase_01 : entryPhase controlWitnessU 0 1 = 1 := by
  rw [entryPhase_apply_of_ne_zero (controlWitnessU_ne_zero 0 1)]
  simp only [controlWitnessU, Matrix.cons_val_zero, Matrix.cons_val_one, norm_four_fifths]
  push_cast
  norm_num

private lemma controlWitnessU_entryPhase_10 : entryPhase controlWitnessU 1 0 = -1 := by
  rw [entryPhase_apply_of_ne_zero (controlWitnessU_ne_zero 1 0)]
  simp only [controlWitnessU, Matrix.cons_val_one, Matrix.cons_val_zero, norm_neg_four_fifths]
  push_cast
  norm_num

private lemma controlWitnessU_entryPhase_11 : entryPhase controlWitnessU 1 1 = 1 := by
  rw [entryPhase_apply_of_ne_zero (controlWitnessU_ne_zero 1 1)]
  simp only [controlWitnessU, Matrix.cons_val_one, Matrix.cons_val_zero, norm_three_fifths]
  push_cast
  norm_num

private lemma controlWitnessUC_00 :
    (controlWitnessU * controlWitnessC) 0 0 = -(4 / 5 : ℂ) * Complex.I := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [controlWitnessU, controlWitnessC]

private lemma controlWitnessUC_01 :
    (controlWitnessU * controlWitnessC) 0 1 = (3 / 5 : ℂ) * Complex.I := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [controlWitnessU, controlWitnessC]

private lemma controlWitnessUC_10 :
    (controlWitnessU * controlWitnessC) 1 0 = -(3 / 5 : ℂ) * Complex.I := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [controlWitnessU, controlWitnessC]

private lemma controlWitnessUC_11 :
    (controlWitnessU * controlWitnessC) 1 1 = -(4 / 5 : ℂ) * Complex.I := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [controlWitnessU, controlWitnessC]
  ring

private lemma controlWitness_accel_sum :
    (∑ a : Fin 2, ∑ b : Fin 2,
      ‖controlWitnessU a b‖ ^ ((1 : ℝ) - 2) *
        (star (controlWitnessU a b) * (controlWitnessU * (controlWitnessC * controlWitnessC)) a b).re) =
      14 / 5 := by
  rw [controlWitnessC_mul_self, Matrix.mul_one]
  have hterm : ∀ a b : Fin 2,
      ‖controlWitnessU a b‖ ^ ((1 : ℝ) - 2) *
        (star (controlWitnessU a b) * controlWitnessU a b).re = ‖controlWitnessU a b‖ := by
    intro a b
    rw [complex_star_mul_eq_norm_sq, Complex.ofReal_re, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (controlWitnessU_ne_zero a b))]
  simp_rw [hterm]
  simp only [Fin.sum_univ_two, controlWitnessU, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_three_fifths, norm_four_fifths, norm_neg_four_fifths]
  norm_num

private lemma hadamard4Generator_phase_cond (θ : ℝ) (ab cd : Fin 2 × Fin 2) :
    ((hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) * hadamard4Generator θ) ab cd *
        star (entryPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) ab cd) *
        Complex.exp (-(Complex.I * (θ : ℂ)))).im = 0 := by
  have hz : ‖Complex.exp (-(2 * Complex.I * (θ : ℂ)))‖ = 1 := by
    have : -(2 * Complex.I * (θ : ℂ)) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I (-2 * θ)
  have hne : hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd ≠ 0 :=
    (hadamard4_isFlat hz).ne_zero ab cd
  rw [hadamard4_mul_generator]
  have hcancel :
      Complex.exp (Complex.I * (θ : ℂ)) * (hadamard4Mask ab cd : ℂ) *
          hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd *
          star (entryPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) ab cd) *
          Complex.exp (-(Complex.I * (θ : ℂ))) =
        ((hadamard4Mask ab cd * ‖hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd‖ : ℝ) : ℂ) := by
    calc Complex.exp (Complex.I * (θ : ℂ)) * (hadamard4Mask ab cd : ℂ) *
            hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd *
            star (entryPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) ab cd) *
            Complex.exp (-(Complex.I * (θ : ℂ)))
        = (hadamard4Mask ab cd : ℂ) *
            (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd *
              star (entryPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) ab cd)) *
            (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) := by ring
      _ = (hadamard4Mask ab cd : ℂ) *
            (‖hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd‖ : ℂ) * 1 := by
          rw [mul_star_entryPhase_of_ne_zero hne, ← Complex.exp_add]
          simp
      _ = ((hadamard4Mask ab cd * ‖hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd‖ : ℝ) : ℂ) := by
          push_cast; ring
  rw [hcancel, Complex.ofReal_im]

private lemma controlWitness_normalizedCurvature_pi_div_two :
    normalizedCurvature 1 (Real.pi / 2) controlWitnessU controlWitnessC = 7 / 30 := by
  unfold normalizedCurvature
  rw [controlWitness_accel_sum]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  simp only [hexp, Fin.sum_univ_two, controlWitnessU_entryPhase_00, controlWitnessU_entryPhase_01,
    controlWitnessU_entryPhase_10, controlWitnessU_entryPhase_11,
    controlWitnessUC_00, controlWitnessUC_01, controlWitnessUC_10, controlWitnessUC_11,
    star_one, star_neg, mul_one, mul_neg]
  have him00 : (Complex.I * (-(4 / 5 : ℂ) * Complex.I)).im = 0 := by
    have : Complex.I * (-(4 / 5 : ℂ) * Complex.I) = ((4 / 5 : ℝ) : ℂ) := by
      push_cast; linear_combination -(4 / 5 : ℂ) * Complex.I_sq
    rw [this, Complex.ofReal_im]
  have him01 : (Complex.I * ((3 / 5 : ℂ) * Complex.I)).im = 0 := by
    have : Complex.I * ((3 / 5 : ℂ) * Complex.I) = ((-3 / 5 : ℝ) : ℂ) := by
      push_cast; linear_combination (3 / 5 : ℂ) * Complex.I_sq
    rw [this, Complex.ofReal_im]
  have him10 : (-(Complex.I * (-(3 / 5 : ℂ) * Complex.I))).im = 0 := by
    have : -(Complex.I * (-(3 / 5 : ℂ) * Complex.I)) = ((-3 / 5 : ℝ) : ℂ) := by
      push_cast; linear_combination (3 / 5 : ℂ) * Complex.I_sq
    rw [this, Complex.ofReal_im]
  rw [him00, him01, him10]
  simp only [controlWitnessU, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_neg,
    Complex.norm_I, mul_one, norm_three_fifths, norm_four_fifths, norm_neg_four_fifths,
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

private lemma controlWitness_normalizedCurvature_zero :
    normalizedCurvature 1 0 controlWitnessU controlWitnessC = -14 / 5 := by
  unfold normalizedCurvature
  rw [controlWitness_accel_sum]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Fin.sum_univ_two,
    controlWitnessU_entryPhase_00, controlWitnessU_entryPhase_01,
    controlWitnessU_entryPhase_10, controlWitnessU_entryPhase_11,
    controlWitnessUC_00, controlWitnessUC_01, controlWitnessUC_10, controlWitnessUC_11,
    star_one, star_neg, mul_one, mul_neg]
  have him00 : (-(4 / 5 : ℂ) * Complex.I).im = -4 / 5 := by
    rw [show -(4 / 5 : ℂ) * Complex.I = ((-4 / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]
  have him01 : ((3 / 5 : ℂ) * Complex.I).im = 3 / 5 := by
    rw [show (3 / 5 : ℂ) * Complex.I = ((3 / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]
  have him10 : (-(-(3 / 5 : ℂ) * Complex.I)).im = 3 / 5 := by
    rw [show -(-(3 / 5 : ℂ) * Complex.I) = ((3 / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]
  rw [him00, him01, him10]
  simp only [controlWitnessU, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_neg,
    Complex.norm_I, mul_one, norm_three_fifths, norm_four_fifths, norm_neg_four_fifths,
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

/-- Exact rational control curvature at selected phase `θ = π/2` (`z = -1`):
`E_1''(0) = 14 / 15 > 0`. -/
theorem controlWitness_curvature_pi_div_two :
    entryEnergyCurvature 1 (controlWitnessU ⊗ₖ hadamard4 (-1))
      (controlWitnessC ⊗ₖ hadamard4Generator (Real.pi / 2)) = 14 / 15 := by
  have hz : Complex.exp (-(2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -1 := by
    have harg : -(2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hH_unit : hadamard4 (-1) ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    hadamard4_mem_unitaryGroup (by simp)
  have hH_flat : IsFlat (hadamard4 (-1)) := hadamard4_isFlat (by simp)
  have hphase : ∀ ab cd,
      ((hadamard4 (-1) * hadamard4Generator (Real.pi / 2)) ab cd *
        star (entryPhase (hadamard4 (-1)) ab cd) *
        Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))).im = 0 := by
    intro ab cd
    have h := hadamard4Generator_phase_cond (Real.pi / 2) ab cd
    rwa [hz] at h
  rw [entryEnergyCurvature_kronecker_of_phase 1 (Real.pi / 2) hH_unit hH_flat
      (hadamard4Generator_isHermitian (Real.pi / 2)) hphase,
    hadamard4Generator_hsNormSq, controlWitness_normalizedCurvature_pi_div_two]
  have hcard : ((Fintype.card (Fin 2 × Fin 2) : ℝ) ^ (1 - (1 : ℝ) / 2)) = 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, show (2 * 2 : ℕ) = 4 by rfl, Nat.cast_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcard]
  norm_num

/-- Exact rational control curvature at perpendicular phase `θ = 0` (`z = 1`):
`E_1''(0) = -56 / 5`. -/
theorem controlWitness_curvature_zero :
    entryEnergyCurvature 1 (controlWitnessU ⊗ₖ hadamard4 1)
      (controlWitnessC ⊗ₖ hadamard4Generator 0) = -56 / 5 := by
  have hz : Complex.exp (-(2 * Complex.I * ((0 : ℝ) : ℂ))) = 1 := by simp
  have hH_unit : hadamard4 1 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    hadamard4_mem_unitaryGroup (by simp)
  have hH_flat : IsFlat (hadamard4 1) := hadamard4_isFlat (by simp)
  have hphase : ∀ ab cd,
      ((hadamard4 1 * hadamard4Generator 0) ab cd *
        star (entryPhase (hadamard4 1) ab cd) *
        Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ)))).im = 0 := by
    intro ab cd
    have h := hadamard4Generator_phase_cond 0 ab cd
    rwa [hz] at h
  rw [entryEnergyCurvature_kronecker_of_phase 1 0 hH_unit hH_flat
      (hadamard4Generator_isHermitian 0) hphase,
    hadamard4Generator_hsNormSq, controlWitness_normalizedCurvature_zero]
  have hcard : ((Fintype.card (Fin 2 × Fin 2) : ℝ) ^ (1 - (1 : ℝ) / 2)) = 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, show (2 * 2 : ℕ) = 4 by rfl, Nat.cast_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcard]
  norm_num

/-- Consequence of the exact rational witness: `controlWitnessU ⊗ hadamard4 (-1)` is not a local
maximizer of `E_1` on `U(8)`. -/
theorem controlWitness_not_isLocalMax_neg_one :
    ¬ IsLocalMaxOnUnitary 1 (controlWitnessU ⊗ₖ hadamard4 (-1)) := by
  have hH_flat : IsFlat (hadamard4 (-1)) := hadamard4_isFlat (by simp)
  have hnz : ∀ x y, (controlWitnessU ⊗ₖ hadamard4 (-1)) x y ≠ 0 := fun x y => by
    simp [controlWitnessU_ne_zero x.1 y.1, hH_flat.ne_zero x.2 y.2]
  have hcurv : 0 < entryEnergyCurvature 1 (controlWitnessU ⊗ₖ hadamard4 (-1))
      (controlWitnessC ⊗ₖ hadamard4Generator (Real.pi / 2)) := by
    rw [controlWitness_curvature_pi_div_two]
    norm_num
  exact not_isLocalMaxOnUnitary_of_curvature_pos (by norm_num)
    (isHermitian_kronecker controlWitnessC_isHermitian (hadamard4Generator_isHermitian (Real.pi / 2)))
    (Or.inl hnz) hcurv

end RationalControlWitness

end TruthMines.AlmostHadamardAmplification
