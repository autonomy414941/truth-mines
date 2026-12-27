/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.EulerLagrange

/-!
# `SU(2) ≅ S³` Quaternion Decomposition, Plaquette Chord Norms, and Link Stationarity

Establishes for `SUN 2` matrices and link configurations on `ℤ⁴`:
1. Exact unit-quaternion coordinates `(su2Re M, su2Im 0 M, su2Im 1 M, su2Im 2 M)` with Pythagorean
   identity `su2Re_sq_add_sum_su2Im_sq`, explicit `2 × 2` matrix decomposition
   `su2_mat_eq_re_add_im`, and Frobenius/quaternion inner product `quatMatInner`;
2. Plaquette defect identities `plaquetteDefectZ4_su2_eq`, `sum_su2Im_plaquette_sq_eq`, and
   `quatMatNormSq_one_sub_eq_two_defect`;
3. Exact matrix link-divergence identity `sum_star_one_sub_plaquette_eq_scalar` turning
   `sum_star_su2Im_eq_zero` into a pure real scalar multiple of the identity matrix at every link.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-- Normalized real trace coordinate `(1/2) Re tr(M)` of `M ∈ SU(2)`. -/
noncomputable def su2Re (M : SUN 2) : ℝ :=
  M.1.trace.re / 2

/-- Unit-quaternion coordinate vector `(su2Re M, su2Im 0 M, su2Im 1 M, su2Im 2 M) ∈ ℝ⁴` of `M ∈ SU(2)`. -/
noncomputable def su2QuatVec (M : SUN 2) : Fin 4 → ℝ
  | 0 => su2Re M
  | 1 => su2Im 0 M
  | 2 => su2Im 1 M
  | 3 => su2Im 2 M

private theorem su2_adjugate_eq_conjTranspose (M : SUN 2) :
    !![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0] = (M.1)ᴴ := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp M.2 with ⟨hU, hdet⟩
  have hdet2 : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rwa [Matrix.det_fin_two] at hdet
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0]
  have hMB : M.1 * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hdet2
    · ring
    · ring
    · linear_combination hdet2
  have hHM : (M.1)ᴴ * M.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  calc B = ((M.1)ᴴ * M.1) * B := by rw [hHM, Matrix.one_mul]
    _ = (M.1)ᴴ * (M.1 * B) := Matrix.mul_assoc _ _ _
    _ = (M.1)ᴴ := by rw [hMB, Matrix.mul_one]

theorem su2_entry_one_one (M : SUN 2) : M.1 1 1 = star (M.1 0 0) := by
  have h := congrFun (congrFun (su2_adjugate_eq_conjTranspose M) 0) 0
  simpa [Matrix.conjTranspose_apply] using h

theorem su2_entry_one_zero (M : SUN 2) : M.1 1 0 = -star (M.1 0 1) := by
  have h := congrFun (congrFun (su2_adjugate_eq_conjTranspose M) 0) 1
  have h' : -M.1 0 1 = star (M.1 1 0) := by
    simpa [Matrix.conjTranspose_apply] using h
  have h'' := congrArg star h'
  simpa using h''.symm

theorem su2_normSq_entries (M : SUN 2) :
    (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 + (M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2 = 1 := by
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp M.2).2
  rw [Matrix.det_fin_two, su2_entry_one_one M, su2_entry_one_zero M] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re] at hre
  linarith

theorem su2Re_eq_entry (M : SUN 2) : su2Re M = (M.1 0 0).re := by
  unfold su2Re
  rw [Matrix.trace_fin_two, su2_entry_one_one M]
  simp [Complex.add_re]

theorem su2Im_zero_eq_entry (M : SUN 2) : su2Im 0 M = (M.1 0 0).im := by
  unfold su2Im su2Gen
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, su2_entry_one_one M,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

theorem su2Im_one_eq_entry (M : SUN 2) : su2Im 1 M = (M.1 0 1).re := by
  unfold su2Im su2Gen
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, su2_entry_one_zero M,
    Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

theorem su2Im_two_eq_entry (M : SUN 2) : su2Im 2 M = (M.1 0 1).im := by
  unfold su2Im su2Gen
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, su2_entry_one_zero M,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- Unit-sphere Pythagorean identity `su2Re(M)² + ∑_{c=0}^2 su2Im_c(M)² = 1` on `SU(2) ≅ S³`. -/
theorem su2Re_sq_add_sum_su2Im_sq (M : SUN 2) :
    su2Re M ^ 2 + ∑ c : Fin 3, su2Im c M ^ 2 = 1 := by
  rw [Fin.sum_univ_three, su2Re_eq_entry, su2Im_zero_eq_entry,
    su2Im_one_eq_entry, su2Im_two_eq_entry]
  linarith [su2_normSq_entries M]

theorem sum_su2QuatVec_sq (M : SUN 2) :
    ∑ m : Fin 4, su2QuatVec M m ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  simpa [su2QuatVec, Fin.sum_univ_three, add_assoc] using su2Re_sq_add_sum_su2Im_sq M

theorem sum_su2Im_sq_eq_defect (M : SUN 2) :
    ∑ c : Fin 3, su2Im c M ^ 2 = (1 - su2Re M) * (2 - (1 - su2Re M)) := by
  have h := su2Re_sq_add_sum_su2Im_sq M
  linarith

theorem plaquetteDefectZ4_su2_eq (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    plaquetteDefectZ4 U p = 1 - su2Re (plaquetteHolonomyZ4 U p) := by
  unfold plaquetteDefectZ4 su2Re
  norm_num

theorem sum_su2Im_plaquette_sq_eq (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    ∑ c : Fin 3, su2Im c (plaquetteHolonomyZ4 U p) ^ 2 =
      plaquetteDefectZ4 U p * (2 - plaquetteDefectZ4 U p) := by
  rw [plaquetteDefectZ4_su2_eq]
  exact sum_su2Im_sq_eq_defect (plaquetteHolonomyZ4 U p)

/-- Explicit `2 × 2` matrix quaternion expansion `M.1 = su2Re(M) • I₂ + ∑_{c=0}^2 su2Im_c(M) • X_c`
for every `M ∈ SUN 2`. -/
theorem su2_mat_eq_re_add_im (M : SUN 2) :
    M.1 = (su2Re M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ c : Fin 3, (su2Im c M : ℂ) • su2Gen c := by
  rw [Fin.sum_univ_three, su2Re_eq_entry, su2Im_zero_eq_entry,
    su2Im_one_eq_entry, su2Im_two_eq_entry]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · apply Complex.ext <;> simp [su2Gen]
  · apply Complex.ext <;> simp [su2Gen]
  · change M.1 1 0 = _; rw [su2_entry_one_zero M]; apply Complex.ext <;> simp [su2Gen]
  · change M.1 1 1 = _; rw [su2_entry_one_one M]; apply Complex.ext <;> simp [su2Gen]

@[simp] theorem su2Re_inv (M : SUN 2) : su2Re M⁻¹ = su2Re M := by
  have h : (M⁻¹).1 = (M.1)ᴴ := rfl
  unfold su2Re
  rw [h, Matrix.trace_conjTranspose]
  simp

@[simp] theorem su2Im_inv (c : Fin 3) (M : SUN 2) : su2Im c M⁻¹ = -su2Im c M := by
  fin_cases c
  · change su2Im 0 M⁻¹ = -su2Im 0 M
    rw [su2Im_zero_eq_entry, su2Im_zero_eq_entry]
    have h : (M⁻¹).1 0 0 = star (M.1 0 0) := rfl
    rw [h]; simp
  · change su2Im 1 M⁻¹ = -su2Im 1 M
    rw [su2Im_one_eq_entry, su2Im_one_eq_entry]
    have h : (M⁻¹).1 0 1 = star (M.1 1 0) := rfl
    rw [h, su2_entry_one_zero M]; simp
  · change su2Im 2 M⁻¹ = -su2Im 2 M
    rw [su2Im_two_eq_entry, su2Im_two_eq_entry]
    have h : (M⁻¹).1 0 1 = star (M.1 1 0) := rfl
    rw [h, su2_entry_one_zero M]; simp

@[simp] theorem su2Re_conj (g M : SUN 2) : su2Re (g * M * g⁻¹) = su2Re M := by
  unfold su2Re
  change ((g.1 * M.1) * (g⁻¹).1).trace.re / 2 = M.1.trace.re / 2
  rw [Matrix.trace_mul_comm]
  have hginv : (g⁻¹).1 * g.1 = 1 := by
    have h : (g⁻¹ * g).1 = (1 : SUN 2).1 := by rw [inv_mul_cancel]
    exact h
  rw [← Matrix.mul_assoc, hginv, Matrix.one_mul]

/-- Normalized real Frobenius / quaternion inner product `⟨A, B⟩ = (1/2) Re tr(A Bᴴ)` on `M₂(ℂ)`. -/
noncomputable def quatMatInner (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (A * Bᴴ).trace.re / 2

/-- Normalized squared Frobenius / quaternion norm `|A|² = ⟨A, A⟩ = (1/2) Re tr(A Aᴴ)` on `M₂(ℂ)`. -/
noncomputable def quatMatNormSq (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  quatMatInner A A

theorem quatMatNormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ quatMatNormSq A := by
  unfold quatMatNormSq quatMatInner
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  have hsq :
      ((A 0 0).re * (A 0 0).re - (A 0 0).im * -(A 0 0).im +
        ((A 0 1).re * (A 0 1).re - (A 0 1).im * -(A 0 1).im) +
        ((A 1 0).re * (A 1 0).re - (A 1 0).im * -(A 1 0).im +
          ((A 1 1).re * (A 1 1).re - (A 1 1).im * -(A 1 1).im))) / 2 =
      ((A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 0 1).re ^ 2 + (A 0 1).im ^ 2 +
        (A 1 0).re ^ 2 + (A 1 0).im ^ 2 + (A 1 1).re ^ 2 + (A 1 1).im ^ 2) / 2 := by ring
  rw [hsq]
  positivity

theorem quatMatInner_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner A B = quatMatInner B A := by
  unfold quatMatInner
  have h : (B * Aᴴ)ᴴ = A * Bᴴ := by simp [Matrix.conjTranspose_mul]
  rw [← h, Matrix.trace_conjTranspose]
  simp

theorem quatMatInner_mul_left_unitary (U : SUN 2) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (U.1 * A) (U.1 * B) = quatMatInner A B := by
  unfold quatMatInner
  have hUH : (U.1)ᴴ * U.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (U.1) A, Matrix.trace_mul_comm (U.1),
    ← Matrix.mul_assoc, Matrix.mul_assoc (A * Bᴴ) (U.1)ᴴ U.1, hUH, Matrix.mul_one]

theorem quatMatInner_mul_right_unitary (A B : Matrix (Fin 2) (Fin 2) ℂ) (U : SUN 2) :
    quatMatInner (A * U.1) (B * U.1) = quatMatInner A B := by
  unfold quatMatInner
  have hUU : U.1 * (U.1)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc A U.1, ← Matrix.mul_assoc U.1 (U.1)ᴴ Bᴴ,
    hUU, Matrix.one_mul]

theorem quatMatNormSq_sub_unitary (M₁ M₂ : SUN 2) :
    quatMatNormSq (M₁.1 - M₂.1) = 2 * (1 - su2Re (M₁ * M₂⁻¹)) := by
  have hU1 : M₁.1 * (M₁.1)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp M₁.2).1
  have hU2 : M₂.1 * (M₂.1)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp M₂.2).1
  unfold quatMatNormSq quatMatInner su2Re
  have hexp : (M₁.1 - M₂.1) * (M₁.1 - M₂.1)ᴴ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) - M₁.1 * (M₂.1)ᴴ - M₂.1 * (M₁.1)ᴴ + 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hU1, hU2]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one]
  have htr : (M₂.1 * (M₁.1)ᴴ).trace.re = (M₁.1 * (M₂.1)ᴴ).trace.re := by
    have hc : (M₁.1 * (M₂.1)ᴴ)ᴴ = M₂.1 * (M₁.1)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [← hc, Matrix.trace_conjTranspose]; simp
  change ((2 : ℂ).re - (M₁.1 * (M₂.1)ᴴ).trace.re - (M₂.1 * (M₁.1)ᴴ).trace.re + (2 : ℂ).re) / 2 =
    2 * (1 - (M₁.1 * (M₂.1)ᴴ).trace.re / 2)
  rw [htr]; simp; ring

theorem quatMatNormSq_one_sub_eq_two_defect (P : SUN 2) :
    quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1) = 2 * (1 - su2Re P) := by
  have h := quatMatNormSq_sub_unitary 1 P
  simpa [su2Re_inv] using h

/-- **Matrix Form of the 6-Plaquette `SU(2)` Euler–Lagrange Equation**:
At every stationary configuration `U`, site `x₀ ∈ ℤ⁴`, and link direction `μ₀ ∈ Fin 4`, the sum of
`(I₂ - P)` over the 6 oriented plaquettes starting along `(x₀, μ₀)` is a pure real nonnegative
scalar multiple of `I₂` (its Lie-algebra imaginary part vanishes identically). -/
theorem sum_star_one_sub_plaquette_eq_scalar {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) (x₀ : SiteZ4) (μ₀ : Fin 4) :
    ∑ ν ∈ Finset.univ.erase μ₀,
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (orientedPlaquetteZ4 U x₀ μ₀ ν).1) +
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (backwardPlaquetteZ4 U x₀ μ₀ ν).1)) =
    ((∑ ν ∈ Finset.univ.erase μ₀,
      ((1 - su2Re (orientedPlaquetteZ4 U x₀ μ₀ ν)) +
        (1 - su2Re (backwardPlaquetteZ4 U x₀ μ₀ ν)))) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hterm : ∀ ν ∈ Finset.univ.erase μ₀,
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (orientedPlaquetteZ4 U x₀ μ₀ ν).1) +
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (backwardPlaquetteZ4 U x₀ μ₀ ν).1)) =
      (((1 - su2Re (orientedPlaquetteZ4 U x₀ μ₀ ν)) +
        (1 - su2Re (backwardPlaquetteZ4 U x₀ μ₀ ν))) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ∑ c : Fin 3,
        (((su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
          su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν)) : ℂ) • su2Gen c) := by
    intro ν _
    rw [su2_mat_eq_re_add_im (orientedPlaquetteZ4 U x₀ μ₀ ν),
        su2_mat_eq_re_add_im (backwardPlaquetteZ4 U x₀ μ₀ ν)]
    ext i j
    simp [Fin.sum_univ_three]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_comm]
  have him0 : ∑ x : Fin 3,
      ∑ y ∈ Finset.univ.erase μ₀,
        ((su2Im x (orientedPlaquetteZ4 U x₀ μ₀ y) +
          su2Im x (backwardPlaquetteZ4 U x₀ μ₀ y) : ℝ) : ℂ) • su2Gen x = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_smul]
    have h0 : (∑ y ∈ Finset.univ.erase μ₀,
        ((su2Im c (orientedPlaquetteZ4 U x₀ μ₀ y) +
          su2Im c (backwardPlaquetteZ4 U x₀ μ₀ y) : ℝ) : ℂ)) = 0 := by
      exact_mod_cast sum_star_su2Im_eq_zero hstat x₀ μ₀ c
    rw [h0, zero_smul]
  push_cast at him0 ⊢
  rw [him0, sub_zero]

end TruthMines.Results.YangMills4DStationaryGap
