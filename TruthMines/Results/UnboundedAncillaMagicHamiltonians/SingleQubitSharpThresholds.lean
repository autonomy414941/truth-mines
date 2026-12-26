/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.ConvexAncillaSaturation
public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.ReverseMagicCczSeparation

/-!
# Sharp Single-Qubit Thresholds `(2 + √3) / 4` vs. `(8 + 5√2) / 16` on `|ψ₂⟩ = (T H T)|+⟩`

Proves Part 3 of `Claim.subspaceAncillaSaturationAndSharpThreshold` and assembles the full proof of
Claim 1:
1. Strict gap `(2 + √3) / 4 < (8 + 5√2) / 16` and exact 1-qubit Pauli decomposition of
   `pureProjMat psi2Vec`.
2. Ancilla-free (`A = 0`) sharp maximum `(2 + √3) / 4` over `OneSandwichDiagStates 1 0` and
   explicit attaining state `ρ₀ ∈ OneSandwichDiagStates 1 0`.
3. Two-qubit (`A = 1`) and unbounded-ancilla (`A ∈ ℕ`) sharp maximum `(8 + 5√2) / 16` over
   `OneSandwichDiagStates 1 A` (via `hermitian_extremal_saturation` reducing `A ∈ ℕ` to
   `A₀ ∈ {0, 1}`, stabilizer diagonal-subgroup trichotomy, and an exact algebraic sum-of-squares
   bound on `(S¹)^4`), together with an explicit attaining state `ρ₁ ∈ OneSandwichDiagStates 1 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

open Matrix
open scoped BigOperators ComplexOrder
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. Strict Threshold Inequality, Pauli Expansion of `|ψ₂⟩⟨ψ₂|`, and Coordinate-Plane Bound -/

theorem threshold_strict_lt :
    (2 + Real.sqrt 3) / 4 < (8 + 5 * Real.sqrt 2) / 16 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlt_sq : (4 * Real.sqrt 3) ^ 2 < (5 * Real.sqrt 2) ^ 2 := by
    nlinarith [hs3_sq, hs2_sq]
  have hlt : 4 * Real.sqrt 3 < 5 * Real.sqrt 2 := by
    nlinarith [hlt_sq, hs3_nn, hs2_nn]
  linarith

private def q1Zero : QubitBasis 1 := fun _ => false
private def q1One : QubitBasis 1 := fun _ => true

private theorem q1Zero_ne_q1One : q1Zero ≠ q1One :=
  fun h => Bool.false_ne_true (congr_fun h 0)

private theorem qubitBasis1_cases (x : QubitBasis 1) : x = q1Zero ∨ x = q1One := by
  by_cases h : x 0 = true
  · right; funext i; fin_cases i; exact h
  · left; funext i; fin_cases i; exact Bool.eq_false_iff.mpr h

private def equivQubit1 : Fin 2 ≃ QubitBasis 1 where
  toFun i := if i = 0 then q1Zero else q1One
  invFun x := if x 0 then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases qubitBasis1_cases x with rfl | rfl <;> rfl

private theorem sum_qubitBasis1 {M : Type*} [AddCommMonoid M] (f : QubitBasis 1 → M) :
    (∑ x : QubitBasis 1, f x) = f q1Zero + f q1One := by
  rw [← equivQubit1.sum_comp, Fin.sum_univ_two]
  rfl

private theorem pauliString1_X_apply (x y : QubitBasis 1) :
    pauliString ![1] x y = if x = y then 0 else 1 := by
  rcases qubitBasis1_cases x with rfl | rfl <;>
    rcases qubitBasis1_cases y with rfl | rfl <;>
    simp [pauliString_apply, q1Zero, q1One, bitToFin2, pauliMatrix,
      q1Zero_ne_q1One, q1Zero_ne_q1One.symm]

private theorem pauliString1_Y_apply (x y : QubitBasis 1) :
    pauliString ![2] x y =
      if x = q1Zero ∧ y = q1One then -Complex.I
      else if x = q1One ∧ y = q1Zero then Complex.I
      else 0 := by
  rcases qubitBasis1_cases x with rfl | rfl <;>
    rcases qubitBasis1_cases y with rfl | rfl <;>
    simp [pauliString_apply, q1Zero, q1One, bitToFin2, pauliMatrix,
      q1Zero_ne_q1One, q1Zero_ne_q1One.symm]

private theorem pauliString1_Z_apply (x y : QubitBasis 1) :
    pauliString ![3] x y =
      if x = q1Zero ∧ y = q1Zero then 1
      else if x = q1One ∧ y = q1One then -1
      else 0 := by
  rcases qubitBasis1_cases x with rfl | rfl <;>
    rcases qubitBasis1_cases y with rfl | rfl <;>
    simp [pauliString_apply, q1Zero, q1One, bitToFin2, pauliMatrix,
      q1Zero_ne_q1One, q1Zero_ne_q1One.symm]

private theorem trace_mul_pauliString1_X (A : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) :
    (A * pauliString ![1]).trace = A q1Zero q1One + A q1One q1Zero := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_qubitBasis1,
    pauliString1_X_apply, ↓reduceIte, q1Zero_ne_q1One, q1Zero_ne_q1One.symm]
  ring

private theorem trace_mul_pauliString1_Y (A : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) :
    (A * pauliString ![2]).trace =
      Complex.I * A q1Zero q1One - Complex.I * A q1One q1Zero := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_qubitBasis1,
    pauliString1_Y_apply, q1Zero_ne_q1One, q1Zero_ne_q1One.symm, and_self, and_false,
    false_and, ↓reduceIte]
  ring

private theorem trace_mul_pauliString1_Z (A : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) :
    (A * pauliString ![3]).trace = A q1Zero q1Zero - A q1One q1One := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_qubitBasis1,
    pauliString1_Z_apply, q1Zero_ne_q1One, q1Zero_ne_q1One.symm, and_self, and_false,
    false_and, ↓reduceIte]
  ring

private theorem inv_sqrt2_sq_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← Complex.ofReal_pow, inv_pow, hs2]
  norm_num

private theorem psi2Vec_q1Zero :
    psi2Vec q1Zero =
      (1 / 2 : ℂ) + ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (1 + Complex.I) := by
  have hH00 : singleQubitH 0 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [singleQubitH]
  have hH01 : singleQubitH 0 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [singleQubitH]
  have hT00 : singleQubitT 0 0 = 1 := rfl
  have hT01 : singleQubitT 0 1 = 0 := rfl
  have hT10 : singleQubitT 1 0 = 0 := rfl
  have hT11 : singleQubitT 1 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
    simp [singleQubitT, one_div]
  have hp0 : plusFin2 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [plusFin2, one_div]
  have hp1 : plusFin2 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [plusFin2, one_div]
  change ((singleQubitT * singleQubitH * singleQubitT) *ᵥ plusFin2) 0 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    hH00, hH01, hT00, hT01, hT10, hT11, hp0, hp1]
  have hrhs : ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) = (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrhs]
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hr2 : r ^ 2 = (1 / 2 : ℂ) := inv_sqrt2_sq_complex
  linear_combination (1 + r * (1 + Complex.I)) * hr2

private theorem psi2Vec_q1One :
    psi2Vec q1One =
      ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (1 + Complex.I) - (1 / 2 : ℂ) * Complex.I := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hH10 : singleQubitH 1 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [singleQubitH]
  have hH11 : singleQubitH 1 1 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [singleQubitH]
  have hT00 : singleQubitT 0 0 = 1 := rfl
  have hT01 : singleQubitT 0 1 = 0 := rfl
  have hT10 : singleQubitT 1 0 = 0 := rfl
  have hT11 : singleQubitT 1 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
    simp [singleQubitT, one_div]
  have hp0 : plusFin2 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [plusFin2, one_div]
  have hp1 : plusFin2 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [plusFin2, one_div]
  change ((singleQubitT * singleQubitH * singleQubitT) *ᵥ plusFin2) 1 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    hH10, hH11, hT00, hT01, hT10, hT11, hp0, hp1]
  have hrhs : ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) = (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrhs]
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hr2 : r ^ 2 = (1 / 2 : ℂ) := inv_sqrt2_sq_complex
  linear_combination (r * (1 + Complex.I) - (1 + Complex.I) ^ 2 * r ^ 2 -
    (1 / 2 : ℂ) - Complex.I - (1 / 2 : ℂ) * Complex.I ^ 2) * hr2 - (1 / 4 : ℂ) * hI2

theorem pureProjMat_psi2Vec_pauli :
    pureProjMat psi2Vec =
      (1 / 2 : ℂ) •
        ((1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) +
          (1 / 2 : ℂ) • pauliString ![1] +
          (-1 / 2 : ℂ) • pauliString ![2] +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliString ![3]) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hrhs : ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) = (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  have hrhs1 : ((1 / Real.sqrt 2 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hr_conj : (starRingEnd ℂ) r = r := Complex.conj_ofReal _
  have hr2 : r ^ 2 = (1 / 2 : ℂ) := inv_sqrt2_sq_complex
  ext x y
  rcases qubitBasis1_cases x with rfl | rfl <;>
    rcases qubitBasis1_cases y with rfl | rfl
  · simp only [pureProjMat_apply, psi2Vec_q1Zero, hrhs, hrhs1, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply_eq, pauliString1_X_apply, pauliString1_Y_apply,
      pauliString1_Z_apply, q1Zero_ne_q1One,
      and_self, and_false, false_and, ↓reduceIte, smul_eq_mul,
      star_add, star_mul', Complex.star_def, hr_conj, Complex.conj_I, map_div₀, map_one, map_ofNat]
    linear_combination ((1 / 2 : ℂ)) * hr2 - ((1 / 4 : ℂ) * r ^ 2) * hI2
  · simp only [pureProjMat_apply, psi2Vec_q1Zero, psi2Vec_q1One, hrhs, hrhs1,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne q1Zero_ne_q1One,
      pauliString1_X_apply, pauliString1_Y_apply, pauliString1_Z_apply,
      q1Zero_ne_q1One, q1Zero_ne_q1One.symm, and_self, and_false, false_and, ↓reduceIte,
      smul_eq_mul, star_sub, star_add, star_mul', Complex.star_def, hr_conj, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    linear_combination ((1 / 2 : ℂ)) * hr2 +
      ((1 / 4 : ℂ) * r - (1 / 4 : ℂ) * r ^ 2) * hI2
  · simp only [pureProjMat_apply, psi2Vec_q1Zero, psi2Vec_q1One, hrhs, hrhs1,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne q1Zero_ne_q1One.symm,
      pauliString1_X_apply, pauliString1_Y_apply, pauliString1_Z_apply,
      q1Zero_ne_q1One, q1Zero_ne_q1One.symm, and_self, and_false, false_and, ↓reduceIte,
      smul_eq_mul, star_add, star_mul', Complex.star_def, hr_conj, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    linear_combination ((1 / 2 : ℂ)) * hr2 +
      ((1 / 4 : ℂ) * r - (1 / 4 : ℂ) * r ^ 2) * hI2
  · simp only [pureProjMat_apply, psi2Vec_q1One, hrhs, hrhs1, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply_eq, pauliString1_X_apply, pauliString1_Y_apply,
      pauliString1_Z_apply, q1Zero_ne_q1One.symm,
      and_self, and_false, false_and, ↓reduceIte, smul_eq_mul,
      star_sub, star_add, star_mul', Complex.star_def, hr_conj, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    linear_combination ((1 / 2 : ℂ)) * hr2 +
      ((1 / 2 : ℂ) * r - (1 / 4 : ℂ) - (1 / 4 : ℂ) * r ^ 2) * hI2

theorem pureProjMat_psi2Vec_isHermitian : (pureProjMat psi2Vec).IsHermitian :=
  pureProjMat_conjTranspose psi2Vec

theorem psi2_overlap_eq_bloch (ρ : DensityMatrix (QubitBasis 1)) :
    (ρ.mat * pureProjMat psi2Vec).trace.re =
      (1 + (1 / 2) * (ρ.mat * pauliString ![1]).trace.re -
        (1 / 2) * (ρ.mat * pauliString ![2]).trace.re +
        (1 / Real.sqrt 2) * (ρ.mat * pauliString ![3]).trace.re) / 2 := by
  rw [pureProjMat_psi2Vec_pauli, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, ρ.trace_one, smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

theorem bloch_norm_sq_le_one (ρ : DensityMatrix (QubitBasis 1)) :
    (ρ.mat * pauliString ![1]).trace.re ^ 2 +
      (ρ.mat * pauliString ![2]).trace.re ^ 2 +
      (ρ.mat * pauliString ![3]).trace.re ^ 2 ≤ 1 := by
  have hH : ρ.mat.IsHermitian := ρ.posSemidef.isHermitian
  let a : ℝ := (ρ.mat q1Zero q1Zero).re
  let d : ℝ := (ρ.mat q1One q1One).re
  let β : ℂ := ρ.mat q1Zero q1One
  have ha_im : (ρ.mat q1Zero q1Zero).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hH.eq q1Zero) q1Zero)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have hd_im : (ρ.mat q1One q1One).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hH.eq q1One) q1One)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have ha_eq : ρ.mat q1Zero q1Zero = (a : ℂ) := Complex.ext rfl ha_im
  have hd_eq : ρ.mat q1One q1One = (d : ℂ) := Complex.ext rfl hd_im
  have hba_eq : ρ.mat q1One q1Zero = star β := by
    have h := congr_fun (congr_fun hH.eq q1One) q1Zero
    simpa [Matrix.conjTranspose_apply, β] using h.symm
  have had_one : a + d = 1 := by
    have htr := ρ.trace_one
    simp only [Matrix.trace, Matrix.diag_apply, sum_qubitBasis1] at htr
    have hre := congr_arg Complex.re htr
    simpa [a, d] using hre
  have hquad : ∀ u0 u1 : ℂ,
      0 ≤ (star u0 * ((a : ℂ) * u0 + β * u1) +
           star u1 * (star β * u0 + (d : ℂ) * u1)).re := by
    intro u0 u1
    let u : QubitBasis 1 → ℂ := fun x => if x 0 then u1 else u0
    have hu := ρ.posSemidef.re_dotProduct_nonneg u
    have hu0 : u q1Zero = u0 := rfl
    have hu1 : u q1One = u1 := rfl
    simp only [Matrix.mulVec, dotProduct, sum_qubitBasis1, Pi.star_apply,
      hu0, hu1, ha_eq, hd_eq, hba_eq] at hu
    exact hu
  have ha_nn : 0 ≤ a := by
    have h := hquad 1 0
    simpa using h
  have hd_nn : 0 ≤ d := by
    have h := hquad 0 1
    simpa using h
  have hdet_nn : β.re ^ 2 + β.im ^ 2 ≤ a * d := by
    by_cases ha0 : a = 0
    · have h' := hquad 2 (-star β)
      rw [ha0, Complex.ofReal_zero] at h'
      have hd1 : d = 1 := by linarith
      rw [hd1, Complex.ofReal_one] at h'
      have hre' : (star (2 : ℂ) * ((0 : ℂ) * 2 + β * -star β) +
          star (-star β) * (star β * 2 + (1 : ℂ) * -star β)).re =
          -3 * (β.re ^ 2 + β.im ^ 2) := by
        simp only [star_neg, Complex.star_def, map_ofNat,
          Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.conj_im]
        norm_num
        ring
      rw [hre'] at h'
      rw [ha0, zero_mul]
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have h := hquad β (-(a : ℂ))
      have hre : (star β * ((a : ℂ) * β + β * -(a : ℂ)) +
          star (-(a : ℂ)) * (star β * β + (d : ℂ) * -(a : ℂ))).re =
          a * (a * d - (β.re ^ 2 + β.im ^ 2)) := by
        simp only [star_neg, Complex.star_def, Complex.conj_ofReal,
          Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        norm_num
        ring
      rw [hre] at h
      nlinarith [h, ha_pos]
  have hx : (ρ.mat * pauliString ![1]).trace.re = 2 * β.re := by
    rw [trace_mul_pauliString1_X, hba_eq]
    change (β + star β).re = 2 * β.re
    simp; ring
  have hy : (ρ.mat * pauliString ![2]).trace.re = -2 * β.im := by
    rw [trace_mul_pauliString1_Y, hba_eq]
    change (Complex.I * β - Complex.I * star β).re = -2 * β.im
    simp; ring
  have hz : (ρ.mat * pauliString ![3]).trace.re = a - d := by
    rw [trace_mul_pauliString1_Z, ha_eq, hd_eq]
    simp
  rw [hx, hy, hz]
  nlinarith [hdet_nn, had_one]

theorem psi2_overlap_le_ancilla_free_of_coord_zero
    {x y z : ℝ} (hsphere : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1)
    (hzero : x = 0 ∨ y = 0 ∨ z = 0) :
    (1 + (1 / 2) * x - (1 / 2) * y + (1 / Real.sqrt 2) * z) / 2 ≤
      (2 + Real.sqrt 3) / 4 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hs2_sq]
  suffices hlin : (1 / 2) * x - (1 / 2) * y + (1 / Real.sqrt 2) * z ≤ Real.sqrt 3 / 2 by
    linarith
  have hsq_le : ((1 / 2) * x - (1 / 2) * y + (1 / Real.sqrt 2) * z) ^ 2 ≤ 3 / 4 := by
    rcases hzero with rfl | rfl | rfl
    · have hcs : (3 / 4) * (y ^ 2 + z ^ 2) -
          (-(1 / 2) * y + (1 / Real.sqrt 2) * z) ^ 2 =
          ((1 / Real.sqrt 2) * y + (1 / 2) * z) ^ 2 := by
        nlinarith [hinv2_sq]
      have hnn : 0 ≤ ((1 / Real.sqrt 2) * y + (1 / 2) * z) ^ 2 := sq_nonneg _
      have hyz : y ^ 2 + z ^ 2 ≤ 1 := by linarith
      nlinarith
    · have hcs : (3 / 4) * (x ^ 2 + z ^ 2) -
          ((1 / 2) * x + (1 / Real.sqrt 2) * z) ^ 2 =
          ((1 / Real.sqrt 2) * x - (1 / 2) * z) ^ 2 := by
        nlinarith [hinv2_sq]
      have hnn : 0 ≤ ((1 / Real.sqrt 2) * x - (1 / 2) * z) ^ 2 := sq_nonneg _
      have hxz : x ^ 2 + z ^ 2 ≤ 1 := by linarith
      nlinarith
    · have hxy : x ^ 2 + y ^ 2 ≤ 1 := by linarith
      have hcs : (1 / 2) * (x ^ 2 + y ^ 2) - ((1 / 2) * x - (1 / 2) * y) ^ 2 =
          ((1 / 2) * x + (1 / 2) * y) ^ 2 := by ring
      have hnn : 0 ≤ ((1 / 2) * x + (1 / 2) * y) ^ 2 := sq_nonneg _
      nlinarith
  have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, hs3_sq]; norm_num
  by_cases hneg : (1 / 2) * x - (1 / 2) * y + (1 / Real.sqrt 2) * z ≤ 0
  · linarith
  · push Not at hneg
    nlinarith [hsq_le, h34, hs3_nn]

/-! ## 2. Ancilla-Free (`A = 0`) Sharp Bound `(2 + √3) / 4` and Attaining Witness -/

private theorem partialTraceAncillaMat_zero_eq {N : ℕ}
    (M : Matrix (QubitBasis (N + 0)) (QubitBasis (N + 0)) ℂ) :
    partialTraceAncillaMat N 0 M = M := by
  ext x y
  simp only [partialTraceAncillaMat, partialTraceRight_apply, Matrix.submatrix_apply]
  have huniq : (Finset.univ : Finset (QubitBasis 0)) = {allZeroBasis 0} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact Fin.elim0 i
  rw [huniq, Finset.sum_singleton]
  have hsp : ∀ u : QubitBasis N, splitBasis N 0 (u, allZeroBasis 0) = u := by
    intro u; funext i; simp [splitBasis]
  rw [hsp x, hsp y]

theorem ancilla_free_psi2_upper_bound :
    ∀ ρ ∈ OneSandwichDiagStates 1 0,
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (2 + Real.sqrt 3) / 4 := by
  intro ρ hρ
  rw [psi2_overlap_eq_bloch ρ]
  refine psi2_overlap_le_ancilla_free_of_coord_zero (bloch_norm_sq_le_one ρ) ?_
  rcases hρ with ⟨S₀, Φ, C₁, hS₀, hΦ, hC₁, hρ_mat⟩
  rw [partialTraceAncillaMat_zero_eq] at hρ_mat
  let v : QubitBasis 1 → ℂ := Φ *ᵥ S₀
  have hC₁' : IsCliffordUnitary 1 C₁ᴴ := isCliffordUnitary_conjTranspose hC₁
  let s1 := (hC₁'.2 ![1]).choose
  let q1 := (hC₁'.2 ![1]).choose_spec.choose
  have hq1 : C₁ᴴ * pauliString ![1] * (C₁ᴴ)ᴴ = (if s1 then (-1 : ℂ) else 1) • pauliString q1 :=
    (hC₁'.2 ![1]).choose_spec.choose_spec
  let s2 := (hC₁'.2 ![2]).choose
  let q2 := (hC₁'.2 ![2]).choose_spec.choose
  have hq2 : C₁ᴴ * pauliString ![2] * (C₁ᴴ)ᴴ = (if s2 then (-1 : ℂ) else 1) • pauliString q2 :=
    (hC₁'.2 ![2]).choose_spec.choose_spec
  let s3 := (hC₁'.2 ![3]).choose
  let q3 := (hC₁'.2 ![3]).choose_spec.choose
  have hq3 : C₁ᴴ * pauliString ![3] * (C₁ᴴ)ᴴ = (if s3 then (-1 : ℂ) else 1) • pauliString q3 :=
    (hC₁'.2 ![3]).choose_spec.choose_spec
  have hsymp12 : sympForm q1 q2 = 1 := by
    rw [clifford_conj_sympForm hC₁'.1 hq1 hq2]; decide
  have hsymp13 : sympForm q1 q3 = 1 := by
    rw [clifford_conj_sympForm hC₁'.1 hq1 hq3]; decide
  have hsymp23 : sympForm q2 q3 = 1 := by
    rw [clifford_conj_sympForm hC₁'.1 hq2 hq3]; decide
  have hsurj_123 : ∀ b : Fin 4, b ≠ 0 → q1 0 = b ∨ q2 0 = b ∨ q3 0 = b := by
    dsimp [sympForm] at hsymp12 hsymp13 hsymp23
    rw [Fin.sum_univ_one] at hsymp12 hsymp13 hsymp23
    generalize q1 0 = a1 at hsymp12 hsymp13 ⊢
    generalize q2 0 = a2 at hsymp12 hsymp23 ⊢
    generalize q3 0 = a3 at hsymp13 hsymp23 ⊢
    fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> intro b hb <;> fin_cases b <;>
      first | exact (hb rfl).elim | decide |
        (exfalso; revert hsymp12 hsymp13 hsymp23; decide)
  have htr_conj : ∀ (k : Fin 4) (s : Bool) (q : Fin 1 → Fin 4),
      C₁ᴴ * pauliString ![k] * (C₁ᴴ)ᴴ = (if s then (-1 : ℂ) else 1) • pauliString q →
      (ρ.mat * pauliString ![k]).trace.re =
        (if s then (-1 : ℝ) else 1) * (pureProjMat v * pauliString ![q 0]).trace.re := by
    intro k s q hq
    have hρ_v : ρ.mat = C₁ * pureProjMat v * C₁ᴴ := by
      rw [hρ_mat]
      have hv_eq : pureProjMat v = Φ * pureProjMat S₀ * Φᴴ :=
        (mul_pureProjMat_conjTranspose Φ S₀).symm
      rw [hv_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hq_ext : q = ![q 0] := by funext i; fin_cases i; rfl
    rw [hρ_v]
    have hcyc : ((C₁ * pureProjMat v * C₁ᴴ) * pauliString ![k]).trace =
        (pureProjMat v * (C₁ᴴ * pauliString ![k] * (C₁ᴴ)ᴴ)).trace := by
      rw [Matrix.conjTranspose_conjTranspose]
      calc ((C₁ * pureProjMat v * C₁ᴴ) * pauliString ![k]).trace
          = (C₁ * (pureProjMat v * (C₁ᴴ * pauliString ![k]))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((pureProjMat v * (C₁ᴴ * pauliString ![k])) * C₁).trace :=
              Matrix.trace_mul_comm _ _
        _ = (pureProjMat v * (C₁ᴴ * pauliString ![k] * C₁)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, hq, ← hq_ext, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    cases s <;> simp
  have hv_zero : (pureProjMat v * pauliString ![1]).trace.re = 0 ∨
      (pureProjMat v * pauliString ![3]).trace.re = 0 := by
    rcases hS₀ with ⟨C₀, hC₀, hS₀_eq⟩
    have hS₀_mul : S₀ = C₀ *ᵥ allZeroVec 1 := by rw [mulVec_allZeroVec, hS₀_eq]
    rcases hC₀.2 ![3] with ⟨s0, p0, hp0⟩
    have hp0_ne0 : p0 0 ≠ 0 := by
      intro h0
      have hp0_zero : p0 = fun _ => 0 := by funext i; fin_cases i; exact h0
      rw [hp0_zero, pauliString_zero] at hp0
      have hC0_C'C : C₀ᴴ * C₀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hC₀.1)
      have htr := congr_arg Matrix.trace hp0
      have htr_lhs : (C₀ * pauliString ![3] * C₀ᴴ).trace = 0 := by
        calc (C₀ * pauliString ![3] * C₀ᴴ).trace
            = (pauliString ![3] * (C₀ᴴ * C₀)).trace := by
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = (pauliString ![3]).trace := by rw [hC0_C'C, Matrix.mul_one]
          _ = 0 := by
                rw [pauliString_trace_eq]
                have hne : (![3] : Fin 1 → Fin 4) ≠ fun _ => 0 := fun h =>
                  absurd (congr_fun h 0) (by decide)
                simp [hne]
      rw [htr_lhs, Matrix.trace_smul, Matrix.trace_one, card_qubitBasis] at htr
      cases s0 <;> norm_num at htr
    have hS₀_proj : pureProjMat S₀ =
        (1 / 2 : ℂ) • (1 + (if s0 then (-1 : ℂ) else 1) • pauliString p0) := by
      rw [hS₀_mul, ← mul_pureProjMat_conjTranspose, pureProjMat_allZeroVec 1]
      have hsum2 : (∑ w : Fin 1 → ZMod 2, pauliString (zVecPauli w)) =
          1 + pauliString ![3] := by
        let ew : ZMod 2 ≃ (Fin 1 → ZMod 2) :=
          { toFun := fun b _ => b
            invFun := fun w => w 0
            left_inv := fun _ => rfl
            right_inv := fun w => by funext i; fin_cases i; rfl }
        rw [← ew.sum_comp]
        have hcard2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [hcard2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        have hz0 : zVecPauli (ew 0) = fun _ => 0 := by
          funext i; fin_cases i; decide
        have hz1 : zVecPauli (ew 1) = ![3] := by
          funext i; fin_cases i; decide
        rw [hz0, hz1, pauliString_zero]
      have hC0_CC : C₀ * C₀ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC₀.1)
      rw [hsum2, Matrix.mul_smul, Matrix.smul_mul]
      simp only [pow_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hC0_CC, hp0]
    rcases hΦ with ⟨θ, rfl⟩
    have hv_norm_sq : ∀ x : QubitBasis 1, ‖v x‖ ^ 2 = ‖S₀ x‖ ^ 2 := by
      intro x
      simp only [v, Matrix.mulVec_diagonal, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hp0_ext : p0 = ![p0 0] := by funext i; fin_cases i; rfl
    have hp0_cases : p0 0 = 1 ∨ p0 0 = 2 ∨ p0 0 = 3 := by
      generalize p0 0 = b at hp0_ne0 ⊢
      fin_cases b
      · exact (hp0_ne0 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hp0_cases with hp1 | hp2 | hp3
    · right
      have hd0 := congr_fun (congr_fun hS₀_proj q1Zero) q1Zero
      have hd1 := congr_fun (congr_fun hS₀_proj q1One) q1One
      rw [hp0_ext, hp1] at hd0 hd1
      simp only [pureProjMat_apply, complex_mul_star_eq_norm_sq, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply_eq, pauliString1_X_apply, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero, mul_one] at hd0 hd1
      have hsq_eq : ‖v q1Zero‖ ^ 2 = ‖v q1One‖ ^ 2 := by
        rw [hv_norm_sq, hv_norm_sq]
        exact Complex.ofReal_injective (hd0.trans hd1.symm)
      rw [trace_mul_pauliString1_Z, pureProjMat_apply, pureProjMat_apply,
        complex_mul_star_eq_norm_sq, complex_mul_star_eq_norm_sq, hsq_eq, sub_self,
        Complex.zero_re]
    · right
      have hd0 := congr_fun (congr_fun hS₀_proj q1Zero) q1Zero
      have hd1 := congr_fun (congr_fun hS₀_proj q1One) q1One
      rw [hp0_ext, hp2] at hd0 hd1
      simp only [pureProjMat_apply, complex_mul_star_eq_norm_sq, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply_eq, pauliString1_Y_apply, q1Zero_ne_q1One,
        q1Zero_ne_q1One.symm, and_false, false_and, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero, mul_one] at hd0 hd1
      have hsq_eq : ‖v q1Zero‖ ^ 2 = ‖v q1One‖ ^ 2 := by
        rw [hv_norm_sq, hv_norm_sq]
        exact Complex.ofReal_injective (hd0.trans hd1.symm)
      rw [trace_mul_pauliString1_Z, pureProjMat_apply, pureProjMat_apply,
        complex_mul_star_eq_norm_sq, complex_mul_star_eq_norm_sq, hsq_eq, sub_self,
        Complex.zero_re]
    · left
      have hoff := congr_fun (congr_fun hS₀_proj q1Zero) q1One
      rw [hp0_ext, hp3] at hoff
      simp only [pureProjMat_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply_ne q1Zero_ne_q1One, pauliString1_Z_apply, q1Zero_ne_q1One,
        q1Zero_ne_q1One.symm, and_false, false_and, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero] at hoff
      rw [trace_mul_pauliString1_X]
      rcases mul_eq_zero.mp hoff with h0 | h1
      · have hv0 : v q1Zero = 0 := by simp [v, Matrix.mulVec_diagonal, h0]
        simp [pureProjMat_apply, hv0]
      · have hv1 : v q1One = 0 := by simp [v, Matrix.mulVec_diagonal, star_eq_zero.mp h1]
        simp [pureProjMat_apply, hv1]
  rcases hv_zero with hv1 | hv3
  · rcases hsurj_123 1 (by decide) with h1 | h2 | h3
    · left; rw [htr_conj 1 s1 q1 hq1, h1, hv1, mul_zero]
    · right; left; rw [htr_conj 2 s2 q2 hq2, h2, hv1, mul_zero]
    · right; right; rw [htr_conj 3 s3 q3 hq3, h3, hv1, mul_zero]
  · rcases hsurj_123 3 (by decide) with h1 | h2 | h3
    · left; rw [htr_conj 1 s1 q1 hq1, h1, hv3, mul_zero]
    · right; left; rw [htr_conj 2 s2 q2 hq2, h2, hv3, mul_zero]
    · right; right; rw [htr_conj 3 s3 q3 hq3, h3, hv3, mul_zero]

theorem ancilla_free_psi2_attained :
    ∃ ρ₀ ∈ OneSandwichDiagStates 1 0,
      (ρ₀.mat * pureProjMat psi2Vec).trace.re = (2 + Real.sqrt 3) / 4 := by
  let H₀ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ := embedSingleGate 0 singleQubitH
  let S_gate : Matrix (QubitBasis 1) (QubitBasis 1) ℂ := embedSingleGate 0 singleQubitS
  have hH₀_clif : IsCliffordUnitary 1 H₀ := isCliffordUnitary_embedSingleH 0
  have hS_clif : IsCliffordUnitary 1 S_gate := isCliffordUnitary_embedSingleS 0
  let S₀ : QubitBasis 1 → ℂ := H₀ *ᵥ allZeroVec 1
  have hS₀ : IsStabilizerVec 1 S₀ :=
    isStabilizerVec_clifford_mulVec hH₀_clif
      ⟨1, isCliffordUnitary_one 1, by funext x; simp [allZeroVec, Matrix.one_apply]⟩
  let α : ℝ := Real.arccos (1 / Real.sqrt 3)
  let θ : QubitBasis 1 → ℝ := fun x => if x 0 then α else 0
  let Φ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ :=
    Matrix.diagonal fun x => Complex.exp ((θ x : ℂ) * Complex.I)
  have hΦ : IsDiagonalUnitary 1 Φ := ⟨θ, rfl⟩
  let C₁ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ := H₀ * S_gate * H₀
  have hC₁ : IsCliffordUnitary 1 C₁ :=
    isCliffordUnitary_mul (isCliffordUnitary_mul hH₀_clif hS_clif) hH₀_clif
  let ρ₀ := mkOneSandwichState 1 0 S₀ hS₀ Φ C₁ hΦ hC₁
  refine ⟨ρ₀, mkOneSandwichState_mem 1 0 S₀ hS₀ Φ C₁ hΦ hC₁, ?_⟩
  rw [psi2_overlap_eq_bloch ρ₀]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_le_s3 : 1 ≤ Real.sqrt 3 := by nlinarith [hs3_sq, hs3_pos]
  have hcos_α : Real.cos α = 1 / Real.sqrt 3 :=
    Real.cos_arccos (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hs3_pos.le])
      ((div_le_one hs3_pos).mpr h1_le_s3)
  have hsin_α : Real.sin α = Real.sqrt 2 / Real.sqrt 3 := by
    dsimp [α]
    rw [Real.sin_arccos]
    have hdiff : 1 - (1 / Real.sqrt 3) ^ 2 = (Real.sqrt 2 / Real.sqrt 3) ^ 2 := by
      rw [div_pow, div_pow, one_pow, hs2_sq, hs3_sq]; norm_num
    rw [hdiff, Real.sqrt_sq (by positivity)]
  have hexp_α : Complex.exp ((α : ℂ) * Complex.I) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) + ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_α, hsin_α]
  -- Heisenberg conjugation of `X, Y, Z` by `C₁ᴴ = H₀ * S_gateᴴ * H₀`
  let v : QubitBasis 1 → ℂ := Φ *ᵥ S₀
  have hρ₀_v : ρ₀.mat = C₁ * pureProjMat v * C₁ᴴ := by
    dsimp [ρ₀, mkOneSandwichState, densityOfPureAncilla, v]
    rw [partialTraceAncillaMat_zero_eq,
      show (C₁ * Φ) *ᵥ S₀ = C₁ *ᵥ (Φ *ᵥ S₀) from (Matrix.mulVec_mulVec _ _ _).symm,
      ← mul_pureProjMat_conjTranspose]
  have hH_herm : H₀ᴴ = H₀ := by
    rw [embedSingleGate_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [singleQubitH]
  have hS_inv : S_gate * S_gateᴴ = 1 ∧ S_gateᴴ * S_gate = 1 := by
    exact ⟨by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hS_clif.1),
           by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hS_clif.1)⟩
  have hC₁_conj : ∀ P : Matrix (QubitBasis 1) (QubitBasis 1) ℂ,
      (ρ₀.mat * P).trace = (pureProjMat v * (C₁ᴴ * P * C₁)).trace := by
    intro P
    rw [hρ₀_v]
    calc ((C₁ * pureProjMat v * C₁ᴴ) * P).trace
        = (C₁ * (pureProjMat v * (C₁ᴴ * P))).trace := by simp only [Matrix.mul_assoc]
      _ = ((pureProjMat v * (C₁ᴴ * P)) * C₁).trace := Matrix.trace_mul_comm _ _
      _ = (pureProjMat v * (C₁ᴴ * P * C₁)).trace := by simp only [Matrix.mul_assoc]
  have hC₁_adj : ∀ P : Matrix (QubitBasis 1) (QubitBasis 1) ℂ,
      C₁ᴴ * P * C₁ = H₀ * (S_gateᴴ * (H₀ * P * H₀ᴴ) * S_gate) * H₀ᴴ := by
    intro P
    dsimp [C₁]
    simp only [Matrix.conjTranspose_mul, hH_herm, Matrix.mul_assoc]
  have hupd1 : ∀ a b : Fin 4, Function.update (![a] : Fin 1 → Fin 4) 0 b = ![b] := by
    intro a b; funext i; fin_cases i; rfl
  have hS_adj_Z : S_gateᴴ * pauliString ![3] * S_gate = pauliString ![3] := by
    have h : S_gate * pauliString ![3] * S_gateᴴ = pauliString ![3] := by
      have h0 := embedSingleS_conj_pauliString_explicit (M := 1) 0 ![3]
      change S_gate * pauliString ![3] * S_gateᴴ = _ at h0
      rw [h0, show (![3] : Fin 1 → Fin 4) 0 = 3 from rfl]
      simp [hupd1]
    calc S_gateᴴ * pauliString ![3] * S_gate
        = S_gateᴴ * (S_gate * pauliString ![3] * S_gateᴴ) * S_gate := by conv_lhs => rw [← h]
      _ = (S_gateᴴ * S_gate) * pauliString ![3] * (S_gateᴴ * S_gate) := by
            simp only [Matrix.mul_assoc]
      _ = pauliString ![3] := by rw [hS_inv.2, Matrix.one_mul, Matrix.mul_one]
  have hS_adj_Y : S_gateᴴ * pauliString ![2] * S_gate = pauliString ![1] := by
    have h : S_gate * pauliString ![1] * S_gateᴴ = pauliString ![2] := by
      have h0 := embedSingleS_conj_pauliString_explicit (M := 1) 0 ![1]
      change S_gate * pauliString ![1] * S_gateᴴ = _ at h0
      rw [h0, show (![1] : Fin 1 → Fin 4) 0 = 1 from rfl]
      simp [hupd1]
    calc S_gateᴴ * pauliString ![2] * S_gate
        = S_gateᴴ * (S_gate * pauliString ![1] * S_gateᴴ) * S_gate := by rw [← h]
      _ = (S_gateᴴ * S_gate) * pauliString ![1] * (S_gateᴴ * S_gate) := by
            simp only [Matrix.mul_assoc]
      _ = pauliString ![1] := by rw [hS_inv.2, Matrix.one_mul, Matrix.mul_one]
  have hS_adj_X : S_gateᴴ * pauliString ![1] * S_gate = (-1 : ℂ) • pauliString ![2] := by
    have h : S_gate * pauliString ![2] * S_gateᴴ = (-1 : ℂ) • pauliString ![1] := by
      have h0 := embedSingleS_conj_pauliString_explicit (M := 1) 0 ![2]
      change S_gate * pauliString ![2] * S_gateᴴ = _ at h0
      rw [h0, show (![2] : Fin 1 → Fin 4) 0 = 2 from rfl]
      simp [hupd1]
    have h2 : S_gate * ((-1 : ℂ) • pauliString ![2]) * S_gateᴴ = pauliString ![1] := by
      rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_smul]; norm_num
    calc S_gateᴴ * pauliString ![1] * S_gate
        = S_gateᴴ * (S_gate * ((-1 : ℂ) • pauliString ![2]) * S_gateᴴ) * S_gate := by rw [← h2]
      _ = (S_gateᴴ * S_gate) * ((-1 : ℂ) • pauliString ![2]) * (S_gateᴴ * S_gate) := by
            simp only [Matrix.mul_assoc]
      _ = (-1 : ℂ) • pauliString ![2] := by rw [hS_inv.2, Matrix.one_mul, Matrix.mul_one]
  have hH_X : H₀ * pauliString ![1] * H₀ᴴ = pauliString ![3] := by
    have h0 := embedSingleH_conj_pauliString_explicit (M := 1) 0 ![1]
    change H₀ * pauliString ![1] * H₀ᴴ = _ at h0
    rw [h0, show (![1] : Fin 1 → Fin 4) 0 = 1 from rfl]
    simp [hupd1]
  have hH_Z : H₀ * pauliString ![3] * H₀ᴴ = pauliString ![1] := by
    have h0 := embedSingleH_conj_pauliString_explicit (M := 1) 0 ![3]
    change H₀ * pauliString ![3] * H₀ᴴ = _ at h0
    rw [h0, show (![3] : Fin 1 → Fin 4) 0 = 3 from rfl]
    simp [hupd1]
  have hH_Y : H₀ * pauliString ![2] * H₀ᴴ = (-1 : ℂ) • pauliString ![2] := by
    have h0 := embedSingleH_conj_pauliString_explicit (M := 1) 0 ![2]
    change H₀ * pauliString ![2] * H₀ᴴ = _ at h0
    rw [h0, show (![2] : Fin 1 → Fin 4) 0 = 2 from rfl]
    simp [hupd1]
  have hv0 : v q1Zero = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hS0 : S₀ q1Zero = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      change (H₀ *ᵥ allZeroVec 1) q1Zero = _
      rw [Matrix.mulVec, dotProduct, sum_qubitBasis1]
      have ha0 : allZeroVec 1 q1Zero = 1 := rfl
      have ha1 : allZeroVec 1 q1One = 0 := by
        simp [allZeroVec, show q1One ≠ allZeroBasis 1 from q1Zero_ne_q1One.symm]
      rw [ha0, ha1, mul_one, mul_zero, add_zero]
      simp [H₀, embedSingleGate, singleQubitH, q1Zero, bitToFin2]
    simp [v, Φ, Matrix.mulVec_diagonal, θ, q1Zero, hS0]
  have hv1 : v q1One =
      (((1 / Real.sqrt 3 : ℝ) : ℂ) + ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hS1 : S₀ q1One = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      change (H₀ *ᵥ allZeroVec 1) q1One = _
      rw [Matrix.mulVec, dotProduct, sum_qubitBasis1]
      have ha0 : allZeroVec 1 q1Zero = 1 := rfl
      have ha1 : allZeroVec 1 q1One = 0 := by
        simp [allZeroVec, show q1One ≠ allZeroBasis 1 from q1Zero_ne_q1One.symm]
      rw [ha0, ha1, mul_one, mul_zero, add_zero]
      simp [H₀, embedSingleGate, singleQubitH, q1Zero, q1One, bitToFin2]
    simp [v, Φ, Matrix.mulVec_diagonal, θ, q1One, hS1, hexp_α]
  have hinv2_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, hs2_sq]; norm_num
  have htrX : (ρ₀.mat * pauliString ![1]).trace.re = 1 / Real.sqrt 3 := by
    rw [hC₁_conj, hC₁_adj, hH_X, hS_adj_Z, hH_Z, trace_mul_pauliString1_X,
      pureProjMat_apply, pureProjMat_apply, hv0, hv1]
    simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    linear_combination (2 / Real.sqrt 3) * hinv2_sq
  have htrY : (ρ₀.mat * pauliString ![2]).trace.re = 0 := by
    rw [hC₁_conj, hC₁_adj, hH_Y, Matrix.mul_smul, Matrix.smul_mul, hS_adj_Y,
      Matrix.mul_smul, Matrix.smul_mul, hH_X, Matrix.mul_smul, Matrix.trace_smul,
      trace_mul_pauliString1_Z, pureProjMat_apply, pureProjMat_apply, hv0, hv1]
    simp only [smul_eq_mul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    field_simp [hs3_pos.ne']
    nlinarith [hinv2_sq, hs2_sq, hs3_sq]
  have htrZ : (ρ₀.mat * pauliString ![3]).trace.re = Real.sqrt 2 / Real.sqrt 3 := by
    rw [hC₁_conj, hC₁_adj, hH_Z, hS_adj_X, Matrix.mul_smul, Matrix.smul_mul, hH_Y,
      smul_smul]
    norm_num
    rw [trace_mul_pauliString1_Y, pureProjMat_apply, pureProjMat_apply, hv0, hv1]
    simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    linear_combination (2 * Real.sqrt 2 / Real.sqrt 3) * hinv2_sq
  rw [htrX, htrY, htrZ]
  field_simp [hs2_pos.ne', hs3_pos.ne']
  nlinarith [hs2_sq, hs3_sq]

/-! ## 3. Unbounded-Ancilla (`A ∈ ℕ`) Sharp Bound `(8 + 5√2) / 16` and `A = 1` Attaining Witness -/

private theorem sos_ap_bound {A B P Qm : ℝ}
    (hAB : A + B = 1) (hPQ : P + Qm = 1) (hB : 0 ≤ B) (hP : 0 ≤ P) :
    A * P + B * Qm ≤ (5 / 4 - (A - P)) ^ 2 := by
  have hA : A = 1 - B := by linarith
  have hQm : Qm = 1 - P := by linarith
  rw [hA, hQm]
  have hid : (5 / 4 - ((1 - B) - P)) ^ 2 - ((1 - B) * P + B * (1 - P)) =
      ((4 * B + 4 * P - 1) ^ 2 + 32 * B * P) / 16 := by ring
  nlinarith [hid, sq_nonneg (4 * B + 4 * P - 1), mul_nonneg hB hP]

private theorem cs_orth_par_bound {X₁ Y₁ X₂ Y₂ x₁ y₁ x₂ y₂ A B : ℝ}
    (hU1 : X₁ ^ 2 + Y₁ ^ 2 = 2 * A)
    (hU2 : X₂ ^ 2 + Y₂ ^ 2 = 2 * B)
    (horth : x₁ * x₂ + y₁ * y₂ = 0)
    (hpar : X₁ * Y₂ - X₂ * Y₁ = 0) :
    2 * ((1 / 2) * (X₁ * x₁ + Y₁ * y₁ + X₂ * x₂ + Y₂ * y₂)) ^ 2 ≤
      A * (x₁ ^ 2 + y₁ ^ 2) + B * (x₂ ^ 2 + y₂ ^ 2) := by
  have hid : (X₁ * x₁ + Y₁ * y₁ + X₂ * x₂ + Y₂ * y₂) ^ 2 +
      (-Y₁ * x₁ + X₁ * y₁ - Y₂ * x₂ + X₂ * y₂) ^ 2 =
      2 * (A * (x₁ ^ 2 + y₁ ^ 2) + B * (x₂ ^ 2 + y₂ ^ 2)) := by
    linear_combination (x₁ ^ 2 + y₁ ^ 2) * hU1 + (x₂ ^ 2 + y₂ ^ 2) * hU2 +
      2 * (X₁ * X₂ + Y₁ * Y₂) * horth + 2 * (x₁ * y₂ - x₂ * y₁) * hpar
  nlinarith [hid, sq_nonneg (-Y₁ * x₁ + X₁ * y₁ - Y₂ * x₂ + X₂ * y₂)]

private theorem sq_le_sq_imp_le_sqst {L R : ℝ} (hR : 0 ≤ R) (h : L ^ 2 ≤ R ^ 2) :
    L ≤ R := by
  nlinarith

/-- Exact algebraic sum-of-squares bound on `(S¹)^4` proving that for any four unit complex numbers
`w₀, w₁, w₂, w₃`, the `|ψ₂⟩` Bloch linear form is bounded by `(8 + 5√2) / 16`. -/
theorem torus4_psi2_linear_bound {w₀ w₁ w₂ w₃ : ℂ}
    (hw₀ : w₀.re ^ 2 + w₀.im ^ 2 = 1)
    (hw₁ : w₁.re ^ 2 + w₁.im ^ 2 = 1)
    (hw₂ : w₂.re ^ 2 + w₂.im ^ 2 = 1)
    (hw₃ : w₃.re ^ 2 + w₃.im ^ 2 = 1) :
    (1 + (1 / 2) * ((1 / 2) * (star w₁ * w₀ + star w₃ * w₂).re) -
      (1 / 2) * ((1 / 2) * (Complex.I * (star w₃ * w₀ + star w₁ * w₂)).re) +
      (1 / Real.sqrt 2) * ((1 / 2) * (star w₂ * w₀ - star w₃ * w₁).re)) / 2 ≤
      (8 + 5 * Real.sqrt 2) / 16 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_s2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [hs2_pos.ne']
    linarith [hs2_sq]
  set eX : ℝ := (1 / 2) * (star w₁ * w₀ + star w₃ * w₂).re
  set eY : ℝ := (1 / 2) * (Complex.I * (star w₃ * w₀ + star w₁ * w₂)).re
  set eZ : ℝ := (1 / 2) * (star w₂ * w₀ - star w₃ * w₁).re
  suffices hscaled : Real.sqrt 2 * ((1 / 2) * eX - (1 / 2) * eY) + eZ ≤ 5 / 4 by
    have hmul := mul_le_mul_of_nonneg_left hscaled hs2_pos.le
    have hmul2 : 2 * ((1 / 2) * eX - (1 / 2) * eY) + Real.sqrt 2 * eZ ≤
        (5 / 4) * Real.sqrt 2 := by
      have hexp : Real.sqrt 2 * (Real.sqrt 2 * ((1 / 2) * eX - (1 / 2) * eY) + eZ) =
          2 * ((1 / 2) * eX - (1 / 2) * eY) + Real.sqrt 2 * eZ := by
        linear_combination ((1 / 2) * eX - (1 / 2) * eY) * hs2_sq
      linarith
    rw [hinv_s2]
    linarith
  let x₁ : ℝ := (w₁.re + w₃.re) / 2
  let y₁ : ℝ := (w₁.im + w₃.im) / 2
  let x₂ : ℝ := (w₁.re - w₃.re) / 2
  let y₂ : ℝ := (w₁.im - w₃.im) / 2
  let vpr : ℝ := (w₀.re + w₂.re) / 2
  let vpi : ℝ := (w₀.im + w₂.im) / 2
  let vmr : ℝ := (w₀.re - w₂.re) / 2
  let vmi : ℝ := (w₀.im - w₂.im) / 2
  let X₁ : ℝ := vpr + vpi
  let Y₁ : ℝ := vpi - vpr
  let X₂ : ℝ := vmr - vmi
  let Y₂ : ℝ := vmr + vmi
  let A : ℝ := vpr ^ 2 + vpi ^ 2
  let B : ℝ := vmr ^ 2 + vmi ^ 2
  let P : ℝ := x₁ ^ 2 + y₁ ^ 2
  let Qm : ℝ := x₂ ^ 2 + y₂ ^ 2
  have hAB : A + B = 1 := by
    dsimp only [A, B, vpr, vpi, vmr, vmi]; linear_combination (hw₀ + hw₂) / 2
  have hPQ : P + Qm = 1 := by
    dsimp only [P, Qm, x₁, y₁, x₂, y₂]; linear_combination (hw₁ + hw₃) / 2
  have hu_orth : x₁ * x₂ + y₁ * y₂ = 0 := by
    dsimp only [x₁, y₁, x₂, y₂]; linear_combination (hw₁ - hw₃) / 4
  have hU_par : X₁ * Y₂ - X₂ * Y₁ = 0 := by
    dsimp only [X₁, Y₁, X₂, Y₂, vpr, vpi, vmr, vmi]; linear_combination (hw₀ - hw₂) / 2
  have heZ : eZ = A - P := by
    dsimp only [eZ, A, P, vpr, vpi, x₁, y₁]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.star_def, Complex.sub_re]
    linear_combination -(1 / 4) * hw₀ - (1 / 4) * hw₂ + (1 / 4) * hw₁ + (1 / 4) * hw₃
  have heXY : (1 / 2) * eX - (1 / 2) * eY =
      (1 / 2) * (X₁ * x₁ + Y₁ * y₁ + X₂ * x₂ + Y₂ * y₂) := by
    dsimp only [eX, eY, X₁, Y₁, X₂, Y₂, vpr, vpi, vmr, vmi, x₁, y₁, x₂, y₂]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  have hU1 : X₁ ^ 2 + Y₁ ^ 2 = 2 * A := by dsimp only [X₁, Y₁, A]; ring
  have hU2 : X₂ ^ 2 + Y₂ ^ 2 = 2 * B := by dsimp only [X₂, Y₂, B]; ring
  have hB_nn : 0 ≤ B := add_nonneg (sq_nonneg vmr) (sq_nonneg vmi)
  have hP_nn : 0 ≤ P := add_nonneg (sq_nonneg x₁) (sq_nonneg y₁)
  have hR_nn : 0 ≤ 5 / 4 - (A - P) := by linarith
  have h1 : 2 * ((1 / 2) * (X₁ * x₁ + Y₁ * y₁ + X₂ * x₂ + Y₂ * y₂)) ^ 2 ≤ A * P + B * Qm :=
    cs_orth_par_bound hU1 hU2 hu_orth hU_par
  have h2 : A * P + B * Qm ≤ (5 / 4 - (A - P)) ^ 2 :=
    sos_ap_bound hAB hPQ hB_nn hP_nn
  have hsq_le : (Real.sqrt 2 * ((1 / 2) * eX - (1 / 2) * eY)) ^ 2 ≤
      (5 / 4 - (A - P)) ^ 2 := by
    rw [heXY, mul_pow, hs2_sq]
    exact h1.trans h2
  rw [heZ]
  have hle := sq_le_sq_imp_le_sqst hR_nn hsq_le
  linarith

private theorem eq_pauliIdx_of_pauliString_eq_smul_sqst {M : ℕ}
    {p q : Fin M → Fin 4} {c : ℂ}
    (h : pauliString p = c • pauliString q) : p = q := by
  by_contra hpq
  have htr := congr_arg (fun X => (X * pauliString p).trace) h
  rw [pauliString_sq, Matrix.trace_one, card_qubitBasis, Matrix.smul_mul, Matrix.trace_smul,
    pauliString_trace_mul] at htr
  simp only [Ne.symm hpq, ↓reduceIte, smul_zero] at htr
  have hne : ((2 ^ M : ℕ) : ℂ) ≠ 0 := by positivity
  exact hne htr

private theorem signed_pauliString_entry_zero_of_xvec_ne {M : ℕ}
    (s : Bool) (p : Fin M → Fin 4) {x y : QubitBasis M}
    (hne : qubitEquivZMod2 M x ≠ qubitEquivZMod2 M y + pauliXVec p) :
    ((if s then (-1 : ℂ) else 1) • pauliString p) x y = 0 := by
  simp only [Matrix.smul_apply, smul_eq_mul, pauliString_entry_zmod2, hne, ↓reduceIte,
    zero_mul, mul_zero]

private theorem signed_pauliString_entry_norm_one_of_xvec_eq {M : ℕ}
    (s : Bool) (p : Fin M → Fin 4) {x y : QubitBasis M}
    (heq : qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec p) :
    ‖((if s then (-1 : ℂ) else 1) • pauliString p) x y‖ = 1 := by
  simp only [Matrix.smul_apply, smul_eq_mul, pauliString_entry_zmod2, heq, ↓reduceIte,
    one_mul, norm_mul, norm_prod]
  have hs : ‖(if s then (-1 : ℂ) else 1)‖ = 1 := by cases s <;> simp
  have hp : (∏ i : Fin M, ‖if pauliXVec p i = 1 ∧ pauliZVec p i = 1 then Complex.I else 1‖) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs <;> simp
  have hz : ‖if (∑ i : Fin M, pauliZVec p i * qubitEquivZMod2 M y i) = 1 then (-1 : ℂ) else 1‖ = 1 := by
    split_ifs <;> simp
  rw [hs, hp, hz, mul_one, mul_one]

private theorem zmod2_vec2_add_self (x : Fin 2 → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = b
  fin_cases b <;> decide

private theorem zmod2_vec2_basis_table :
    ∀ (a c : Fin 2 → ZMod 2), a ≠ 0 → c ≠ 0 → a ≠ c →
      (∀ i j : Fin 4, (![0, a, c, a + c] : Fin 4 → (Fin 2 → ZMod 2)) i =
          (![0, a, c, a + c] : Fin 4 → (Fin 2 → ZMod 2)) j → i = j) ∧
      (∀ i j : Fin 4,
          (![0, a, c, a + c] : Fin 4 → (Fin 2 → ZMod 2)) i =
            (![0, a, c, a + c] : Fin 4 → (Fin 2 → ZMod 2)) j + a ↔
          ((i, j) = (0, 1) ∨ (i, j) = (1, 0) ∨ (i, j) = (2, 3) ∨ (i, j) = (3, 2))) ∧
      (∀ i j : Fin 4,
          (![0, a, c, a + c] : Fin 4 → (Fin 2 → ZMod 2)) i =
            (![0, a, c, a + c] : Fin 4 → (Fin 2 → ZMod 2)) j + c ↔
          ((i, j) = (0, 2) ∨ (i, j) = (2, 0) ∨ (i, j) = (1, 3) ∨ (i, j) = (3, 1))) := by
  decide

private theorem half_conj_bilinear_pair (a b γ : ℂ) (hγ : star γ * γ = 1 ∧ γ * star γ = 1) :
    ((1 / 2 : ℂ) * a) * star ((1 / 2 : ℂ) * (γ * b)) * γ +
      ((1 / 2 : ℂ) * (γ * b)) * star ((1 / 2 : ℂ) * a) * star γ =
      (1 / 4 : ℂ) * (star b * a + star (star b * a)) := by
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  simp only [star_mul', star_star, hhalf]
  linear_combination
    ((1 / 4 : ℂ) * a * star b) * hγ.1 + ((1 / 4 : ℂ) * b * star a) * hγ.2

private theorem trace_pureProjMat_monomial_pauli2
    {v : QubitBasis 2 → ℂ} (hv : ∀ z : QubitBasis 2, ‖v z‖ ^ 2 = 1 / 4)
    (s₁ s₂ s₃ : Bool) (p₁ p₂ p₃ : Fin 2 → Fin 4)
    (hanticomm :
      (((if s₁ then (-1 : ℂ) else 1) • pauliString p₁) *
       ((if s₃ then (-1 : ℂ) else 1) • pauliString p₃)) =
      -(((if s₃ then (-1 : ℂ) else 1) • pauliString p₃) *
        ((if s₁ then (-1 : ℂ) else 1) • pauliString p₁)))
    (hPY :
      ((if s₂ then (-1 : ℂ) else 1) • pauliString p₂) =
      Complex.I •
        (((if s₁ then (-1 : ℂ) else 1) • pauliString p₁) *
         ((if s₃ then (-1 : ℂ) else 1) • pauliString p₃)))
    (hx₁ : pauliXVec p₁ ≠ 0) (hx₂ : pauliXVec p₂ ≠ 0) (hx₃ : pauliXVec p₃ ≠ 0) :
    (1 + (1 / 2) * (pureProjMat v * ((if s₁ then (-1 : ℂ) else 1) • pauliString p₁)).trace.re -
      (1 / 2) * (pureProjMat v * ((if s₂ then (-1 : ℂ) else 1) • pauliString p₂)).trace.re +
      (1 / Real.sqrt 2) *
        (pureProjMat v * ((if s₃ then (-1 : ℂ) else 1) • pauliString p₃)).trace.re) / 2 ≤
      (8 + 5 * Real.sqrt 2) / 16 := by
  set P_X : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    (if s₁ then (-1 : ℂ) else 1) • pauliString p₁
  set P_Y : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    (if s₂ then (-1 : ℂ) else 1) • pauliString p₂
  set P_Z : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    (if s₃ then (-1 : ℂ) else 1) • pauliString p₃
  set a_vec : Fin 2 → ZMod 2 := pauliXVec p₁
  set c_vec : Fin 2 → ZMod 2 := pauliXVec p₃
  have hp2_xvec : pauliXVec p₂ = a_vec + c_vec := by
    have h1 := hPY
    dsimp only [P_Y, P_X, P_Z] at h1
    rw [smul_mul_smul_comm, pauliString_mul_eq, smul_smul, smul_smul] at h1
    have h2 := congr_arg (fun X => (if s₂ then (-1 : ℂ) else 1) • X) h1
    simp only [smul_smul] at h2
    have hss : (if s₂ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1) = 1 := by
      cases s₂ <;> norm_num
    rw [hss, one_smul] at h2
    have hp_eq : p₂ = fun i => pauliMulIdx (p₁ i) (p₃ i) :=
      eq_pauliIdx_of_pauliString_eq_smul_sqst h2
    funext i
    rw [hp_eq]
    dsimp [pauliXVec, a_vec, c_vec]
    generalize p₁ i = b1; generalize p₃ i = b3
    fin_cases b1 <;> fin_cases b3 <;> decide
  have hac_ne : a_vec ≠ c_vec := by
    intro h
    apply hx₂
    rw [hp2_xvec, h, zmod2_vec2_add_self]
  rcases zmod2_vec2_basis_table a_vec c_vec hx₁ hx₃ hac_ne with ⟨htbl_inj, htbl_X, htbl_Z⟩
  let z₀ : QubitBasis 2 := (qubitEquivZMod2 2).symm 0
  let z₁ : QubitBasis 2 := (qubitEquivZMod2 2).symm a_vec
  let z₂ : QubitBasis 2 := (qubitEquivZMod2 2).symm c_vec
  let z₃ : QubitBasis 2 := (qubitEquivZMod2 2).symm (a_vec + c_vec)
  let f4 : Fin 4 → QubitBasis 2 := ![z₀, z₁, z₂, z₃]
  have hf4_zmod2 : ∀ i : Fin 4,
      qubitEquivZMod2 2 (f4 i) = (![0, a_vec, c_vec, a_vec + c_vec] : Fin 4 → _) i := by
    intro i; fin_cases i <;> simp [f4, z₀, z₁, z₂, z₃]
  have hf4_inj : Function.Injective f4 := by
    intro i j hij
    have h := congr_arg (qubitEquivZMod2 2) hij
    rw [hf4_zmod2, hf4_zmod2] at h
    exact htbl_inj i j h
  have hf4_bij : Function.Bijective f4 :=
    (Fintype.bijective_iff_injective_and_card f4).mpr
      ⟨hf4_inj, by rw [Fintype.card_fin, card_qubitBasis]; norm_num⟩
  let e4 : Fin 4 ≃ QubitBasis 2 := Equiv.ofBijective f4 hf4_bij
  have he4_coe : (e4 : Fin 4 → QubitBasis 2) = f4 := rfl
  have hPX_herm : P_Xᴴ = P_X := by
    dsimp [P_X]
    rw [Matrix.conjTranspose_smul, pauliString_conjTranspose]
    cases s₁ <;> simp
  have hPZ_herm : P_Zᴴ = P_Z := by
    dsimp [P_Z]
    rw [Matrix.conjTranspose_smul, pauliString_conjTranspose]
    cases s₃ <;> simp
  let α₀ : ℂ := P_X z₁ z₀
  let α₁ : ℂ := P_X z₃ z₂
  let β₀ : ℂ := P_Z z₂ z₀
  let β₁ : ℂ := P_Z z₃ z₁
  have hα₀_norm : ‖α₀‖ = 1 :=
    signed_pauliString_entry_norm_one_of_xvec_eq s₁ p₁ (by simp [z₀, z₁, a_vec])
  have hα₁_norm : ‖α₁‖ = 1 :=
    signed_pauliString_entry_norm_one_of_xvec_eq s₁ p₁ (by simp [z₂, z₃, a_vec, add_comm])
  have hβ₀_norm : ‖β₀‖ = 1 :=
    signed_pauliString_entry_norm_one_of_xvec_eq s₃ p₃ (by simp [z₀, z₂, c_vec])
  have hβ₁_norm : ‖β₁‖ = 1 :=
    signed_pauliString_entry_norm_one_of_xvec_eq s₃ p₃ (by simp [z₁, z₃, a_vec, c_vec])
  have hunit_mul : ∀ γ : ℂ, ‖γ‖ = 1 → star γ * γ = 1 ∧ γ * star γ = 1 := fun γ hγ => by
    rw [complex_star_mul_eq_norm_sq, complex_mul_star_eq_norm_sq, hγ]
    norm_num
  have hPX_01 : P_X z₀ z₁ = star α₀ := by
    have h := congr_fun (congr_fun hPX_herm z₀) z₁
    simpa [Matrix.conjTranspose_apply, α₀] using h.symm
  have hPX_23 : P_X z₂ z₃ = star α₁ := by
    have h := congr_fun (congr_fun hPX_herm z₂) z₃
    simpa [Matrix.conjTranspose_apply, α₁] using h.symm
  have hPZ_02 : P_Z z₀ z₂ = star β₀ := by
    have h := congr_fun (congr_fun hPZ_herm z₀) z₂
    simpa [Matrix.conjTranspose_apply, β₀] using h.symm
  have hPZ_13 : P_Z z₁ z₃ = star β₁ := by
    have h := congr_fun (congr_fun hPZ_herm z₁) z₃
    simpa [Matrix.conjTranspose_apply, β₁] using h.symm
  have hPX_mat : ∀ i j : Fin 4,
      P_X (f4 i) (f4 j) =
        if i = 0 ∧ j = 1 then star α₀
        else if i = 1 ∧ j = 0 then α₀
        else if i = 2 ∧ j = 3 then star α₁
        else if i = 3 ∧ j = 2 then α₁
        else 0 := by
    intro i j
    by_cases h : (i, j) = (0, 1) ∨ (i, j) = (1, 0) ∨ (i, j) = (2, 3) ∨ (i, j) = (3, 2)
    · rcases h with h1 | h2 | h3 | h4
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simpa [f4] using hPX_01
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; simpa [f4] using hPX_23
      · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; rfl
    · have h0 : P_X (f4 i) (f4 j) = 0 := by
        refine signed_pauliString_entry_zero_of_xvec_ne s₁ p₁ ?_
        rw [hf4_zmod2, hf4_zmod2]
        exact fun heq => h ((htbl_X i j).mp heq)
      rw [h0]
      revert h; fin_cases i <;> fin_cases j <;> intro h <;>
        first | exact (h (by decide)).elim | simp
  have hPZ_mat : ∀ i j : Fin 4,
      P_Z (f4 i) (f4 j) =
        if i = 0 ∧ j = 2 then star β₀
        else if i = 2 ∧ j = 0 then β₀
        else if i = 1 ∧ j = 3 then star β₁
        else if i = 3 ∧ j = 1 then β₁
        else 0 := by
    intro i j
    by_cases h : (i, j) = (0, 2) ∨ (i, j) = (2, 0) ∨ (i, j) = (1, 3) ∨ (i, j) = (3, 1)
    · rcases h with h1 | h2 | h3 | h4
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simpa [f4] using hPZ_02
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; simpa [f4] using hPZ_13
      · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; rfl
    · have h0 : P_Z (f4 i) (f4 j) = 0 := by
        refine signed_pauliString_entry_zero_of_xvec_ne s₃ p₃ ?_
        rw [hf4_zmod2, hf4_zmod2]
        exact fun heq => h ((htbl_Z i j).mp heq)
      rw [h0]
      revert h; fin_cases i <;> fin_cases j <;> intro h <;>
        first | exact (h (by decide)).elim | simp
  have hphase_rel : α₁ * β₀ = -(β₁ * α₀) := by
    have h30 := congr_fun (congr_fun hanticomm (f4 3)) (f4 0)
    simp only [Matrix.neg_apply, Matrix.mul_apply, ← e4.sum_comp, he4_coe,
      Fin.sum_univ_four, hPX_mat, hPZ_mat] at h30
    norm_num at h30
    exact h30
  let u : QubitBasis 2 → ℂ := fun z => (2 : ℂ) * v z
  have hu_norm : ∀ z : QubitBasis 2, ‖u z‖ = 1 := by
    intro z
    have hsq : ‖u z‖ ^ 2 = 1 := by
      dsimp [u]; rw [norm_mul, Complex.norm_ofNat, mul_pow, hv z]; norm_num
    nlinarith [norm_nonneg (u z), hsq]
  let w₀ : ℂ := u z₀
  let w₁ : ℂ := star α₀ * u z₁
  let w₂ : ℂ := star β₀ * u z₂
  let w₃ : ℂ := star (β₀ * α₁) * u z₃
  have hw_sq : ∀ γ : ℂ, ‖γ‖ = 1 → γ.re ^ 2 + γ.im ^ 2 = 1 := fun γ hγ => by
    have h1 : Complex.normSq γ = ‖γ‖ ^ 2 := Complex.normSq_eq_norm_sq γ
    rw [hγ, one_pow] at h1
    simpa [Complex.normSq_apply, sq] using h1
  have hw₀_unit : w₀.re ^ 2 + w₀.im ^ 2 = 1 := hw_sq w₀ (hu_norm z₀)
  have hw₁_unit : w₁.re ^ 2 + w₁.im ^ 2 = 1 :=
    hw_sq w₁ (by simp [w₁, hα₀_norm, hu_norm z₁])
  have hw₂_unit : w₂.re ^ 2 + w₂.im ^ 2 = 1 :=
    hw_sq w₂ (by simp [w₂, hβ₀_norm, hu_norm z₂])
  have hw₃_unit : w₃.re ^ 2 + w₃.im ^ 2 = 1 :=
    hw_sq w₃ (by simp [w₃, hβ₀_norm, hα₁_norm, hu_norm z₃])
  have hv_u : ∀ z : QubitBasis 2, v z = (1 / 2 : ℂ) * u z := fun z => by
    dsimp [u]; ring
  have hu₁_eq : u z₁ = α₀ * w₁ := by
    change u z₁ = α₀ * (star α₀ * u z₁)
    rw [← mul_assoc, (hunit_mul α₀ hα₀_norm).2, one_mul]
  have hu₂_eq : u z₂ = β₀ * w₂ := by
    change u z₂ = β₀ * (star β₀ * u z₂)
    rw [← mul_assoc, (hunit_mul β₀ hβ₀_norm).2, one_mul]
  have hβα_norm : ‖β₀ * α₁‖ = 1 := by simp [hβ₀_norm, hα₁_norm]
  have hu₃_eq : u z₃ = β₀ * α₁ * w₃ := by
    change u z₃ = (β₀ * α₁) * (star (β₀ * α₁) * u z₃)
    rw [← mul_assoc, (hunit_mul (β₀ * α₁) hβα_norm).2, one_mul]
  have hu₃_alt : u z₃ = (α₀ * β₁) * (-w₃) := by
    rw [hu₃_eq, show β₀ * α₁ = α₁ * β₀ by ring, hphase_rel]
    ring
  have hf4_0 : f4 0 = z₀ := rfl
  have hf4_1 : f4 1 = z₁ := rfl
  have hf4_2 : f4 2 = z₂ := rfl
  have hf4_3 : f4 3 = z₃ := rfl
  have hhalf_star : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have htr_PX : (pureProjMat v * P_X).trace.re = (1 / 2) * (star w₁ * w₀ + star w₃ * w₂).re := by
    have hmat_sum : (pureProjMat v * P_X).trace =
        ((1 / 2 : ℂ) * w₀ * star ((1 / 2 : ℂ) * (α₀ * w₁)) * α₀ +
         (1 / 2 : ℂ) * (α₀ * w₁) * star ((1 / 2 : ℂ) * w₀) * star α₀ +
         (1 / 2 : ℂ) * (β₀ * w₂) * star ((1 / 2 : ℂ) * (β₀ * α₁ * w₃)) * α₁ +
         (1 / 2 : ℂ) * (β₀ * α₁ * w₃) * star ((1 / 2 : ℂ) * (β₀ * w₂)) * star α₁) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← e4.sum_comp, he4_coe,
        Fin.sum_univ_four, pureProjMat_apply, hPX_mat]
      norm_num
      rw [hf4_0, hf4_1, hf4_2, hf4_3, hv_u z₀, hv_u z₁, hv_u z₂, hv_u z₃,
        show u z₀ = w₀ from rfl, hu₁_eq, hu₂_eq, hu₃_eq]
      simp only [map_mul, map_div₀, map_one, map_ofNat]
    have hp1 := half_conj_bilinear_pair w₀ w₁ α₀ (hunit_mul α₀ hα₀_norm)
    have hp2 : ((1 / 2 : ℂ) * (β₀ * w₂)) * star ((1 / 2 : ℂ) * (β₀ * α₁ * w₃)) * α₁ +
        ((1 / 2 : ℂ) * (β₀ * α₁ * w₃)) * star ((1 / 2 : ℂ) * (β₀ * w₂)) * star α₁ =
        (1 / 4 : ℂ) * (star w₃ * w₂ + star (star w₃ * w₂)) := by
      have h := half_conj_bilinear_pair (β₀ * w₂) (β₀ * w₃) α₁ (hunit_mul α₁ hα₁_norm)
      have hmul3 : α₁ * (β₀ * w₃) = β₀ * α₁ * w₃ := by ring
      have hcancel : star (β₀ * w₃) * (β₀ * w₂) = star w₃ * w₂ := by
        rw [star_mul' β₀ w₃]
        linear_combination (star w₃ * w₂) * (hunit_mul β₀ hβ₀_norm).1
      rwa [hmul3, hcancel] at h
    have htot' : ((1 / 2 : ℂ) * w₀ * star ((1 / 2 : ℂ) * (α₀ * w₁)) * α₀ +
        (1 / 2 : ℂ) * (α₀ * w₁) * star ((1 / 2 : ℂ) * w₀) * star α₀ +
        (1 / 2 : ℂ) * (β₀ * w₂) * star ((1 / 2 : ℂ) * (β₀ * α₁ * w₃)) * α₁ +
        (1 / 2 : ℂ) * (β₀ * α₁ * w₃) * star ((1 / 2 : ℂ) * (β₀ * w₂)) * star α₁) =
        (1 / 4 : ℂ) * ((star w₁ * w₀ + star (star w₁ * w₀)) +
          (star w₃ * w₂ + star (star w₃ * w₂))) := by
      linear_combination hp1 + hp2
    rw [hmat_sum, htot']
    simp only [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re]
    norm_num; ring
  have htr_PZ : (pureProjMat v * P_Z).trace.re = (1 / 2) * (star w₂ * w₀ - star w₃ * w₁).re := by
    have hmat_sum : (pureProjMat v * P_Z).trace =
        ((1 / 2 : ℂ) * w₀ * star ((1 / 2 : ℂ) * (β₀ * w₂)) * β₀ +
         (1 / 2 : ℂ) * (β₀ * w₂) * star ((1 / 2 : ℂ) * w₀) * star β₀ +
         (1 / 2 : ℂ) * (α₀ * w₁) * star ((1 / 2 : ℂ) * ((α₀ * β₁) * (-w₃))) * β₁ +
         (1 / 2 : ℂ) * ((α₀ * β₁) * (-w₃)) * star ((1 / 2 : ℂ) * (α₀ * w₁)) * star β₁) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← e4.sum_comp, he4_coe,
        Fin.sum_univ_four, pureProjMat_apply, hPZ_mat]
      norm_num
      rw [hf4_0, hf4_1, hf4_2, hf4_3, hv_u z₀, hv_u z₁, hv_u z₂, hv_u z₃,
        show u z₀ = w₀ from rfl, hu₁_eq, hu₂_eq, hu₃_alt]
      simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat]
      ring
    have hp1 := half_conj_bilinear_pair w₀ w₂ β₀ (hunit_mul β₀ hβ₀_norm)
    have hp2 : ((1 / 2 : ℂ) * (α₀ * w₁)) * star ((1 / 2 : ℂ) * ((α₀ * β₁) * (-w₃))) * β₁ +
        ((1 / 2 : ℂ) * ((α₀ * β₁) * (-w₃))) * star ((1 / 2 : ℂ) * (α₀ * w₁)) * star β₁ =
        -(1 / 4 : ℂ) * (star w₃ * w₁ + star (star w₃ * w₁)) := by
      have h := half_conj_bilinear_pair (α₀ * w₁) (α₀ * (-w₃)) β₁ (hunit_mul β₁ hβ₁_norm)
      have hmul3 : β₁ * (α₀ * (-w₃)) = (α₀ * β₁) * (-w₃) := by ring
      have hcancel : star (α₀ * (-w₃)) * (α₀ * w₁) = -(star w₃ * w₁) := by
        rw [star_mul' α₀ (-w₃), star_neg]
        linear_combination -(star w₃ * w₁) * (hunit_mul α₀ hα₀_norm).1
      rw [hmul3, hcancel, star_neg] at h
      linear_combination h
    have htot' : ((1 / 2 : ℂ) * w₀ * star ((1 / 2 : ℂ) * (β₀ * w₂)) * β₀ +
        (1 / 2 : ℂ) * (β₀ * w₂) * star ((1 / 2 : ℂ) * w₀) * star β₀ +
        (1 / 2 : ℂ) * (α₀ * w₁) * star ((1 / 2 : ℂ) * ((α₀ * β₁) * (-w₃))) * β₁ +
        (1 / 2 : ℂ) * ((α₀ * β₁) * (-w₃)) * star ((1 / 2 : ℂ) * (α₀ * w₁)) * star β₁) =
        (1 / 4 : ℂ) * ((star w₂ * w₀ + star (star w₂ * w₀)) -
          (star w₃ * w₁ + star (star w₃ * w₁))) := by
      linear_combination hp1 + hp2
    rw [hmat_sum, htot']
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
    norm_num; ring
  have htr_PY : (pureProjMat v * P_Y).trace.re =
      (1 / 2) * (Complex.I * (star w₃ * w₀ + star w₁ * w₂)).re := by
    have hterm_single : ∀ (a b γ₁ γ₂ : ℂ),
        star (1 / 2 : ℂ) = 1 / 2 →
        ((1 / 2 : ℂ) * a) * (star ((1 / 2 : ℂ) * b) * (γ₁ * γ₂)) =
        (1 / 4 : ℂ) * (a * star b * γ₁ * γ₂) := by
      intro a b γ₁ γ₂ hh; rw [star_mul', hh]; ring
    have hmat_sum : (pureProjMat v * P_Y).trace =
        Complex.I *
          (((1 / 2 : ℂ) * u z₀) * (star ((1 / 2 : ℂ) * u z₃) * (α₁ * β₀)) +
           ((1 / 2 : ℂ) * u z₁) * (star ((1 / 2 : ℂ) * u z₂) * (star α₁ * β₁)) +
           ((1 / 2 : ℂ) * u z₂) * (star ((1 / 2 : ℂ) * u z₁) * (α₀ * star β₀)) +
           ((1 / 2 : ℂ) * u z₃) * (star ((1 / 2 : ℂ) * u z₀) * (star α₀ * star β₁))) := by
      have hPY' : P_Y = Complex.I • (P_X * P_Z) := hPY
      rw [hPY', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← e4.sum_comp, he4_coe,
        Fin.sum_univ_four, pureProjMat_apply, hPX_mat, hPZ_mat]
      norm_num
      rw [hf4_0, hf4_1, hf4_2, hf4_3, hv_u z₀, hv_u z₁, hv_u z₂, hv_u z₃]
      simp only [map_mul, map_div₀, map_one, map_ofNat]
      ring
    have ht1 : ((1 / 2 : ℂ) * u z₀) * (star ((1 / 2 : ℂ) * u z₃) * (α₁ * β₀)) =
        (1 / 4 : ℂ) * (star w₃ * w₀) := by
      rw [hterm_single _ _ _ _ hhalf_star, show u z₀ = w₀ from rfl, hu₃_eq]
      rw [star_mul' (β₀ * α₁) w₃, star_mul' β₀ α₁]
      linear_combination
        ((1 / 4 : ℂ) * w₀ * star w₃ * (star α₁ * α₁)) * (hunit_mul β₀ hβ₀_norm).1 +
        ((1 / 4 : ℂ) * w₀ * star w₃) * (hunit_mul α₁ hα₁_norm).1
    have ht4 : ((1 / 2 : ℂ) * u z₃) * (star ((1 / 2 : ℂ) * u z₀) * (star α₀ * star β₁)) =
        -(1 / 4 : ℂ) * star (star w₃ * w₀) := by
      have hrhs : star (star w₃ * w₀) = star w₀ * w₃ := by
        rw [star_mul' (star w₃) w₀, star_star]; ring
      rw [hrhs, hterm_single _ _ _ _ hhalf_star, show u z₀ = w₀ from rfl, hu₃_alt]
      linear_combination
        -((1 / 4 : ℂ) * w₃ * star w₀ * (β₁ * star β₁)) * (hunit_mul α₀ hα₀_norm).2 -
        ((1 / 4 : ℂ) * w₃ * star w₀) * (hunit_mul β₁ hβ₁_norm).2
    have ht3 : ((1 / 2 : ℂ) * u z₂) * (star ((1 / 2 : ℂ) * u z₁) * (α₀ * star β₀)) =
        (1 / 4 : ℂ) * (star w₁ * w₂) := by
      rw [hterm_single _ _ _ _ hhalf_star, hu₁_eq, hu₂_eq, star_mul' α₀ w₁]
      linear_combination
        ((1 / 4 : ℂ) * w₂ * star w₁ * (star α₀ * α₀)) * (hunit_mul β₀ hβ₀_norm).2 +
        ((1 / 4 : ℂ) * w₂ * star w₁) * (hunit_mul α₀ hα₀_norm).1
    have ht2 : ((1 / 2 : ℂ) * u z₁) * (star ((1 / 2 : ℂ) * u z₂) * (star α₁ * β₁)) =
        -(1 / 4 : ℂ) * star (star w₁ * w₂) := by
      have hrel2 : star α₁ * β₁ = -(star α₀ * β₀) := by
        have h1 := congr_arg (fun z => star α₀ * star α₁ * z) hphase_rel
        have h2 : star α₀ * star α₁ * (α₁ * β₀) = star α₀ * β₀ := by
          linear_combination (star α₀ * β₀) * (hunit_mul α₁ hα₁_norm).1
        have h3 : star α₀ * star α₁ * -(β₁ * α₀) = -(star α₁ * β₁) := by
          linear_combination -(star α₁ * β₁) * (hunit_mul α₀ hα₀_norm).1
        rw [h2, h3] at h1
        linear_combination h1
      have hpair : star α₁ * β₁ = (-star α₀) * β₀ := by rw [hrel2]; ring
      have hrhs : star (star w₁ * w₂) = star w₂ * w₁ := by
        rw [star_mul' (star w₁) w₂, star_star]; ring
      rw [hrhs, hpair, hterm_single _ _ _ _ hhalf_star, hu₁_eq, hu₂_eq, star_mul' β₀ w₂]
      linear_combination
        -((1 / 4 : ℂ) * w₁ * star w₂ * (star β₀ * β₀)) * (hunit_mul α₀ hα₀_norm).2 -
        ((1 / 4 : ℂ) * w₁ * star w₂) * (hunit_mul β₀ hβ₀_norm).1
    have htot' : Complex.I *
        (((1 / 2 : ℂ) * u z₀) * (star ((1 / 2 : ℂ) * u z₃) * (α₁ * β₀)) +
         ((1 / 2 : ℂ) * u z₁) * (star ((1 / 2 : ℂ) * u z₂) * (star α₁ * β₁)) +
         ((1 / 2 : ℂ) * u z₂) * (star ((1 / 2 : ℂ) * u z₁) * (α₀ * star β₀)) +
         ((1 / 2 : ℂ) * u z₃) * (star ((1 / 2 : ℂ) * u z₀) * (star α₀ * star β₁))) =
        Complex.I * ((1 / 4 : ℂ) * (star w₃ * w₀) - (1 / 4 : ℂ) * star (star w₃ * w₀)) +
        Complex.I * ((1 / 4 : ℂ) * (star w₁ * w₂) - (1 / 4 : ℂ) * star (star w₁ * w₂)) := by
      rw [ht1, ht2, ht3, ht4]; ring
    have hI_re : ∀ z : ℂ, (Complex.I * ((1 / 4 : ℂ) * z - (1 / 4 : ℂ) * star z)).re =
        (1 / 2) * (Complex.I * z).re := by
      intro z
      simp only [Complex.star_def, Complex.mul_re, Complex.sub_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      norm_num; ring
    rw [hmat_sum, htot', Complex.add_re, hI_re, hI_re]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  rw [htr_PX, htr_PY, htr_PZ]
  exact torus4_psi2_linear_bound hw₀_unit hw₁_unit hw₂_unit hw₃_unit

/-! ## 3b. Two-Qubit (`A = 1`) and Unbounded-Ancilla (`A ∈ ℕ`) Sharp Bound and Attaining Witness -/

private theorem trace_diag_mul_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hB : ∀ x y : ι, x ≠ y → B x y = 0) :
    (A * B).trace = ∑ x : ι, A x x * B x x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · intro y _ hyx
    rw [hB y x hyx, mul_zero]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

private theorem trace_left_diag_mul_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : ∀ x y : ι, x ≠ y → A x y = 0) :
    (A * B).trace = ∑ x : ι, A x x * B x x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · intro y _ hyx
    rw [hA x y (fun h => hyx h.symm), zero_mul]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

private theorem sympForm_of_pauliXVec_zero_left {M : ℕ} {p q : Fin M → Fin 4}
    (hp : pauliXVec p = 0) :
    sympForm p q = ∑ i : Fin M, pauliZVec p i * pauliXVec q i := by
  dsimp [sympForm, sympForm1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : (pauliSympPair (p i)).1 = 0 := congr_fun hp i
  change (pauliSympPair (p i)).1 * (pauliSympPair (q i)).2 +
      (pauliSympPair (p i)).2 * (pauliSympPair (q i)).1 =
    pauliZVec p i * pauliXVec q i
  rw [hpi, zero_mul, zero_add]
  rfl

private theorem ne_zero_pauli_of_sympForm_one {M : ℕ} {p q : Fin M → Fin 4}
    (hsymp : sympForm p q = 1) : p ≠ fun _ => 0 := by
  intro h
  subst h
  have h0 : sympForm (fun _ : Fin M => (0 : Fin 4)) q = 0 := by
    simp [sympForm, sympForm1, pauliSympPair]
  rw [h0] at hsymp
  exact zero_ne_one hsymp

private theorem pauliXVec_add_of_signed_mul {M : ℕ} {s₁ s₂ s₃ : Bool}
    {p₁ p₂ p₃ : Fin M → Fin 4} {c : ℂ}
    (h : ((if s₃ then (-1 : ℂ) else 1) • pauliString p₃) =
      c • (((if s₁ then (-1 : ℂ) else 1) • pauliString p₁) *
           ((if s₂ then (-1 : ℂ) else 1) • pauliString p₂))) :
    pauliXVec p₃ = pauliXVec p₁ + pauliXVec p₂ := by
  have h1 := h
  rw [smul_mul_smul_comm, pauliString_mul_eq, smul_smul, smul_smul] at h1
  have h2 := congr_arg (fun X => (if s₃ then (-1 : ℂ) else 1) • X) h1
  simp only [smul_smul] at h2
  have hss : (if s₃ then (-1 : ℂ) else 1) * (if s₃ then (-1 : ℂ) else 1) = 1 := by
    cases s₃ <;> norm_num
  rw [hss, one_smul] at h2
  have hp_eq : p₃ = fun i => pauliMulIdx (p₁ i) (p₂ i) :=
    eq_pauliIdx_of_pauliString_eq_smul_sqst h2
  funext i
  rw [hp_eq]
  dsimp [pauliXVec]
  generalize p₁ i = b1; generalize p₂ i = b2
  fin_cases b1 <;> fin_cases b2 <;> decide

private theorem pauliString_padPauli11_two :
    pauliString (padPauli 1 1 ![2]) =
      Complex.I • (pauliString (padPauli 1 1 ![1]) * pauliString (padPauli 1 1 ![3])) := by
  rw [pauliString_mul_eq, smul_smul]
  have hph : Complex.I * (∏ i : Fin (1 + 1),
      pauliMulPhase (padPauli 1 1 ![1] i) (padPauli 1 1 ![3] i)) = 1 := by
    rw [Fin.prod_univ_two]
    change Complex.I * (pauliMulPhase 1 3 * pauliMulPhase 0 0) = 1
    dsimp [pauliMulPhase]
    norm_num [Complex.I_sq]
  have hidx : (fun i : Fin (1 + 1) =>
      pauliMulIdx (padPauli 1 1 ![1] i) (padPauli 1 1 ![3] i)) = padPauli 1 1 ![2] := by
    funext i; fin_cases i <;> decide
  rw [hph, hidx, one_smul]

theorem two_qubit_psi2_upper_bound :
    ∀ ρ ∈ OneSandwichDiagStates 1 1,
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (8 + 5 * Real.sqrt 2) / 16 := by
  intro ρ hρ
  rcases hρ with ⟨S₀, Φ, C₁, hS₀, hΦ, hC₁, hρ_mat⟩
  let v : QubitBasis 2 → ℂ := Φ *ᵥ S₀
  have hC₁' : IsCliffordUnitary 2 C₁ᴴ := isCliffordUnitary_conjTranspose hC₁
  let s₁ := (hC₁'.2 (padPauli 1 1 ![1])).choose
  let p₁ := (hC₁'.2 (padPauli 1 1 ![1])).choose_spec.choose
  have hp₁ : C₁ᴴ * pauliString (padPauli 1 1 ![1]) * (C₁ᴴ)ᴴ =
      (if s₁ then (-1 : ℂ) else 1) • pauliString p₁ :=
    (hC₁'.2 (padPauli 1 1 ![1])).choose_spec.choose_spec
  let s₂ := (hC₁'.2 (padPauli 1 1 ![2])).choose
  let p₂ := (hC₁'.2 (padPauli 1 1 ![2])).choose_spec.choose
  have hp₂ : C₁ᴴ * pauliString (padPauli 1 1 ![2]) * (C₁ᴴ)ᴴ =
      (if s₂ then (-1 : ℂ) else 1) • pauliString p₂ :=
    (hC₁'.2 (padPauli 1 1 ![2])).choose_spec.choose_spec
  let s₃ := (hC₁'.2 (padPauli 1 1 ![3])).choose
  let p₃ := (hC₁'.2 (padPauli 1 1 ![3])).choose_spec.choose
  have hp₃ : C₁ᴴ * pauliString (padPauli 1 1 ![3]) * (C₁ᴴ)ᴴ =
      (if s₃ then (-1 : ℂ) else 1) • pauliString p₃ :=
    (hC₁'.2 (padPauli 1 1 ![3])).choose_spec.choose_spec
  let P₁ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    (if s₁ then (-1 : ℂ) else 1) • pauliString p₁
  let P₂ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    (if s₂ then (-1 : ℂ) else 1) • pauliString p₂
  let P₃ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    (if s₃ then (-1 : ℂ) else 1) • pauliString p₃
  have htr_P : ∀ (k : Fin 4) (P : Matrix (QubitBasis 2) (QubitBasis 2) ℂ),
      C₁ᴴ * pauliString (padPauli 1 1 ![k]) * (C₁ᴴ)ᴴ = P →
      (ρ.mat * pauliString ![k]).trace = (pureProjMat v * P).trace := by
    intro k P hP
    have hρ_v : ρ.mat = partialTraceAncillaMat 1 1 (C₁ * pureProjMat v * C₁ᴴ) := by
      rw [hρ_mat]
      have hv_eq : pureProjMat v = Φ * pureProjMat S₀ * Φᴴ :=
        (mul_pureProjMat_conjTranspose Φ S₀).symm
      rw [hv_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hρ_v, trace_partialTraceAncillaMat_mul_pauliString, ← hP,
      Matrix.conjTranspose_conjTranspose]
    calc ((C₁ * pureProjMat v * C₁ᴴ) * pauliString (padPauli 1 1 ![k])).trace
        = (C₁ * (pureProjMat v * (C₁ᴴ * pauliString (padPauli 1 1 ![k])))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((pureProjMat v * (C₁ᴴ * pauliString (padPauli 1 1 ![k]))) * C₁).trace :=
            Matrix.trace_mul_comm _ _
      _ = (pureProjMat v * (C₁ᴴ * pauliString (padPauli 1 1 ![k]) * C₁)).trace := by
            simp only [Matrix.mul_assoc]
  have htr1 : (ρ.mat * pauliString ![1]).trace = (pureProjMat v * P₁).trace := htr_P 1 P₁ hp₁
  have htr2 : (ρ.mat * pauliString ![2]).trace = (pureProjMat v * P₂).trace := htr_P 2 P₂ hp₂
  have htr3 : (ρ.mat * pauliString ![3]).trace = (pureProjMat v * P₃).trace := htr_P 3 P₃ hp₃
  have hzero_suff :
      ((pureProjMat v * pauliString p₁).trace.re = 0 ∨
       (pureProjMat v * pauliString p₂).trace.re = 0 ∨
       (pureProjMat v * pauliString p₃).trace.re = 0) →
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (8 + 5 * Real.sqrt 2) / 16 := by
    intro hzero
    rw [psi2_overlap_eq_bloch ρ]
    refine (psi2_overlap_le_ancilla_free_of_coord_zero (bloch_norm_sq_le_one ρ) ?_).trans
      threshold_strict_lt.le
    rcases hzero with h1 | h2 | h3
    · left
      rw [htr1]; dsimp [P₁]
      rw [Matrix.mul_smul, Matrix.trace_smul]
      cases s₁ <;> simp [h1]
    · right; left
      rw [htr2]; dsimp [P₂]
      rw [Matrix.mul_smul, Matrix.trace_smul]
      cases s₂ <;> simp [h2]
    · right; right
      rw [htr3]; dsimp [P₃]
      rw [Matrix.mul_smul, Matrix.trace_smul]
      cases s₃ <;> simp [h3]
  have hsymp12 : sympForm p₁ p₂ = 1 := by
    rw [clifford_conj_sympForm hC₁'.1 hp₁ hp₂]; decide
  have hsymp13 : sympForm p₁ p₃ = 1 := by
    rw [clifford_conj_sympForm hC₁'.1 hp₁ hp₃]; decide
  have hsymp23 : sympForm p₂ p₃ = 1 := by
    rw [clifford_conj_sympForm hC₁'.1 hp₂ hp₃]; decide
  have hanticomm : P₁ * P₃ = -(P₃ * P₁) := by
    dsimp [P₁, P₃]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (if s₃ then (-1 : ℂ) else 1),
      pauliString_comm_eq p₁ p₃, hsymp13]
    simp
  have hC₁_CC : C₁ * C₁ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC₁.1)
  have hPY : P₂ = Complex.I • (P₁ * P₃) := by
    dsimp [P₁, P₂, P₃]
    rw [← hp₁, ← hp₂, ← hp₃, Matrix.conjTranspose_conjTranspose, pauliString_padPauli11_two]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    congr 1
    calc C₁ᴴ * (pauliString (padPauli 1 1 ![1]) * (pauliString (padPauli 1 1 ![3]) * C₁))
        = C₁ᴴ * (pauliString (padPauli 1 1 ![1]) * ((C₁ * C₁ᴴ) *
            (pauliString (padPauli 1 1 ![3]) * C₁))) := by rw [hC₁_CC, Matrix.one_mul]
      _ = C₁ᴴ * (pauliString (padPauli 1 1 ![1]) *
            (C₁ * (C₁ᴴ * (pauliString (padPauli 1 1 ![3]) * C₁)))) := by
          simp only [Matrix.mul_assoc]
  have hp2_xvec : pauliXVec p₂ = pauliXVec p₁ + pauliXVec p₃ :=
    pauliXVec_add_of_signed_mul hPY
  rcases hS₀ with ⟨C₀, hC₀, hS₀_eq⟩
  rcases hΦ with ⟨θ, rfl⟩
  change QubitBasis 2 → ℂ at S₀
  change QubitBasis 2 → ℝ at θ
  change Matrix (QubitBasis 2) (QubitBasis 2) ℂ at C₀ C₁
  change IsCliffordUnitary 2 C₀ at hC₀
  change IsCliffordUnitary 2 C₁ at hC₁
  have hS₀_mul : S₀ = C₀ *ᵥ allZeroVec 2 := by rw [mulVec_allZeroVec, hS₀_eq]
  have hC₀_CC : C₀ * C₀ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC₀.1)
  have hC₀_C'C : C₀ᴴ * C₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hC₀.1)
  have hv_norm_sq : ∀ z : QubitBasis 2, ‖v z‖ ^ 2 = ‖S₀ z‖ ^ 2 := by
    intro z
    simp only [v, Matrix.mulVec_diagonal, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hv_diag : ∀ z : QubitBasis 2, pureProjMat v z z = pureProjMat S₀ z z := by
    intro z
    rw [pureProjMat_apply, pureProjMat_apply, complex_mul_star_eq_norm_sq,
      complex_mul_star_eq_norm_sq, hv_norm_sq]
  have hv_off_zero : ∀ x y : QubitBasis 2, pureProjMat S₀ x y = 0 → pureProjMat v x y = 0 := by
    intro x y h0
    simp only [pureProjMat_apply] at h0 ⊢
    simp only [v, Matrix.mulVec_diagonal, star_mul']
    linear_combination
      (Complex.exp ((θ x : ℂ) * Complex.I) * star (Complex.exp ((θ y : ℂ) * Complex.I))) * h0
  let σ_S : (Fin 2 → ZMod 2) → Bool := fun w => (hC₀.2 (zVecPauli w)).choose
  let π_S : (Fin 2 → ZMod 2) → (Fin 2 → Fin 4) :=
    fun w => (hC₀.2 (zVecPauli w)).choose_spec.choose
  let P_S : (Fin 2 → ZMod 2) → Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    fun w => (if σ_S w then (-1 : ℂ) else 1) • pauliString (π_S w)
  have hP_S_def : ∀ w : Fin 2 → ZMod 2,
      P_S w = (if σ_S w then (-1 : ℂ) else 1) • pauliString (π_S w) := fun _ => rfl
  have hP_S : ∀ w : Fin 2 → ZMod 2,
      C₀ * pauliString (zVecPauli w) * C₀ᴴ = P_S w :=
    fun w => (hC₀.2 (zVecPauli w)).choose_spec.choose_spec
  have hS₀_proj : pureProjMat S₀ = (1 / 4 : ℂ) • ∑ w : Fin 2 → ZMod 2, P_S w := by
    rw [hS₀_mul, ← mul_pureProjMat_conjTranspose, pureProjMat_allZeroVec 2]
    have hpow : (((1 / ((2 : ℝ) ^ 2)) : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; norm_num
    rw [hpow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    exact hP_S w
  have hP_S_zero : P_S 0 = 1 := by
    rw [← hP_S 0, zVecPauli_zero, pauliString_zero, Matrix.mul_one, hC₀_CC]
  have hπ_zero : pauliXVec (π_S 0) = 0 := by
    have h1 : (if σ_S 0 then (-1 : ℂ) else 1) • pauliString (π_S 0) =
        (1 : ℂ) • pauliString (fun _ : Fin 2 => (0 : Fin 4)) := by
      rw [one_smul, pauliString_zero]
      exact hP_S_zero
    have h2 := congr_arg (fun X => (if σ_S 0 then (-1 : ℂ) else 1) • X) h1
    simp only [smul_smul] at h2
    have hss : (if σ_S 0 then (-1 : ℂ) else 1) * (if σ_S 0 then (-1 : ℂ) else 1) = 1 := by
      cases σ_S 0 <;> norm_num
    rw [hss, one_smul] at h2
    rw [eq_pauliIdx_of_pauliString_eq_smul_sqst h2]
    funext i; fin_cases i <;> decide
  have hP_S_mul : ∀ w₁ w₂ : Fin 2 → ZMod 2, P_S (w₁ + w₂) = P_S w₁ * P_S w₂ := by
    intro w₁ w₂
    rw [← hP_S (w₁ + w₂), ← hP_S w₁, ← hP_S w₂, pauliString_zVecPauli_add]
    calc C₀ * (pauliString (zVecPauli w₁) * pauliString (zVecPauli w₂)) * C₀ᴴ
        = C₀ * (pauliString (zVecPauli w₁) * ((C₀ᴴ * C₀) * pauliString (zVecPauli w₂))) * C₀ᴴ := by
            rw [hC₀_C'C, Matrix.one_mul]
      _ = (C₀ * pauliString (zVecPauli w₁) * C₀ᴴ) *
            (C₀ * pauliString (zVecPauli w₂) * C₀ᴴ) := by
            simp only [Matrix.mul_assoc]
  have hπ_add : ∀ w₁ w₂ : Fin 2 → ZMod 2,
      pauliXVec (π_S (w₁ + w₂)) = pauliXVec (π_S w₁) + pauliXVec (π_S w₂) := by
    intro w₁ w₂
    refine pauliXVec_add_of_signed_mul
      (s₁ := σ_S w₁) (s₂ := σ_S w₂) (s₃ := σ_S (w₁ + w₂)) (c := 1) ?_
    rw [one_smul]
    exact hP_S_mul w₁ w₂
  by_cases hker_nontriv : ∃ w₀ : Fin 2 → ZMod 2, w₀ ≠ 0 ∧ pauliXVec (π_S w₀) = 0
  · by_cases hker_all : ∀ w : Fin 2 → ZMod 2, pauliXVec (π_S w) = 0
    · -- Case 2: `pureProjMat S₀` (hence `pureProjMat v`) is diagonal
      apply hzero_suff
      have hv_is_diag : ∀ x y : QubitBasis 2, x ≠ y → pureProjMat v x y = 0 := by
        intro x y hxy
        apply hv_off_zero
        rw [hS₀_proj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        suffices hsum0 : (∑ w : Fin 2 → ZMod 2, P_S w x y) = 0 by
          rw [hsum0, mul_zero]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [hP_S_def, Matrix.smul_apply,
          (pauliString_diag_of_pauliXVec_zero (hker_all w) x y).1 hxy, smul_zero]
      have hnot_both_zero : pauliXVec p₁ ≠ 0 ∨ pauliXVec p₂ ≠ 0 := by
        by_contra h
        push Not at h
        have h0 : sympForm p₁ p₂ = 0 := by
          rw [sympForm_of_pauliXVec_zero_left h.1, h.2]; simp
        rw [h0] at hsymp12
        exact zero_ne_one hsymp12
      rcases hnot_both_zero with hx1 | hx2
      · left
        rw [trace_left_diag_mul_eq_sum _ _ hv_is_diag]
        have h0 : (∑ z : QubitBasis 2, pureProjMat v z z * pauliString p₁ z z) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [pauliString_diag_zero_of_pauliXVec_ne_zero hx1 z, mul_zero]
        rw [h0, Complex.zero_re]
      · right; left
        rw [trace_left_diag_mul_eq_sum _ _ hv_is_diag]
        have h0 : (∑ z : QubitBasis 2, pureProjMat v z z * pauliString p₂ z z) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [pauliString_diag_zero_of_pauliXVec_ne_zero hx2 z, mul_zero]
        rw [h0, Complex.zero_re]
    · -- Case 3: 1-dimensional diagonal stabilizer subgroup `{0, w₀}` and shift `δ`
      apply hzero_suff
      push Not at hker_all
      rcases hker_nontriv with ⟨w₀, hw₀_ne, hw₀_x⟩
      rcases hker_all with ⟨w₁, hw₁_x⟩
      let δ : Fin 2 → ZMod 2 := pauliXVec (π_S w₁)
      have hδ_ne : δ ≠ 0 := hw₁_x
      have hw₁_ne : w₁ ≠ 0 := by
        intro h; subst h; exact hw₁_x hπ_zero
      have hw₀₁_ne : w₀ ≠ w₁ := by
        intro h; subst h; exact hw₁_x hw₀_x
      rcases zmod2_vec2_basis_table w₀ w₁ hw₀_ne hw₁_ne hw₀₁_ne with ⟨hw_inj, _, _⟩
      let fw : Fin 4 → (Fin 2 → ZMod 2) := ![0, w₀, w₁, w₀ + w₁]
      have hfw_bij : Function.Bijective fw :=
        (Fintype.bijective_iff_injective_and_card fw).mpr
          ⟨hw_inj, by simp [Fintype.card_pi]⟩
      let ew : Fin 4 ≃ (Fin 2 → ZMod 2) := Equiv.ofBijective fw hfw_bij
      have hsum_PS : (∑ w : Fin 2 → ZMod 2, P_S w) =
          1 + P_S w₀ + P_S w₁ + P_S (w₀ + w₁) := by
        rw [← ew.sum_comp, Fin.sum_univ_four]
        change P_S 0 + P_S w₀ + P_S w₁ + P_S (w₀ + w₁) = _
        rw [hP_S_zero]
      have hw₀₁_x : pauliXVec (π_S (w₀ + w₁)) = δ := by
        rw [hπ_add, hw₀_x, zero_add]
      have hv_diag_case3 : ∀ z : QubitBasis 2,
          pureProjMat v z z = (1 / 4 : ℂ) * (1 + P_S w₀ z z) := by
        intro z
        rw [hv_diag, hS₀_proj, hsum_PS, Matrix.smul_apply, smul_eq_mul]
        have hw1_zz : P_S w₁ z z = 0 := by
          rw [hP_S_def, Matrix.smul_apply,
            pauliString_diag_zero_of_pauliXVec_ne_zero hδ_ne z, smul_zero]
        have hw01_zz : P_S (w₀ + w₁) z z = 0 := by
          rw [hP_S_def, Matrix.smul_apply,
            pauliString_diag_zero_of_pauliXVec_ne_zero (hw₀₁_x.symm ▸ hδ_ne) z, smul_zero]
        simp only [Matrix.add_apply, Matrix.one_apply_eq, hw1_zz, hw01_zz, add_zero]
      have hv_off_case3 : ∀ x y : QubitBasis 2,
          qubitEquivZMod2 2 x ≠ qubitEquivZMod2 2 y →
          qubitEquivZMod2 2 x ≠ qubitEquivZMod2 2 y + δ →
          pureProjMat v x y = 0 := by
        intro x y hne0 hneδ
        have hxy : x ≠ y := fun h => hne0 (congr_arg (qubitEquivZMod2 2) h)
        apply hv_off_zero
        rw [hS₀_proj, hsum_PS, Matrix.smul_apply, smul_eq_mul]
        have h10 : (1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) x y = 0 :=
          Matrix.one_apply_ne hxy
        have hw0_0 : P_S w₀ x y = 0 := by
          rw [hP_S_def, Matrix.smul_apply,
            (pauliString_diag_of_pauliXVec_zero hw₀_x x y).1 hxy, smul_zero]
        have hw1_0 : P_S w₁ x y = 0 := by
          rw [hP_S_def, Matrix.smul_apply, pauliString_entry_zmod2]
          change _ • ((if qubitEquivZMod2 2 x = qubitEquivZMod2 2 y + δ then (1 : ℂ) else 0) *
            _ * _) = 0
          simp [hneδ]
        have hw01_0 : P_S (w₀ + w₁) x y = 0 := by
          rw [hP_S_def, Matrix.smul_apply, pauliString_entry_zmod2, hw₀₁_x]
          simp [hneδ]
        simp only [Matrix.add_apply, h10, hw0_0, hw1_0, hw01_0, add_zero, mul_zero]
      have htr_outside : ∀ p : Fin 2 → Fin 4,
          pauliXVec p ≠ 0 → pauliXVec p ≠ δ →
          (pureProjMat v * pauliString p).trace = 0 := by
        intro p hp0 hpδ
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hyx : qubitEquivZMod2 2 y = qubitEquivZMod2 2 x + pauliXVec p
        · have hxy_eq : qubitEquivZMod2 2 x = qubitEquivZMod2 2 y + pauliXVec p := by
            rw [hyx, add_assoc, zmod2_vec2_add_self, add_zero]
          have hne0 : qubitEquivZMod2 2 x ≠ qubitEquivZMod2 2 y := by
            intro h
            apply hp0
            have h1 := congr_arg (fun t => qubitEquivZMod2 2 y + t) hxy_eq
            rw [h, zmod2_vec2_add_self, ← add_assoc, zmod2_vec2_add_self, zero_add] at h1
            exact h1.symm
          have hneδ : qubitEquivZMod2 2 x ≠ qubitEquivZMod2 2 y + δ := by
            intro h
            apply hpδ
            have h1 := congr_arg (fun t => qubitEquivZMod2 2 y + t) (hxy_eq.symm.trans h)
            rw [← add_assoc, zmod2_vec2_add_self, zero_add,
                ← add_assoc, zmod2_vec2_add_self, zero_add] at h1
            exact h1
          rw [hv_off_case3 x y hne0 hneδ, zero_mul]
        · rw [pauliString_entry_zmod2 p y x]
          simp [hyx]
      have htr_zero_xvec : ∀ (p q : Fin 2 → Fin 4),
          pauliXVec p = 0 → pauliXVec q = δ → sympForm p q = 1 →
          (pureProjMat v * pauliString p).trace = 0 := by
        intro p q hpX hqX hsymp_pq
        have hp_ne0 : p ≠ fun _ => 0 := ne_zero_pauli_of_sympForm_one hsymp_pq
        have hp_ne_w0 : π_S w₀ ≠ p := by
          intro h_eq
          have hsymp_S : sympForm (π_S w₀) (π_S w₁) = 0 := by
            rw [clifford_conj_sympForm hC₀.1 (hP_S w₀) (hP_S w₁)]
            have hzX : pauliXVec (zVecPauli w₀) = 0 := by
              funext i; dsimp [pauliXVec, zVecPauli, pauliSympPair]
              by_cases h : w₀ i = 1 <;> simp [h]
            have hzX1 : pauliXVec (zVecPauli w₁) = 0 := by
              funext i; dsimp [pauliXVec, zVecPauli, pauliSympPair]
              by_cases h : w₁ i = 1 <;> simp [h]
            rw [sympForm_of_pauliXVec_zero_left hzX, hzX1]; simp
          rw [sympForm_of_pauliXVec_zero_left hw₀_x] at hsymp_S
          rw [sympForm_of_pauliXVec_zero_left hpX, hqX] at hsymp_pq
          rw [h_eq] at hsymp_S
          exact zero_ne_one (hsymp_S.symm.trans hsymp_pq)
        have hp_diag : ∀ x y : QubitBasis 2, x ≠ y → pauliString p x y = 0 :=
          fun x y => (pauliString_diag_of_pauliXVec_zero hpX x y).1
        rw [trace_diag_mul_eq_sum _ _ hp_diag]
        have hsplit : (∑ z : QubitBasis 2, pureProjMat v z z * pauliString p z z) =
            (1 / 4 : ℂ) * (pauliString p).trace +
            (1 / 4 : ℂ) * (P_S w₀ * pauliString p).trace := by
          rw [trace_diag_mul_eq_sum (P_S w₀) (pauliString p) hp_diag]
          simp only [Matrix.trace, Matrix.diag_apply, hv_diag_case3, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
        rw [hsplit, pauliString_trace_eq]
        simp only [hp_ne0, ↓reduceIte, mul_zero, zero_add]
        rw [hP_S_def, Matrix.smul_mul, Matrix.trace_smul, pauliString_trace_mul, smul_eq_mul]
        simp [hp_ne_w0]
      by_cases hp1_0 : pauliXVec p₁ = 0
      · by_cases hp3_0 : pauliXVec p₃ = 0
        · exfalso
          have h0 : sympForm p₁ p₃ = 0 := by
            rw [sympForm_of_pauliXVec_zero_left hp1_0, hp3_0]; simp
          rw [h0] at hsymp13
          exact zero_ne_one hsymp13
        · by_cases hp3_δ : pauliXVec p₃ = δ
          · left
            rw [htr_zero_xvec p₁ p₃ hp1_0 hp3_δ hsymp13, Complex.zero_re]
          · right; right
            rw [htr_outside p₃ hp3_0 hp3_δ, Complex.zero_re]
      · by_cases hp1_δ : pauliXVec p₁ = δ
        · by_cases hp3_0 : pauliXVec p₃ = 0
          · right; right
            have hsymp31 : sympForm p₃ p₁ = 1 := by
              rw [sympForm_comm_zmod2]; exact hsymp13
            rw [htr_zero_xvec p₃ p₁ hp3_0 hp1_δ hsymp31, Complex.zero_re]
          · by_cases hp3_δ : pauliXVec p₃ = δ
            · right; left
              have hp2_0 : pauliXVec p₂ = 0 := by
                rw [hp2_xvec, hp1_δ, hp3_δ, zmod2_vec2_add_self]
              have hsymp21 : sympForm p₂ p₁ = 1 := by
                rw [sympForm_comm_zmod2]; exact hsymp12
              rw [htr_zero_xvec p₂ p₁ hp2_0 hp1_δ hsymp21, Complex.zero_re]
            · right; right
              rw [htr_outside p₃ hp3_0 hp3_δ, Complex.zero_re]
        · left
          rw [htr_outside p₁ hp1_0 hp1_δ, Complex.zero_re]
  · -- Case 1: `∀ w ≠ 0, pauliXVec (π_S w) ≠ 0`, so `‖v z‖² = 1 / 4` for all `z`
    push Not at hker_nontriv
    have hv_quarter : ∀ z : QubitBasis 2, ‖v z‖ ^ 2 = 1 / 4 := by
      intro z
      have hdiag_z := hv_diag z
      rw [pureProjMat_apply, complex_mul_star_eq_norm_sq, hS₀_proj,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hdiag_z
      have hsum1 : (∑ w : Fin 2 → ZMod 2, P_S w z z) = 1 := by
        rw [Finset.sum_eq_single 0]
        · rw [hP_S_zero, Matrix.one_apply_eq]
        · intro w _ hw0
          rw [hP_S_def, Matrix.smul_apply,
            pauliString_diag_zero_of_pauliXVec_ne_zero (hker_nontriv w hw0) z, smul_zero]
        · intro h0; exact (h0 (Finset.mem_univ 0)).elim
      rw [hsum1, mul_one] at hdiag_z
      have hre := congr_arg Complex.re hdiag_z
      rw [Complex.ofReal_re] at hre
      norm_num at hre
      exact hre
    have hdiag_zero_tr : ∀ (p q : Fin 2 → Fin 4),
        pauliXVec p = 0 → sympForm p q = 1 →
        (pureProjMat v * pauliString p).trace = 0 := by
      intro p q hpX hsymp_pq
      have hp_ne0 : p ≠ fun _ => 0 := ne_zero_pauli_of_sympForm_one hsymp_pq
      rw [trace_diag_mul_eq_sum _ _ (fun x y => (pauliString_diag_of_pauliXVec_zero hpX x y).1)]
      have hconst : ∀ z : QubitBasis 2, pureProjMat v z z = (1 / 4 : ℂ) := by
        intro z
        rw [pureProjMat_apply, complex_mul_star_eq_norm_sq, hv_quarter z]
        push_cast; ring
      have hpull : (∑ z : QubitBasis 2, pureProjMat v z z * pauliString p z z) =
          (1 / 4 : ℂ) * (pauliString p).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, hconst, Finset.mul_sum]
      rw [hpull, pauliString_trace_eq]
      simp [hp_ne0]
    by_cases hx1 : pauliXVec p₁ = 0
    · exact hzero_suff (Or.inl (by rw [hdiag_zero_tr p₁ p₂ hx1 hsymp12, Complex.zero_re]))
    · by_cases hx2 : pauliXVec p₂ = 0
      · exact hzero_suff (Or.inr (Or.inl (by rw [hdiag_zero_tr p₂ p₃ hx2 hsymp23, Complex.zero_re])))
      · by_cases hx3 : pauliXVec p₃ = 0
        · have hsymp31 : sympForm p₃ p₁ = 1 := by rw [sympForm_comm_zmod2]; exact hsymp13
          exact hzero_suff
            (Or.inr (Or.inr (by rw [hdiag_zero_tr p₃ p₁ hx3 hsymp31, Complex.zero_re])))
        · rw [psi2_overlap_eq_bloch ρ, htr1, htr2, htr3]
          exact trace_pureProjMat_monomial_pauli2 hv_quarter s₁ s₂ s₃ p₁ p₂ p₃
            hanticomm hPY hx1 hx2 hx3

theorem unbounded_ancilla_psi2_upper_bound :
    ∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates 1 A,
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (8 + 5 * Real.sqrt 2) / 16 := by
  intro A ρ hρ
  rcases ((hermitian_extremal_saturation 1 (by norm_num) (pureProjMat psi2Vec)
    pureProjMat_psi2Vec_isHermitian).1 A ρ hρ).2 with ⟨A₀, hA₀, σ_max, hσ_mem, hle⟩
  have hcases : A₀ = 0 ∨ A₀ = 1 := by omega
  rcases hcases with rfl | rfl
  · exact hle.trans ((ancilla_free_psi2_upper_bound σ_max hσ_mem).trans threshold_strict_lt.le)
  · exact hle.trans (two_qubit_psi2_upper_bound σ_max hσ_mem)

private def qb2_00 : QubitBasis 2 := ![false, false]
private def qb2_01 : QubitBasis 2 := ![false, true]
private def qb2_10 : QubitBasis 2 := ![true, false]
private def qb2_11 : QubitBasis 2 := ![true, true]

private def equivQubit2 : Fin 4 ≃ QubitBasis 2 where
  toFun := ![qb2_00, qb2_01, qb2_10, qb2_11]
  invFun z :=
    if z 0 then (if z 1 then 3 else 2) else (if z 1 then 1 else 0)
  left_inv i := by fin_cases i <;> rfl
  right_inv z := by
    funext j; fin_cases j <;> cases h0 : z 0 <;> cases h1 : z 1 <;>
      simp [qb2_00, qb2_01, qb2_10, qb2_11, h0, h1]

private theorem sum_qubitBasis2 {M : Type*} [AddCommMonoid M] (f : QubitBasis 2 → M) :
    (∑ z : QubitBasis 2, f z) = f qb2_00 + f qb2_01 + f qb2_10 + f qb2_11 := by
  rw [← equivQubit2.sum_comp, Fin.sum_univ_four]
  rfl

private theorem embedSingleH0_mulVec_qb2 (f : QubitBasis 2 → ℂ) :
    let H₀ := embedSingleGate (0 : Fin 2) singleQubitH
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    (H₀ *ᵥ f) qb2_00 = r * (f qb2_00 + f qb2_10) ∧
    (H₀ *ᵥ f) qb2_01 = r * (f qb2_01 + f qb2_11) ∧
    (H₀ *ᵥ f) qb2_10 = r * (f qb2_00 - f qb2_10) ∧
    (H₀ *ᵥ f) qb2_11 = r * (f qb2_01 - f qb2_11) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [Matrix.mulVec, dotProduct, sum_qubitBasis2, embedSingleGate, Fin.prod_univ_two,
      qb2_00, qb2_01, qb2_10, qb2_11, bitToFin2_false, bitToFin2_true, Matrix.one_apply,
      singleQubitH]
    ring

private theorem cnot01_entry_table :
    let L := zmod2TransvectionX (0 : Fin 2) ![1, 1] rfl
    let CNOT := linearPermUnitary L
    (∀ f : QubitBasis 2 → ℂ,
      (CNOT *ᵥ f) qb2_00 = f qb2_00 ∧
      (CNOT *ᵥ f) qb2_01 = f qb2_01 ∧
      (CNOT *ᵥ f) qb2_10 = f qb2_11 ∧
      (CNOT *ᵥ f) qb2_11 = f qb2_10) := by
  intro L CNOT f
  have h1 : ∀ (x y : QubitBasis 2),
      (∀ i : Fin 2, qubitEquivZMod2 2 x i = L (qubitEquivZMod2 2 y) i) →
      CNOT x y = 1 := by
    intro x y hall
    have heq : qubitEquivZMod2 2 x = L (qubitEquivZMod2 2 y) := funext hall
    simp [CNOT, linearPermUnitary, heq]
  have h0 : ∀ (x y : QubitBasis 2),
      ¬ (∀ i : Fin 2, qubitEquivZMod2 2 x i = L (qubitEquivZMod2 2 y) i) →
      CNOT x y = 0 := by
    intro x y hnot
    have hne : qubitEquivZMod2 2 x ≠ L (qubitEquivZMod2 2 y) :=
      fun heq => hnot fun i => congr_fun heq i
    simp [CNOT, linearPermUnitary, hne]
  have h00_00 : CNOT qb2_00 qb2_00 = 1 := h1 _ _ (by decide)
  have h00_01 : CNOT qb2_00 qb2_01 = 0 := h0 _ _ (by decide)
  have h00_10 : CNOT qb2_00 qb2_10 = 0 := h0 _ _ (by decide)
  have h00_11 : CNOT qb2_00 qb2_11 = 0 := h0 _ _ (by decide)
  have h01_00 : CNOT qb2_01 qb2_00 = 0 := h0 _ _ (by decide)
  have h01_01 : CNOT qb2_01 qb2_01 = 1 := h1 _ _ (by decide)
  have h01_10 : CNOT qb2_01 qb2_10 = 0 := h0 _ _ (by decide)
  have h01_11 : CNOT qb2_01 qb2_11 = 0 := h0 _ _ (by decide)
  have h10_00 : CNOT qb2_10 qb2_00 = 0 := h0 _ _ (by decide)
  have h10_01 : CNOT qb2_10 qb2_01 = 0 := h0 _ _ (by decide)
  have h10_10 : CNOT qb2_10 qb2_10 = 0 := h0 _ _ (by decide)
  have h10_11 : CNOT qb2_10 qb2_11 = 1 := h1 _ _ (by decide)
  have h11_00 : CNOT qb2_11 qb2_00 = 0 := h0 _ _ (by decide)
  have h11_01 : CNOT qb2_11 qb2_01 = 0 := h0 _ _ (by decide)
  have h11_10 : CNOT qb2_11 qb2_10 = 1 := h1 _ _ (by decide)
  have h11_11 : CNOT qb2_11 qb2_11 = 0 := h0 _ _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, sum_qubitBasis2, h00_00, h00_01, h00_10, h00_11]
  · simp [Matrix.mulVec, dotProduct, sum_qubitBasis2, h01_00, h01_01, h01_10, h01_11]
  · simp [Matrix.mulVec, dotProduct, sum_qubitBasis2, h10_00, h10_01, h10_10, h10_11]
  · simp [Matrix.mulVec, dotProduct, sum_qubitBasis2, h11_00, h11_01, h11_10, h11_11]

theorem one_ancilla_psi2_attained :
    ∃ ρ₁ ∈ OneSandwichDiagStates 1 1,
      (ρ₁.mat * pureProjMat psi2Vec).trace.re = (8 + 5 * Real.sqrt 2) / 16 := by
  let H₀ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := embedSingleGate (0 : Fin 2) singleQubitH
  let H₁ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := embedSingleGate (1 : Fin 2) singleQubitH
  have hH₀_clif : IsCliffordUnitary 2 H₀ := isCliffordUnitary_embedSingleH 0
  have hH₁_clif : IsCliffordUnitary 2 H₁ := isCliffordUnitary_embedSingleH 1
  let S₀ : QubitBasis 2 → ℂ := (H₀ * H₁) *ᵥ allZeroVec 2
  have hS₀ : IsStabilizerVec 2 S₀ :=
    isStabilizerVec_clifford_mulVec (isCliffordUnitary_mul hH₀_clif hH₁_clif)
      ⟨1, isCliffordUnitary_one 2, by funext z; simp [allZeroVec, Matrix.one_apply]⟩
  let θ₁ : ℝ := -Real.arccos ((Real.sqrt 2 - Real.sqrt 6) / 4)
  let θ₃ : ℝ := -Real.arccos (-(Real.sqrt 2 + Real.sqrt 6) / 4)
  let θ : QubitBasis 2 → ℝ := fun z => if z 1 then (if z 0 then θ₃ else θ₁) else 0
  let Φ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
    Matrix.diagonal fun z => Complex.exp ((θ z : ℂ) * Complex.I)
  have hΦ : IsDiagonalUnitary 2 Φ := ⟨θ, rfl⟩
  let L := zmod2TransvectionX (0 : Fin 2) ![1, 1] rfl
  let CNOT : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := linearPermUnitary L
  have hCNOT_clif : IsCliffordUnitary 2 CNOT := isCliffordUnitary_linearPermUnitary L
  let C₁ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := CNOT * H₀
  have hC₁ : IsCliffordUnitary 2 C₁ := isCliffordUnitary_mul hCNOT_clif hH₀_clif
  let ρ₁ := mkOneSandwichState 1 1 S₀ hS₀ Φ C₁ hΦ hC₁
  refine ⟨ρ₁, mkOneSandwichState_mem 1 1 S₀ hS₀ Φ C₁ hΦ hC₁, ?_⟩
  rw [psi2_overlap_eq_bloch ρ₁]
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs6_nn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 3]; norm_num
  have hs2_le_s6 : Real.sqrt 2 ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by norm_num)
  have hs3_le_2 : Real.sqrt 3 ≤ 2 := by nlinarith [hs3_sq, hs3_nn]
  have hs2_le_2 : Real.sqrt 2 ≤ 2 := by nlinarith [hs2_sq, hs2_nn]
  have hs6_le_3 : Real.sqrt 6 ≤ 3 := by nlinarith [hs6_sq, hs6_nn]
  have hs26_sq : (Real.sqrt 2 + Real.sqrt 6) ^ 2 ≤ 16 := by
    rw [hs6_eq]; nlinarith [hs2_sq, hs3_sq, hs3_le_2]
  have hs26_le_4 : Real.sqrt 2 + Real.sqrt 6 ≤ 4 := by
    nlinarith [hs26_sq, hs2_nn, hs6_nn]
  have hcos_θ₁ : Real.cos θ₁ = (Real.sqrt 2 - Real.sqrt 6) / 4 := by
    dsimp [θ₁]
    rw [Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]
  have hsin_θ₁ : Real.sin θ₁ = -(Real.sqrt 2 + Real.sqrt 6) / 4 := by
    dsimp [θ₁]
    rw [Real.sin_neg, Real.sin_arccos]
    have hdiff : 1 - ((Real.sqrt 2 - Real.sqrt 6) / 4) ^ 2 =
        ((Real.sqrt 2 + Real.sqrt 6) / 4) ^ 2 := by
      nlinarith [hs2_sq, hs6_sq]
    rw [hdiff, Real.sqrt_sq (by linarith)]
    ring
  have hcos_θ₃ : Real.cos θ₃ = -(Real.sqrt 2 + Real.sqrt 6) / 4 := by
    dsimp [θ₃]
    rw [Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]
  have hsin_θ₃ : Real.sin θ₃ = (Real.sqrt 2 - Real.sqrt 6) / 4 := by
    dsimp [θ₃]
    rw [Real.sin_neg, Real.sin_arccos]
    have hdiff : 1 - (-(Real.sqrt 2 + Real.sqrt 6) / 4) ^ 2 =
        ((Real.sqrt 6 - Real.sqrt 2) / 4) ^ 2 := by
      nlinarith [hs2_sq, hs6_sq]
    rw [hdiff, Real.sqrt_sq (by linarith)]
    ring
  let e₁ : ℂ := Complex.exp ((θ₁ : ℂ) * Complex.I)
  let e₃ : ℂ := Complex.exp ((θ₃ : ℂ) * Complex.I)
  have he₁_val : e₁ = (((Real.sqrt 2 - Real.sqrt 6) / 4 : ℝ) : ℂ) +
      ((-(Real.sqrt 2 + Real.sqrt 6) / 4 : ℝ) : ℂ) * Complex.I := by
    dsimp [e₁]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_θ₁, hsin_θ₁]
  have he₃_val : e₃ = ((-(Real.sqrt 2 + Real.sqrt 6) / 4 : ℝ) : ℂ) +
      (((Real.sqrt 2 - Real.sqrt 6) / 4 : ℝ) : ℂ) * Complex.I := by
    dsimp [e₃]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_θ₃, hsin_θ₃]
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hr2 : r ^ 2 = (1 / 2 : ℂ) := inv_sqrt2_sq_complex
  have hr_conj : (starRingEnd ℂ) r = r := Complex.conj_ofReal _
  have hs2_inv_c : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
  -- Evaluate `S₀ = H₀ *ᵥ (H₁ *ᵥ allZeroVec 2)` on all 4 basis states
  have hH₁_zero :
      (H₁ *ᵥ allZeroVec 2) qb2_00 = r ∧
      (H₁ *ᵥ allZeroVec 2) qb2_01 = r ∧
      (H₁ *ᵥ allZeroVec 2) qb2_10 = 0 ∧
      (H₁ *ᵥ allZeroVec 2) qb2_11 = 0 := by
    have hall0 : allZeroBasis 2 = qb2_00 := by funext i; fin_cases i <;> rfl
    rw [mulVec_allZeroVec, hall0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [H₁, embedSingleGate, Fin.prod_univ_two, qb2_00, qb2_01, qb2_10, qb2_11,
        bitToFin2_false, bitToFin2_true, Matrix.one_apply, singleQubitH, r]
  have hS₀_vals :
      S₀ qb2_00 = (1 / 2 : ℂ) ∧ S₀ qb2_01 = (1 / 2 : ℂ) ∧
      S₀ qb2_10 = (1 / 2 : ℂ) ∧ S₀ qb2_11 = (1 / 2 : ℂ) := by
    have hS_step : S₀ = H₀ *ᵥ (H₁ *ᵥ allZeroVec 2) := (Matrix.mulVec_mulVec _ _ _).symm
    rcases embedSingleH0_mulVec_qb2 (H₁ *ᵥ allZeroVec 2) with ⟨ha, hb, hc, hd⟩
    rw [hS_step]
    simp only [hH₁_zero.1, hH₁_zero.2.1, hH₁_zero.2.2.1, hH₁_zero.2.2.2] at ha hb hc hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha]; linear_combination hr2
    · rw [hb]; linear_combination hr2
    · rw [hc]; linear_combination hr2
    · rw [hd]; linear_combination hr2
  -- Evaluate `v = Φ *ᵥ S₀`, `w = H₀ *ᵥ v`, and `Ψ = (C₁ * Φ) *ᵥ S₀ = CNOT *ᵥ w`
  let v : QubitBasis 2 → ℂ := Φ *ᵥ S₀
  have hv_vals :
      v qb2_00 = (1 / 2 : ℂ) ∧ v qb2_01 = (1 / 2 : ℂ) * e₁ ∧
      v qb2_10 = (1 / 2 : ℂ) ∧ v qb2_11 = (1 / 2 : ℂ) * e₃ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [v, Φ]; rw [Matrix.mulVec_diagonal, hS₀_vals.1]; simp [θ, qb2_00]
    · dsimp [v, Φ]; rw [Matrix.mulVec_diagonal, hS₀_vals.2.1]
      have hθ : θ qb2_01 = θ₁ := rfl
      rw [hθ]; change e₁ * (1 / 2 : ℂ) = _; ring
    · dsimp [v, Φ]; rw [Matrix.mulVec_diagonal, hS₀_vals.2.2.1]; simp [θ, qb2_10]
    · dsimp [v, Φ]; rw [Matrix.mulVec_diagonal, hS₀_vals.2.2.2]
      have hθ : θ qb2_11 = θ₃ := rfl
      rw [hθ]; change e₃ * (1 / 2 : ℂ) = _; ring
  let Ψ : QubitBasis 2 → ℂ := (C₁ * Φ) *ᵥ S₀
  have hΨ_step : Ψ = CNOT *ᵥ (H₀ *ᵥ v) := by
    dsimp [Ψ, C₁, v]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rcases embedSingleH0_mulVec_qb2 v with ⟨hw00, hw01, hw10, hw11⟩
  rcases cnot01_entry_table (H₀ *ᵥ v) with ⟨hc00, hc01, hc10, hc11⟩
  have hΨ_00 : Ψ qb2_00 = r := by
    rw [hΨ_step, hc00, hw00, hv_vals.1, hv_vals.2.2.1]; ring
  have hΨ_01 : Ψ qb2_01 = -(1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [hΨ_step, hc01, hw01, hv_vals.2.1, hv_vals.2.2.2, he₁_val, he₃_val, hs6_eq]
    push_cast
    linear_combination (-(1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * (1 + Complex.I)) * hs2_inv_c
  have hΨ_10 : Ψ qb2_10 = (1 / 4 : ℂ) * (1 - Complex.I) := by
    rw [hΨ_step, hc10, hw11, hv_vals.2.1, hv_vals.2.2.2, he₁_val, he₃_val, hs6_eq]
    push_cast
    linear_combination ((1 / 4 : ℂ) * (1 - Complex.I)) * hs2_inv_c
  have hΨ_11 : Ψ qb2_11 = 0 := by
    rw [hΨ_step, hc11, hw10, hv_vals.1, hv_vals.2.2.1]; ring
  -- Evaluate the 2×2 reduced density matrix `ρ₁.mat = partialTraceAncillaMat 1 1 (pureProjMat Ψ)`
  have hρ₁_apply : ∀ x y : QubitBasis 1,
      ρ₁.mat x y =
        Ψ (splitBasis 1 1 (x, q1Zero)) * star (Ψ (splitBasis 1 1 (y, q1Zero))) +
        Ψ (splitBasis 1 1 (x, q1One)) * star (Ψ (splitBasis 1 1 (y, q1One))) := by
    intro x y
    change ∑ a : QubitBasis 1,
        pureProjMat Ψ (splitBasis 1 1 (x, a)) (splitBasis 1 1 (y, a)) = _
    rw [sum_qubitBasis1, pureProjMat_apply, pureProjMat_apply]
  have hsp00 : splitBasis 1 1 (q1Zero, q1Zero) = qb2_00 := by funext i; fin_cases i <;> rfl
  have hsp01 : splitBasis 1 1 (q1Zero, q1One) = qb2_01 := by funext i; fin_cases i <;> rfl
  have hsp10 : splitBasis 1 1 (q1One, q1Zero) = qb2_10 := by funext i; fin_cases i <;> rfl
  have hsp11 : splitBasis 1 1 (q1One, q1One) = qb2_11 := by funext i; fin_cases i <;> rfl
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hs3_conj : (starRingEnd ℂ) ((Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs3_sq_c : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, hs3_sq]; norm_num
  have h14_conj : (starRingEnd ℂ) (1 / 4 : ℂ) = (1 / 4 : ℂ) := by simp [map_ofNat]
  have hρ00 : ρ₁.mat q1Zero q1Zero = (7 / 8 : ℂ) := by
    rw [hρ₁_apply, hsp00, hsp01, hΨ_00, hΨ_01]
    simp only [star_mul', star_add, star_neg, Complex.star_def, hr_conj, hs3_conj, Complex.conj_I,
      h14_conj, map_one]
    linear_combination hr2 + ((1 / 8 : ℂ)) * hs3_sq_c - ((1 / 16 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2) * hI2
  have hρ11 : ρ₁.mat q1One q1One = (1 / 8 : ℂ) := by
    rw [hρ₁_apply, hsp10, hsp11, hΨ_10, hΨ_11, star_zero, mul_zero, add_zero]
    simp only [star_mul', star_sub, Complex.star_def, Complex.conj_I, h14_conj, map_one]
    linear_combination -(1 / 16 : ℂ) * hI2
  have hρ01 : ρ₁.mat q1Zero q1One = (1 / 4 : ℂ) * r * (1 + Complex.I) := by
    rw [hρ₁_apply, hsp00, hsp01, hsp10, hsp11, hΨ_00, hΨ_10, hΨ_11, star_zero, mul_zero, add_zero]
    simp only [star_mul', star_sub, Complex.star_def, Complex.conj_I, h14_conj, map_one]
    ring
  have hρ10 : ρ₁.mat q1One q1Zero = (1 / 4 : ℂ) * r * (1 - Complex.I) := by
    rw [hρ₁_apply, hsp00, hsp01, hsp10, hsp11, hΨ_00, hΨ_10, hΨ_11, zero_mul, add_zero]
    simp only [Complex.star_def, hr_conj]
    ring
  have htrX : (ρ₁.mat * pauliString ![1]).trace.re = (Real.sqrt 2)⁻¹ / 2 := by
    rw [trace_mul_pauliString1_X, hρ01, hρ10]
    have hsum : (1 / 4 : ℂ) * r * (1 + Complex.I) + (1 / 4 : ℂ) * r * (1 - Complex.I) =
        (((Real.sqrt 2)⁻¹ / 2 : ℝ) : ℂ) := by
      dsimp [r]; push_cast; ring
    rw [hsum, Complex.ofReal_re]
  have htrY : (ρ₁.mat * pauliString ![2]).trace.re = -((Real.sqrt 2)⁻¹ / 2) := by
    rw [trace_mul_pauliString1_Y, hρ01, hρ10]
    have hsum : Complex.I * ((1 / 4 : ℂ) * r * (1 + Complex.I)) -
        Complex.I * ((1 / 4 : ℂ) * r * (1 - Complex.I)) =
        ((-((Real.sqrt 2)⁻¹ / 2) : ℝ) : ℂ) := by
      dsimp [r]; push_cast
      linear_combination ((1 / 2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹) * hI2
    rw [hsum, Complex.ofReal_re]
  have htrZ : (ρ₁.mat * pauliString ![3]).trace.re = 3 / 4 := by
    rw [trace_mul_pauliString1_Z, hρ00, hρ11]
    norm_num
  rw [htrX, htrY, htrZ]
  have hinv_s2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hs2_ne
    rw [mul_inv_cancel₀ hs2_ne]
    nlinarith [hs2_sq]
  simp only [one_div, hinv_s2]
  ring

/-! ## 4. Assembly of `Claim.subspaceAncillaSaturationAndSharpThreshold` -/

theorem prove_subspaceAncillaSaturationAndSharpThreshold :
    Claim.subspaceAncillaSaturationAndSharpThreshold :=
  ⟨oneSandwichDiag_convex_saturation,
   hermitian_extremal_saturation,
   threshold_strict_lt,
   ancilla_free_psi2_upper_bound,
   ancilla_free_psi2_attained,
   unbounded_ancilla_psi2_upper_bound,
   one_ancilla_psi2_attained⟩

end TruthMines.Results.UnboundedAncillaMagicHamiltonians
