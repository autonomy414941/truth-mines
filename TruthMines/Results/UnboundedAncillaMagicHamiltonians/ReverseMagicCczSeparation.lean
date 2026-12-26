/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TruthMines.Core.InformationTheory.Quantum.UhlmannFidelity
public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.PauliCliffordBasics

/-!
# Unbounded-Ancilla Single-Qubit Reverse-Magic Ceiling on `CCZ|+++⟩` and Two-Way Separation

Machine-checked proof of `Claim.unboundedAncillaMagicInjectionAndTwoWaySeparation`:
1. Single-qubit Bloch-ball inequality `r_x² + r_y² + r_z² ≤ 1` and exhaustive `4³ = 64`-case
   quartic Pauli expectation classification (`T1`: `w(b, c) = 1`; `T₀`: pairwise commuting;
   `T2`: `w(b, c) = 0` with `w(a, b) = 1 ∨ w(a, c) = 1`).
2. Global symplectic parity across arbitrary `M = 3 + A` wires (`A ∈ ℕ` unbounded) combined with
   Uhlmann–Fuchs–van de Graaf trace-distance stability on `(X₀, X₀ Z₁, X₀ Z₂, X₀ Z₁ Z₂)` to prove
   `⟨φ_CCZ|ρ|φ_CCZ⟩ ≤ 1 - (3^{3/4} - 2)² / (48 √3)` for all `ρ ∈ M_{inj, 1, A}(3)`.
3. Uniform two-way trace-distance non-containment for all `N ≥ 3` via Holevo–Helstrom effect bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. Arithmetic Constants and Single-Qubit Bloch-Ball Quartic Classification -/

/-- Reverse-magic fidelity gap `δ_ccz = (3^{3/4} - 2)² / (48 √3) > 0` on `CCZ|+++⟩`. -/
noncomputable def deltaCcz : ℝ :=
  ((3 : ℝ) ^ ((3 : ℝ) / 4) - 2) ^ 2 / (48 * Real.sqrt 3)

/-- Forward `1`-sandwich fidelity gap `δ_psi2 = (8 - 5√2) / 16 > 0` on `(T H T)|+⟩`. -/
noncomputable def deltaPsi2 : ℝ :=
  (8 - 5 * Real.sqrt 2) / 16

theorem three_rpow_three_fourths_gt_two : (2 : ℝ) < (3 : ℝ) ^ ((3 : ℝ) / 4) := by
  have h16_27 : (2 : ℝ) ^ (4 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by norm_num
  have hpos3 : (0 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  have hpow4 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (3 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [← hpow4] at h16_27
  by_contra hle
  push Not at hle
  have hle4 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) :=
    pow_le_pow_left₀ hpos3 hle 4
  linarith

theorem deltaCcz_pos : 0 < deltaCcz := by
  unfold deltaCcz
  have hnum : 0 < ((3 : ℝ) ^ ((3 : ℝ) / 4) - 2) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr three_rpow_three_fourths_gt_two)
  have hden : 0 < 48 * Real.sqrt 3 := by positivity
  exact div_pos hnum hden

theorem deltaPsi2_pos : 0 < deltaPsi2 := by
  unfold deltaPsi2
  have h50_64 : (5 * Real.sqrt 2) ^ 2 < (8 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt : 5 * Real.sqrt 2 < 8 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- Real Bloch expectation `Tr(σ σ_a)` of a single-qubit state `σ` along `a : Fin 4`. -/
def blochCoord (σ : DensityMatrix (Fin 2)) (a : Fin 4) : ℝ :=
  (σ.mat * pauliMatrix a).trace.re

theorem trace_density_mul_hermitian_eq_ofReal_re {ι : Type*} [Fintype ι]
    (ρ : DensityMatrix ι) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (ρ.mat * A).trace = (((ρ.mat * A).trace.re : ℝ) : ℂ) := by
  have hconj : star (ρ.mat * A).trace = (ρ.mat * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, ρ.isHermitian.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · have him := congr_arg Complex.im hconj
    simp at him ⊢
    linarith

theorem trace_singleQubit_pauli (σ : DensityMatrix (Fin 2)) (a : Fin 4) :
    (σ.mat * pauliMatrix a).trace = ((blochCoord σ a : ℝ) : ℂ) :=
  trace_density_mul_hermitian_eq_ofReal_re σ (pauliMatrix_conjTranspose a)

theorem blochCoord_zero (σ : DensityMatrix (Fin 2)) :
    blochCoord σ 0 = 1 := by
  unfold blochCoord
  rw [pauliMatrix_zero, Matrix.mul_one, σ.trace_one, Complex.one_re]

theorem singleQubit_mat_bloch_eq (σ : DensityMatrix (Fin 2)) :
    σ.mat = ((1 / 2 : ℝ) : ℂ) •
      (pauliMatrix 0 + (blochCoord σ 1 : ℂ) • pauliMatrix 1 +
        (blochCoord σ 2 : ℂ) • pauliMatrix 2 + (blochCoord σ 3 : ℂ) • pauliMatrix 3) := by
  have htr : σ.mat 0 0 + σ.mat 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using σ.trace_one
  have hherm00 : star (σ.mat 0 0) = σ.mat 0 0 := by
    have h := congr_fun (congr_fun σ.isHermitian.eq 0) 0
    simpa [Matrix.conjTranspose_apply] using h
  have hherm11 : star (σ.mat 1 1) = σ.mat 1 1 := by
    have h := congr_fun (congr_fun σ.isHermitian.eq 1) 1
    simpa [Matrix.conjTranspose_apply] using h
  have hherm01 : star (σ.mat 1 0) = σ.mat 0 1 := by
    have h := congr_fun (congr_fun σ.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  have him00 : (σ.mat 0 0).im = 0 := by
    have h := congr_arg Complex.im hherm00; simp at h; linarith
  have him11 : (σ.mat 1 1).im = 0 := by
    have h := congr_arg Complex.im hherm11; simp at h; linarith
  have hre10 : (σ.mat 1 0).re = (σ.mat 0 1).re := by
    have h := congr_arg Complex.re hherm01; simpa using h
  have him10 : (σ.mat 1 0).im = -(σ.mat 0 1).im := by
    have h := congr_arg Complex.im hherm01; simp at h; linarith
  have hre_tr : (σ.mat 0 0).re + (σ.mat 1 1).re = 1 := by
    have h := congr_arg Complex.re htr; simpa using h
  have hbx : blochCoord σ 1 = (σ.mat 0 1).re + (σ.mat 1 0).re := by
    simp [blochCoord, pauliMatrix, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  have hby : blochCoord σ 2 = (σ.mat 1 0).im - (σ.mat 0 1).im := by
    simp [blochCoord, pauliMatrix, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring
  have hbz : blochCoord σ 3 = (σ.mat 0 0).re - (σ.mat 1 1).re := by
    simp [blochCoord, pauliMatrix, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliMatrix, hbx, hby, hbz] <;> linarith

theorem singleQubit_bloch_norm_sq_le_one (σ : DensityMatrix (Fin 2)) :
    blochCoord σ 1 ^ 2 + blochCoord σ 2 ^ 2 + blochCoord σ 3 ^ 2 ≤ 1 := by
  set rx := blochCoord σ 1
  set ry := blochCoord σ 2
  set rz := blochCoord σ 3
  have hM := singleQubit_mat_bloch_eq σ
  have hquad : ∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ (σ.mat *ᵥ v)).re := fun v =>
    RCLike.nonneg_iff.mp (σ.posSemidef.dotProduct_mulVec_nonneg v) |>.1
  have hv0 := hquad ![(1 : ℂ), 0]
  rw [hM] at hv0
  have hrz_ge : -1 ≤ rz := by
    simp [pauliMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hv0
    linarith
  by_cases h1 : 1 + rz = 0
  · have hrz_eq : blochCoord σ 3 = -1 := by linarith
    have hrx0 : rx = 0 := by
      by_contra hne
      have hv := hquad ![((-2 / rx : ℝ) : ℂ), 1]
      rw [hM, hrz_eq] at hv
      simp [pauliMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hv
      have hmul : (-2 / rx) * blochCoord σ 1 = -2 := div_mul_cancel₀ (-2) hne
      linarith
    have hry0 : ry = 0 := by
      by_contra hne
      have hv := hquad ![-Complex.I * ((-2 / ry : ℝ) : ℂ), 1]
      rw [hM, hrz_eq] at hv
      simp [pauliMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hv
      have hmul : (-2 / ry) * blochCoord σ 2 = -2 := div_mul_cancel₀ (-2) hne
      linarith
    have hrz' : rz = -1 := hrz_eq
    rw [hrx0, hry0, hrz']; norm_num
  · have hpos : 0 < 1 + rz := lt_of_le_of_ne (by linarith) (Ne.symm h1)
    have hv := hquad ![(-((rx : ℂ) - Complex.I * (ry : ℂ))), ((1 + rz : ℝ) : ℂ)]
    rw [hM] at hv
    simp [pauliMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hv
    nlinarith

private theorem bloch_coord_sq_le_one (σ : DensityMatrix (Fin 2)) :
    blochCoord σ 1 ^ 2 ≤ 1 ∧ blochCoord σ 2 ^ 2 ≤ 1 ∧ blochCoord σ 3 ^ 2 ≤ 1 := by
  have h := singleQubit_bloch_norm_sq_le_one σ
  exact ⟨by nlinarith [sq_nonneg (blochCoord σ 2), sq_nonneg (blochCoord σ 3)],
    by nlinarith [sq_nonneg (blochCoord σ 1), sq_nonneg (blochCoord σ 3)],
    by nlinarith [sq_nonneg (blochCoord σ 1), sq_nonneg (blochCoord σ 2)]⟩

private theorem bloch_pair_prod_le_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : a * b ≤ 1 / 4 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (1 - (a + b))]

private theorem bloch_triple_prod_le (σ : DensityMatrix (Fin 2)) :
    |blochCoord σ 1 * blochCoord σ 2 * blochCoord σ 3| ≤ 1 / (3 * Real.sqrt 3) := by
  set a := blochCoord σ 1 ^ 2
  set b := blochCoord σ 2 ^ 2
  set c := blochCoord σ 3 ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _
  have hs : a + b + c ≤ 1 := singleQubit_bloch_norm_sq_le_one σ
  set s := a + b + c
  have hamgm : 27 * (a * b * c) ≤ s ^ 3 := by
    have hid : s ^ 3 - 27 * (a * b * c) =
        (27 / 4) * c * (a - b) ^ 2 + (1 / 4) * (3 * c - s) ^ 2 * (3 * (a + b) + s) := by
      dsimp [s]; ring
    have hnonneg : 0 ≤ (27 / 4) * c * (a - b) ^ 2 +
        (1 / 4) * (3 * c - s) ^ 2 * (3 * (a + b) + s) := by
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      nlinarith [sq_nonneg (a - b), sq_nonneg (3 * c - s)]
    linarith
  have hs3 : s ^ 3 ≤ 1 := by
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    nlinarith [sq_nonneg s]
  have habc : a * b * c ≤ 1 / 27 := by linarith
  have hsq_lhs : |blochCoord σ 1 * blochCoord σ 2 * blochCoord σ 3| ^ 2 = a * b * c := by
    rw [sq_abs]
    dsimp [a, b, c]; ring
  have hsq_rhs : (1 / (3 * Real.sqrt 3)) ^ 2 = 1 / 27 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hrhs_pos : 0 ≤ 1 / (3 * Real.sqrt 3) := by positivity
  by_contra hgt
  push Not at hgt
  have hsq_gt : (1 / (3 * Real.sqrt 3)) ^ 2 <
      |blochCoord σ 1 * blochCoord σ 2 * blochCoord σ 3| ^ 2 :=
    pow_lt_pow_left₀ hgt hrhs_pos (by norm_num)
  linarith

/-- Single-qubit quartic Pauli expectation factor
`Tr(σ σ_a) Tr(σ σ_a σ_b) Tr(σ σ_a σ_c) Tr(σ σ_a σ_b σ_c)`. -/
def siteQuartic (σ : DensityMatrix (Fin 2)) (a b c : Fin 4) : ℂ :=
  (σ.mat * pauliMatrix a).trace *
    (σ.mat * (pauliMatrix a * pauliMatrix b)).trace *
    (σ.mat * (pauliMatrix a * pauliMatrix c)).trace *
    (σ.mat * (pauliMatrix a * pauliMatrix b * pauliMatrix c)).trace

private theorem trace_pauli_triple (σ : DensityMatrix (Fin 2)) (a b c : Fin 4) :
    (σ.mat * (pauliMatrix a * pauliMatrix b * pauliMatrix c)).trace =
      (pauliMulPhase a b * pauliMulPhase (pauliMulIdx a b) c) *
        ((blochCoord σ (pauliMulIdx (pauliMulIdx a b) c) : ℝ) : ℂ) := by
  rw [pauliMatrix_mul_eq a b, Matrix.smul_mul, pauliMatrix_mul_eq, smul_smul,
    Matrix.mul_smul, Matrix.trace_smul, trace_singleQubit_pauli, smul_eq_mul]

private theorem trace_pauli_pair (σ : DensityMatrix (Fin 2)) (a b : Fin 4) :
    (σ.mat * (pauliMatrix a * pauliMatrix b)).trace =
      pauliMulPhase a b * ((blochCoord σ (pauliMulIdx a b) : ℝ) : ℂ) := by
  rw [pauliMatrix_mul_eq a b, Matrix.mul_smul, Matrix.trace_smul, trace_singleQubit_pauli,
    smul_eq_mul]

theorem siteQuartic_norm_le_one (σ : DensityMatrix (Fin 2)) (a b c : Fin 4) :
    ‖siteQuartic σ a b c‖ ≤ 1 := by
  have hb_le : ∀ k : Fin 4, ‖((blochCoord σ k : ℝ) : ℂ)‖ ≤ 1 := by
    intro k
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases bloch_coord_sq_le_one σ with ⟨h1, h2, h3⟩
    fin_cases k <;> dsimp
    · rw [blochCoord_zero]; norm_num
    · exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    · exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    · exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  unfold siteQuartic
  rw [trace_singleQubit_pauli, trace_pauli_pair σ a b, trace_pauli_pair σ a c,
    trace_pauli_triple σ a b c]
  simp only [norm_mul, pauliMulPhase_norm, one_mul]
  have h01 : 0 ≤ ‖((blochCoord σ a : ℝ) : ℂ)‖ := norm_nonneg _
  have h02 : 0 ≤ ‖((blochCoord σ (pauliMulIdx a b) : ℝ) : ℂ)‖ := norm_nonneg _
  have h03 : 0 ≤ ‖((blochCoord σ (pauliMulIdx a c) : ℝ) : ℂ)‖ := norm_nonneg _
  calc ‖((blochCoord σ a : ℝ) : ℂ)‖ *
        ‖((blochCoord σ (pauliMulIdx a b) : ℝ) : ℂ)‖ *
        ‖((blochCoord σ (pauliMulIdx a c) : ℝ) : ℂ)‖ *
        ‖((blochCoord σ (pauliMulIdx (pauliMulIdx a b) c) : ℝ) : ℂ)‖
      ≤ 1 * 1 * 1 * 1 := by
        gcongr
        · exact hb_le a
        · exact hb_le _
        · exact hb_le _
        · exact hb_le _
    _ = 1 := by norm_num

theorem siteQuartic_type1_norm_le (σ : DensityMatrix (Fin 2)) {a b c : Fin 4}
    (h : sympForm1 (pauliSympPair b) (pauliSympPair c) = 1) :
    ‖siteQuartic σ a b c‖ ≤ 1 / (3 * Real.sqrt 3) := by
  have htriple := bloch_triple_prod_le σ
  unfold siteQuartic
  rw [trace_singleQubit_pauli, trace_pauli_pair σ a b, trace_pauli_pair σ a c,
    trace_pauli_triple σ a b c]
  simp only [norm_mul, pauliMulPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  fin_cases b <;> fin_cases c
  all_goals
    try (exfalso; revert h; decide)
  all_goals
    fin_cases a <;>
      refine le_trans (le_of_eq ?_) htriple <;>
      (norm_num [pauliMulIdx, Fin.ext_iff, blochCoord_zero, ← abs_mul]; try (congr 1; ring))

theorem siteQuartic_type0_real_nonneg (σ : DensityMatrix (Fin 2)) {a b c : Fin 4}
    (hbc : sympForm1 (pauliSympPair b) (pauliSympPair c) = 0)
    (hab : sympForm1 (pauliSympPair a) (pauliSympPair b) = 0)
    (hac : sympForm1 (pauliSympPair a) (pauliSympPair c) = 0) :
    (siteQuartic σ a b c).im = 0 ∧ 0 ≤ (siteQuartic σ a b c).re := by
  have hsq1 : 0 ≤ blochCoord σ 1 ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ blochCoord σ 2 ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ blochCoord σ 3 ^ 2 := sq_nonneg _
  have hpow1 : 0 ≤ blochCoord σ 1 ^ 4 := by positivity
  have hpow2 : 0 ≤ blochCoord σ 2 ^ 4 := by positivity
  have hpow3 : 0 ≤ blochCoord σ 3 ^ 4 := by positivity
  unfold siteQuartic
  rw [trace_singleQubit_pauli, trace_pauli_pair σ a b, trace_pauli_pair σ a c,
    trace_pauli_triple σ a b c]
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals
    try (exfalso; revert hbc; decide)
    try (exfalso; revert hab; decide)
    try (exfalso; revert hac; decide)
  all_goals
    norm_num [pauliMulIdx, pauliMulPhase, Fin.ext_iff, blochCoord_zero, Complex.I_mul_I]
    try nlinarith

theorem siteQuartic_type2_real_nonpos (σ : DensityMatrix (Fin 2)) {a b c : Fin 4}
    (hbc : sympForm1 (pauliSympPair b) (pauliSympPair c) = 0)
    (h2 : sympForm1 (pauliSympPair a) (pauliSympPair b) = 1 ∨
      sympForm1 (pauliSympPair a) (pauliSympPair c) = 1) :
    (siteQuartic σ a b c).im = 0 ∧
      (siteQuartic σ a b c).re ≤ 0 ∧
      |(siteQuartic σ a b c).re| ≤ 1 / 4 := by
  have hnorm := singleQubit_bloch_norm_sq_le_one σ
  have h12 : blochCoord σ 1 ^ 2 * blochCoord σ 2 ^ 2 ≤ 1 / 4 :=
    bloch_pair_prod_le_quarter (sq_nonneg _) (sq_nonneg _)
      (by linarith [sq_nonneg (blochCoord σ 3)])
  have h13 : blochCoord σ 1 ^ 2 * blochCoord σ 3 ^ 2 ≤ 1 / 4 :=
    bloch_pair_prod_le_quarter (sq_nonneg _) (sq_nonneg _)
      (by linarith [sq_nonneg (blochCoord σ 2)])
  have h23 : blochCoord σ 2 ^ 2 * blochCoord σ 3 ^ 2 ≤ 1 / 4 :=
    bloch_pair_prod_le_quarter (sq_nonneg _) (sq_nonneg _)
      (by linarith [sq_nonneg (blochCoord σ 1)])
  unfold siteQuartic
  rw [trace_singleQubit_pauli, trace_pauli_pair σ a b, trace_pauli_pair σ a c,
    trace_pauli_triple σ a b c]
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals
    try (exfalso; revert hbc; decide)
    try (exfalso; revert h2; decide)
  all_goals
    simp only [pauliMulIdx, pauliMulPhase, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, Nat.reduceEqDiff, or_true, or_false, and_self, and_false, false_and,
      true_and, and_true, false_or, true_or]
    refine ⟨by simp, ?_, ?_⟩
    · simp; nlinarith [sq_nonneg (blochCoord σ 1), sq_nonneg (blochCoord σ 2),
        sq_nonneg (blochCoord σ 3)]
    · rw [abs_le]; constructor <;> (simp; nlinarith)

/-! ## 2. Fuchs–van de Graaf Pauli Stability and `CCZ|+++⟩` Quartic Expectations -/

theorem uhlmannFidelity_ge_pureProj_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) {φ : ι → ℂ} (hφ : ∑ i : ι, ‖φ i‖ ^ 2 = 1) :
    (ρ.mat * pureProjMat φ).trace.re ≤ uhlmannFidelity ρ (DensityMatrix.pureVec hφ) := by
  obtain ⟨R, _, hRR, _, _⟩ := exists_purification_eq_rootFidelity ρ ρ
  let w : ι → ℂ := Rᴴ *ᵥ φ
  have hw_norm_sq : (∑ j : ι, ‖w j‖ ^ 2) = (ρ.mat * pureProjMat φ).trace.re := by
    have hC : (((∑ j : ι, ‖w j‖ ^ 2 : ℝ) : ℂ)) = (ρ.mat * pureProjMat φ).trace := by
      rw [Complex.ofReal_sum]
      have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z =>
        (complex_star_mul_eq_norm_sq z).symm
      simp_rw [h1]
      change star (Rᴴ *ᵥ φ) ⬝ᵥ (Rᴴ *ᵥ φ) = (ρ.mat * pureProjMat φ).trace
      rw [trace_mul_pureProjMat, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hRR, ← Matrix.dotProduct_mulVec]
    have hre := congr_arg Complex.re hC
    rw [Complex.ofReal_re] at hre
    exact hre
  by_cases hw0 : (∑ j : ι, ‖w j‖ ^ 2) = 0
  · rw [← hw_norm_sq, hw0]
    exact uhlmannFidelity_nonneg ρ (DensityMatrix.pureVec hφ)
  · have hw_pos : 0 < ∑ j : ι, ‖w j‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hw0)
    set s : ℝ := Real.sqrt (∑ j : ι, ‖w j‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
    let u : ι → ℂ := fun j => ((s⁻¹ : ℝ) : ℂ) * w j
    have hu_norm : (∑ j : ι, u j * star (u j)) = 1 := by
      have hterm : ∀ j : ι, u j * star (u j) = (((s⁻¹) ^ 2 : ℝ) : ℂ) * ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
        intro j
        have hu_eq : u j = ((s⁻¹ : ℝ) : ℂ) * w j := rfl
        rw [hu_eq, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        calc ((s⁻¹ : ℝ) : ℂ) * w j * (((s⁻¹ : ℝ) : ℂ) * star (w j))
            = (((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ)) * (w j * star (w j)) := by ring
          _ = (((s⁻¹) ^ 2 : ℝ) : ℂ) * ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
              rw [complex_mul_star_eq_norm_sq, Complex.ofReal_pow, Complex.ofReal_pow]
              ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
      have hreal : (s⁻¹) ^ 2 * (∑ j : ι, ‖w j‖ ^ 2) = 1 := by
        rw [inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
      rw [hreal, Complex.ofReal_one]
    let B : Matrix ι ι ℂ := Matrix.vecMulVec φ (star u)
    have hBB : B * Bᴴ = (DensityMatrix.pureVec hφ).mat := by
      ext i k
      simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, DensityMatrix.pureVec]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (by rw [← Finset.mul_sum, hu_norm, mul_one])
      simp only [star_mul', star_star]
      ring
    have htr_AB : (Rᴴ * B).trace = ((s : ℝ) : ℂ) := by
      simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply]
      calc (∑ j : ι, ∑ i : ι, Rᴴ j i * (φ i * star (u j)))
          = ∑ j : ι, star (u j) * (Rᴴ *ᵥ φ) j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ((s⁻¹ : ℝ) : ℂ) * ∑ j : ι, ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hu_eq : u j = ((s⁻¹ : ℝ) : ℂ) * w j := rfl
              change star (u j) * w j = _
              rw [hu_eq, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
                mul_assoc, complex_star_mul_eq_norm_sq]
        _ = ((s : ℝ) : ℂ) := by
              rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
              congr 1
              have hsq : ∑ j : ι, ‖w j‖ ^ 2 = s * s := (Real.mul_self_sqrt hw_pos.le).symm
              rw [hsq, inv_mul_cancel_left₀ hs_pos.ne']
    have hfid := norm_sq_trace_purification_le_uhlmannFidelity ρ (DensityMatrix.pureVec hφ)
      R B hRR hBB
    rw [htr_AB, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
      Real.sq_sqrt hw_pos.le, hw_norm_sq] at hfid
    exact hfid

theorem isQuantumEffect_half_one_add_pauliString {N : ℕ} (p : Fin N → Fin 4) :
    IsQuantumEffect (((1 / 2 : ℝ) : ℂ) • (1 + pauliString p)) ∧
    IsQuantumEffect (((1 / 2 : ℝ) : ℂ) • (1 - pauliString p)) := by
  set E_pos : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • (1 + pauliString p)
  set E_neg : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • (1 - pauliString p)
  have hsum : 1 - E_pos = E_neg := by
    ext x y; dsimp [E_pos, E_neg]; norm_num; ring
  have hsum' : 1 - E_neg = E_pos := by
    ext x y; dsimp [E_pos, E_neg]; norm_num; ring
  have hpos_sq : E_posᴴ * E_pos = E_pos := by
    have h1 : E_posᴴ = E_pos := by
      dsimp [E_pos]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        pauliString_conjTranspose]
      norm_num
    rw [h1]
    dsimp [E_pos]
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
      pauliString_sq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply]
    norm_num; ring
  have hneg_sq : E_negᴴ * E_neg = E_neg := by
    have h1 : E_negᴴ = E_neg := by
      dsimp [E_neg]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        pauliString_conjTranspose]
      norm_num
    rw [h1]
    dsimp [E_neg]
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
      pauliString_sq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply]
    norm_num; ring
  have hpos_psd : E_pos.PosSemidef := by
    rw [← hpos_sq]; exact Matrix.posSemidef_conjTranspose_mul_self E_pos
  have hneg_psd : E_neg.PosSemidef := by
    rw [← hneg_sq]; exact Matrix.posSemidef_conjTranspose_mul_self E_neg
  refine ⟨⟨hpos_psd, ?_⟩, ⟨hneg_psd, ?_⟩⟩
  · rw [hsum]; exact hneg_psd
  · rw [hsum']; exact hpos_psd

theorem abs_pauliString_expect_sub_le_two_traceDistance {N : ℕ}
    (ρ σ : DensityMatrix (QubitBasis N)) (p : Fin N → Fin 4) :
    |(ρ.mat * pauliString p).trace.re - (σ.mat * pauliString p).trace.re| ≤
      2 * traceDistance ρ σ := by
  rcases isQuantumEffect_half_one_add_pauliString p with ⟨hpos, hneg⟩
  have h1 := re_hsInner_effect_sub_le_traceDistance ρ σ hpos
  have h2 := re_hsInner_effect_sub_le_traceDistance ρ σ hneg
  have hpos_herm : (((1 / 2 : ℝ) : ℂ) • (1 + pauliString p)).IsHermitian :=
    hpos.1.isHermitian
  have hneg_herm : (((1 / 2 : ℝ) : ℂ) • (1 - pauliString p)).IsHermitian :=
    hneg.1.isHermitian
  have heval1 : (hsInner (((1 / 2 : ℝ) : ℂ) • (1 + pauliString p)) (ρ.mat - σ.mat)).re =
      ((ρ.mat * pauliString p).trace.re - (σ.mat * pauliString p).trace.re) / 2 := by
    simp only [hsInner, hpos_herm.eq]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm _ ρ.mat,
      Matrix.trace_mul_comm _ σ.mat, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, mul_add, mul_add, Matrix.mul_one, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_add, ρ.trace_one, σ.trace_one]
    simp; ring
  have heval2 : (hsInner (((1 / 2 : ℝ) : ℂ) • (1 - pauliString p)) (ρ.mat - σ.mat)).re =
      ((σ.mat * pauliString p).trace.re - (ρ.mat * pauliString p).trace.re) / 2 := by
    simp only [hsInner, hneg_herm.eq]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm _ ρ.mat,
      Matrix.trace_mul_comm _ σ.mat, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, mul_sub, mul_sub, Matrix.mul_one, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_sub, ρ.trace_one, σ.trace_one]
    simp; ring
  rw [heval1] at h1
  rw [heval2] at h2
  rw [abs_le]
  constructor <;> linarith

theorem abs_pauliString_expect_sub_pure_le_two_sqrt {N : ℕ}
    (ρ : DensityMatrix (QubitBasis N)) {φ : QubitBasis N → ℂ}
    (hφ : ∑ x : QubitBasis N, ‖φ x‖ ^ 2 = 1) (p : Fin N → Fin 4) :
    |(ρ.mat * pauliString p).trace.re - (pureProjMat φ * pauliString p).trace.re| ≤
      2 * Real.sqrt (1 - (ρ.mat * pureProjMat φ).trace.re) := by
  have h1 := abs_pauliString_expect_sub_le_two_traceDistance ρ (DensityMatrix.pureVec hφ) p
  have h2 := traceDistance_le_sqrt_one_sub_uhlmannFidelity ρ (DensityMatrix.pureVec hφ)
  have h3 := uhlmannFidelity_ge_pureProj_overlap ρ hφ
  have hsqrt : Real.sqrt (1 - uhlmannFidelity ρ (DensityMatrix.pureVec hφ)) ≤
      Real.sqrt (1 - (ρ.mat * pureProjMat φ).trace.re) :=
    Real.sqrt_le_sqrt (by linarith)
  change |(ρ.mat * pauliString p).trace.re -
      ((DensityMatrix.pureVec hφ).mat * pauliString p).trace.re| ≤ _ at h1
  have hmat : (DensityMatrix.pureVec hφ).mat = pureProjMat φ := rfl
  rw [hmat] at h1
  linarith

/-! ## 3. Quartic Expectation Ceiling on `CCZ|+++⟩` Against `M_{inj, 1, A}(3)` -/

theorem sum_norm_sq_cczPlusVec : (∑ x : QubitBasis 3, ‖cczPlusVec x‖ ^ 2) = 1 := by
  have hterm : ∀ x : QubitBasis 3, ‖cczPlusVec x‖ ^ 2 = (1 / 8 : ℝ) := by
    intro x
    unfold cczPlusVec
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 / (2 * Real.sqrt 2)| ^ 2 = (1 / 8 : ℝ) := by
      rw [sq_abs, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : ‖(if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1)‖ ^ 2 = 1 := by
      by_cases hb : (x 0 && x 1 && x 2) = true <;> simp [hb]
    rw [h1, h2, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_qubitBasis]
  norm_num

private def equivBool3 : Bool × Bool × Bool ≃ QubitBasis 3 where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv t := by rcases t with ⟨b₀, b₁, b₂⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem cczPlusVec_pauli_quartic_traces :
    (pureProjMat cczPlusVec * pauliString ![1, 0, 0]).trace.re = 1 / 2 ∧
    (pureProjMat cczPlusVec * pauliString ![1, 3, 0]).trace.re = 1 / 2 ∧
    (pureProjMat cczPlusVec * pauliString ![1, 0, 3]).trace.re = 1 / 2 ∧
    (pureProjMat cczPlusVec * pauliString ![1, 3, 3]).trace.re = -(1 / 2) := by
  have heval : ∀ (b₁ b₂ : Fin 4),
      b₁ = 0 ∨ b₁ = 3 → b₂ = 0 ∨ b₂ = 3 →
      (pureProjMat cczPlusVec * pauliString ![1, b₁, b₂]).trace.re =
        (1 / 8 : ℝ) * ∑ t : Bool × Bool × Bool,
          (if b₁ = 3 ∧ t.2.1 = true then (-1 : ℝ) else 1) *
          (if b₂ = 3 ∧ t.2.2 = true then (-1 : ℝ) else 1) *
          (if (t.2.1 && t.2.2) = true then (-1 : ℝ) else 1) := by
    intro b₁ b₂ hb₁ hb₂
    rw [trace_pureProjMat_mul]
    simp only [dotProduct, Matrix.mulVec]
    rw [← equivBool3.sum_comp (fun x : QubitBasis 3 =>
      (star cczPlusVec x * ∑ y : QubitBasis 3, pauliString ![1, b₁, b₂] x y * cczPlusVec y : ℂ))]
    have hinner : ∀ t : Bool × Bool × Bool,
        star cczPlusVec (equivBool3 t) *
          (∑ y : QubitBasis 3, pauliString ![1, b₁, b₂] (equivBool3 t) y * cczPlusVec y) =
        (((1 / 8 : ℝ) *
          ((if b₁ = 3 ∧ t.2.1 = true then (-1 : ℝ) else 1) *
           (if b₂ = 3 ∧ t.2.2 = true then (-1 : ℝ) else 1) *
           (if (t.2.1 && t.2.2) = true then (-1 : ℝ) else 1)) : ℝ) : ℂ) := by
      intro ⟨t₀, t₁, t₂⟩
      let y₀ : QubitBasis 3 := equivBool3 (!t₀, t₁, t₂)
      rw [Finset.sum_eq_single y₀]
      · set c₀ : ℂ := ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)
        have hc₀_star : star c₀ = c₀ := Complex.conj_ofReal _
        have hsq : c₀ * c₀ = ((1 / 8 : ℝ) : ℂ) := by
          dsimp [c₀]
          rw [← Complex.ofReal_mul]
          congr 1
          rw [div_mul_div_comm, one_mul, mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
          norm_num
        have hx0 : star (cczPlusVec (equivBool3 (t₀, t₁, t₂))) =
            c₀ * (if (t₀ && t₁ && t₂) = true then (-1 : ℂ) else 1) := by
          change star (c₀ * (if (t₀ && t₁ && t₂) = true then (-1 : ℂ) else 1)) = _
          rw [star_mul', hc₀_star, mul_comm]
          cases (t₀ && t₁ && t₂) <;> simp
        have hy0 : cczPlusVec y₀ =
            c₀ * (if ((!t₀) && t₁ && t₂) = true then (-1 : ℂ) else 1) := rfl
        have hp0 : pauliString ![1, b₁, b₂] (equivBool3 (t₀, t₁, t₂)) y₀ =
            (if b₁ = 3 ∧ t₁ = true then (-1 : ℂ) else 1) *
              (if b₂ = 3 ∧ t₂ = true then (-1 : ℂ) else 1) := by
          rw [pauliString_apply, Fin.prod_univ_three]
          dsimp [equivBool3, y₀]
          have hm0 : pauliMatrix 1 (bitToFin2 t₀) (bitToFin2 (!t₀)) = 1 := by
            cases t₀ <;> simp [pauliMatrix, bitToFin2]
          have hm1 : pauliMatrix b₁ (bitToFin2 t₁) (bitToFin2 t₁) =
              if b₁ = 3 ∧ t₁ = true then (-1 : ℂ) else 1 := by
            rcases hb₁ with rfl | rfl <;> cases t₁ <;> simp [pauliMatrix, bitToFin2]
          have hm2 : pauliMatrix b₂ (bitToFin2 t₂) (bitToFin2 t₂) =
              if b₂ = 3 ∧ t₂ = true then (-1 : ℂ) else 1 := by
            rcases hb₂ with rfl | rfl <;> cases t₂ <;> simp [pauliMatrix, bitToFin2]
          rw [hm0, hm1, hm2, one_mul]
        have hsgn : (if (t₀ && t₁ && t₂) = true then (-1 : ℂ) else 1) *
            (if ((!t₀) && t₁ && t₂) = true then (-1 : ℂ) else 1) =
            if (t₁ && t₂) = true then (-1 : ℂ) else 1 := by
          cases t₀ <;> cases t₁ <;> cases t₂ <;> norm_num
        change star (cczPlusVec (equivBool3 (t₀, t₁, t₂))) *
          (pauliString ![1, b₁, b₂] (equivBool3 (t₀, t₁, t₂)) y₀ * cczPlusVec y₀) = _
        rw [hx0, hy0, hp0]
        calc (c₀ * (if (t₀ && t₁ && t₂) = true then (-1 : ℂ) else 1)) *
              (((if b₁ = 3 ∧ t₁ = true then (-1 : ℂ) else 1) *
                (if b₂ = 3 ∧ t₂ = true then (-1 : ℂ) else 1)) *
                (c₀ * (if ((!t₀) && t₁ && t₂) = true then (-1 : ℂ) else 1)))
            = (c₀ * c₀) *
              (((if b₁ = 3 ∧ t₁ = true then (-1 : ℂ) else 1) *
                (if b₂ = 3 ∧ t₂ = true then (-1 : ℂ) else 1)) *
               ((if (t₀ && t₁ && t₂) = true then (-1 : ℂ) else 1) *
                (if ((!t₀) && t₁ && t₂) = true then (-1 : ℂ) else 1))) := by ring
          _ = _ := by
              rw [hsq, hsgn]
              push_cast
              split_ifs <;> norm_num
      · intro y _ hy
        have hdiff : y 0 ≠ (!t₀) ∨ y 1 ≠ t₁ ∨ y 2 ≠ t₂ := by
          by_contra h
          push Not at h
          apply hy
          funext i; fin_cases i
          · exact h.1
          · exact h.2.1
          · exact h.2.2
        simp only [pauliString_apply, Fin.prod_univ_three, equivBool3, Equiv.coe_fn_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        rcases hdiff with h0 | h1 | h2
        · have hz : pauliMatrix 1 (bitToFin2 t₀) (bitToFin2 (y 0)) = 0 := by
            cases t₀ <;> cases h : y 0 <;> simp [h] at h0 <;> simp [pauliMatrix, bitToFin2]
          simp [hz]
        · have hz : pauliMatrix b₁ (bitToFin2 t₁) (bitToFin2 (y 1)) = 0 := by
            rcases hb₁ with rfl | rfl <;> cases t₁ <;> cases h : y 1 <;>
              simp [h] at h1 <;> simp [pauliMatrix, bitToFin2]
          simp [hz]
        · have hz : pauliMatrix b₂ (bitToFin2 t₂) (bitToFin2 (y 2)) = 0 := by
            rcases hb₂ with rfl | rfl <;> cases t₂ <;> cases h : y 2 <;>
              simp [h] at h2 <;> simp [pauliMatrix, bitToFin2]
          simp [hz]
      · intro h; exact (h (Finset.mem_univ y₀)).elim
    simp_rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval 0 0 (Or.inl rfl) (Or.inl rfl)]
    simp [Fintype.sum_prod_type]; norm_num
  · rw [heval 3 0 (Or.inr rfl) (Or.inl rfl)]
    simp [Fintype.sum_prod_type]; norm_num
  · rw [heval 0 3 (Or.inl rfl) (Or.inr rfl)]
    simp [Fintype.sum_prod_type]; norm_num
  · rw [heval 3 3 (Or.inr rfl) (Or.inr rfl)]
    simp [Fintype.sum_prod_type]; norm_num

/-- Tensor product `⨂_{i=0}^{M-1} B_i` of `M` single-qubit `2 × 2` matrices. -/
private def kronSingleMat {M : ℕ} (B : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    ∏ i : Fin M, B i (bitToFin2 (x i)) (bitToFin2 (y i))

private theorem kronSingleMat_mul {M : ℕ} (B₁ B₂ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    kronSingleMat B₁ * kronSingleMat B₂ = kronSingleMat (fun i => B₁ i * B₂ i) := by
  ext x z
  simp only [Matrix.mul_apply, kronSingleMat, Matrix.of_apply, ← Finset.prod_mul_distrib]
  have hsum := sum_qubitBasis_prod (M := M) (fun i b =>
    B₁ i (bitToFin2 (x i)) (bitToFin2 b) * B₂ i (bitToFin2 b) (bitToFin2 (z i)))
  change (∑ y : Fin M → Bool, ∏ i : Fin M,
    B₁ i (bitToFin2 (x i)) (bitToFin2 (y i)) * B₂ i (bitToFin2 (y i)) (bitToFin2 (z i))) = _
  rw [hsum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, bitToFin2_false, bitToFin2_true]

private theorem trace_tensorProductSingleQubitMat_mul_kron {M : ℕ}
    (τ : Fin M → DensityMatrix (Fin 2)) (B : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorProductSingleQubitMat τ * kronSingleMat B).trace =
      ∏ i : Fin M, ((τ i).mat * B i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorProductSingleQubitMat,
    kronSingleMat, Matrix.of_apply, ← Finset.prod_mul_distrib]
  have hinner : ∀ x : QubitBasis M,
      (∑ y : QubitBasis M, ∏ i : Fin M,
        (τ i).mat (bitToFin2 (x i)) (bitToFin2 (y i)) *
          B i (bitToFin2 (y i)) (bitToFin2 (x i))) =
      ∏ i : Fin M, ((τ i).mat * B i) (bitToFin2 (x i)) (bitToFin2 (x i)) := by
    intro x
    have hsum := sum_qubitBasis_prod (M := M) (fun i b =>
      (τ i).mat (bitToFin2 (x i)) (bitToFin2 b) * B i (bitToFin2 b) (bitToFin2 (x i)))
    change (∑ y : Fin M → Bool, ∏ i : Fin M,
      (τ i).mat (bitToFin2 (x i)) (bitToFin2 (y i)) * B i (bitToFin2 (y i)) (bitToFin2 (x i))) = _
    rw [hsum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two, bitToFin2_false, bitToFin2_true]
  simp_rw [hinner]
  have houter := sum_qubitBasis_prod (M := M) (fun i b =>
    ((τ i).mat * B i) (bitToFin2 b) (bitToFin2 b))
  change (∑ x : Fin M → Bool, ∏ i : Fin M,
    ((τ i).mat * B i) (bitToFin2 (x i)) (bitToFin2 (x i))) = _
  rw [houter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bitToFin2_false, bitToFin2_true]
  change ((τ i).mat * B i) 0 0 + ((τ i).mat * B i) 1 1 =
    ∑ j : Fin 2, ((τ i).mat * B i) j j
  rw [Fin.sum_univ_two]

private theorem even_filter_sympForm1_of_sympForm_zero {M : ℕ}
    {p q : Fin M → Fin 4} (h : sympForm p q = 0) :
    Even ((Finset.univ.filter (fun i : Fin M =>
      sympForm1 (pauliSympPair (p i)) (pauliSympPair (q i)) = 1)).card) := by
  set S := Finset.univ.filter (fun i : Fin M =>
    sympForm1 (pauliSympPair (p i)) (pauliSympPair (q i)) = 1)
  have hcast : ((S.card : ℕ) : ZMod 2) = sympForm p q := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    unfold sympForm
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize sympForm1 (pauliSympPair (p i)) (pauliSympPair (q i)) = z
    by_cases hz : z = 1
    · subst hz; simp
    · have hz0 : z = 0 := by fin_cases z <;> first | rfl | exact (hz rfl).elim
      subst hz0; simp [hz]
  rw [h] at hcast
  have hmod : S.card % 2 = 0 := by
    have hv := congr_arg ZMod.val hcast
    simpa [ZMod.val_natCast] using hv
  exact Nat.even_iff.mpr hmod

private theorem card_union_ne_one_of_even {ι : Type*} [DecidableEq ι]
    {S₁ S₂ : Finset ι} (h₁ : Even S₁.card) (h₂ : Even S₂.card) :
    (S₁ ∪ S₂).card ≠ 1 := by
  intro h1
  have hle1 : S₁.card ≤ 1 := h1 ▸ Finset.card_le_card Finset.subset_union_left
  have hle2 : S₂.card ≤ 1 := h1 ▸ Finset.card_le_card Finset.subset_union_right
  have hc1 : S₁.card = 0 := by
    rcases h₁ with ⟨k, hk⟩; omega
  have hc2 : S₂.card = 0 := by
    rcases h₂ with ⟨k, hk⟩; omega
  rw [Finset.card_eq_zero.mp hc1, Finset.card_eq_zero.mp hc2] at h1
  simp at h1

private theorem delta_ccz_fourth_power_gap {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < deltaCcz) :
    0 < (1 / 2 : ℝ) - 2 * Real.sqrt ε ∧
      (1 / 27 : ℝ) < ((1 / 2 : ℝ) - 2 * Real.sqrt ε) ^ 4 := by
  set r : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4)
  have hr_gt2 : 2 < r := three_rpow_three_fourths_gt_two
  have hr_pos : 0 < r := by linarith
  have hr_sq : r ^ 2 = 3 * Real.sqrt 3 := by
    dsimp [r]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have h32 : ((3 : ℝ) / 4 * (2 : ℕ)) = (1 : ℝ) + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hr_pow4 : r ^ 4 = 27 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (3 * Real.sqrt 3) ^ 2 := by rw [hr_sq]
      _ = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdelta_eq : deltaCcz = ((r - 2) / (4 * r)) ^ 2 := by
    unfold deltaCcz
    change (r - 2) ^ 2 / (48 * Real.sqrt 3) = ((r - 2) / (4 * r)) ^ 2
    rw [div_pow, mul_pow, hr_sq]
    ring
  have hsqrt_delta : Real.sqrt deltaCcz = (r - 2) / (4 * r) := by
    rw [hdelta_eq, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have hsqrt_lt : Real.sqrt ε < (r - 2) / (4 * r) := by
    rw [← hsqrt_delta]
    exact Real.sqrt_lt_sqrt hε0 hε
  have hd_gt : 1 / r < (1 / 2 : ℝ) - 2 * Real.sqrt ε := by
    have h1 : (1 / 2 : ℝ) - 2 * ((r - 2) / (4 * r)) = 1 / r := by
      field_simp [hr_pos.ne']; ring
    linarith
  have hinv_pos : 0 < 1 / r := div_pos one_pos hr_pos
  refine ⟨by linarith, ?_⟩
  have hpow : (1 / r) ^ 4 < ((1 / 2 : ℝ) - 2 * Real.sqrt ε) ^ 4 :=
    pow_lt_pow_left₀ hd_gt hinv_pos.le (by norm_num)
  have h27 : (1 / r) ^ 4 = (1 / 27 : ℝ) := by
    rw [div_pow, one_pow, hr_pow4]
  linarith

theorem ccz_reverse_magic_ceiling (A : ℕ) (ρ : DensityMatrix (QubitBasis 3))
    (hρ : ρ ∈ SingleQubitMagicInjectedStates 3 A) :
    (ρ.mat * pureProjMat cczPlusVec).trace.re ≤ 1 - deltaCcz := by
  by_contra hlt_neg
  push Not at hlt_neg
  set ε : ℝ := 1 - (ρ.mat * pureProjMat cczPlusVec).trace.re
  have hε_lt : ε < deltaCcz := by dsimp [ε]; linarith
  have hε0 : 0 ≤ ε := by
    have h1 := uhlmannFidelity_ge_pureProj_overlap ρ sum_norm_sq_cczPlusVec
    have h2 := uhlmannFidelity_le_one ρ (DensityMatrix.pureVec sum_norm_sq_cczPlusVec)
    dsimp [ε]; linarith
  rcases delta_ccz_fourth_power_gap hε0 hε_lt with ⟨hd_pos, hd_pow4⟩
  set d : ℝ := (1 / 2 : ℝ) - 2 * Real.sqrt ε
  -- Apply Fuchs-van de Graaf stability to the four commuting CCZ Pauli involutions
  rcases cczPlusVec_pauli_quartic_traces with ⟨ht00, ht10, ht01, ht11⟩
  have hb00 := abs_pauliString_expect_sub_pure_le_two_sqrt ρ sum_norm_sq_cczPlusVec ![1, 0, 0]
  have hb10 := abs_pauliString_expect_sub_pure_le_two_sqrt ρ sum_norm_sq_cczPlusVec ![1, 3, 0]
  have hb01 := abs_pauliString_expect_sub_pure_le_two_sqrt ρ sum_norm_sq_cczPlusVec ![1, 0, 3]
  have hb11 := abs_pauliString_expect_sub_pure_le_two_sqrt ρ sum_norm_sq_cczPlusVec ![1, 3, 3]
  rw [ht00] at hb00; rw [ht10] at hb10; rw [ht01] at hb01; rw [ht11] at hb11
  set e00 : ℝ := (ρ.mat * pauliString ![1, 0, 0]).trace.re
  set e10 : ℝ := (ρ.mat * pauliString ![1, 3, 0]).trace.re
  set e01 : ℝ := (ρ.mat * pauliString ![1, 0, 3]).trace.re
  set e11 : ℝ := (ρ.mat * pauliString ![1, 3, 3]).trace.re
  have he00 : d ≤ e00 := by rw [abs_le] at hb00; dsimp [d, ε]; linarith
  have he10 : d ≤ e10 := by rw [abs_le] at hb10; dsimp [d, ε]; linarith
  have he01 : d ≤ e01 := by rw [abs_le] at hb01; dsimp [d, ε]; linarith
  have he11 : e11 ≤ -d := by rw [abs_le] at hb11; dsimp [d, ε]; linarith
  have hprod_neg : e00 * e10 * e01 * e11 < 0 := by
    have hpos3 : 0 < e00 * e10 * e01 :=
      mul_pos (mul_pos (lt_of_lt_of_le hd_pos he00) (lt_of_lt_of_le hd_pos he10))
        (lt_of_lt_of_le hd_pos he01)
    have hneg1 : e11 < 0 := lt_of_le_of_lt he11 (neg_lt_zero.mpr hd_pos)
    exact mul_neg_of_pos_of_neg hpos3 hneg1
  have hprod_abs : d ^ 4 ≤ |e00 * e10 * e01 * e11| := by
    have hneg_e11 : d ≤ -e11 := by linarith
    have heq : |e00 * e10 * e01 * e11| = e00 * e10 * e01 * (-e11) := by
      rw [abs_of_neg hprod_neg]; ring
    rw [heq]
    calc d ^ 4 = d * d * d * d := by ring
      _ ≤ e00 * e10 * e01 * (-e11) := by
          have hd0 : 0 ≤ d := hd_pos.le
          have h12 : d * d ≤ e00 * e10 := mul_le_mul he00 he10 hd0 (le_trans hd0 he00)
          have h123 : d * d * d ≤ e00 * e10 * e01 :=
            mul_le_mul h12 he01 hd0 (mul_nonneg (le_trans hd0 he00) (le_trans hd0 he10))
          exact mul_le_mul h123 hneg_e11 hd0
            (mul_nonneg (mul_nonneg (le_trans hd0 he00) (le_trans hd0 he10)) (le_trans hd0 he01))
  -- Unpack `ρ ∈ SingleQubitMagicInjectedStates 3 A` and factorize the quartic product across `3 + A`
  rcases hρ with ⟨τ, C_top, hC_top, hρ_mat⟩
  have hC_inv : IsCliffordUnitary (3 + A) C_topᴴ := isCliffordUnitary_conjTranspose hC_top
  have hCU : C_topᴴ * C_top = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hC_top.1)
  rcases hC_inv.2 (padPauli 3 A ![1, 0, 0]) with ⟨s₁, α, hα⟩
  rcases hC_inv.2 (padPauli 3 A ![0, 3, 0]) with ⟨s₂, ζ, hζ⟩
  rcases hC_inv.2 (padPauli 3 A ![0, 0, 3]) with ⟨s₃, η, hη⟩
  rw [Matrix.conjTranspose_conjTranspose] at hα hζ hη
  have hpad_symp : ∀ p q : Fin 3 → Fin 4,
      sympForm (padPauli 3 A p) (padPauli 3 A q) = sympForm p q := by
    intro p q
    unfold sympForm
    rw [← finSumFinEquiv.sum_comp]
    rw [Fintype.sum_sum_type]
    have hL : (∑ i : Fin 3, sympForm1
        (pauliSympPair (padPauli 3 A p (finSumFinEquiv (Sum.inl i))))
        (pauliSympPair (padPauli 3 A q (finSumFinEquiv (Sum.inl i))))) =
        ∑ i : Fin 3, sympForm1 (pauliSympPair (p i)) (pauliSympPair (q i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.1 < 3 := i.2
      simp [finSumFinEquiv, padPauli, hi]
    have hR : (∑ j : Fin A, sympForm1
        (pauliSympPair (padPauli 3 A p (finSumFinEquiv (Sum.inr j))))
        (pauliSympPair (padPauli 3 A q (finSumFinEquiv (Sum.inr j))))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ¬ (3 + j.1 < 3) := by omega
      simp [finSumFinEquiv, padPauli, hj, pauliSympPair, sympForm1]
    rw [hL, hR, add_zero]
  have hsymp_αζ : sympForm α ζ = 0 := by
    rw [clifford_conj_sympForm hC_inv.1 (by simpa using hα) (by simpa using hζ), hpad_symp]
    decide
  have hsymp_αη : sympForm α η = 0 := by
    rw [clifford_conj_sympForm hC_inv.1 (by simpa using hα) (by simpa using hη), hpad_symp]
    decide
  have hsymp_ζη : sympForm ζ η = 0 := by
    rw [clifford_conj_sympForm hC_inv.1 (by simpa using hζ) (by simpa using hη), hpad_symp]
    decide
  have hpad_mul : ∀ p q : Fin 3 → Fin 4,
      (∀ i : Fin 3, p i = 0 ∨ q i = 0) →
      pauliString (padPauli 3 A (fun i => pauliMulIdx (p i) (q i))) =
        pauliString (padPauli 3 A p) * pauliString (padPauli 3 A q) := by
    intro p q hpq
    rw [pauliString_mul_eq]
    have hph : (∏ k : Fin (3 + A),
        pauliMulPhase (padPauli 3 A p k) (padPauli 3 A q k)) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      unfold padPauli
      split_ifs with hk
      · rcases hpq ⟨k.1, hk⟩ with h0 | h0 <;> simp [h0, pauliMulPhase]
      · simp [pauliMulPhase]
    have hid : (fun k : Fin (3 + A) =>
        pauliMulIdx (padPauli 3 A p k) (padPauli 3 A q k)) =
        padPauli 3 A (fun i => pauliMulIdx (p i) (q i)) := by
      funext k; unfold padPauli; split_ifs <;> simp [pauliMulIdx]
    rw [hph, hid, one_smul]
  have hp10 : pauliString (padPauli 3 A ![1, 3, 0]) =
      pauliString (padPauli 3 A ![1, 0, 0]) * pauliString (padPauli 3 A ![0, 3, 0]) := by
    rw [← hpad_mul ![1, 0, 0] ![0, 3, 0] (fun i => by fin_cases i <;> simp)]
    congr 2; funext i; fin_cases i <;> decide
  have hp01 : pauliString (padPauli 3 A ![1, 0, 3]) =
      pauliString (padPauli 3 A ![1, 0, 0]) * pauliString (padPauli 3 A ![0, 0, 3]) := by
    rw [← hpad_mul ![1, 0, 0] ![0, 0, 3] (fun i => by fin_cases i <;> simp)]
    congr 2; funext i; fin_cases i <;> decide
  have hp11 : pauliString (padPauli 3 A ![1, 3, 3]) =
      pauliString (padPauli 3 A ![1, 3, 0]) * pauliString (padPauli 3 A ![0, 0, 3]) := by
    rw [← hpad_mul ![1, 3, 0] ![0, 0, 3] (fun i => by fin_cases i <;> simp)]
    congr 2; funext i; fin_cases i <;> decide
  have hpull : ∀ p : Fin 3 → Fin 4,
      (ρ.mat * pauliString p).trace =
        (tensorProductSingleQubitMat τ * (C_topᴴ * pauliString (padPauli 3 A p) * C_top)).trace := by
    intro p
    rw [hρ_mat, trace_partialTraceAncillaMat_mul_pauliString]
    calc (C_top * tensorProductSingleQubitMat τ * C_topᴴ * pauliString (padPauli 3 A p)).trace
        = (C_top * (tensorProductSingleQubitMat τ * C_topᴴ * pauliString (padPauli 3 A p))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((tensorProductSingleQubitMat τ * C_topᴴ * pauliString (padPauli 3 A p)) * C_top).trace :=
            Matrix.trace_mul_comm _ _
      _ = (tensorProductSingleQubitMat τ *
            (C_topᴴ * pauliString (padPauli 3 A p) * C_top)).trace := by
            simp only [Matrix.mul_assoc]
  have hconj_mul : ∀ A₁ A₂ : Matrix (QubitBasis (3 + A)) (QubitBasis (3 + A)) ℂ,
      C_topᴴ * (A₁ * A₂) * C_top = (C_topᴴ * A₁ * C_top) * (C_topᴴ * A₂ * C_top) := by
    intro A₁ A₂
    calc C_topᴴ * (A₁ * A₂) * C_top
        = C_topᴴ * A₁ * (C_top * C_topᴴ) * A₂ * C_top := by
            have hCC : C_top * C_topᴴ = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC_top.1)
            rw [hCC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (C_topᴴ * A₁ * C_top) * (C_topᴴ * A₂ * C_top) := by simp only [Matrix.mul_assoc]
  have hk0 : pauliString α = kronSingleMat (fun i => pauliMatrix (α i)) := rfl
  have hk10 : pauliString α * pauliString ζ =
      kronSingleMat (fun i => pauliMatrix (α i) * pauliMatrix (ζ i)) := by
    rw [← kronSingleMat_mul]; rfl
  have hk01 : pauliString α * pauliString η =
      kronSingleMat (fun i => pauliMatrix (α i) * pauliMatrix (η i)) := by
    rw [← kronSingleMat_mul]; rfl
  have hk_eta : pauliString η = kronSingleMat (fun i => pauliMatrix (η i)) := rfl
  have hk11 : pauliString α * pauliString ζ * pauliString η =
      kronSingleMat (fun i => pauliMatrix (α i) * pauliMatrix (ζ i) * pauliMatrix (η i)) := by
    rw [hk10, hk_eta, kronSingleMat_mul]
  have hquartic_C :
      (((e00 * e10 * e01 * e11 : ℝ) : ℂ)) =
        ∏ i : Fin (3 + A), siteQuartic (τ i) (α i) (ζ i) (η i) := by
    have hreal : ∀ p : Fin 3 → Fin 4,
        (((ρ.mat * pauliString p).trace.re : ℝ) : ℂ) = (ρ.mat * pauliString p).trace :=
      fun p => (trace_density_mul_hermitian_eq_ofReal_re ρ (pauliString_isHermitian p)).symm
    push_cast
    rw [hreal ![1, 0, 0], hreal ![1, 3, 0], hreal ![1, 0, 3], hreal ![1, 3, 3],
      hpull ![1, 0, 0], hpull ![1, 3, 0], hpull ![1, 0, 3], hpull ![1, 3, 3],
      hp11, hp10, hp01, hconj_mul, hconj_mul, hconj_mul, hconj_mul, hα, hζ, hη]
    simp only [smul_mul_assoc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hk11, hk10, hk01, hk0,
      trace_tensorProductSingleQubitMat_mul_kron,
      trace_tensorProductSingleQubitMat_mul_kron,
      trace_tensorProductSingleQubitMat_mul_kron,
      trace_tensorProductSingleQubitMat_mul_kron]
    trans ((∏ i, ((τ i).mat * pauliMatrix (α i)).trace) *
           (∏ i, ((τ i).mat * (pauliMatrix (α i) * pauliMatrix (ζ i))).trace) *
           (∏ i, ((τ i).mat * (pauliMatrix (α i) * pauliMatrix (η i))).trace) *
           (∏ i, ((τ i).mat *
             (pauliMatrix (α i) * pauliMatrix (ζ i) * pauliMatrix (η i))).trace))
    · cases s₁ <;> cases s₂ <;> cases s₃ <;> norm_num
    · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rfl
  -- Global symplectic parity case analysis on `T1` and `T2`
  let T1 : Finset (Fin (3 + A)) := Finset.univ.filter fun i =>
    sympForm1 (pauliSympPair (ζ i)) (pauliSympPair (η i)) = 1
  have hT1_even : Even T1.card := even_filter_sympForm1_of_sympForm_zero hsymp_ζη
  by_cases hT1_ne : T1.card ≠ 0
  · have hT1_ge2 : 2 ≤ T1.card := by
      rcases hT1_even with ⟨k, hk⟩; omega
    obtain ⟨U1, hU1_sub, hU1_card⟩ := Finset.exists_subset_card_eq hT1_ge2
    have hnorm_prod : |e00 * e10 * e01 * e11| ≤ (1 / 27 : ℝ) := by
      have hnorm_eq : |e00 * e10 * e01 * e11| =
          ∏ i : Fin (3 + A), ‖siteQuartic (τ i) (α i) (ζ i) (η i)‖ := by
        have h := congr_arg norm hquartic_C
        simpa [Complex.norm_real, Real.norm_eq_abs, norm_prod] using h
      rw [hnorm_eq, ← Finset.prod_sdiff (Finset.subset_univ U1)]
      have hrest : (∏ i ∈ Finset.univ \ U1, ‖siteQuartic (τ i) (α i) (ζ i) (η i)‖) ≤ 1 := by
        have h1 : (∏ i ∈ Finset.univ \ U1, ‖siteQuartic (τ i) (α i) (ζ i) (η i)‖) ≤
            ∏ _i ∈ Finset.univ \ U1, (1 : ℝ) := by
          gcongr with i _
          exact siteQuartic_norm_le_one (τ i) (α i) (ζ i) (η i)
        simpa using h1
      have hU1_le : (∏ i ∈ U1, ‖siteQuartic (τ i) (α i) (ζ i) (η i)‖) ≤
          (1 / (3 * Real.sqrt 3)) ^ 2 := by
        calc (∏ i ∈ U1, ‖siteQuartic (τ i) (α i) (ζ i) (η i)‖)
            ≤ ∏ _i ∈ U1, (1 / (3 * Real.sqrt 3) : ℝ) := by
              gcongr with i hi
              have hiT : i ∈ T1 := hU1_sub hi
              simp only [T1, Finset.mem_filter] at hiT
              exact siteQuartic_type1_norm_le (τ i) hiT.2
          _ = (1 / (3 * Real.sqrt 3)) ^ 2 := by
              rw [Finset.prod_const, hU1_card]
      have h27 : (1 / (3 * Real.sqrt 3) : ℝ) ^ 2 = 1 / 27 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc (∏ i ∈ Finset.univ \ U1, ‖siteQuartic (τ i) (α i) (ζ i) (η i)‖) *
            (∏ i ∈ U1, ‖siteQuartic (τ i) (α i) (ζ i) (η i)‖)
          ≤ 1 * (1 / (3 * Real.sqrt 3)) ^ 2 :=
            mul_le_mul hrest hU1_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = 1 / 27 := by rw [one_mul, h27]
    linarith
  · push Not at hT1_ne
    have hbc_zero : ∀ i : Fin (3 + A),
        sympForm1 (pauliSympPair (ζ i)) (pauliSympPair (η i)) = 0 := by
      intro i
      have hnot : i ∉ T1 := by
        rw [Finset.card_eq_zero.mp hT1_ne]; exact Finset.notMem_empty i
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      generalize sympForm1 (pauliSympPair (ζ i)) (pauliSympPair (η i)) = z at hnot ⊢
      fin_cases z <;> first | rfl | exact (hnot rfl).elim
    let g : Fin (3 + A) → ℝ := fun i => (siteQuartic (τ i) (α i) (ζ i) (η i)).re
    have hg_eq : ∀ i : Fin (3 + A),
        siteQuartic (τ i) (α i) (ζ i) (η i) = ((g i : ℝ) : ℂ) := by
      intro i
      have him : (siteQuartic (τ i) (α i) (ζ i) (η i)).im = 0 := by
        by_cases h2 : sympForm1 (pauliSympPair (α i)) (pauliSympPair (ζ i)) = 1 ∨
            sympForm1 (pauliSympPair (α i)) (pauliSympPair (η i)) = 1
        · exact (siteQuartic_type2_real_nonpos (τ i) (hbc_zero i) h2).1
        · push Not at h2
          have hab0 : sympForm1 (pauliSympPair (α i)) (pauliSympPair (ζ i)) = 0 := by
            have h1 := h2.1
            generalize sympForm1 (pauliSympPair (α i)) (pauliSympPair (ζ i)) = z at h1 ⊢
            fin_cases z <;> first | rfl | exact (h1 rfl).elim
          have hac0 : sympForm1 (pauliSympPair (α i)) (pauliSympPair (η i)) = 0 := by
            have h1 := h2.2
            generalize sympForm1 (pauliSympPair (α i)) (pauliSympPair (η i)) = z at h1 ⊢
            fin_cases z <;> first | rfl | exact (h1 rfl).elim
          exact (siteQuartic_type0_real_nonneg (τ i) (hbc_zero i) hab0 hac0).1
      apply Complex.ext
      · simp [g]
      · simp [him]
    have hprod_real : e00 * e10 * e01 * e11 = ∏ i : Fin (3 + A), g i := by
      apply Complex.ofReal_injective
      rw [hquartic_C, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ => hg_eq i
    let S_zeta : Finset (Fin (3 + A)) := Finset.univ.filter fun i =>
      sympForm1 (pauliSympPair (α i)) (pauliSympPair (ζ i)) = 1
    let S_eta : Finset (Fin (3 + A)) := Finset.univ.filter fun i =>
      sympForm1 (pauliSympPair (α i)) (pauliSympPair (η i)) = 1
    let T2 : Finset (Fin (3 + A)) := S_zeta ∪ S_eta
    have hT2_ne1 : T2.card ≠ 1 :=
      card_union_ne_one_of_even
        (even_filter_sympForm1_of_sympForm_zero hsymp_αζ)
        (even_filter_sympForm1_of_sympForm_zero hsymp_αη)
    have hg_nonneg_compl : ∀ i ∈ Finset.univ \ T2, 0 ≤ g i := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, T2, Finset.mem_union,
        S_zeta, S_eta, Finset.mem_filter] at hi
      push Not at hi
      have hab0 : sympForm1 (pauliSympPair (α i)) (pauliSympPair (ζ i)) = 0 := by
        have h1 := hi.1
        generalize sympForm1 (pauliSympPair (α i)) (pauliSympPair (ζ i)) = z at h1 ⊢
        fin_cases z <;> first | rfl | exact (h1 rfl).elim
      have hac0 : sympForm1 (pauliSympPair (α i)) (pauliSympPair (η i)) = 0 := by
        have h1 := hi.2
        generalize sympForm1 (pauliSympPair (α i)) (pauliSympPair (η i)) = z at h1 ⊢
        fin_cases z <;> first | rfl | exact (h1 rfl).elim
      exact (siteQuartic_type0_real_nonneg (τ i) (hbc_zero i) hab0 hac0).2
    have hg_type2 : ∀ i ∈ T2, g i ≤ 0 ∧ |g i| ≤ 1 / 4 := by
      intro i hi
      have h2 : sympForm1 (pauliSympPair (α i)) (pauliSympPair (ζ i)) = 1 ∨
          sympForm1 (pauliSympPair (α i)) (pauliSympPair (η i)) = 1 := by
        simp only [T2, Finset.mem_union, S_zeta, S_eta, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi
        exact hi
      have ht2 := siteQuartic_type2_real_nonpos (τ i) (hbc_zero i) h2
      exact ⟨ht2.2.1, ht2.2.2⟩
    by_cases hT2_lt3 : T2.card < 3
    · have h02 : T2.card = 0 ∨ T2.card = 2 := by omega
      rcases h02 with h0 | h2
      · have hnonneg : 0 ≤ ∏ i : Fin (3 + A), g i := by
          refine Finset.prod_nonneg fun i _ => hg_nonneg_compl i ?_
          rw [Finset.card_eq_zero.mp h0]; simp
        linarith [hprod_real]
      · rcases Finset.card_eq_two.mp h2 with ⟨i₁, i₂, hi12, hT2_eq⟩
        have hsub : T2 ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_sdiff hsub] at hprod_real
        have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ \ T2, g i :=
          Finset.prod_nonneg hg_nonneg_compl
        have hpair_nn : 0 ≤ ∏ i ∈ T2, g i := by
          have hi₁ : i₁ ∈ T2 := by rw [hT2_eq]; simp
          have hi₂ : i₂ ∈ T2 := by rw [hT2_eq]; simp
          rw [hT2_eq, Finset.prod_pair hi12]
          exact mul_nonneg_of_nonpos_of_nonpos (hg_type2 i₁ hi₁).1 (hg_type2 i₂ hi₂).1
        have htot_nn : 0 ≤ (∏ i ∈ Finset.univ \ T2, g i) * (∏ i ∈ T2, g i) :=
          mul_nonneg hrest_nn hpair_nn
        linarith [hprod_real]
    · have hT2_ge3 : 3 ≤ T2.card := by omega
      obtain ⟨U2, hU2_sub, hU2_card⟩ := Finset.exists_subset_card_eq hT2_ge3
      have hU2_univ : U2 ⊆ Finset.univ := Finset.subset_univ _
      have habs_le : |e00 * e10 * e01 * e11| ≤ (1 / 64 : ℝ) := by
        rw [hprod_real, Finset.abs_prod, ← Finset.prod_sdiff hU2_univ]
        have hrest : (∏ i ∈ Finset.univ \ U2, |g i|) ≤ 1 := by
          have h1 : (∏ i ∈ Finset.univ \ U2, |g i|) ≤ ∏ _i ∈ Finset.univ \ U2, (1 : ℝ) := by
            gcongr with i _
            have h := siteQuartic_norm_le_one (τ i) (α i) (ζ i) (η i)
            rw [hg_eq i, Complex.norm_real, Real.norm_eq_abs] at h
            exact h
          simpa using h1
        have hU2_le : (∏ i ∈ U2, |g i|) ≤ (1 / 4 : ℝ) ^ 3 := by
          calc (∏ i ∈ U2, |g i|)
              ≤ ∏ _i ∈ U2, (1 / 4 : ℝ) := by
                gcongr with i hi
                exact (hg_type2 i (hU2_sub hi)).2
            _ = (1 / 4 : ℝ) ^ 3 := by rw [Finset.prod_const, hU2_card]
        calc (∏ i ∈ Finset.univ \ U2, |g i|) * (∏ i ∈ U2, |g i|)
            ≤ 1 * (1 / 4 : ℝ) ^ 3 :=
              mul_le_mul hrest hU2_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
          _ = 1 / 64 := by norm_num
      linarith

/-! ## 4. Uniform `N ≥ 3` Two-Way Trace-Distance Separation Under Unbounded Discarded Ancillas -/

private noncomputable def psi2Fin2 : Fin 2 → ℂ :=
  (singleQubitT * singleQubitH * singleQubitT) *ᵥ plusFin2

private theorem sum_norm_sq_psi2Fin2 : ∑ a : Fin 2, ‖psi2Fin2 a‖ ^ 2 = 1 := by
  have hc2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have hC := congr_arg Complex.ofReal hR
    push_cast at hC ⊢
    exact hC
  have hH_unit : singleQubitH ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hH_sym : singleQubitHᴴ = singleQubitH := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [singleQubitH, Matrix.conjTranspose_apply]
    rw [hH_sym]
    set H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
    change (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) * (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) = 1
    rw [smul_mul_smul_comm, hc2]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_unit : singleQubitT ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    set α : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)
    have hα : α * (starRingEnd ℂ) α = 1 := by
      dsimp [α]
      rw [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
      calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + -Complex.I))
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (1 - Complex.I * Complex.I) := by ring
        _ = 1 := by rw [hc2, Complex.I_mul_I]; norm_num
    change !![(1 : ℂ), 0; 0, α] * (!![(1 : ℂ), 0; 0, α])ᴴ = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hα]
  have hTHT_unit : singleQubitT * singleQubitH * singleQubitT ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hT_unit hH_unit) hT_unit
  unfold psi2Fin2
  rw [sum_norm_sq_unitary_mulVec hTHT_unit plusFin2]
  simp only [plusFin2, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem sum_norm_sq_psi2Vec : ∑ x : QubitBasis 1, ‖psi2Vec x‖ ^ 2 = 1 := by
  let e1 : Fin 2 ≃ QubitBasis 1 :=
    { toFun := fun a _ => decide (a = 1)
      invFun := fun x => bitToFin2 (x 0)
      left_inv := fun a => by fin_cases a <;> rfl
      right_inv := fun x => by
        funext i; fin_cases i
        cases h : x 0 <;> simp [h, bitToFin2] }
  rw [← e1.sum_comp]
  have heq : ∀ a : Fin 2, psi2Vec (e1 a) = psi2Fin2 a := by
    intro a; fin_cases a <;> rfl
  simp_rw [heq]
  exact sum_norm_sq_psi2Fin2

private theorem partialTraceAncillaMat_zero (N : ℕ)
    (M : Matrix (QubitBasis (N + 0)) (QubitBasis (N + 0)) ℂ) :
    partialTraceAncillaMat N 0 M = M := by
  ext x y
  simp only [partialTraceAncillaMat, partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply]
  have huniq : (Finset.univ : Finset (QubitBasis 0)) = {allZeroBasis 0} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext j; exact Fin.elim0 j
  rw [huniq, Finset.sum_singleton]
  have hx : splitBasis N 0 (x, allZeroBasis 0) = x := by
    funext i; simp [splitBasis]
  have hy : splitBasis N 0 (y, allZeroBasis 0) = y := by
    funext i; simp [splitBasis]
  rw [hx, hy]

private def castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂) : QubitBasis M₁ ≃ QubitBasis M₂ where
  toFun x i := x (i.cast h.symm)
  invFun y j := y (j.cast h)
  left_inv _ := by funext _; rfl
  right_inv _ := by funext _; rfl

private theorem isCliffordUnitary_submatrix_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    {U : Matrix (QubitBasis M₂) (QubitBasis M₂) ℂ} (hU : IsCliffordUnitary M₂ U) :
    IsCliffordUnitary M₁ (U.submatrix (castBasis h) (castBasis h)) := by
  subst h; exact hU

private theorem isDiagonalUnitary_submatrix_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    {Φ : Matrix (QubitBasis M₂) (QubitBasis M₂) ℂ} (hΦ : IsDiagonalUnitary M₂ Φ) :
    IsDiagonalUnitary M₁ (Φ.submatrix (castBasis h) (castBasis h)) := by
  subst h; exact hΦ

private theorem isStabilizerVec_comp_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    {S₀ : QubitBasis M₂ → ℂ} (hS₀ : IsStabilizerVec M₂ S₀) :
    IsStabilizerVec M₁ (S₀ ∘ castBasis h) := by
  subst h; exact hS₀

private theorem pureProjMat_comp_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (ψ : QubitBasis M₂ → ℂ) :
    (pureProjMat ψ).submatrix (castBasis h) (castBasis h) = pureProjMat (ψ ∘ castBasis h) := by
  subst h; rfl

private theorem tensorProductSingleQubitMat_submatrix_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (τ : Fin M₂ → DensityMatrix (Fin 2)) :
    (tensorProductSingleQubitMat τ).submatrix (castBasis h) (castBasis h) =
      tensorProductSingleQubitMat (fun i => τ (i.cast h)) := by
  subst h; rfl

private theorem submatrix_mul_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (A B : Matrix (QubitBasis M₂) (QubitBasis M₂) ℂ) :
    (A * B).submatrix (castBasis h) (castBasis h) =
      A.submatrix (castBasis h) (castBasis h) * B.submatrix (castBasis h) (castBasis h) := by
  subst h; rfl

private theorem submatrix_conjTranspose_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (A : Matrix (QubitBasis M₂) (QubitBasis M₂) ℂ) :
    (Aᴴ).submatrix (castBasis h) (castBasis h) =
      (A.submatrix (castBasis h) (castBasis h))ᴴ := by
  subst h; rfl

private theorem pauliString_submatrix_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (p : Fin M₂ → Fin 4) :
    (pauliString p).submatrix (castBasis h) (castBasis h) =
      pauliString (fun i => p (i.cast h)) := by
  subst h; rfl

private theorem trace_submatrix_castBasis {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (A : Matrix (QubitBasis M₂) (QubitBasis M₂) ℂ) :
    (A.submatrix (castBasis h) (castBasis h)).trace = A.trace := by
  subst h; rfl

private theorem partialTraceAncillaMat_iter (k m A : ℕ)
    (M : Matrix (QubitBasis ((k + m) + A)) (QubitBasis ((k + m) + A)) ℂ) :
    partialTraceAncillaMat k m (partialTraceAncillaMat (k + m) A M) =
      partialTraceAncillaMat k (m + A)
        (M.submatrix (castBasis (Nat.add_assoc k m A).symm)
          (castBasis (Nat.add_assoc k m A).symm)) := by
  set h : k + (m + A) = (k + m) + A := (Nat.add_assoc k m A).symm
  apply eq_of_trace_mul_pauliString_eq
  intro p
  rw [trace_partialTraceAncillaMat_mul_pauliString,
    trace_partialTraceAncillaMat_mul_pauliString,
    trace_partialTraceAncillaMat_mul_pauliString]
  have hpad : padPauli k (m + A) p =
      fun i : Fin (k + (m + A)) => padPauli (k + m) A (padPauli k m p) (i.cast h) := by
    funext i
    unfold padPauli
    by_cases hik : i.1 < k
    · have hikm : i.1 < k + m := by omega
      simp [hik, hikm]
    · by_cases hikm : i.1 < k + m
      · simp [hik, hikm]
      · simp [hik, hikm]
  rw [hpad, ← pauliString_submatrix_castBasis h, ← submatrix_mul_castBasis h,
    trace_submatrix_castBasis h]

private def marginalSystem (k m : ℕ) (ρ : DensityMatrix (QubitBasis (k + m))) :
    DensityMatrix (QubitBasis k) where
  mat := partialTraceAncillaMat k m ρ.mat
  posSemidef := posSemidef_partialTraceRight (ρ.posSemidef.submatrix (splitBasis k m))
  trace_one := by
    unfold partialTraceAncillaMat
    rw [trace_partialTraceRight]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [(splitBasis k m).sum_comp (fun x => ρ.mat x x)]
    exact ρ.trace_one

private theorem marginalSystem_mem_singleQubitMagicInjected (k m A : ℕ)
    {ρ : DensityMatrix (QubitBasis (k + m))}
    (hρ : ρ ∈ SingleQubitMagicInjectedStates (k + m) A) :
    marginalSystem k m ρ ∈ SingleQubitMagicInjectedStates k (m + A) := by
  rcases hρ with ⟨τ, C_top, hC_top, hmat⟩
  set h : k + (m + A) = (k + m) + A := (Nat.add_assoc k m A).symm
  refine ⟨fun i => τ (i.cast h), C_top.submatrix (castBasis h) (castBasis h),
    isCliffordUnitary_submatrix_castBasis h hC_top, ?_⟩
  change partialTraceAncillaMat k m ρ.mat = _
  rw [hmat, partialTraceAncillaMat_iter, submatrix_mul_castBasis, submatrix_mul_castBasis,
    submatrix_conjTranspose_castBasis, tensorProductSingleQubitMat_submatrix_castBasis]

private theorem marginalSystem_mem_oneSandwichDiag (k m A : ℕ)
    {ρ : DensityMatrix (QubitBasis (k + m))}
    (hρ : ρ ∈ OneSandwichDiagStates (k + m) A) :
    marginalSystem k m ρ ∈ OneSandwichDiagStates k (m + A) := by
  rcases hρ with ⟨S₀, Φ, C₁, hS₀, hΦ, hC₁, hmat⟩
  set h : k + (m + A) = (k + m) + A := (Nat.add_assoc k m A).symm
  refine ⟨S₀ ∘ castBasis h, Φ.submatrix (castBasis h) (castBasis h),
    C₁.submatrix (castBasis h) (castBasis h),
    isStabilizerVec_comp_castBasis h hS₀,
    isDiagonalUnitary_submatrix_castBasis h hΦ,
    isCliffordUnitary_submatrix_castBasis h hC₁, ?_⟩
  change partialTraceAncillaMat k m ρ.mat = _
  rw [hmat, partialTraceAncillaMat_iter, submatrix_mul_castBasis, submatrix_mul_castBasis,
    submatrix_mul_castBasis, submatrix_conjTranspose_castBasis, submatrix_mul_castBasis,
    pureProjMat_comp_castBasis]

private theorem liftSystemMat_conjTranspose (k m : ℕ)
    (H : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (liftSystemMat k m H)ᴴ = liftSystemMat k m Hᴴ := by
  simp [liftSystemMat, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

private theorem liftSystemMat_mul (k m : ℕ)
    (A B : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    liftSystemMat k m A * liftSystemMat k m B = liftSystemMat k m (A * B) := by
  ext u v
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (splitBasis k m).surjective u
  obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (splitBasis k m).surjective v
  simp only [Matrix.mul_apply, liftSystemMat, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [← (splitBasis k m).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  by_cases hxz : x₂ = z₂
  · subst hxz
    trans ∑ y₁ : QubitBasis k, A x₁ y₁ * B y₁ z₁
    · refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · simp
      · intro y₂ _ hy₂; simp [hy₂.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [↓reduceIte, mul_one]
  · simp only [hxz, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
    by_cases hy : x₂ = y₂
    · subst hy; simp [hxz]
    · simp [hy]

private theorem one_sub_marginal_overlap_le_traceDistance (k m : ℕ)
    {φ : QubitBasis k → ℂ} (hφ : ∑ x : QubitBasis k, ‖φ x‖ ^ 2 = 1)
    (σ ρ : DensityMatrix (QubitBasis (k + m)))
    (hσ : partialTraceAncillaMat k m σ.mat = pureProjMat φ) :
    1 - ((marginalSystem k m ρ).mat * pureProjMat φ).trace.re ≤ traceDistance σ ρ := by
  have hP_herm : (pureProjMat φ)ᴴ = pureProjMat φ := pureProjMat_conjTranspose φ
  have hP_idem : pureProjMat φ * pureProjMat φ = pureProjMat φ := by
    ext x y
    simp only [Matrix.mul_apply, pureProjMat_apply]
    have h1 : (∑ z : QubitBasis k, φ x * star (φ z) * (φ z * star (φ y))) =
        φ x * (∑ z : QubitBasis k, star (φ z) * φ z) * star (φ y) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    have hsum1 : (∑ z : QubitBasis k, star (φ z) * φ z) = 1 := by
      have hc := congr_arg Complex.ofReal hφ
      push_cast at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun z _ => ?_
      simpa using complex_star_mul_eq_norm_sq (φ z)
    rw [h1, hsum1, mul_one]
  set P : Matrix (QubitBasis (k + m)) (QubitBasis (k + m)) ℂ :=
    liftSystemMat k m (pureProjMat φ)
  have hP_lift_herm : Pᴴ = P := by
    dsimp [P]; rw [liftSystemMat_conjTranspose, hP_herm]
  have hP_lift_idem : P * P = P := by
    dsimp [P]; rw [liftSystemMat_mul, hP_idem]
  have hP_pos : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP_lift_herm, hP_lift_idem] at h
  have h1P_pos : (1 - P).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self
      ((1 : Matrix (QubitBasis (k + m)) (QubitBasis (k + m)) ℂ) - P)
    have heq : ((1 : Matrix (QubitBasis (k + m)) (QubitBasis (k + m)) ℂ) - P)ᴴ *
        ((1 : Matrix (QubitBasis (k + m)) (QubitBasis (k + m)) ℂ) - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_lift_herm,
        sub_mul, one_mul, mul_sub, mul_one, hP_lift_idem, sub_self, sub_zero]
    rwa [heq] at h
  have hbound := re_hsInner_effect_sub_le_traceDistance σ ρ ⟨hP_pos, h1P_pos⟩
  have hhs : hsInner P (σ.mat - ρ.mat) =
      1 - ((marginalSystem k m ρ).mat * pureProjMat φ).trace := by
    unfold hsInner
    rw [hP_lift_herm, Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub]
    dsimp [P, marginalSystem]
    rw [← trace_partialTraceAncillaMat_mul, ← trace_partialTraceAncillaMat_mul, hσ, hP_idem]
    have htr1 : (pureProjMat φ).trace = 1 := (DensityMatrix.pureVec hφ).trace_one
    rw [htr1]
  have hre := congr_arg Complex.re hhs
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith

private def padZeroAncillaVec (k m : ℕ) (φ : QubitBasis k → ℂ) : QubitBasis (k + m) → ℂ :=
  fun u =>
    if ((splitBasis k m).symm u).2 = allZeroBasis m then φ ((splitBasis k m).symm u).1 else 0

private theorem sum_norm_sq_padZeroAncillaVec (k m : ℕ) {φ : QubitBasis k → ℂ}
    (hφ : ∑ x : QubitBasis k, ‖φ x‖ ^ 2 = 1) :
    ∑ u : QubitBasis (k + m), ‖padZeroAncillaVec k m φ u‖ ^ 2 = 1 := by
  rw [← (splitBasis k m).sum_comp]
  simp only [padZeroAncillaVec, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hinner : ∀ x : QubitBasis k,
      (∑ z : QubitBasis m, ‖if z = allZeroBasis m then φ x else 0‖ ^ 2) = ‖φ x‖ ^ 2 := by
    intro x
    rw [Finset.sum_eq_single (allZeroBasis m)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  exact hφ

private theorem partialTraceAncillaMat_padZeroAncillaVec (k m : ℕ) (φ : QubitBasis k → ℂ) :
    partialTraceAncillaMat k m (pureProjMat (padZeroAncillaVec k m φ)) = pureProjMat φ := by
  ext x₁ y₁
  simp only [partialTraceAncillaMat, partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply,
    pureProjMat_apply, padZeroAncillaVec, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (allZeroBasis m)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem prod_if_eq_false_eq_allZeroBasis (m : ℕ) (z : QubitBasis m) :
    (∏ j : Fin m, (if z j = false then (1 : ℂ) else 0)) =
      if z = allZeroBasis m then 1 else 0 := by
  by_cases hz : z = allZeroBasis m
  · subst hz
    simp [allZeroBasis]
  · have hex : ∃ j : Fin m, z j ≠ false := by
      by_contra hall
      push Not at hall
      exact hz (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    simp only [hz, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private theorem exists_sigma_diag_ccz_separation {N : ℕ} (hN : 3 ≤ N) :
    ∃ σ_diag ∈ OneSandwichDiagStates N 0,
      ∀ (A : ℕ), ∀ ρ_inj ∈ SingleQubitMagicInjectedStates N A,
        deltaCcz ≤ traceDistance σ_diag ρ_inj := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  let σ_diag : DensityMatrix (QubitBasis (3 + m)) :=
    DensityMatrix.pureVec (sum_norm_sq_padZeroAncillaVec 3 m sum_norm_sq_cczPlusVec)
  have hmem : σ_diag ∈ OneSandwichDiagStates (3 + m) 0 := by
    let q0 : Fin (3 + m) := ⟨0, by omega⟩
    let q1 : Fin (3 + m) := ⟨1, by omega⟩
    let q2 : Fin (3 + m) := ⟨2, by omega⟩
    let C₀ : Matrix (QubitBasis (3 + m)) (QubitBasis (3 + m)) ℂ :=
      embedSingleGate q0 singleQubitH *
        (embedSingleGate q1 singleQubitH * embedSingleGate q2 singleQubitH)
    have hC₀ : IsCliffordUnitary (3 + m) C₀ :=
      isCliffordUnitary_mul (isCliffordUnitary_embedSingleH q0)
        (isCliffordUnitary_mul (isCliffordUnitary_embedSingleH q1)
          (isCliffordUnitary_embedSingleH q2))
    let S₀ : QubitBasis (3 + m) → ℂ := fun u => C₀ u (allZeroBasis (3 + m))
    let θ : QubitBasis (3 + m) → ℝ := fun u =>
      if u q0 && u q1 && u q2 then Real.pi else 0
    let Φ : Matrix (QubitBasis (3 + m)) (QubitBasis (3 + m)) ℂ :=
      Matrix.diagonal fun u => Complex.exp ((θ u : ℂ) * Complex.I)
    refine ⟨S₀, Φ, 1, ⟨C₀, hC₀, rfl⟩, ⟨θ, rfl⟩, isCliffordUnitary_one (3 + m), ?_⟩
    rw [partialTraceAncillaMat_zero, Matrix.one_mul, mul_pureProjMat_conjTranspose]
    change pureProjMat (padZeroAncillaVec 3 m cczPlusVec) = pureProjMat (Φ *ᵥ S₀)
    congr 1
    funext u
    let G : Fin (3 + m) → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
      (if i = q0 then singleQubitH else 1) *
        ((if i = q1 then singleQubitH else 1) * (if i = q2 then singleQubitH else 1))
    have hC₀_kron : C₀ = kronSingleMat G := by
      change kronSingleMat (fun i => if i = q0 then singleQubitH else 1) *
          (kronSingleMat (fun i => if i = q1 then singleQubitH else 1) *
            kronSingleMat (fun i => if i = q2 then singleQubitH else 1)) = _
      rw [kronSingleMat_mul, kronSingleMat_mul]
    have hS₀_val : S₀ u =
        ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) *
          (if ((splitBasis 3 m).symm u).2 = allZeroBasis m then (1 : ℂ) else 0) := by
      dsimp [S₀]
      rw [hC₀_kron]
      have hG_app : kronSingleMat G u (allZeroBasis (3 + m)) =
          ∏ i : Fin (3 + m), G i (bitToFin2 (u i)) 0 := rfl
      rw [hG_app, ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
      have hq01 : q0 ≠ q1 := by simp [q0, q1, Fin.ext_iff]
      have hq02 : q0 ≠ q2 := by simp [q0, q2, Fin.ext_iff]
      have hq12 : q1 ≠ q2 := by simp [q1, q2, Fin.ext_iff]
      have hL : (∏ i : Fin 3,
          G (finSumFinEquiv (Sum.inl i))
            (bitToFin2 (u (finSumFinEquiv (Sum.inl i)))) 0) =
          ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
        have hcol : ∀ b : Bool, singleQubitH (bitToFin2 b) 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
          intro b; cases b <;> simp [singleQubitH, bitToFin2]
        have h0 : G (finSumFinEquiv (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m))
            (bitToFin2 (u (finSumFinEquiv (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)))) 0 =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
          have heq0 : finSumFinEquiv (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m) = q0 := by ext; rfl
          rw [heq0]
          dsimp [G]
          simp only [hq01, hq02, ↓reduceIte, Matrix.mul_one]
          exact hcol _
        have h1 : G (finSumFinEquiv (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m))
            (bitToFin2 (u (finSumFinEquiv (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)))) 0 =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
          have heq1 : finSumFinEquiv (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m) = q1 := by ext; rfl
          rw [heq1]
          dsimp [G]
          simp only [Ne.symm hq01, hq12, ↓reduceIte, Matrix.one_mul, Matrix.mul_one]
          exact hcol _
        have h2 : G (finSumFinEquiv (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m))
            (bitToFin2 (u (finSumFinEquiv (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)))) 0 =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
          have heq2 : finSumFinEquiv (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m) = q2 := by ext; rfl
          rw [heq2]
          dsimp [G]
          simp only [Ne.symm hq02, Ne.symm hq12, ↓reduceIte, Matrix.one_mul]
          exact hcol _
        rw [Fin.prod_univ_three, h0, h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
        rw [hsq]
        ring
      have hR : (∏ j : Fin m,
          G (finSumFinEquiv (Sum.inr j))
            (bitToFin2 (u (finSumFinEquiv (Sum.inr j)))) 0) =
          if ((splitBasis 3 m).symm u).2 = allZeroBasis m then 1 else 0 := by
        have hterm : ∀ j : Fin m,
            G (finSumFinEquiv (Sum.inr j))
              (bitToFin2 (u (finSumFinEquiv (Sum.inr j)))) 0 =
            if ((splitBasis 3 m).symm u).2 j = false then (1 : ℂ) else 0 := by
          intro j
          have h0 : finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m) ≠ q0 := by
            simp [q0, Fin.ext_iff]
          have h1 : finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m) ≠ q1 := by
            simp [q1, Fin.ext_iff]; omega
          have h2 : finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m) ≠ q2 := by
            simp [q2, Fin.ext_iff]; omega
          have hGj : G (finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m)) = 1 := by
            change (if finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m) = q0 then singleQubitH else 1) *
              ((if finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m) = q1 then singleQubitH else 1) *
                (if finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m) = q2 then singleQubitH else 1)) = 1
            simp only [h0, h1, h2, ↓reduceIte, Matrix.mul_one]
          rw [hGj]
          have heq : u (finSumFinEquiv (Sum.inr j : Fin 3 ⊕ Fin m)) =
              ((splitBasis 3 m).symm u).2 j := rfl
          rw [heq]
          cases ((splitBasis 3 m).symm u).2 j <;> rfl
        simp_rw [hterm]
        exact prod_if_eq_false_eq_allZeroBasis m ((splitBasis 3 m).symm u).2
      rw [hL, hR]
    have hΦ_val : (Φ *ᵥ S₀) u =
        (if u q0 && u q1 && u q2 then (-1 : ℂ) else 1) * S₀ u := by
      simp only [Φ, Matrix.mulVec_diagonal, θ]
      by_cases hb : (u q0 && u q1 && u q2) = true
      · simp [hb, Complex.exp_pi_mul_I]
      · simp [hb]
    rw [hΦ_val, hS₀_val]
    unfold padZeroAncillaVec cczPlusVec
    have hb0 : ((splitBasis 3 m).symm u).1 0 = u q0 := rfl
    have hb1 : ((splitBasis 3 m).symm u).1 1 = u q1 := rfl
    have hb2 : ((splitBasis 3 m).symm u).1 2 = u q2 := rfl
    rw [hb0, hb1, hb2]
    by_cases hz : ((splitBasis 3 m).symm u).2 = allZeroBasis m <;>
      by_cases hb : (u q0 && u q1 && u q2) = true <;> simp [hz, hb]
  refine ⟨σ_diag, hmem, fun A ρ_inj hρ_inj => ?_⟩
  have hmarg_mem : marginalSystem 3 m ρ_inj ∈ SingleQubitMagicInjectedStates 3 (m + A) :=
    marginalSystem_mem_singleQubitMagicInjected 3 m A hρ_inj
  have hceil := ccz_reverse_magic_ceiling (m + A) (marginalSystem 3 m ρ_inj) hmarg_mem
  have htd := one_sub_marginal_overlap_le_traceDistance 3 m sum_norm_sq_cczPlusVec σ_diag ρ_inj
    (partialTraceAncillaMat_padZeroAncillaVec 3 m cczPlusVec)
  linarith

private theorem exists_sigma_inj_psi2_separation
    (h_psi2 : ∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates 1 A,
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (8 + 5 * Real.sqrt 2) / 16)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ σ_inj ∈ SingleQubitMagicInjectedStates N 0,
      ∀ (A : ℕ), ∀ ρ_diag ∈ OneSandwichDiagStates N A,
        deltaPsi2 ≤ traceDistance σ_inj ρ_diag := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  let σ_inj : DensityMatrix (QubitBasis (1 + m)) :=
    DensityMatrix.pureVec (sum_norm_sq_padZeroAncillaVec 1 m sum_norm_sq_psi2Vec)
  have hket0 : ∑ a : Fin 2, ‖(![1, 0] : Fin 2 → ℂ) a‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_two]
  have hmem : σ_inj ∈ SingleQubitMagicInjectedStates (1 + m) 0 := by
    let τ : Fin (1 + m) → DensityMatrix (Fin 2) := fun i =>
      if i.1 = 0 then DensityMatrix.pureVec sum_norm_sq_psi2Fin2
      else DensityMatrix.pureVec hket0
    refine ⟨τ, 1, isCliffordUnitary_one (1 + m), ?_⟩
    rw [partialTraceAncillaMat_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    change pureProjMat (padZeroAncillaVec 1 m psi2Vec) = tensorProductSingleQubitMat τ
    ext u v
    simp only [tensorProductSingleQubitMat, Matrix.of_apply, pureProjMat_apply, padZeroAncillaVec]
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    have hL : (∏ i : Fin 1,
        (τ (finSumFinEquiv (Sum.inl i))).mat
          (bitToFin2 (u (finSumFinEquiv (Sum.inl i))))
          (bitToFin2 (v (finSumFinEquiv (Sum.inl i))))) =
        psi2Vec ((splitBasis 1 m).symm u).1 * star (psi2Vec ((splitBasis 1 m).symm v).1) := by
      rw [Fin.prod_univ_one]
      have h0 : (finSumFinEquiv (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin m)).1 = 0 := rfl
      simp only [τ, h0, ↓reduceIte, DensityMatrix.pureVec, Matrix.vecMulVec_apply, Pi.star_apply]
      rfl
    have hR : (∏ j : Fin m,
        (τ (finSumFinEquiv (Sum.inr j))).mat
          (bitToFin2 (u (finSumFinEquiv (Sum.inr j))))
          (bitToFin2 (v (finSumFinEquiv (Sum.inr j))))) =
        (if ((splitBasis 1 m).symm u).2 = allZeroBasis m then (1 : ℂ) else 0) *
          (if ((splitBasis 1 m).symm v).2 = allZeroBasis m then (1 : ℂ) else 0) := by
      have hterm : ∀ j : Fin m,
          (τ (finSumFinEquiv (Sum.inr j))).mat
            (bitToFin2 (u (finSumFinEquiv (Sum.inr j))))
            (bitToFin2 (v (finSumFinEquiv (Sum.inr j)))) =
          (if ((splitBasis 1 m).symm u).2 j = false then (1 : ℂ) else 0) *
            (if ((splitBasis 1 m).symm v).2 j = false then (1 : ℂ) else 0) := by
        intro j
        have hne : (finSumFinEquiv (Sum.inr j : Fin 1 ⊕ Fin m)).1 ≠ 0 := by
          change 1 + j.1 ≠ 0; omega
        simp only [τ, hne, ↓reduceIte, DensityMatrix.pureVec, Matrix.vecMulVec_apply,
          Pi.star_apply]
        have hu : u (finSumFinEquiv (Sum.inr j : Fin 1 ⊕ Fin m)) =
            ((splitBasis 1 m).symm u).2 j := rfl
        have hv : v (finSumFinEquiv (Sum.inr j : Fin 1 ⊕ Fin m)) =
            ((splitBasis 1 m).symm v).2 j := rfl
        rw [hu, hv]
        cases ((splitBasis 1 m).symm u).2 j <;> cases ((splitBasis 1 m).symm v).2 j <;>
          simp [bitToFin2]
      simp_rw [hterm, Finset.prod_mul_distrib,
        prod_if_eq_false_eq_allZeroBasis m ((splitBasis 1 m).symm u).2,
        prod_if_eq_false_eq_allZeroBasis m ((splitBasis 1 m).symm v).2]
    rw [hL, hR]
    by_cases hu : ((splitBasis 1 m).symm u).2 = allZeroBasis m <;>
      by_cases hv : ((splitBasis 1 m).symm v).2 = allZeroBasis m <;> simp [hu, hv]
  refine ⟨σ_inj, hmem, fun A ρ_diag hρ_diag => ?_⟩
  have hmarg_mem : marginalSystem 1 m ρ_diag ∈ OneSandwichDiagStates 1 (m + A) :=
    marginalSystem_mem_oneSandwichDiag 1 m A hρ_diag
  have hceil := h_psi2 (m + A) (marginalSystem 1 m ρ_diag) hmarg_mem
  have htd := one_sub_marginal_overlap_le_traceDistance 1 m sum_norm_sq_psi2Vec σ_inj ρ_diag
    (partialTraceAncillaMat_padZeroAncillaVec 1 m psi2Vec)
  have hgap : 1 - (8 + 5 * Real.sqrt 2) / 16 = deltaPsi2 := by
    unfold deltaPsi2; ring
  linarith

theorem prove_unboundedAncillaMagicInjectionAndTwoWaySeparation
    (h_psi2 : ∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates 1 A,
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (8 + 5 * Real.sqrt 2) / 16) :
    Claim.unboundedAncillaMagicInjectionAndTwoWaySeparation := by
  refine ⟨deltaCcz_pos, deltaPsi2_pos, ccz_reverse_magic_ceiling, fun N hN => ?_⟩
  rcases exists_sigma_diag_ccz_separation hN with ⟨σ_diag, hσ_diag, hsep_diag⟩
  rcases exists_sigma_inj_psi2_separation h_psi2 (by omega : 1 ≤ N) with
    ⟨σ_inj, hσ_inj, hsep_inj⟩
  exact ⟨σ_diag, hσ_diag, σ_inj, hσ_inj, hsep_diag, hsep_inj⟩

end TruthMines.Results.UnboundedAncillaMagicHamiltonians
