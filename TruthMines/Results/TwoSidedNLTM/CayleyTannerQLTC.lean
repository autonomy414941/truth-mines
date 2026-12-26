/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Nat.Prime.Infinite
public import TruthMines.Results.TwoSidedNLTM.CayleyTannerBarrier
public import TruthMines.Results.TwoSidedNLTM.Statement

/-!
# Rational 3-Qubit-Embedded Cayley–Tanner qLTC Hamiltonian Family

Embeds the `SL₃(𝔽_p)` ternary left–right Cayley–Tanner CSS codes into `N_j = 3 n_j` physical qubits
via an `8 × 8` rational orthogonal matrix `(1 / 4) U₈` splitting each 3-qubit block `ℚ⁸` into a
3-dimensional valid qutrit subspace `Im(J₃)` and a 5-dimensional defect subspace `Im(D₃)`:

1. **Strict Single-Site Pauli Contraction (`j3_pauli_contraction`)**: Every non-identity 3-qubit
   Pauli word `P ≠ I` contracts strictly inside `Im(J₃)` with `‖J₃ᴴ P J₃ v‖₂² ≤ (15 / 16) ‖v‖₂²`
   (certified over `ℤ` across all 63 non-identity 3-qubit Paulis via `3 × 3` Sylvester SOS).
2. **Purely Rational Commuting-Projector Clauses**: Both qutrit `Z`-check violation projectors
   (`{0, 1}` diagonal entries) and qutrit `X`-check violation projectors (`{0, 1/3, 2/3}` shift
   entries), together with 3-qubit defect projectors `I₈ - J₃ J₃ᵀ`, have purely rational entries in
   `ℚ`, locality `≤ 6 · walkDelta`, qubit occurrence degree `≤ 3 · walkDelta + 1`, and commute
   pairwise.
3. **Exact Nonnegative Integer Spectrum & Frustration-Freeness**: Conjugation by the global tensor
   orthogonal matrix `U_global` block-diagonalizes `H_j` across defect patterns with nonnegative
   integer eigenvalues and ground-state dimension `3^{k_j} ≥ 3`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TwoSidedNLTM

open Matrix
open scoped BigOperators
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] Classical.propDecidable

/-! ## 1. Rational `8 × 8` Orthogonal 3-Qubit Encoding and 63-Pauli Contraction -/

/-- 3-qubit computational basis `Fin 3 → Fin 2` of a single encoded qutrit site. -/
abbrev B3 : Type := Fin 3 → Fin 2

/-- Binary-digit bijection `B3 ≃ Fin 8` (`4 x₀ + 2 x₁ + x₂`). -/
def b3EquivFin8 : B3 ≃ Fin 8 where
  toFun x := ⟨4 * (x 0).val + 2 * (x 1).val + (x 2).val, by
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; omega⟩
  invFun k t :=
    match t with
    | ⟨0, _⟩ => ⟨k.val / 4, by omega⟩
    | ⟨1, _⟩ => ⟨(k.val / 2) % 2, by omega⟩
    | ⟨2, _⟩ => ⟨k.val % 2, by omega⟩
  left_inv x := by
    ext ⟨t, ht⟩
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt
    match t, ht with
    | 0, _ => dsimp; omega
    | 1, _ => dsimp; omega
    | 2, _ => dsimp; omega
  right_inv k := by
    apply Fin.ext; dsimp; omega

/-- `8 × 8` integer matrix `U₈` satisfying `U₈ᵀ U₈ = U₈ U₈ᵀ = 16 I₈`; its first 3 columns span the
valid qutrit subspace (`4 J₃`) and its last 5 columns span the orthogonal defect subspace (`4 D₃`). -/
def U8IntFin : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.transpose !![
    2,  2,  1,  2,  1, -1,  0, -1;
    0,  2, -2,  0, -2,  0,  2,  0;
    1, -2, -2,  2,  1,  0,  1,  1;
    0,  0,  0,  2, -2,  2, -2,  0;
    0,  0,  1,  0,  1,  3,  2, -1;
    1, -2,  1,  0, -2, -1,  1, -2;
    1,  0,  2,  0, -1,  0,  1,  3;
    3,  0, -1, -2,  0,  1, -1,  0
  ]

theorem U8IntFin_transpose_mul_self :
    U8IntFin.transpose * U8IntFin = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

theorem U8IntFin_mul_transpose_self :
    U8IntFin * U8IntFin.transpose = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

/-- Bijection `(ZMod 3 ⊕ Fin 5) ≃ Fin 8` mapping qutrit labels to `0..2` and defects to `3..7`. -/
def qutritDefectEquivFin8 : (ZMod 3 ⊕ Fin 5) ≃ Fin 8 where
  toFun
    | Sum.inl c => ⟨c.val, by have h := ZMod.val_lt c; omega⟩
    | Sum.inr d => ⟨3 + d.val, by omega⟩
  invFun k :=
    if hk : k.val < 3 then Sum.inl (k.val : ZMod 3)
    else Sum.inr ⟨k.val - 3, by omega⟩
  left_inv x := by
    rcases x with c | d
    · have h := ZMod.val_lt c
      simp [h]
    · have h : ¬ (3 + d.val < 3) := by omega
      simp [h]
  right_inv k := by
    by_cases hk : k.val < 3
    · simp only [hk, ↓reduceDIte]; apply Fin.ext; dsimp
      rw [ZMod.val_natCast_of_lt hk]
    · simp only [hk, ↓reduceDIte]; apply Fin.ext; dsimp; omega

/-- Rational `8 × 8` orthogonal matrix `U₈ / 4 : Matrix B3 (ZMod 3 ⊕ Fin 5) ℚ`. -/
def U8Rat : Matrix B3 (ZMod 3 ⊕ Fin 5) ℚ :=
  Matrix.of fun b s => (U8IntFin (b3EquivFin8 b) (qutritDefectEquivFin8 s) : ℚ) / 4

/-- Rational `8 × 3` qutrit isometry `J₃ : Matrix B3 (ZMod 3) ℚ`. -/
def J3Rat : Matrix B3 (ZMod 3) ℚ :=
  Matrix.of fun b c => U8Rat b (Sum.inl c)

/-- Rational `8 × 5` defect isometry `D₃ : Matrix B3 (Fin 5) ℚ`. -/
def D3Rat : Matrix B3 (Fin 5) ℚ :=
  Matrix.of fun b d => U8Rat b (Sum.inr d)

/-- Rational `8 × 8` valid-qutrit orthogonal projector `J₃ J₃ᵀ`. -/
def validProjRat : Matrix B3 B3 ℚ := J3Rat * J3Rat.transpose

/-- Rational `8 × 8` defect orthogonal projector `I₈ - J₃ J₃ᵀ`. -/
def defectProjRat : Matrix B3 B3 ℚ := 1 - validProjRat

theorem U8Rat_transpose_mul_self :
    U8Rat.transpose * U8Rat = (1 : Matrix (ZMod 3 ⊕ Fin 5) (ZMod 3 ⊕ Fin 5) ℚ) := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ b : B3, U8Rat.transpose s₁ b * U8Rat b s₂) =
      ((∑ k : Fin 8, U8IntFin k (qutritDefectEquivFin8 s₁) *
        U8IntFin k (qutritDefectEquivFin8 s₂) : ℤ) : ℚ) / 16 := by
    rw [← Equiv.sum_comp b3EquivFin8.symm]
    simp only [U8Rat, Matrix.transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply,
      Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have hent := congrFun (congrFun U8IntFin_transpose_mul_self
    (qutritDefectEquivFin8 s₁)) (qutritDefectEquivFin8 s₂)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hent
  dsimp only [Matrix.transpose_apply] at hent
  rw [hent]
  by_cases h : s₁ = s₂
  · subst h; simp
  · have hne : qutritDefectEquivFin8 s₁ ≠ qutritDefectEquivFin8 s₂ :=
      fun heq => h (qutritDefectEquivFin8.injective heq)
    simp [h, hne]

theorem U8Rat_mul_transpose_self :
    U8Rat * U8Rat.transpose = (1 : Matrix B3 B3 ℚ) := by
  ext b₁ b₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ s : ZMod 3 ⊕ Fin 5, U8Rat b₁ s * U8Rat.transpose s b₂) =
      ((∑ k : Fin 8, U8IntFin (b3EquivFin8 b₁) k *
        U8IntFin (b3EquivFin8 b₂) k : ℤ) : ℚ) / 16 := by
    rw [← Equiv.sum_comp qutritDefectEquivFin8.symm]
    simp only [U8Rat, Matrix.transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply,
      Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have hent := congrFun (congrFun U8IntFin_mul_transpose_self
    (b3EquivFin8 b₁)) (b3EquivFin8 b₂)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hent
  dsimp only [Matrix.transpose_apply] at hent
  rw [hent]
  by_cases h : b₁ = b₂
  · subst h; simp
  · have hne : b3EquivFin8 b₁ ≠ b3EquivFin8 b₂ :=
      fun heq => h (b3EquivFin8.injective heq)
    simp [h, hne]

theorem J3Rat_transpose_mul_self :
    J3Rat.transpose * J3Rat = (1 : Matrix (ZMod 3) (ZMod 3) ℚ) := by
  ext c₁ c₂
  have h := congrFun (congrFun U8Rat_transpose_mul_self (Sum.inl c₁)) (Sum.inl c₂)
  simpa [Matrix.mul_apply, J3Rat, Matrix.one_apply] using h

theorem D3Rat_transpose_mul_self :
    D3Rat.transpose * D3Rat = (1 : Matrix (Fin 5) (Fin 5) ℚ) := by
  ext d₁ d₂
  have h := congrFun (congrFun U8Rat_transpose_mul_self (Sum.inr d₁)) (Sum.inr d₂)
  simpa [Matrix.mul_apply, D3Rat, Matrix.one_apply] using h

theorem J3Rat_transpose_mul_D3Rat :
    J3Rat.transpose * D3Rat = 0 := by
  ext c d
  have h := congrFun (congrFun U8Rat_transpose_mul_self (Sum.inl c)) (Sum.inr d)
  simpa [Matrix.mul_apply, J3Rat, D3Rat, Matrix.one_apply] using h

theorem validProjRat_add_defectProjRat :
    validProjRat + defectProjRat = 1 := by
  unfold defectProjRat; abel

theorem defectProjRat_eq_D3_mul_transpose :
    defectProjRat = D3Rat * D3Rat.transpose := by
  unfold defectProjRat validProjRat
  rw [sub_eq_iff_eq_add', ← U8Rat_mul_transpose_self]
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, J3Rat, D3Rat,
    Matrix.transpose_apply, Matrix.of_apply]

theorem defectProjRat_transpose : defectProjRat.transpose = defectProjRat := by
  rw [defectProjRat_eq_D3_mul_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem defectProjRat_mul_self : defectProjRat * defectProjRat = defectProjRat := by
  rw [defectProjRat_eq_D3_mul_transpose]
  calc
    (D3Rat * D3Rat.transpose) * (D3Rat * D3Rat.transpose)
      = D3Rat * (D3Rat.transpose * D3Rat) * D3Rat.transpose := by
          simp only [Matrix.mul_assoc]
    _ = D3Rat * D3Rat.transpose := by rw [D3Rat_transpose_mul_self, Matrix.mul_one]

theorem defectProjRat_ne_zero : defectProjRat ≠ 0 := by
  intro h0
  have h1 : D3Rat.transpose * defectProjRat * D3Rat = 1 := by
    rw [defectProjRat_eq_D3_mul_transpose]
    calc
      D3Rat.transpose * (D3Rat * D3Rat.transpose) * D3Rat
        = (D3Rat.transpose * D3Rat) * (D3Rat.transpose * D3Rat) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [D3Rat_transpose_mul_self, Matrix.mul_one]
  rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
  have h00 := congrFun (congrFun h1 0) 0
  norm_num at h00

/-- Complex lifts of `U8Rat`, `J3Rat`, `D3Rat`, `validProjRat`, and `defectProjRat`. -/
def U8C : Matrix B3 (ZMod 3 ⊕ Fin 5) ℂ := U8Rat.map fun q : ℚ => (q : ℂ)
def J3C : Matrix B3 (ZMod 3) ℂ := J3Rat.map fun q : ℚ => (q : ℂ)
def D3C : Matrix B3 (Fin 5) ℂ := D3Rat.map fun q : ℚ => (q : ℂ)
def validProjC : Matrix B3 B3 ℂ := validProjRat.map fun q : ℚ => (q : ℂ)
def defectProjC : Matrix B3 B3 ℂ := defectProjRat.map fun q : ℚ => (q : ℂ)

private lemma conjTranspose_ratCast {α β : Type*} (M : Matrix α β ℚ) :
    (M.map fun q : ℚ => (q : ℂ))ᴴ = M.transpose.map fun q : ℚ => (q : ℂ) := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma map_ratCast_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℚ) (B : Matrix β γ ℚ) :
    (A.map fun q : ℚ => (q : ℂ)) * (B.map fun q : ℚ => (q : ℂ)) =
      (A * B).map fun q : ℚ => (q : ℂ) := by
  ext i k; simp [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]

theorem U8C_conjTranspose_mul_self : U8Cᴴ * U8C = 1 := by
  unfold U8C
  rw [conjTranspose_ratCast, map_ratCast_mul, U8Rat_transpose_mul_self]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem U8C_mul_conjTranspose_self : U8C * U8Cᴴ = 1 := by
  unfold U8C
  rw [conjTranspose_ratCast, map_ratCast_mul, U8Rat_mul_transpose_self]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem J3C_conjTranspose_mul_self : J3Cᴴ * J3C = 1 := by
  unfold J3C
  rw [conjTranspose_ratCast, map_ratCast_mul, J3Rat_transpose_mul_self]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem validProjC_eq : validProjC = J3C * J3Cᴴ := by
  unfold validProjC validProjRat J3C
  rw [conjTranspose_ratCast, map_ratCast_mul]

theorem defectProjC_eq_sub : defectProjC = 1 - validProjC := by
  unfold defectProjC defectProjRat validProjC
  ext i j; by_cases h : i = j <;> simp [h]

/-- Integer signed Pauli kernel `pauliMatrix a = (I ^ isPauliY a) • pauliIntMat a`. -/
def pauliIntMat (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -1; 1, 0], !![1, 0; 0, -1]] a

def isPauliY (a : Fin 4) : ℕ := if a = 2 then 1 else 0

private lemma pauliMatrix_eq_int (a : Fin 4) (x y : Fin 2) :
    pauliMatrix a x y = (Complex.I ^ isPauliY a) * ((pauliIntMat a x y : ℤ) : ℂ) := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;>
    simp [pauliMatrix, pauliIntMat, isPauliY]

/-- Integer `8 × 3` qutrit matrix `4 J₃` indexed by `Fin 8 × Fin 3` for decidable integer verification. -/
def J4IntFin : Matrix (Fin 8) (Fin 3) ℤ :=
  Matrix.of fun k c => U8IntFin k ⟨c.val, by omega⟩

/-- Integer `8 × 8` signed 3-qubit Pauli matrix indexed on `Fin 8`. -/
def pauliWord3IntFin (P : Fin 3 → Fin 4) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun k₁ k₂ =>
    ∏ t : Fin 3, pauliIntMat (P t) (b3EquivFin8.symm k₁ t) (b3EquivFin8.symm k₂ t)

/-- `3 × 3` integer matrix `240 I₃ - A_Pᵀ A_P` certifying `(15 / 16) I₃ - (J₃ᴴ P J₃)ᴴ (J₃ᴴ P J₃) ≽ 0`. -/
def sylvesterCert3 (P : Fin 3 → Fin 4) : Matrix (Fin 3) (Fin 3) ℤ :=
  let A := J4IntFin.transpose * pauliWord3IntFin P * J4IntFin
  (240 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - A.transpose * A

/-- Decidable check of symmetry and strict positivity of all 3 leading principal minors across all
63 non-identity 3-qubit Pauli words `P ≠ 0`. -/
theorem sylvesterCert3_posDef_all :
    ∀ P : Fin 3 → Fin 4, P ≠ (fun _ => 0) →
      let C := sylvesterCert3 P
      C.transpose = C ∧
      0 < C 0 0 ∧
      0 < C 0 0 * C 1 1 - C 0 1 * C 0 1 ∧
      0 < C 0 0 * (C 1 1 * C 2 2 - C 1 2 * C 1 2) -
          C 0 1 * (C 0 1 * C 2 2 - C 1 2 * C 0 2) +
          C 0 2 * (C 0 1 * C 1 2 - C 1 1 * C 0 2) := by
  decide

private lemma real_symm3_quad_nonneg (C : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : C.transpose = C)
    (hd1 : 0 < C 0 0)
    (hd2 : 0 < C 0 0 * C 1 1 - C 0 1 * C 0 1)
    (hd3 : 0 < C 0 0 * (C 1 1 * C 2 2 - C 1 2 * C 1 2) -
               C 0 1 * (C 0 1 * C 2 2 - C 1 2 * C 0 2) +
               C 0 2 * (C 0 1 * C 1 2 - C 1 1 * C 0 2))
    (v : Fin 3 → ℂ) :
    0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * (C i j : ℂ) * v j).re := by
  have hc10 : C 1 0 = C 0 1 := congrFun (congrFun hsym 0) 1
  have hc20 : C 2 0 = C 0 2 := congrFun (congrFun hsym 0) 2
  have hc21 : C 2 1 = C 1 2 := congrFun (congrFun hsym 1) 2
  let d1 := C 0 0
  let d2 := C 0 0 * C 1 1 - C 0 1 * C 0 1
  let m := C 0 0 * C 1 2 - C 0 1 * C 0 2
  let d3 := C 0 0 * (C 1 1 * C 2 2 - C 1 2 * C 1 2) -
            C 0 1 * (C 0 1 * C 2 2 - C 1 2 * C 0 2) +
            C 0 2 * (C 0 1 * C 1 2 - C 1 1 * C 0 2)
  let w0 : ℂ := (d1 : ℂ) * v 0 + (C 0 1 : ℂ) * v 1 + (C 0 2 : ℂ) * v 2
  let w1 : ℂ := (d2 : ℂ) * v 1 + (m : ℂ) * v 2
  have hid :
      d1 * d2 * (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * (C i j : ℂ) * v j).re =
        d2 * Complex.normSq w0 + Complex.normSq w1 + d1 * d3 * Complex.normSq (v 2) := by
    simp only [Fin.sum_univ_three, hc10, hc20, hc21, w0, w1, d1, d2, m, d3,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrhs : 0 ≤ d2 * Complex.normSq w0 + Complex.normSq w1 + d1 * d3 * Complex.normSq (v 2) := by
    have h0 := Complex.normSq_nonneg w0
    have h1 := Complex.normSq_nonneg w1
    have h2 := Complex.normSq_nonneg (v 2)
    positivity
  rw [← hid] at hrhs
  have hd12 : 0 < d1 * d2 := mul_pos hd1 hd2
  exact nonneg_of_mul_nonneg_right hrhs hd12

/-- **Strict Single-Site 3-Qubit Pauli Contraction (`η₃² ≤ 15 / 16`)**:
For every non-identity 3-qubit Pauli word `P ≠ 0` and every `v : ZMod 3 → ℂ`,
`∑ c, ‖(J₃ᴴ (evalPauliWord P) J₃ *ᵥ v) c‖² ≤ (15 / 16) ∑ c, ‖v c‖²`. -/
theorem j3_pauli_contraction (P : PauliWord 3) (hP : P ≠ 0) (v : ZMod 3 → ℂ) :
    (∑ c : ZMod 3, Complex.normSq (((J3Cᴴ * evalPauliWord P * J3C) *ᵥ v) c)) ≤
      (15 / 16 : ℝ) * (∑ c : ZMod 3, Complex.normSq (v c)) := by
  have hP' : P ≠ (fun _ => 0) := hP
  have hcert := sylvesterCert3_posDef_all P hP'
  let C_R : Matrix (Fin 3) (Fin 3) ℝ := (sylvesterCert3 P).map fun z : ℤ => (z : ℝ)
  have hsym_R : C_R.transpose = C_R := by
    ext i j
    have h := congrFun (congrFun hcert.1 i) j
    simpa [C_R, Matrix.transpose_apply] using congrArg (fun z : ℤ => (z : ℝ)) h
  have hd1_R : 0 < C_R 0 0 := by
    dsimp only [C_R, Matrix.map_apply]; exact_mod_cast hcert.2.1
  have hd2_R : 0 < C_R 0 0 * C_R 1 1 - C_R 0 1 * C_R 0 1 := by
    dsimp only [C_R, Matrix.map_apply]; exact_mod_cast hcert.2.2.1
  have hd3_R : 0 < C_R 0 0 * (C_R 1 1 * C_R 2 2 - C_R 1 2 * C_R 1 2) -
                   C_R 0 1 * (C_R 0 1 * C_R 2 2 - C_R 1 2 * C_R 0 2) +
                   C_R 0 2 * (C_R 0 1 * C_R 1 2 - C_R 1 1 * C_R 0 2) := by
    dsimp only [C_R, Matrix.map_apply]; exact_mod_cast hcert.2.2.2
  let eZ3 : Fin 3 ≃ ZMod 3 := ZMod.finEquiv 3
  let vF : Fin 3 → ℂ := fun i => v (eZ3 i)
  have hquad := real_symm3_quad_nonneg C_R hsym_R hd1_R hd2_R hd3_R vF
  -- Relate `J3Cᴴ * evalPauliWord P * J3C` to `(Complex.I ^ ny / 16) • A_int`
  let ny : ℕ := isPauliY (P 0) + isPauliY (P 1) + isPauliY (P 2)
  let A_int : Matrix (Fin 3) (Fin 3) ℤ := J4IntFin.transpose * pauliWord3IntFin P * J4IntFin
  have hM_eq : ∀ i j : Fin 3,
      (J3Cᴴ * evalPauliWord P * J3C) (eZ3 i) (eZ3 j) =
        (Complex.I ^ ny / 16 : ℂ) * (A_int i j : ℂ) := by
    intro i j
    have heZ_q : ∀ r : Fin 3,
        qutritDefectEquivFin8 (Sum.inl (eZ3 r)) = ⟨r.val, by omega⟩ := by
      intro r; fin_cases r <;> rfl
    have h1 : (J3Cᴴ * evalPauliWord P * J3C) (eZ3 i) (eZ3 j) =
        ∑ x : B3, ∑ y : B3,
          (((U8IntFin (b3EquivFin8 x) ⟨i.val, by omega⟩ : ℤ) : ℂ) / 4) *
          evalPauliWord P x y *
          (((U8IntFin (b3EquivFin8 y) ⟨j.val, by omega⟩ : ℤ) : ℂ) / 4) := by
      simp only [Matrix.mul_apply, Finset.sum_mul, J3C, J3Rat, U8Rat, Matrix.conjTranspose_apply,
        Matrix.map_apply, Matrix.of_apply, heZ_q, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
        star_div₀, Complex.star_def, map_intCast, map_ofNat]
      rw [Finset.sum_comm]
    rw [h1]
    have hP_ent : ∀ x y : B3,
        evalPauliWord P x y =
          (Complex.I ^ ny) * ((pauliWord3IntFin P (b3EquivFin8 x) (b3EquivFin8 y) : ℤ) : ℂ) := by
      intro x y
      simp only [evalPauliWord, Fin.prod_univ_three, pauliWord3IntFin, Matrix.of_apply,
        Equiv.symm_apply_apply, pauliMatrix_eq_int, ny, pow_add, Int.cast_mul]
      ring
    simp_rw [hP_ent]
    rw [← Equiv.sum_comp b3EquivFin8.symm]
    have hinner : ∀ k₁ : Fin 8,
        (∑ y : B3,
          (((U8IntFin (b3EquivFin8 (b3EquivFin8.symm k₁)) ⟨i.val, by omega⟩ : ℤ) : ℂ) / 4) *
          ((Complex.I ^ ny) * ((pauliWord3IntFin P (b3EquivFin8 (b3EquivFin8.symm k₁))
            (b3EquivFin8 y) : ℤ) : ℂ)) *
          (((U8IntFin (b3EquivFin8 y) ⟨j.val, by omega⟩ : ℤ) : ℂ) / 4)) =
        (Complex.I ^ ny / 16 : ℂ) *
          ∑ k₂ : Fin 8, ((U8IntFin k₁ ⟨i.val, by omega⟩ *
            pauliWord3IntFin P k₁ k₂ * U8IntFin k₂ ⟨j.val, by omega⟩ : ℤ) : ℂ) := by
      intro k₁
      rw [← Equiv.sum_comp b3EquivFin8.symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      simp only [Equiv.apply_symm_apply, Int.cast_mul]
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [A_int]
    simp only [Matrix.mul_apply, J4IntFin, Matrix.transpose_apply, Matrix.of_apply,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  -- Expand `(1 / 256) * vFᴴ C_R vF = (15 / 16) ∑ ‖v‖² - ∑ ‖M v‖²`
  have hId_phase : Complex.normSq (Complex.I ^ ny) = 1 := by
    rw [map_pow, Complex.normSq_I, one_pow]
  have hCR_entry : ∀ i j : Fin 3,
      (C_R i j : ℂ) =
        (if i = j then (240 : ℂ) else 0) -
        ∑ k : Fin 3, (A_int k i : ℂ) * (A_int k j : ℂ) := by
    intro i j
    have h0 : sylvesterCert3 P =
        (240 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - A_int.transpose * A_int := rfl
    dsimp only [C_R]
    rw [Matrix.map_apply, h0]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_sum,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast]
    by_cases hij : i = j <;> simp [hij]
  have hdiff :
      (∑ i : Fin 3, ∑ j : Fin 3, star (vF i) * (C_R i j : ℂ) * vF j).re =
        240 * (∑ c : ZMod 3, Complex.normSq (v c)) -
        256 * (∑ c : ZMod 3, Complex.normSq (((J3Cᴴ * evalPauliWord P * J3C) *ᵥ v) c)) := by
    rw [← Equiv.sum_comp eZ3, ← Equiv.sum_comp eZ3]
    have hMv : ∀ i : Fin 3,
        (((J3Cᴴ * evalPauliWord P * J3C) *ᵥ v) (eZ3 i)) =
          (Complex.I ^ ny / 16 : ℂ) * ∑ j : Fin 3, (A_int i j : ℂ) * vF j := by
      intro i
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eZ3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM_eq i j]; dsimp only [vF]; ring
    simp_rw [hMv, map_mul, map_div₀, hId_phase]
    have h16 : Complex.normSq (16 : ℂ) = 256 := by norm_num [Complex.normSq_apply]
    rw [h16]
    have hcancel :
        256 * (∑ x : Fin 3, (1 / 256 : ℝ) * Complex.normSq (∑ j : Fin 3, (A_int x j : ℂ) * vF j)) =
          ∑ x : Fin 3, Complex.normSq (∑ j : Fin 3, (A_int x j : ℂ) * vF j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hcancel]
    have hnormSq_eq : ∀ z : ℂ, Complex.normSq z = (star z * z).re :=
      fun z => by simp [Complex.normSq_apply, Complex.mul_re]
    simp_rw [hnormSq_eq, hCR_entry]
    change (∑ i : Fin 3, ∑ j : Fin 3,
        star (vF i) * ((if i = j then (240 : ℂ) else 0) -
          ∑ k : Fin 3, (A_int k i : ℂ) * (A_int k j : ℂ)) * vF j).re =
      240 * (∑ i : Fin 3, (star (vF i) * vF i).re) -
      ∑ k : Fin 3, (star (∑ j : Fin 3, (A_int k j : ℂ) * vF j) *
        (∑ j : Fin 3, (A_int k j : ℂ) * vF j)).re
    simp only [Fin.sum_univ_three, ↓reduceIte, Fin.isValue,
      star_add, star_mul, Complex.star_def, map_intCast,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.conj_re, Complex.conj_im]
    norm_num
    ring
  linarith

/-! ## 2. Site-Factored `3 n`-Qubit Register, Global Orthogonal Basis, and Rational Clauses -/

/-- Configuration space `Site → (ZMod 3 ⊕ Fin 5)` in the global orthogonal basis `U_global`. -/
abbrev Cfg (Site : Type*) : Type _ := Site → (ZMod 3 ⊕ Fin 5)

/-- Reindex an `N`-qubit computational basis word `Fin N → Fin 2` as `Site → B3`. -/
def siteBitsEquiv {Site : Type*} {N : ℕ} (eQubit : Fin N ≃ Site × Fin 3) :
    Kitaev.Qubits (Fin N) ≃ (Site → B3) where
  toFun x s t := x (eQubit.symm (s, t))
  invFun g q := g (eQubit q).1 (eQubit q).2
  left_inv x := by ext q; simp
  right_inv g := by ext s t; simp

/-- Reindex a pair of `N`-qubit words as `Site → B3 × B3`. -/
def pairSiteBitsEquiv {Site : Type*} {N : ℕ} (eQubit : Fin N ≃ Site × Fin 3) :
    (Kitaev.Qubits (Fin N) × Kitaev.Qubits (Fin N)) ≃ (Site → B3 × B3) where
  toFun xy s := (siteBitsEquiv eQubit xy.1 s, siteBitsEquiv eQubit xy.2 s)
  invFun p := ((siteBitsEquiv eQubit).symm (fun s => (p s).1),
               (siteBitsEquiv eQubit).symm (fun s => (p s).2))
  left_inv xy := by cases xy; simp
  right_inv p := by ext s <;> simp

/-- Physical qubit support `Q(S) ⊆ Fin N` of a subset of qutrit sites `S ⊆ Site`. -/
def qubitSupport {Site : Type*} [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (S : Finset Site) : Finset (Fin N) :=
  Finset.univ.filter fun q : Fin N => (eQubit q).1 ∈ S

@[simp]
theorem mem_qubitSupport {Site : Type*} [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (S : Finset Site) (q : Fin N) :
    q ∈ qubitSupport eQubit S ↔ (eQubit q).1 ∈ S := by
  simp [qubitSupport]

theorem card_qubitSupport {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (S : Finset Site) :
    (qubitSupport eQubit S).card = 3 * S.card := by
  have heq : Fintype.card {q : Fin N // q ∈ qubitSupport eQubit S} =
      Fintype.card ({s : Site // s ∈ S} × Fin 3) := by
    refine Fintype.card_congr
      { toFun := fun q => (⟨(eQubit q.1).1, (mem_qubitSupport eQubit S q.1).mp q.2⟩, (eQubit q.1).2)
        invFun := fun st => ⟨eQubit.symm (st.1.1, st.2), by
          rw [mem_qubitSupport, Equiv.apply_symm_apply]; exact st.1.2⟩
        left_inv := fun q => by apply Subtype.ext; simp
        right_inv := fun st => by ext <;> simp }
  rw [Fintype.card_coe] at heq
  rw [heq, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm]

theorem qubitSupport_nonempty {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) {S : Finset Site} (hS : S.Nonempty) :
    (qubitSupport eQubit S).Nonempty := by
  obtain ⟨s, hs⟩ := hS
  refine ⟨eQubit.symm (s, 0), ?_⟩
  rw [mem_qubitSupport, Equiv.apply_symm_apply]
  exact hs

private lemma splitSites_off_eq_iff {Site : Type*} [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (S : Finset Site)
    (x y : Kitaev.Qubits (Fin N)) :
    (Kitaev.splitSites (qubitSupport eQubit S) x).2 =
      (Kitaev.splitSites (qubitSupport eQubit S) y).2 ↔
      ∀ s : Site, s ∉ S → siteBitsEquiv eQubit x s = siteBitsEquiv eQubit y s := by
  constructor
  · intro h s hs
    funext t
    have hq : eQubit.symm (s, t) ∉ qubitSupport eQubit S := by
      rw [mem_qubitSupport, Equiv.apply_symm_apply]; exact hs
    exact congrFun h ⟨eQubit.symm (s, t), hq⟩
  · intro h
    funext ⟨q, hq⟩
    rw [mem_qubitSupport] at hq
    have hs := congrFun (h (eQubit q).1 hq) (eQubit q).2
    simpa [siteBitsEquiv, Kitaev.splitSites] using hs

/-- Global tensor orthogonal transformation `U_global : Matrix (Qubits (Fin N)) (Cfg Site) ℂ`. -/
def UGlobal {Site : Type*} [Fintype Site] {N : ℕ} (eQubit : Fin N ≃ Site × Fin 3) :
    Matrix (Kitaev.Qubits (Fin N)) (Cfg Site) ℂ :=
  Matrix.of fun x cfg => ∏ s : Site, U8C (siteBitsEquiv eQubit x s) (cfg s)

theorem UGlobal_conjTranspose_apply {Site : Type*} [Fintype Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (cfg : Cfg Site) (x : Kitaev.Qubits (Fin N)) :
    (UGlobal eQubit)ᴴ cfg x = ∏ s : Site, U8C (siteBitsEquiv eQubit x s) (cfg s) := by
  simp only [UGlobal, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp [U8C]

theorem UGlobal_conjTranspose_mul_self {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) :
    (UGlobal eQubit)ᴴ * UGlobal eQubit = 1 := by
  ext cfg₁ cfg₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [UGlobal_conjTranspose_apply, UGlobal, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp (siteBitsEquiv eQubit).symm]
  simp only [Equiv.apply_symm_apply]
  rw [← (Fintype.prod_sum (fun s b => U8C b (cfg₁ s) * U8C b (cfg₂ s)))]
  have hsite : ∀ s : Site,
      (∑ b : B3, U8C b (cfg₁ s) * U8C b (cfg₂ s)) = if cfg₁ s = cfg₂ s then 1 else 0 := by
    intro s
    have h := congrFun (congrFun U8C_conjTranspose_mul_self (cfg₁ s)) (cfg₂ s)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [U8C, Matrix.conjTranspose_apply]
  simp_rw [hsite]
  by_cases h : cfg₁ = cfg₂
  · subst h; simp
  · have hex : ∃ s : Site, cfg₁ s ≠ cfg₂ s := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])

theorem UGlobal_mul_conjTranspose_self {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) :
    UGlobal eQubit * (UGlobal eQubit)ᴴ = 1 := by
  ext x₁ x₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [UGlobal_conjTranspose_apply, UGlobal, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← (Fintype.prod_sum (fun s v =>
    U8C (siteBitsEquiv eQubit x₁ s) v * U8C (siteBitsEquiv eQubit x₂ s) v))]
  have hsite : ∀ s : Site,
      (∑ v : ZMod 3 ⊕ Fin 5,
        U8C (siteBitsEquiv eQubit x₁ s) v * U8C (siteBitsEquiv eQubit x₂ s) v) =
        if siteBitsEquiv eQubit x₁ s = siteBitsEquiv eQubit x₂ s then 1 else 0 := by
    intro s
    have h := congrFun (congrFun U8C_mul_conjTranspose_self
      (siteBitsEquiv eQubit x₁ s)) (siteBitsEquiv eQubit x₂ s)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [U8C, Matrix.conjTranspose_apply]
  simp_rw [hsite]
  by_cases h : x₁ = x₂
  · subst h; simp
  · have hex : ∃ s : Site, siteBitsEquiv eQubit x₁ s ≠ siteBitsEquiv eQubit x₂ s := by
      by_contra hall; push Not at hall
      exact h ((siteBitsEquiv eQubit).injective (funext hall))
    obtain ⟨s₀, hs₀⟩ := hex
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])

/-- Helper: restrict `xS : Kitaev.On (qubitSupport eQubit S)` to the 3-qubit block `B3` at `s ∈ S`. -/
def onSiteBits {Site : Type*} [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) {S : Finset Site}
    (xS : Kitaev.On (qubitSupport eQubit S)) (s : {s // s ∈ S}) : B3 :=
  fun t => xS ⟨eQubit.symm (s.1, t), by
    rw [mem_qubitSupport, Equiv.apply_symm_apply]; exact s.2⟩

/-- 3-qubit defect clause `I₈ - J₃ J₃ᵀ` at a single site `s₀ : Site`. -/
def defectClauseOfSite {Site : Type*} [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (s₀ : Site) : LocalProjectorClause N where
  support := qubitSupport eQubit {s₀}
  localMat := Matrix.of fun xS yS =>
    defectProjRat (onSiteBits eQubit xS ⟨s₀, Finset.mem_singleton_self s₀⟩)
                  (onSiteBits eQubit yS ⟨s₀, Finset.mem_singleton_self s₀⟩)

/-- Embed any rational qutrit matrix `M : Matrix (S → ZMod 3) (S → ZMod 3) ℚ` on `S : Finset Site`
as a `LocalProjectorClause N` via `J_S * M * J_Sᵀ`. -/
def qutritClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (S : Finset Site)
    (M : Matrix (S → ZMod 3) (S → ZMod 3) ℚ) : LocalProjectorClause N where
  support := qubitSupport eQubit S
  localMat := Matrix.of fun xS yS =>
    ∑ c₁ : (S → ZMod 3), ∑ c₂ : (S → ZMod 3),
      (∏ s : S, J3Rat (onSiteBits eQubit xS s) (c₁ s)) *
      M c₁ c₂ *
      (∏ s : S, J3Rat (onSiteBits eQubit yS s) (c₂ s))

theorem defectClauseOfSite_localMat_ne_zero {Site : Type*} [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (s₀ : Site) :
    (defectClauseOfSite eQubit s₀).localMat ≠ 0 := by
  intro h0
  apply defectProjRat_ne_zero
  ext b₁ b₂
  let mkOn (b : B3) : Kitaev.On (qubitSupport eQubit {s₀}) :=
    fun q => b (eQubit q.1).2
  have hmk : ∀ b : B3, onSiteBits eQubit (mkOn b) ⟨s₀, Finset.mem_singleton_self s₀⟩ = b := by
    intro b; ext t; simp [onSiteBits, mkOn]
  have hent : (defectClauseOfSite eQubit s₀).localMat (mkOn b₁) (mkOn b₂) = 0 := by
    rw [h0]; rfl
  simpa [defectClauseOfSite, hmk] using hent

theorem qutritClause_localMat_ne_zero {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (S : Finset Site)
    {M : Matrix (S → ZMod 3) (S → ZMod 3) ℚ} (hM : M ≠ 0) :
    (qutritClause eQubit S M).localMat ≠ 0 := by
  intro h0
  apply hM
  -- Left- and right-multiply by `J_Sᵀ` and `J_S` over `B3^S`
  ext c₁ c₂
  let mkOn (g : S → B3) : Kitaev.On (qubitSupport eQubit S) :=
    fun q => g ⟨(eQubit q.1).1, (mem_qubitSupport eQubit S q.1).mp q.2⟩ (eQubit q.1).2
  have hmk : ∀ (g : S → B3) (s : S), onSiteBits eQubit (mkOn g) s = g s := by
    intro g s; ext t; simp [onSiteBits, mkOn]
  have hzero_sum :
      (∑ g₁ : (S → B3), ∑ g₂ : (S → B3),
        (∏ s : S, J3Rat (g₁ s) (c₁ s)) *
        (qutritClause eQubit S M).localMat (mkOn g₁) (mkOn g₂) *
        (∏ s : S, J3Rat (g₂ s) (c₂ s))) = 0 := by
    have hent : ∀ g₁ g₂ : (S → B3), (qutritClause eQubit S M).localMat (mkOn g₁) (mkOn g₂) = 0 :=
      fun _ _ => by rw [h0]; rfl
    simp [hent]
  have heval :
      (∑ g₁ : (S → B3), ∑ g₂ : (S → B3),
        (∏ s : S, J3Rat (g₁ s) (c₁ s)) *
        (qutritClause eQubit S M).localMat (mkOn g₁) (mkOn g₂) *
        (∏ s : S, J3Rat (g₂ s) (c₂ s))) = M c₁ c₂ := by
    have hJortho : ∀ c c' : (S → ZMod 3),
        (∑ g : (S → B3), ∏ s : S, J3Rat (g s) (c s) * J3Rat (g s) (c' s)) =
          if c = c' then 1 else 0 := by
      intro c c'
      rw [← (Fintype.prod_sum (fun (s : S) (b : B3) => J3Rat b (c s) * J3Rat b (c' s)))]
      have hs : ∀ s : S, (∑ b : B3, J3Rat b (c s) * J3Rat b (c' s)) =
          if c s = c' s then 1 else 0 := by
        intro s
        have h := congrFun (congrFun J3Rat_transpose_mul_self (c s)) (c' s)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp_rw [hs]
      by_cases hc : c = c'
      · subst hc; simp
      · have hex : ∃ s : S, c s ≠ c' s := by
          by_contra hall; push Not at hall; exact hc (funext hall)
        obtain ⟨s₀, hs₀⟩ := hex
        simp only [hc, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])
    dsimp only [qutritClause, Matrix.of_apply]
    simp_rw [hmk]
    have hswap :
        (∑ g₁ : (S → B3), ∑ g₂ : (S → B3),
          (∏ s : S, J3Rat (g₁ s) (c₁ s)) *
          (∑ d₁ : (S → ZMod 3), ∑ d₂ : (S → ZMod 3),
            (∏ s : S, J3Rat (g₁ s) (d₁ s)) * M d₁ d₂ * (∏ s : S, J3Rat (g₂ s) (d₂ s))) *
          (∏ s : S, J3Rat (g₂ s) (c₂ s))) =
        ∑ d₁ : (S → ZMod 3), ∑ d₂ : (S → ZMod 3),
          (∑ g₁ : (S → B3), ∏ s : S, J3Rat (g₁ s) (c₁ s) * J3Rat (g₁ s) (d₁ s)) *
          M d₁ d₂ *
          (∑ g₂ : (S → B3), ∏ s : S, J3Rat (g₂ s) (d₂ s) * J3Rat (g₂ s) (c₂ s)) := by
      have h1 : ∀ g₁ g₂ : (S → B3),
          (∏ s : S, J3Rat (g₁ s) (c₁ s)) *
          (∑ d₁ : (S → ZMod 3), ∑ d₂ : (S → ZMod 3),
            (∏ s : S, J3Rat (g₁ s) (d₁ s)) * M d₁ d₂ * (∏ s : S, J3Rat (g₂ s) (d₂ s))) *
          (∏ s : S, J3Rat (g₂ s) (c₂ s)) =
          ∑ d₁ : (S → ZMod 3), ∑ d₂ : (S → ZMod 3),
            (∏ s : S, J3Rat (g₁ s) (c₁ s) * J3Rat (g₁ s) (d₁ s)) *
            M d₁ d₂ *
            (∏ s : S, J3Rat (g₂ s) (d₂ s) * J3Rat (g₂ s) (c₂ s)) := by
        intro g₁ g₂
        simp only [Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib]
        refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => by ring
      simp_rw [h1]
      conv_lhs => enter [2, g₁]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      conv_lhs => enter [2, g₁]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hswap]
    simp_rw [hJortho]
    simp
  rw [heval] at hzero_sum
  exact hzero_sum

/-! ### Universal `UGlobal` Conjugation Formulas -/

private lemma U8C_transpose_defectProjC_U8C (v₁ v₂ : ZMod 3 ⊕ Fin 5) :
    (∑ b₁ : B3, ∑ b₂ : B3, U8C b₁ v₁ * defectProjC b₁ b₂ * U8C b₂ v₂) =
      if v₁ = v₂ ∧ v₁.isRight then 1 else 0 := by
  have h1 : (∑ b₁ : B3, ∑ b₂ : B3, U8C b₁ v₁ * defectProjC b₁ b₂ * U8C b₂ v₂) =
      (U8Cᴴ * defectProjC * U8C) v₁ v₂ := by
    simp only [Matrix.mul_apply, U8C, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.star_def, map_ratCast, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1]
  have hD : U8Cᴴ * defectProjC * U8C =
      Matrix.diagonal (fun v : ZMod 3 ⊕ Fin 5 => if v.isRight then (1 : ℂ) else 0) := by
    rw [defectProjC_eq_sub, validProjC_eq]
    have hmul : U8Cᴴ * (1 - J3C * J3Cᴴ) * U8C =
        U8Cᴴ * U8C - (U8Cᴴ * J3C) * (U8Cᴴ * J3C)ᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hmul, U8C_conjTranspose_mul_self]
    have hUJ : ∀ (v : ZMod 3 ⊕ Fin 5) (c : ZMod 3),
        (U8Cᴴ * J3C) v c = if v = Sum.inl c then 1 else 0 := by
      intro v c
      have h := congrFun (congrFun U8C_conjTranspose_mul_self v) (Sum.inl c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h, Matrix.mul_apply]
      simp [J3C, J3Rat, U8C]
    ext u₁ u₂
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, hUJ]
    rcases u₁ with c₁ | d₁ <;> rcases u₂ with c₂ | d₂ <;> simp
  rw [hD, Matrix.diagonal_apply]
  by_cases h : v₁ = v₂
  · subst h; simp
  · simp [h]

private lemma U8C_transpose_J3C_apply (v : ZMod 3 ⊕ Fin 5) (c : ZMod 3) :
    (∑ b : B3, U8C b v * J3C b c) = if v = Sum.inl c then 1 else 0 := by
  have h := congrFun (congrFun U8C_conjTranspose_mul_self v) (Sum.inl c)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [U8C, J3C, J3Rat, Matrix.conjTranspose_apply]

theorem uglobal_conj_defectClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (s₀ : Site) :
    (UGlobal eQubit)ᴴ * (defectClauseOfSite eQubit s₀).toMatrix * UGlobal eQubit =
      Matrix.diagonal (fun cfg : Cfg Site => if (cfg s₀).isRight then (1 : ℂ) else 0) := by
  ext cfg₁ cfg₂
  rw [Matrix.diagonal_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← (Fintype.sum_prod_type (fun xy : Kitaev.Qubits (Fin N) × Kitaev.Qubits (Fin N) =>
    (UGlobal eQubit)ᴴ cfg₁ xy.1 * (defectClauseOfSite eQubit s₀).toMatrix xy.1 xy.2 *
    UGlobal eQubit xy.2 cfg₂))]
  rw [← Equiv.sum_comp (pairSiteBitsEquiv eQubit).symm]
  have hterm :
      ∀ p : Site → B3 × B3,
        (UGlobal eQubit)ᴴ cfg₁ ((pairSiteBitsEquiv eQubit).symm p).1 *
        (defectClauseOfSite eQubit s₀).toMatrix
          ((pairSiteBitsEquiv eQubit).symm p).1 ((pairSiteBitsEquiv eQubit).symm p).2 *
        UGlobal eQubit ((pairSiteBitsEquiv eQubit).symm p).2 cfg₂ =
        ∏ s : Site,
          if s = s₀ then
            U8C (p s).1 (cfg₁ s) * defectProjC (p s).1 (p s).2 * U8C (p s).2 (cfg₂ s)
          else
            U8C (p s).1 (cfg₁ s) * (if (p s).1 = (p s).2 then (1 : ℂ) else 0) * U8C (p s).2 (cfg₂ s) := by
    intro p
    let x := ((pairSiteBitsEquiv eQubit).symm p).1
    let y := ((pairSiteBitsEquiv eQubit).symm p).2
    have hx : ∀ s, siteBitsEquiv eQubit x s = (p s).1 := fun s => by simp [x, pairSiteBitsEquiv]
    have hy : ∀ s, siteBitsEquiv eQubit y s = (p s).2 := fun s => by simp [y, pairSiteBitsEquiv]
    have hto :
        (defectClauseOfSite eQubit s₀).toMatrix x y =
          if ∀ s : Site, s ≠ s₀ → (p s).1 = (p s).2 then
            defectProjC (p s₀).1 (p s₀).2
          else 0 := by
      unfold LocalProjectorClause.toMatrix defectClauseOfSite
      rw [Kitaev.inflate_apply]
      simp only [splitSites_off_eq_iff, Finset.mem_singleton, hx, hy]
      by_cases hoff : ∀ s : Site, s ≠ s₀ → (p s).1 = (p s).2
      · rw [ite_eq_left hoff, ite_eq_left hoff]
        have honx : onSiteBits eQubit (Kitaev.splitSites (qubitSupport eQubit {s₀}) x).1
            ⟨s₀, Finset.mem_singleton_self s₀⟩ = (p s₀).1 := by
          rw [← hx s₀]; ext t; rfl
        have hony : onSiteBits eQubit (Kitaev.splitSites (qubitSupport eQubit {s₀}) y).1
            ⟨s₀, Finset.mem_singleton_self s₀⟩ = (p s₀).2 := by
          rw [← hy s₀]; ext t; rfl
        simp [defectProjC, honx, hony]
      · rw [ite_eq_right hoff, ite_eq_right hoff]
    change (UGlobal eQubit)ᴴ cfg₁ x * (defectClauseOfSite eQubit s₀).toMatrix x y *
      UGlobal eQubit y cfg₂ = _
    rw [UGlobal_conjTranspose_apply, UGlobal, Matrix.of_apply, hto]
    simp_rw [hx, hy]
    by_cases hoff : ∀ s : Site, s ≠ s₀ → (p s).1 = (p s).2
    · rw [ite_eq_left hoff]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s₀),
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ s₀)]
      conv_rhs => rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s₀)]
      simp only [↓reduceIte]
      have hprod_eq :
          (∏ s ∈ Finset.univ.erase s₀, U8C (p s).1 (cfg₁ s)) *
          (∏ s ∈ Finset.univ.erase s₀, U8C (p s).2 (cfg₂ s)) =
          ∏ s ∈ Finset.univ.erase s₀,
            (if s = s₀ then
              U8C (p s).1 (cfg₁ s) * defectProjC (p s).1 (p s).2 * U8C (p s).2 (cfg₂ s)
            else
              U8C (p s).1 (cfg₁ s) * (if (p s).1 = (p s).2 then 1 else 0) * U8C (p s).2 (cfg₂ s)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
        simp [hne, hoff s hne]
      calc
        ((∏ s ∈ Finset.univ.erase s₀, U8C (p s).1 (cfg₁ s)) * U8C (p s₀).1 (cfg₁ s₀)) *
          defectProjC (p s₀).1 (p s₀).2 *
          ((∏ s ∈ Finset.univ.erase s₀, U8C (p s).2 (cfg₂ s)) * U8C (p s₀).2 (cfg₂ s₀))
          = ((∏ s ∈ Finset.univ.erase s₀, U8C (p s).1 (cfg₁ s)) *
             (∏ s ∈ Finset.univ.erase s₀, U8C (p s).2 (cfg₂ s))) *
            (U8C (p s₀).1 (cfg₁ s₀) * defectProjC (p s₀).1 (p s₀).2 * U8C (p s₀).2 (cfg₂ s₀)) := by
              ring
        _ = _ := by rw [hprod_eq]
    · rw [ite_eq_right hoff, mul_zero, zero_mul]
      push Not at hoff
      obtain ⟨s₁, hne₁, hp₁⟩ := hoff
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ s₁) ?_
      simp [hne₁, hp₁]
  simp_rw [hterm]
  rw [← (Fintype.prod_sum (fun (s : Site) (b : B3 × B3) =>
    if s = s₀ then
      U8C b.1 (cfg₁ s) * defectProjC b.1 b.2 * U8C b.2 (cfg₂ s)
    else
      U8C b.1 (cfg₁ s) * (if b.1 = b.2 then (1 : ℂ) else 0) * U8C b.2 (cfg₂ s)))]
  have hsite_sum :
      ∀ s : Site,
        (∑ b : B3 × B3,
          if s = s₀ then
            U8C b.1 (cfg₁ s) * defectProjC b.1 b.2 * U8C b.2 (cfg₂ s)
          else
            U8C b.1 (cfg₁ s) * (if b.1 = b.2 then (1 : ℂ) else 0) * U8C b.2 (cfg₂ s)) =
        if s = s₀ then
          (if cfg₁ s₀ = cfg₂ s₀ ∧ (cfg₁ s₀).isRight then 1 else 0)
        else
          (if cfg₁ s = cfg₂ s then 1 else 0) := by
    intro s
    by_cases hs : s = s₀
    · subst hs
      simp only [↓reduceIte, Fintype.sum_prod_type]
      exact U8C_transpose_defectProjC_U8C (cfg₁ s) (cfg₂ s)
    · simp only [hs, ↓reduceIte, Fintype.sum_prod_type]
      have hdiag : ∀ b₁ : B3,
          (∑ b₂ : B3, U8C b₁ (cfg₁ s) * (if b₁ = b₂ then (1 : ℂ) else 0) * U8C b₂ (cfg₂ s)) =
          U8C b₁ (cfg₁ s) * U8C b₁ (cfg₂ s) := by
        intro b₁
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₂ _ hb₂; simp [Ne.symm hb₂]
        · intro h; exact (h (Finset.mem_univ b₁)).elim
      simp_rw [hdiag]
      have h := congrFun (congrFun U8C_conjTranspose_mul_self (cfg₁ s)) (cfg₂ s)
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      simp [U8C, Matrix.conjTranspose_apply]
  simp_rw [hsite_sum]
  by_cases hcfg : cfg₁ = cfg₂
  · subst hcfg
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s₀)]
    have herase :
        (∏ s ∈ Finset.univ.erase s₀,
          if s = s₀ then (if cfg₁ s₀ = cfg₁ s₀ ∧ (cfg₁ s₀).isRight then (1 : ℂ) else 0)
          else (if cfg₁ s = cfg₁ s then 1 else 0)) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
      simp [hne]
    rw [herase, one_mul]
    simp
  · simp only [hcfg, ↓reduceIte]
    have hex : ∃ s : Site, cfg₁ s ≠ cfg₂ s := by
      by_contra hall; push Not at hall; exact hcfg (funext hall)
    obtain ⟨s₁, hs₁⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ s₁) ?_
    by_cases h10 : s₁ = s₀
    · subst h10; simp [hs₁]
    · simp [h10, hs₁]

/-- Lift a qutrit matrix `M : Matrix (S → ZMod 3) (S → ZMod 3) ℚ` directly onto `Cfg Site`
(acting as `M` when all `s ∈ S` are valid qutrits `Sum.inl c_s` and all `s ∉ S` satisfy `cfg₁ s = cfg₂ s`,
and `0` whenever any `s ∈ S` is a defect `Sum.inr _`). -/
def liftQutritToCfg {Site : Type*} [Fintype Site] [DecidableEq Site]
    (S : Finset Site) (M : Matrix (S → ZMod 3) (S → ZMod 3) ℚ) :
    Matrix (Cfg Site) (Cfg Site) ℂ :=
  Matrix.of fun cfg₁ cfg₂ =>
    if ∀ s : Site, s ∉ S → cfg₁ s = cfg₂ s then
      ∑ c₁ : (S → ZMod 3), ∑ c₂ : (S → ZMod 3),
        (if ∀ s : S, cfg₁ s.1 = Sum.inl (c₁ s) then (1 : ℂ) else 0) *
        (M c₁ c₂ : ℂ) *
        (if ∀ s : S, cfg₂ s.1 = Sum.inl (c₂ s) then (1 : ℂ) else 0)
    else 0

theorem uglobal_conj_qutritClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (S : Finset Site)
    (M : Matrix (S → ZMod 3) (S → ZMod 3) ℚ) :
    (UGlobal eQubit)ᴴ * (qutritClause eQubit S M).toMatrix * UGlobal eQubit =
      liftQutritToCfg S M := by
  ext cfg₁ cfg₂
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← (Fintype.sum_prod_type (fun xy : Kitaev.Qubits (Fin N) × Kitaev.Qubits (Fin N) =>
    (UGlobal eQubit)ᴴ cfg₁ xy.1 * (qutritClause eQubit S M).toMatrix xy.1 xy.2 *
    UGlobal eQubit xy.2 cfg₂))]
  rw [← Equiv.sum_comp (pairSiteBitsEquiv eQubit).symm]
  have hexpand :
      ∀ p : Site → B3 × B3,
        (UGlobal eQubit)ᴴ cfg₁ ((pairSiteBitsEquiv eQubit).symm p).1 *
        (qutritClause eQubit S M).toMatrix
          ((pairSiteBitsEquiv eQubit).symm p).1 ((pairSiteBitsEquiv eQubit).symm p).2 *
        UGlobal eQubit ((pairSiteBitsEquiv eQubit).symm p).2 cfg₂ =
        ∑ c₁ : (S → ZMod 3), ∑ c₂ : (S → ZMod 3),
          (M c₁ c₂ : ℂ) *
          ∏ s : Site,
            if hs : s ∈ S then
              (U8C (p s).1 (cfg₁ s) * J3C (p s).1 (c₁ ⟨s, hs⟩)) *
              (U8C (p s).2 (cfg₂ s) * J3C (p s).2 (c₂ ⟨s, hs⟩))
            else
              U8C (p s).1 (cfg₁ s) * (if (p s).1 = (p s).2 then (1 : ℂ) else 0) *
                U8C (p s).2 (cfg₂ s) := by
    intro p
    let x := ((pairSiteBitsEquiv eQubit).symm p).1
    let y := ((pairSiteBitsEquiv eQubit).symm p).2
    have hx : ∀ s, siteBitsEquiv eQubit x s = (p s).1 := fun s => by simp [x, pairSiteBitsEquiv]
    have hy : ∀ s, siteBitsEquiv eQubit y s = (p s).2 := fun s => by simp [y, pairSiteBitsEquiv]
    have hto :
        (qutritClause eQubit S M).toMatrix x y =
          if ∀ s : Site, s ∉ S → (p s).1 = (p s).2 then
            ∑ c₁ : (S → ZMod 3), ∑ c₂ : (S → ZMod 3),
              (∏ s : S, J3C (p s.1).1 (c₁ s)) * (M c₁ c₂ : ℂ) *
              (∏ s : S, J3C (p s.1).2 (c₂ s))
          else 0 := by
      unfold LocalProjectorClause.toMatrix qutritClause
      rw [Kitaev.inflate_apply]
      simp only [splitSites_off_eq_iff, hx, hy]
      by_cases hoff : ∀ s : Site, s ∉ S → (p s).1 = (p s).2
      · rw [ite_eq_left hoff, ite_eq_left hoff]
        have honx : ∀ s : S, onSiteBits eQubit (Kitaev.splitSites (qubitSupport eQubit S) x).1 s =
            (p s.1).1 := fun s => by rw [← hx s.1]; ext t; rfl
        have hony : ∀ s : S, onSiteBits eQubit (Kitaev.splitSites (qubitSupport eQubit S) y).1 s =
            (p s.1).2 := fun s => by rw [← hy s.1]; ext t; rfl
        simp [J3C, honx, hony, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      · rw [ite_eq_right hoff, ite_eq_right hoff]
    change (UGlobal eQubit)ᴴ cfg₁ x * (qutritClause eQubit S M).toMatrix x y *
      UGlobal eQubit y cfg₂ = _
    rw [UGlobal_conjTranspose_apply, UGlobal, Matrix.of_apply, hto]
    simp_rw [hx, hy]
    by_cases hoff : ∀ s : Site, s ∉ S → (p s).1 = (p s).2
    · rw [ite_eq_left hoff]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      have hprodS : ∀ (f : S → ℂ), (∏ s : S, f s) = ∏ s ∈ S.attach, f s := fun _ => rfl
      rw [hprodS (fun s => J3C (p s.1).1 (c₁ s)), hprodS (fun s => J3C (p s.1).2 (c₂ s))]
      rw [← Finset.prod_sdiff (Finset.subset_univ S),
          ← Finset.prod_sdiff (Finset.subset_univ S) (f := fun s => U8C (p s).2 (cfg₂ s))]
      conv_rhs => arg 2; rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      have hoff_prod :
          (∏ s ∈ Finset.univ \ S, U8C (p s).1 (cfg₁ s)) *
          (∏ s ∈ Finset.univ \ S, U8C (p s).2 (cfg₂ s)) =
          ∏ s ∈ Finset.univ \ S,
            (if hs : s ∈ S then
              (U8C (p s).1 (cfg₁ s) * J3C (p s).1 (c₁ ⟨s, hs⟩)) *
              (U8C (p s).2 (cfg₂ s) * J3C (p s).2 (c₂ ⟨s, hs⟩))
            else
              U8C (p s).1 (cfg₁ s) * (if (p s).1 = (p s).2 then 1 else 0) *
                U8C (p s).2 (cfg₂ s)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s hs => ?_
        have hns : s ∉ S := (Finset.mem_sdiff.mp hs).2
        simp [hns, hoff s hns]
      have hon_prod :
          (∏ s ∈ S, U8C (p s).1 (cfg₁ s)) * (∏ s ∈ S.attach, J3C (p s.1).1 (c₁ s)) *
          ((∏ s ∈ S, U8C (p s).2 (cfg₂ s)) * (∏ s ∈ S.attach, J3C (p s.1).2 (c₂ s))) =
          ∏ s ∈ S,
            (if hs : s ∈ S then
              (U8C (p s).1 (cfg₁ s) * J3C (p s).1 (c₁ ⟨s, hs⟩)) *
              (U8C (p s).2 (cfg₂ s) * J3C (p s).2 (c₂ ⟨s, hs⟩))
            else
              U8C (p s).1 (cfg₁ s) * (if (p s).1 = (p s).2 then 1 else 0) *
                U8C (p s).2 (cfg₂ s)) := by
        rw [← Finset.prod_attach S (fun s => U8C (p s).1 (cfg₁ s)),
            ← Finset.prod_attach S (fun s => U8C (p s).2 (cfg₂ s))]
        conv_rhs => rw [← Finset.prod_attach S]
        simp_rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ⟨s, hs⟩ _ => ?_
        simp only [hs, ↓reduceDIte]
      calc
        ((∏ s ∈ Finset.univ \ S, U8C (p s).1 (cfg₁ s)) * ∏ s ∈ S, U8C (p s).1 (cfg₁ s)) *
          ((∏ s ∈ S.attach, J3C (p s.1).1 (c₁ s)) * (M c₁ c₂ : ℂ) *
           (∏ s ∈ S.attach, J3C (p s.1).2 (c₂ s))) *
          ((∏ s ∈ Finset.univ \ S, U8C (p s).2 (cfg₂ s)) * ∏ s ∈ S, U8C (p s).2 (cfg₂ s))
          = (M c₁ c₂ : ℂ) *
            (((∏ s ∈ Finset.univ \ S, U8C (p s).1 (cfg₁ s)) *
              (∏ s ∈ Finset.univ \ S, U8C (p s).2 (cfg₂ s))) *
             ((∏ s ∈ S, U8C (p s).1 (cfg₁ s)) * (∏ s ∈ S.attach, J3C (p s.1).1 (c₁ s)) *
              ((∏ s ∈ S, U8C (p s).2 (cfg₂ s)) * (∏ s ∈ S.attach, J3C (p s.1).2 (c₂ s))))) := by
              ring
        _ = _ := by rw [hoff_prod, hon_prod]
    · rw [ite_eq_right hoff, mul_zero, zero_mul]
      push Not at hoff
      obtain ⟨s₁, hns₁, hp₁⟩ := hoff
      symm
      refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ s₁)]
      · ring
      · simp [hns₁, hp₁]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Site → B3 × B3)), ← Finset.mul_sum]
  have hprod_eval :
      ∀ c₁ c₂ : (S → ZMod 3),
        (∑ p : Site → B3 × B3,
          ∏ s : Site,
            if hs : s ∈ S then
              (U8C (p s).1 (cfg₁ s) * J3C (p s).1 (c₁ ⟨s, hs⟩)) *
              (U8C (p s).2 (cfg₂ s) * J3C (p s).2 (c₂ ⟨s, hs⟩))
            else
              U8C (p s).1 (cfg₁ s) * (if (p s).1 = (p s).2 then (1 : ℂ) else 0) *
                U8C (p s).2 (cfg₂ s)) =
        (if ∀ s : Site, s ∉ S → cfg₁ s = cfg₂ s then 1 else 0) *
        (if ∀ s : S, cfg₁ s.1 = Sum.inl (c₁ s) then 1 else 0) *
        (if ∀ s : S, cfg₂ s.1 = Sum.inl (c₂ s) then 1 else 0) := by
    intro c₁ c₂
    rw [← (Fintype.prod_sum (fun (s : Site) (b : B3 × B3) =>
      if hs : s ∈ S then
        (U8C b.1 (cfg₁ s) * J3C b.1 (c₁ ⟨s, hs⟩)) *
        (U8C b.2 (cfg₂ s) * J3C b.2 (c₂ ⟨s, hs⟩))
      else
        U8C b.1 (cfg₁ s) * (if b.1 = b.2 then (1 : ℂ) else 0) * U8C b.2 (cfg₂ s)))]
    have hsite :
        ∀ s : Site,
          (∑ b : B3 × B3,
            if hs : s ∈ S then
              (U8C b.1 (cfg₁ s) * J3C b.1 (c₁ ⟨s, hs⟩)) *
              (U8C b.2 (cfg₂ s) * J3C b.2 (c₂ ⟨s, hs⟩))
            else
              U8C b.1 (cfg₁ s) * (if b.1 = b.2 then (1 : ℂ) else 0) *
                U8C b.2 (cfg₂ s)) =
          if hs : s ∈ S then
            (if cfg₁ s = Sum.inl (c₁ ⟨s, hs⟩) then 1 else 0) *
            (if cfg₂ s = Sum.inl (c₂ ⟨s, hs⟩) then 1 else 0)
          else
            (if cfg₁ s = cfg₂ s then 1 else 0) := by
      intro s
      by_cases hs : s ∈ S
      · simp only [hs, ↓reduceDIte, Fintype.sum_prod_type]
        have hfac :
            (∑ b₁ : B3, ∑ b₂ : B3,
              (U8C b₁ (cfg₁ s) * J3C b₁ (c₁ ⟨s, hs⟩)) *
              (U8C b₂ (cfg₂ s) * J3C b₂ (c₂ ⟨s, hs⟩))) =
            (∑ b₁ : B3, U8C b₁ (cfg₁ s) * J3C b₁ (c₁ ⟨s, hs⟩)) *
            (∑ b₂ : B3, U8C b₂ (cfg₂ s) * J3C b₂ (c₂ ⟨s, hs⟩)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => by rw [Finset.mul_sum]
        rw [hfac, U8C_transpose_J3C_apply, U8C_transpose_J3C_apply]
      · simp only [hs, ↓reduceDIte, Fintype.sum_prod_type]
        have hdiag : ∀ b₁ : B3,
            (∑ b₂ : B3, U8C b₁ (cfg₁ s) * (if b₁ = b₂ then (1 : ℂ) else 0) * U8C b₂ (cfg₂ s)) =
            U8C b₁ (cfg₁ s) * U8C b₁ (cfg₂ s) := by
          intro b₁
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₂ _ hb₂; simp [Ne.symm hb₂]
          · intro h; exact (h (Finset.mem_univ b₁)).elim
        simp_rw [hdiag]
        have h := congrFun (congrFun U8C_conjTranspose_mul_self (cfg₁ s)) (cfg₂ s)
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        rw [← h]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        simp [U8C, Matrix.conjTranspose_apply]
    simp_rw [hsite]
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have hp1 :
        (∏ s ∈ Finset.univ \ S,
          if hs : s ∈ S then
            (if cfg₁ s = Sum.inl (c₁ ⟨s, hs⟩) then (1 : ℂ) else 0) *
            (if cfg₂ s = Sum.inl (c₂ ⟨s, hs⟩) then 1 else 0)
          else (if cfg₁ s = cfg₂ s then 1 else 0)) =
        if ∀ s : Site, s ∉ S → cfg₁ s = cfg₂ s then 1 else 0 := by
      by_cases hall : ∀ s : Site, s ∉ S → cfg₁ s = cfg₂ s
      · rw [ite_eq_left hall]
        refine Finset.prod_eq_one fun s hs => ?_
        have hns : s ∉ S := (Finset.mem_sdiff.mp hs).2
        simp [hns, hall s hns]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨s₀, hns₀, hne₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₀, hns₀⟩) ?_
        simp [hns₀, hne₀]
    have hp2 :
        (∏ s ∈ S,
          if hs : s ∈ S then
            (if cfg₁ s = Sum.inl (c₁ ⟨s, hs⟩) then (1 : ℂ) else 0) *
            (if cfg₂ s = Sum.inl (c₂ ⟨s, hs⟩) then 1 else 0)
          else (if cfg₁ s = cfg₂ s then 1 else 0)) =
        (if ∀ s : S, cfg₁ s.1 = Sum.inl (c₁ s) then 1 else 0) *
        (if ∀ s : S, cfg₂ s.1 = Sum.inl (c₂ s) then 1 else 0) := by
      rw [← Finset.prod_attach S]
      have hsimp :
          (∏ s ∈ S.attach,
            if hs : s.1 ∈ S then
              (if cfg₁ s.1 = Sum.inl (c₁ ⟨s.1, hs⟩) then (1 : ℂ) else 0) *
              (if cfg₂ s.1 = Sum.inl (c₂ ⟨s.1, hs⟩) then 1 else 0)
            else (if cfg₁ s.1 = cfg₂ s.1 then 1 else 0)) =
          (∏ s : S, if cfg₁ s.1 = Sum.inl (c₁ s) then (1 : ℂ) else 0) *
          (∏ s : S, if cfg₂ s.1 = Sum.inl (c₂ s) then (1 : ℂ) else 0) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ⟨s, hs⟩ _ => by simp [hs]
      rw [hsimp]
      congr 1
      · by_cases h1 : ∀ s : S, cfg₁ s.1 = Sum.inl (c₁ s)
        · rw [ite_eq_left h1]; exact Finset.prod_eq_one fun s _ => by rw [ite_eq_left (h1 s)]
        · rw [ite_eq_right h1]; push Not at h1; obtain ⟨s₀, hs₀⟩ := h1
          exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [ite_eq_right hs₀])
      · by_cases h2 : ∀ s : S, cfg₂ s.1 = Sum.inl (c₂ s)
        · rw [ite_eq_left h2]; exact Finset.prod_eq_one fun s _ => by rw [ite_eq_left (h2 s)]
        · rw [ite_eq_right h2]; push Not at h2; obtain ⟨s₀, hs₀⟩ := h2
          exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [ite_eq_right hs₀])
    rw [hp1, hp2]; ring
  simp_rw [hprod_eval]
  unfold liftQutritToCfg
  dsimp only [Matrix.of_apply]
  by_cases hoff : ∀ s : Site, s ∉ S → cfg₁ s = cfg₂ s
  · simp_rw [ite_eq_left hoff]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
  · simp_rw [ite_eq_right hoff]
    refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by ring

/-! ### Unitary Equivalence Transport and Closed-Form `Cfg Site` Algebra -/

theorem eq_of_uglobal_conj_eq {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3)
    {A B : Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ}
    (h : (UGlobal eQubit)ᴴ * A * UGlobal eQubit = (UGlobal eQubit)ᴴ * B * UGlobal eQubit) :
    A = B := by
  have hU1 := UGlobal_mul_conjTranspose_self eQubit
  calc
    A = (UGlobal eQubit * (UGlobal eQubit)ᴴ) * A * (UGlobal eQubit * (UGlobal eQubit)ᴴ) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = UGlobal eQubit * ((UGlobal eQubit)ᴴ * A * UGlobal eQubit) * (UGlobal eQubit)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = UGlobal eQubit * ((UGlobal eQubit)ᴴ * B * UGlobal eQubit) * (UGlobal eQubit)ᴴ := by
          rw [h]
    _ = (UGlobal eQubit * (UGlobal eQubit)ᴴ) * B * (UGlobal eQubit * (UGlobal eQubit)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = B := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

theorem isOrthogonalProjector_of_uglobal_conj {Site : Type*} [Fintype Site] [DecidableEq Site]
    {N : ℕ} (eQubit : Fin N ≃ Site × Fin 3)
    {P : Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ}
    (h : IsOrthogonalProjector ((UGlobal eQubit)ᴴ * P * UGlobal eQubit)) :
    IsOrthogonalProjector P := by
  obtain ⟨hH, hIdem⟩ := h
  refine ⟨?_, ?_⟩
  · apply eq_of_uglobal_conj_eq eQubit
    have hadj : ((UGlobal eQubit)ᴴ * P * UGlobal eQubit)ᴴ =
        (UGlobal eQubit)ᴴ * Pᴴ * UGlobal eQubit := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← hadj, hH]
  · apply eq_of_uglobal_conj_eq eQubit
    have hmul : ((UGlobal eQubit)ᴴ * P * UGlobal eQubit) *
        ((UGlobal eQubit)ᴴ * P * UGlobal eQubit) =
        (UGlobal eQubit)ᴴ * (P * P) * UGlobal eQubit := by
      calc
        ((UGlobal eQubit)ᴴ * P * UGlobal eQubit) * ((UGlobal eQubit)ᴴ * P * UGlobal eQubit)
          = (UGlobal eQubit)ᴴ * P * (UGlobal eQubit * (UGlobal eQubit)ᴴ) * P * UGlobal eQubit := by
              simp only [Matrix.mul_assoc]
        _ = (UGlobal eQubit)ᴴ * (P * P) * UGlobal eQubit := by
              rw [UGlobal_mul_conjTranspose_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [← hmul, hIdem]

theorem commute_of_uglobal_conj_commute {Site : Type*} [Fintype Site] [DecidableEq Site]
    {N : ℕ} (eQubit : Fin N ≃ Site × Fin 3)
    {A B : Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ}
    (h : ((UGlobal eQubit)ᴴ * A * UGlobal eQubit) * ((UGlobal eQubit)ᴴ * B * UGlobal eQubit) =
         ((UGlobal eQubit)ᴴ * B * UGlobal eQubit) * ((UGlobal eQubit)ᴴ * A * UGlobal eQubit)) :
    A * B = B * A := by
  apply eq_of_uglobal_conj_eq eQubit
  have hmul : ∀ X Y : Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ,
      ((UGlobal eQubit)ᴴ * X * UGlobal eQubit) * ((UGlobal eQubit)ᴴ * Y * UGlobal eQubit) =
        (UGlobal eQubit)ᴴ * (X * Y) * UGlobal eQubit := by
    intro X Y
    calc
      ((UGlobal eQubit)ᴴ * X * UGlobal eQubit) * ((UGlobal eQubit)ᴴ * Y * UGlobal eQubit)
        = (UGlobal eQubit)ᴴ * X * (UGlobal eQubit * (UGlobal eQubit)ᴴ) * Y * UGlobal eQubit := by
            simp only [Matrix.mul_assoc]
      _ = (UGlobal eQubit)ᴴ * (X * Y) * UGlobal eQubit := by
            rw [UGlobal_mul_conjTranspose_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [← hmul A B, ← hmul B A, h]

/-- Extract the qutrit coordinate (`0` on defect states). -/
def getQutrit : ZMod 3 ⊕ Fin 5 → ZMod 3
  | Sum.inl c => c
  | Sum.inr _ => 0

theorem liftQutritToCfg_apply {Site : Type*} [Fintype Site] [DecidableEq Site]
    (S : Finset Site) (M : Matrix (S → ZMod 3) (S → ZMod 3) ℚ)
    (cfg₁ cfg₂ : Cfg Site) :
    liftQutritToCfg S M cfg₁ cfg₂ =
      if (∀ s : Site, s ∉ S → cfg₁ s = cfg₂ s) ∧
         (∀ s ∈ S, (cfg₁ s).isLeft) ∧ (∀ s ∈ S, (cfg₂ s).isLeft) then
        (M (fun s : S => getQutrit (cfg₁ s.1)) (fun s : S => getQutrit (cfg₂ s.1)) : ℂ)
      else 0 := by
  unfold liftQutritToCfg
  dsimp only [Matrix.of_apply]
  by_cases hoff : ∀ s : Site, s ∉ S → cfg₁ s = cfg₂ s
  · rw [ite_eq_left hoff]
    by_cases hL : (∀ s ∈ S, (cfg₁ s).isLeft) ∧ (∀ s ∈ S, (cfg₂ s).isLeft)
    · rw [ite_eq_left ⟨hoff, hL⟩]
      let c₁₀ : S → ZMod 3 := fun s => getQutrit (cfg₁ s.1)
      let c₂₀ : S → ZMod 3 := fun s => getQutrit (cfg₂ s.1)
      have hc₁₀ : ∀ s : S, cfg₁ s.1 = Sum.inl (c₁₀ s) := by
        intro ⟨s, hs⟩
        have hl := hL.1 s hs
        rcases hcs : cfg₁ s with c | d
        · simp [c₁₀, getQutrit, hcs]
        · simp [hcs] at hl
      have hc₂₀ : ∀ s : S, cfg₂ s.1 = Sum.inl (c₂₀ s) := by
        intro ⟨s, hs⟩
        have hl := hL.2 s hs
        rcases hcs : cfg₂ s with c | d
        · simp [c₂₀, getQutrit, hcs]
        · simp [hcs] at hl
      rw [Finset.sum_eq_single c₁₀]
      · rw [Finset.sum_eq_single c₂₀]
        · rw [ite_eq_left hc₁₀, ite_eq_left hc₂₀]; ring
        · intro c₂ _ hne₂
          have hfalse : ¬ (∀ s : S, cfg₂ s.1 = Sum.inl (c₂ s)) := by
            intro hall; apply hne₂; ext s
            exact Sum.inl.inj ((hall s).symm.trans (hc₂₀ s))
          rw [ite_eq_right hfalse]; ring
        · intro h; exact (h (Finset.mem_univ c₂₀)).elim
      · intro c₁ _ hne₁
        have hfalse : ¬ (∀ s : S, cfg₁ s.1 = Sum.inl (c₁ s)) := by
          intro hall; apply hne₁; ext s
          exact Sum.inl.inj ((hall s).symm.trans (hc₁₀ s))
        refine Finset.sum_eq_zero fun c₂ _ => ?_
        rw [ite_eq_right hfalse]; ring
      · intro h; exact (h (Finset.mem_univ c₁₀)).elim
    · rw [ite_eq_right (fun h => hL h.2)]
      by_cases hL1 : ∀ s ∈ S, (cfg₁ s).isLeft
      · have hL2 : ¬ (∀ s ∈ S, (cfg₂ s).isLeft) := fun h2 => hL ⟨hL1, h2⟩
        push Not at hL2
        obtain ⟨s₀, hs₀, hnot⟩ := hL2
        refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        have hf : ¬ (∀ s : S, cfg₂ s.1 = Sum.inl (c₂ s)) := by
          intro hall
          have h := hall ⟨s₀, hs₀⟩
          simp [h] at hnot
        rw [ite_eq_right hf]; ring
      · push Not at hL1
        obtain ⟨s₀, hs₀, hnot⟩ := hL1
        refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
        have hf : ¬ (∀ s : S, cfg₁ s.1 = Sum.inl (c₁ s)) := by
          intro hall
          have h := hall ⟨s₀, hs₀⟩
          simp [h] at hnot
        rw [ite_eq_right hf]; ring
  · rw [ite_eq_right hoff, ite_eq_right (fun h => hoff h.1)]

/-- Support `Finset Site` of a qutrit vector `w : Site → ZMod 3`. -/
def suppSites {Site : Type*} [Fintype Site] [DecidableEq Site] (w : Site → ZMod 3) : Finset Site :=
  Finset.univ.filter fun s => w s ≠ 0

theorem suppSites_nonempty {Site : Type*} [Fintype Site] [DecidableEq Site]
    {w : Site → ZMod 3} (hw : w ≠ 0) : (suppSites w).Nonempty := by
  have hex : ∃ s : Site, w s ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨s, hs⟩ := hex
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩

/-- Rational qutrit `Z`-check violation matrix `I - Π_{Z(w)=1}` on `(suppSites w → ZMod 3)`. -/
def zQutritMat {Site : Type*} [Fintype Site] [DecidableEq Site] (w : Site → ZMod 3) :
    Matrix (suppSites w → ZMod 3) (suppSites w → ZMod 3) ℚ :=
  Matrix.diagonal fun c => if (∑ s : suppSites w, w s.1 * c s) ≠ 0 then 1 else 0

/-- Rational qutrit shift matrix `c₁ = c₂ + k • u` on `(suppSites u → ZMod 3)`. -/
def shiftQutritMat {Site : Type*} [Fintype Site] [DecidableEq Site]
    (u : Site → ZMod 3) (k : ZMod 3) :
    Matrix (suppSites u → ZMod 3) (suppSites u → ZMod 3) ℚ :=
  Matrix.of fun c₁ c₂ => if ∀ s : suppSites u, c₁ s = c₂ s + k * u s.1 then 1 else 0

/-- Rational qutrit `X`-check violation matrix `I - (1/3)(I + X(u) + X(2 u))` on `(suppSites u → ZMod 3)`. -/
def xQutritMat {Site : Type*} [Fintype Site] [DecidableEq Site] (u : Site → ZMod 3) :
    Matrix (suppSites u → ZMod 3) (suppSites u → ZMod 3) ℚ :=
  (1 / 3 : ℚ) • ((2 : ℚ) • (1 : Matrix (suppSites u → ZMod 3) (suppSites u → ZMod 3) ℚ) -
    shiftQutritMat u 1 - shiftQutritMat u 2)

/-- Rational `Z`-check `LocalProjectorClause N` for `w : Site → ZMod 3`. -/
def zClauseOfVec {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (w : Site → ZMod 3) : LocalProjectorClause N :=
  qutritClause eQubit (suppSites w) (zQutritMat w)

/-- Rational `X`-check `LocalProjectorClause N` for `u : Site → ZMod 3`. -/
def xClauseOfVec {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (u : Site → ZMod 3) : LocalProjectorClause N :=
  qutritClause eQubit (suppSites u) (xQutritMat u)

theorem zQutritMat_ne_zero {Site : Type*} [Fintype Site] [DecidableEq Site]
    {w : Site → ZMod 3} (hw : w ≠ 0) : zQutritMat w ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ := suppSites_nonempty hw
  have hws₀ : w s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  let c₀ : suppSites w → ZMod 3 := Pi.single ⟨s₀, hs₀⟩ 1
  intro h0
  have hent : zQutritMat w c₀ c₀ = 0 := by rw [h0]; rfl
  unfold zQutritMat at hent
  rw [Matrix.diagonal_apply_eq] at hent
  have hsum : (∑ s : suppSites w, w s.1 * c₀ s) = w s₀ := by
    rw [Finset.sum_eq_single ⟨s₀, hs₀⟩]
    · simp [c₀]
    · intro s _ hs; simp [c₀, Pi.single_eq_of_ne hs]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, ite_eq_left hws₀] at hent
  norm_num at hent

theorem xQutritMat_ne_zero {Site : Type*} [Fintype Site] [DecidableEq Site]
    {u : Site → ZMod 3} (hu : u ≠ 0) : xQutritMat u ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ := suppSites_nonempty hu
  have hus₀ : u s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  let c₀ : suppSites u → ZMod 3 := 0
  intro h0
  have hent : xQutritMat u c₀ c₀ = 0 := by rw [h0]; rfl
  unfold xQutritMat at hent
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte] at hent
  have hf1 : shiftQutritMat u 1 c₀ c₀ = 0 := by
    unfold shiftQutritMat; dsimp only [Matrix.of_apply]
    have hnot : ¬ (∀ s : suppSites u, c₀ s = c₀ s + 1 * u s.1) := by
      intro hall
      have h := hall ⟨s₀, hs₀⟩
      dsimp [c₀] at h
      exact hus₀ (by linear_combination -h)
    rw [ite_eq_right hnot]
  have hf2 : shiftQutritMat u 2 c₀ c₀ = 0 := by
    unfold shiftQutritMat; dsimp only [Matrix.of_apply]
    have hnot : ¬ (∀ s : suppSites u, c₀ s = c₀ s + 2 * u s.1) := by
      intro hall
      have h := hall ⟨s₀, hs₀⟩
      dsimp [c₀] at h
      have h2 : (2 : ZMod 3) * u s₀ = 0 := by linear_combination -h
      have h4 : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
      have h3 : u s₀ = (2 : ZMod 3) * ((2 : ZMod 3) * u s₀) := by
        rw [← mul_assoc, h4, one_mul]
      rw [h2, mul_zero] at h3
      exact hus₀ h3
    rw [ite_eq_right hnot]
  rw [hf1, hf2] at hent
  norm_num at hent

/-- Shift a configuration `cfg : Cfg Site` on qutrit coordinates by `v : Site → ZMod 3`, leaving
defect coordinates unchanged. -/
def shiftCfg {Site : Type*} (v : Site → ZMod 3) (cfg : Cfg Site) : Cfg Site :=
  fun s =>
    match cfg s with
    | Sum.inl c => Sum.inl (c + v s)
    | Sum.inr d => Sum.inr d

@[simp]
theorem shiftCfg_zero {Site : Type*} (cfg : Cfg Site) :
    shiftCfg (0 : Site → ZMod 3) cfg = cfg := by
  ext s; unfold shiftCfg; rcases h : cfg s with c | d <;> simp

theorem shiftCfg_add {Site : Type*} (v₁ v₂ : Site → ZMod 3) (cfg : Cfg Site) :
    shiftCfg v₁ (shiftCfg v₂ cfg) = shiftCfg (v₁ + v₂) cfg := by
  ext s; unfold shiftCfg
  rcases h : cfg s with c | d
  · dsimp; congr 1; ring
  · rfl

@[simp]
theorem shiftCfg_isLeft {Site : Type*} (v : Site → ZMod 3) (cfg : Cfg Site) (s : Site) :
    (shiftCfg v cfg s).isLeft = (cfg s).isLeft := by
  unfold shiftCfg; rcases h : cfg s with c | d <;> rfl

@[simp]
theorem shiftCfg_isRight {Site : Type*} (v : Site → ZMod 3) (cfg : Cfg Site) (s : Site) :
    (shiftCfg v cfg s).isRight = (cfg s).isRight := by
  unfold shiftCfg; rcases h : cfg s with c | d <;> rfl

/-- Partial-shift matrix on `Cfg Site`: requires all `s ∈ S` to be valid qutrits and shifts by `v`. -/
def shiftCfgMat {Site : Type*} [Fintype Site] [DecidableEq Site]
    (S : Finset Site) (v : Site → ZMod 3) : Matrix (Cfg Site) (Cfg Site) ℂ :=
  Matrix.of fun cfg₁ cfg₂ =>
    if (∀ s ∈ S, (cfg₂ s).isLeft) ∧ cfg₁ = shiftCfg v cfg₂ then 1 else 0

theorem shiftCfgMat_mul {Site : Type*} [Fintype Site] [DecidableEq Site]
    (S₁ S₂ : Finset Site) (v₁ v₂ : Site → ZMod 3) :
    shiftCfgMat S₁ v₁ * shiftCfgMat S₂ v₂ = shiftCfgMat (S₁ ∪ S₂) (v₁ + v₂) := by
  ext cfg₁ cfg₃
  rw [Matrix.mul_apply]
  unfold shiftCfgMat
  dsimp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (shiftCfg v₂ cfg₃)]
  · simp only [Finset.mem_union, shiftCfg_isLeft, shiftCfg_add, and_true]
    by_cases h₃ : (∀ s : Site, s ∈ S₁ ∨ s ∈ S₂ → (cfg₃ s).isLeft) ∧ cfg₁ = shiftCfg (v₁ + v₂) cfg₃
    · have h₁ : (∀ s ∈ S₁, (cfg₃ s).isLeft) ∧ cfg₁ = shiftCfg (v₁ + v₂) cfg₃ :=
        ⟨fun s hs => h₃.1 s (Or.inl hs), h₃.2⟩
      have h₂ : ∀ s ∈ S₂, (cfg₃ s).isLeft := fun s hs => h₃.1 s (Or.inr hs)
      rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃]; ring
    · rw [ite_eq_right h₃]
      by_cases h₁ : (∀ s ∈ S₁, (cfg₃ s).isLeft) ∧ cfg₁ = shiftCfg (v₁ + v₂) cfg₃
      · have h₂ : ¬ (∀ s ∈ S₂, (cfg₃ s).isLeft) := by
          intro h2; apply h₃
          refine ⟨fun s hs => ?_, h₁.2⟩
          rcases hs with hs | hs
          · exact h₁.1 s hs
          · exact h2 s hs
        rw [ite_eq_left h₁, ite_eq_right h₂]; ring
      · rw [ite_eq_right h₁, zero_mul]
  · intro cfg₂ _ hne
    have hnot : ¬ ((∀ s ∈ S₂, (cfg₃ s).isLeft) ∧ cfg₂ = shiftCfg v₂ cfg₃) :=
      fun h => hne h.2
    rw [ite_eq_right hnot, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem shiftCfgMat_conjTranspose {Site : Type*} [Fintype Site] [DecidableEq Site]
    (S : Finset Site) (v : Site → ZMod 3) :
    (shiftCfgMat S v)ᴴ = shiftCfgMat S (-v) := by
  ext cfg₁ cfg₂
  unfold shiftCfgMat
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have heq_iff : cfg₂ = shiftCfg v cfg₁ ↔ cfg₁ = shiftCfg (-v) cfg₂ := by
    constructor
    · intro h; rw [h, shiftCfg_add, neg_add_cancel, shiftCfg_zero]
    · intro h; rw [h, shiftCfg_add, add_neg_cancel, shiftCfg_zero]
  by_cases h₁ : (∀ s ∈ S, (cfg₁ s).isLeft) ∧ cfg₂ = shiftCfg v cfg₁
  · have h₂ : (∀ s ∈ S, (cfg₂ s).isLeft) ∧ cfg₁ = shiftCfg (-v) cfg₂ := by
      refine ⟨?_, heq_iff.mp h₁.2⟩
      intro s hs; rw [h₁.2, shiftCfg_isLeft]; exact h₁.1 s hs
    rw [ite_eq_left h₁, ite_eq_left h₂, star_one]
  · have h₂ : ¬ ((∀ s ∈ S, (cfg₂ s).isLeft) ∧ cfg₁ = shiftCfg (-v) cfg₂) := by
      intro h2; apply h₁
      refine ⟨?_, heq_iff.mpr h2.2⟩
      intro s hs; rw [h2.2, shiftCfg_isLeft]; exact h2.1 s hs
    rw [ite_eq_right h₁, ite_eq_right h₂, star_zero]

theorem diagonal_commute_shiftCfgMat {Site : Type*} [Fintype Site] [DecidableEq Site]
    (d : Cfg Site → ℂ) (S : Finset Site) (v : Site → ZMod 3)
    (hinv : ∀ cfg : Cfg Site, (∀ s ∈ S, (cfg s).isLeft) → d (shiftCfg v cfg) = d cfg) :
    Matrix.diagonal d * shiftCfgMat S v = shiftCfgMat S v * Matrix.diagonal d := by
  ext cfg₁ cfg₂
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, shiftCfgMat, Matrix.of_apply]
  by_cases h : (∀ s ∈ S, (cfg₂ s).isLeft) ∧ cfg₁ = shiftCfg v cfg₂
  · rw [ite_eq_left h, mul_one, one_mul, h.2, hinv cfg₂ h.1]
  · rw [ite_eq_right h, mul_zero, zero_mul]

theorem uglobal_conj_zClauseOfVec {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (w : Site → ZMod 3) :
    (UGlobal eQubit)ᴴ * (zClauseOfVec eQubit w).toMatrix * UGlobal eQubit =
      Matrix.diagonal (fun cfg : Cfg Site =>
        if (∀ s ∈ suppSites w, (cfg s).isLeft) ∧
           (∑ s : Site, w s * getQutrit (cfg s)) ≠ 0 then (1 : ℂ) else 0) := by
  unfold zClauseOfVec
  rw [uglobal_conj_qutritClause]
  ext cfg₁ cfg₂
  rw [liftQutritToCfg_apply, Matrix.diagonal_apply]
  have hsum_eq : ∀ cfg : Cfg Site,
      (∑ s : suppSites w, w s.1 * getQutrit (cfg s.1)) =
      ∑ s : Site, w s * getQutrit (cfg s) := by
    intro cfg
    have h1 : (∑ s : suppSites w, w s.1 * getQutrit (cfg s.1)) =
        ∑ s ∈ suppSites w, w s * getQutrit (cfg s) := by
      exact Finset.sum_attach (suppSites w) (fun s => w s * getQutrit (cfg s))
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hns => ?_
    have hw0 : w s = 0 := by
      unfold suppSites at hns; simp at hns; exact hns
    rw [hw0, zero_mul]
  by_cases hcfg : cfg₁ = cfg₂
  · subst hcfg
    rw [ite_eq_left rfl]
    unfold zQutritMat
    rw [Matrix.diagonal_apply_eq, hsum_eq]
    by_cases hL : ∀ s ∈ suppSites w, (cfg₁ s).isLeft
    · have h1 : (∀ s : Site, s ∉ suppSites w → cfg₁ s = cfg₁ s) ∧
          (∀ s ∈ suppSites w, (cfg₁ s).isLeft) ∧ (∀ s ∈ suppSites w, (cfg₁ s).isLeft) :=
        ⟨fun _ _ => rfl, hL, hL⟩
      rw [ite_eq_left h1]
      by_cases hsum : (∑ s : Site, w s * getQutrit (cfg₁ s)) ≠ 0
      · rw [ite_eq_left hsum, ite_eq_left ⟨hL, hsum⟩]; simp
      · rw [ite_eq_right hsum, ite_eq_right (fun h => hsum h.2)]; simp
    · rw [ite_eq_right (fun h => hL h.2.1), ite_eq_right (fun h => hL h.1)]
  · rw [ite_eq_right hcfg]
    by_cases hoff : (∀ s : Site, s ∉ suppSites w → cfg₁ s = cfg₂ s) ∧
        (∀ s ∈ suppSites w, (cfg₁ s).isLeft) ∧ (∀ s ∈ suppSites w, (cfg₂ s).isLeft)
    · rw [ite_eq_left hoff]
      unfold zQutritMat
      have hne_c : (fun s : suppSites w => getQutrit (cfg₁ s.1)) ≠
          (fun s : suppSites w => getQutrit (cfg₂ s.1)) := by
        intro heq
        apply hcfg; ext s
        by_cases hs : s ∈ suppSites w
        · have hl1 := hoff.2.1 s hs
          have hl2 := hoff.2.2 s hs
          have hg := congrFun heq ⟨s, hs⟩
          rcases h1 : cfg₁ s with c₁ | d₁ <;> rcases h2 : cfg₂ s with c₂ | d₂
          · dsimp [getQutrit] at hg; rw [h1, h2] at hg; exact congrArg Sum.inl hg
          · simp [h2] at hl2
          · simp [h1] at hl1
          · simp [h1] at hl1
        · exact hoff.1 s hs
      rw [Matrix.diagonal_apply_ne _ hne_c, Rat.cast_zero]
    · rw [ite_eq_right hoff]

theorem uglobal_conj_xClauseOfVec {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (u : Site → ZMod 3) :
    (UGlobal eQubit)ᴴ * (xClauseOfVec eQubit u).toMatrix * UGlobal eQubit =
      (1 / 3 : ℂ) • ((2 : ℂ) • shiftCfgMat (suppSites u) 0 -
        shiftCfgMat (suppSites u) u - shiftCfgMat (suppSites u) ((2 : ZMod 3) • u)) := by
  unfold xClauseOfVec
  rw [uglobal_conj_qutritClause]
  ext cfg₁ cfg₂
  rw [liftQutritToCfg_apply]
  have hshift_k : ∀ k : ZMod 3,
      (if (∀ s : Site, s ∉ suppSites u → cfg₁ s = cfg₂ s) ∧
          (∀ s ∈ suppSites u, (cfg₁ s).isLeft) ∧ (∀ s ∈ suppSites u, (cfg₂ s).isLeft) then
        (if ∀ s : suppSites u, getQutrit (cfg₁ s.1) = getQutrit (cfg₂ s.1) + k * u s.1
         then (1 : ℂ) else 0)
       else 0) = shiftCfgMat (suppSites u) (k • u) cfg₁ cfg₂ := by
    intro k
    unfold shiftCfgMat
    dsimp only [Matrix.of_apply]
    by_cases hrhs : (∀ s ∈ suppSites u, (cfg₂ s).isLeft) ∧ cfg₁ = shiftCfg (k • u) cfg₂
    · rw [ite_eq_left hrhs]
      have hoff : ∀ s : Site, s ∉ suppSites u → cfg₁ s = cfg₂ s := by
        intro s hns
        have hu0 : u s = 0 := by unfold suppSites at hns; simp at hns; exact hns
        rw [hrhs.2]; unfold shiftCfg
        rcases hcs : cfg₂ s with c | d <;> simp [hu0]
      have hL1 : ∀ s ∈ suppSites u, (cfg₁ s).isLeft := by
        intro s hs; rw [hrhs.2, shiftCfg_isLeft]; exact hrhs.1 s hs
      have hq : ∀ s : suppSites u, getQutrit (cfg₁ s.1) = getQutrit (cfg₂ s.1) + k * u s.1 := by
        intro ⟨s, hs⟩
        have hl2 := hrhs.1 s hs
        rw [hrhs.2]
        rcases h2 : cfg₂ s with c | d
        · unfold shiftCfg; simp [h2, getQutrit]
        · simp [h2] at hl2
      have hall_lhs : (∀ s : Site, s ∉ suppSites u → cfg₁ s = cfg₂ s) ∧
          (∀ s ∈ suppSites u, (cfg₁ s).isLeft) ∧ (∀ s ∈ suppSites u, (cfg₂ s).isLeft) :=
        ⟨hoff, hL1, hrhs.1⟩
      rw [ite_eq_left hall_lhs, ite_eq_left hq]
    · rw [ite_eq_right hrhs]
      by_cases hlhs : (∀ s : Site, s ∉ suppSites u → cfg₁ s = cfg₂ s) ∧
          (∀ s ∈ suppSites u, (cfg₁ s).isLeft) ∧ (∀ s ∈ suppSites u, (cfg₂ s).isLeft)
      · rw [ite_eq_left hlhs]
        have hnotq : ¬ (∀ s : suppSites u,
            getQutrit (cfg₁ s.1) = getQutrit (cfg₂ s.1) + k * u s.1) := by
          intro hq
          apply hrhs
          refine ⟨hlhs.2.2, ?_⟩
          ext s
          by_cases hs : s ∈ suppSites u
          · have hl1 := hlhs.2.1 s hs
            have hl2 := hlhs.2.2 s hs
            have hqs := hq ⟨s, hs⟩
            rcases h1 : cfg₁ s with c₁ | d₁ <;> rcases h2 : cfg₂ s with c₂ | d₂
            · simp [getQutrit, h1, h2] at hqs
              unfold shiftCfg; simp [h2, hqs]
            · simp [h2] at hl2
            · simp [h1] at hl1
            · simp [h1] at hl1
          · have hu0 : u s = 0 := by unfold suppSites at hs; simp at hs; exact hs
            rw [hlhs.1 s hs]; unfold shiftCfg
            rcases hcs : cfg₂ s with c | d <;> simp [hu0]
        rw [ite_eq_right hnotq]
      · rw [ite_eq_right hlhs]
  have h0 := hshift_k 0
  have h1 := hshift_k 1
  have h2 := hshift_k 2
  simp only [zero_smul, one_smul] at h0 h1 h2
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [← h0, ← h1, ← h2]
  unfold xQutritMat shiftQutritMat
  by_cases hc : (∀ s : Site, s ∉ suppSites u → cfg₁ s = cfg₂ s) ∧
      (∀ s ∈ suppSites u, (cfg₁ s).isLeft) ∧ (∀ s ∈ suppSites u, (cfg₂ s).isLeft)
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
    have hone : ((1 : Matrix (suppSites u → ZMod 3) (suppSites u → ZMod 3) ℚ)
        (fun s => getQutrit (cfg₁ s.1)) (fun s => getQutrit (cfg₂ s.1)) : ℂ) =
        if ∀ s : suppSites u, getQutrit (cfg₁ s.1) = getQutrit (cfg₂ s.1) + 0 * u s.1
        then 1 else 0 := by
      simp only [Matrix.one_apply, zero_mul, add_zero, funext_iff]
      split_ifs <;> simp
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    rw [hone]
    split_ifs <;> ring
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]; ring

/-! ### Orthogonal Projector Properties and Pairwise Commutativity -/

private lemma isOrthogonalProjector_diagonal_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] :
    IsOrthogonalProjector (Matrix.diagonal fun i : ι => if p i then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> ring

theorem isOrthogonalProjector_defectClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (s₀ : Site) :
    IsOrthogonalProjector (defectClauseOfSite eQubit s₀).toMatrix := by
  apply isOrthogonalProjector_of_uglobal_conj eQubit
  rw [uglobal_conj_defectClause]
  exact isOrthogonalProjector_diagonal_zero_one (fun cfg : Cfg Site => (cfg s₀).isRight = true)

theorem isOrthogonalProjector_zClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (w : Site → ZMod 3) :
    IsOrthogonalProjector (zClauseOfVec eQubit w).toMatrix := by
  apply isOrthogonalProjector_of_uglobal_conj eQubit
  rw [uglobal_conj_zClauseOfVec]
  exact isOrthogonalProjector_diagonal_zero_one _

theorem isOrthogonalProjector_xClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (u : Site → ZMod 3) :
    IsOrthogonalProjector (xClauseOfVec eQubit u).toMatrix := by
  apply isOrthogonalProjector_of_uglobal_conj eQubit
  rw [uglobal_conj_xClauseOfVec]
  let S := suppSites u
  let T0 := shiftCfgMat S (0 : Site → ZMod 3)
  let T1 := shiftCfgMat S u
  let T2 := shiftCfgMat S ((2 : ZMod 3) • u)
  have hz_neg2 : ∀ a : ZMod 3, - a = 2 * a := by decide
  have hz_neg2m : ∀ a : ZMod 3, - (2 * a) = a := by decide
  have hz_3m : ∀ a : ZMod 3, a + 2 * a = 0 := by decide
  have hz_3m' : ∀ a : ZMod 3, 2 * a + a = 0 := by decide
  have hz_4m : ∀ a : ZMod 3, 2 * a + 2 * a = a := by decide
  have hneg0 : (- (0 : Site → ZMod 3)) = 0 := neg_zero
  have hneg1 : (- u) = (2 : ZMod 3) • u := by ext s; exact hz_neg2 (u s)
  have hneg2 : (- ((2 : ZMod 3) • u)) = u := by ext s; exact hz_neg2m (u s)
  have hu_add_u : u + u = (2 : ZMod 3) • u := by ext s; change u s + u s = 2 * u s; ring
  have hu_add_2u : u + (2 : ZMod 3) • u = 0 := by ext s; exact hz_3m (u s)
  have h2u_add_u : (2 : ZMod 3) • u + u = 0 := by ext s; exact hz_3m' (u s)
  have h2u_add_2u : (2 : ZMod 3) • u + (2 : ZMod 3) • u = u := by ext s; exact hz_4m (u s)
  have hSS : S ∪ S = S := Finset.union_idempotent S
  refine ⟨?_, ?_⟩
  · change ((1 / 3 : ℂ) • ((2 : ℂ) • T0 - T1 - T2))ᴴ = (1 / 3 : ℂ) • ((2 : ℂ) • T0 - T1 - T2)
    have hadj0 : T0ᴴ = T0 := by dsimp only [T0]; rw [shiftCfgMat_conjTranspose, hneg0]
    have hadj1 : T1ᴴ = T2 := by dsimp only [T1, T2]; rw [shiftCfgMat_conjTranspose, hneg1]
    have hadj2 : T2ᴴ = T1 := by dsimp only [T1, T2]; rw [shiftCfgMat_conjTranspose, hneg2]
    ext cfg₁ cfg₂
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hadj0, hadj1, hadj2,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def, map_div₀, map_one,
      map_ofNat]
    ring
  · change ((1 / 3 : ℂ) • ((2 : ℂ) • T0 - T1 - T2)) * ((1 / 3 : ℂ) • ((2 : ℂ) • T0 - T1 - T2)) =
      (1 / 3 : ℂ) • ((2 : ℂ) • T0 - T1 - T2)
    have hm00 : T0 * T0 = T0 := by dsimp only [T0]; rw [shiftCfgMat_mul, hSS, add_zero]
    have hm01 : T0 * T1 = T1 := by dsimp only [T0, T1]; rw [shiftCfgMat_mul, hSS, zero_add]
    have hm02 : T0 * T2 = T2 := by dsimp only [T0, T2]; rw [shiftCfgMat_mul, hSS, zero_add]
    have hm10 : T1 * T0 = T1 := by dsimp only [T0, T1]; rw [shiftCfgMat_mul, hSS, add_zero]
    have hm20 : T2 * T0 = T2 := by dsimp only [T0, T2]; rw [shiftCfgMat_mul, hSS, add_zero]
    have hm11 : T1 * T1 = T2 := by dsimp only [T1, T2]; rw [shiftCfgMat_mul, hSS, hu_add_u]
    have hm12 : T1 * T2 = T0 := by dsimp only [T0, T1, T2]; rw [shiftCfgMat_mul, hSS, hu_add_2u]
    have hm21 : T2 * T1 = T0 := by dsimp only [T0, T1, T2]; rw [shiftCfgMat_mul, hSS, h2u_add_u]
    have hm22 : T2 * T2 = T1 := by dsimp only [T1, T2]; rw [shiftCfgMat_mul, hSS, h2u_add_2u]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      hm00, hm01, hm02, hm10, hm20, hm11, hm12, hm21, hm22]
    ext cfg₁ cfg₂
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

theorem commute_defectClause_defectClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (s₁ s₂ : Site) :
    (defectClauseOfSite eQubit s₁).toMatrix * (defectClauseOfSite eQubit s₂).toMatrix =
    (defectClauseOfSite eQubit s₂).toMatrix * (defectClauseOfSite eQubit s₁).toMatrix := by
  apply commute_of_uglobal_conj_commute eQubit
  rw [uglobal_conj_defectClause, uglobal_conj_defectClause,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext cfg; ring

theorem commute_defectClause_zClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (s₀ : Site) (w : Site → ZMod 3) :
    (defectClauseOfSite eQubit s₀).toMatrix * (zClauseOfVec eQubit w).toMatrix =
    (zClauseOfVec eQubit w).toMatrix * (defectClauseOfSite eQubit s₀).toMatrix := by
  apply commute_of_uglobal_conj_commute eQubit
  rw [uglobal_conj_defectClause, uglobal_conj_zClauseOfVec,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext cfg; ring

theorem commute_zClause_zClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (w₁ w₂ : Site → ZMod 3) :
    (zClauseOfVec eQubit w₁).toMatrix * (zClauseOfVec eQubit w₂).toMatrix =
    (zClauseOfVec eQubit w₂).toMatrix * (zClauseOfVec eQubit w₁).toMatrix := by
  apply commute_of_uglobal_conj_commute eQubit
  rw [uglobal_conj_zClauseOfVec, uglobal_conj_zClauseOfVec,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext cfg; ring

theorem commute_defectClause_xClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (s₀ : Site) (u : Site → ZMod 3) :
    (defectClauseOfSite eQubit s₀).toMatrix * (xClauseOfVec eQubit u).toMatrix =
    (xClauseOfVec eQubit u).toMatrix * (defectClauseOfSite eQubit s₀).toMatrix := by
  apply commute_of_uglobal_conj_commute eQubit
  rw [uglobal_conj_defectClause, uglobal_conj_xClauseOfVec]
  let D := Matrix.diagonal fun cfg : Cfg Site => if (cfg s₀).isRight then (1 : ℂ) else 0
  have hcomm : ∀ v : Site → ZMod 3,
      D * shiftCfgMat (suppSites u) v = shiftCfgMat (suppSites u) v * D := by
    intro v
    refine diagonal_commute_shiftCfgMat _ (suppSites u) v ?_
    intro cfg _; simp
  change D * ((1 / 3 : ℂ) • ((2 : ℂ) • shiftCfgMat (suppSites u) 0 -
    shiftCfgMat (suppSites u) u - shiftCfgMat (suppSites u) ((2 : ZMod 3) • u))) =
    ((1 / 3 : ℂ) • ((2 : ℂ) • shiftCfgMat (suppSites u) 0 -
    shiftCfgMat (suppSites u) u - shiftCfgMat (suppSites u) ((2 : ZMod 3) • u))) * D
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    hcomm 0, hcomm u, hcomm ((2 : ZMod 3) • u)]

theorem commute_xClause_xClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (u₁ u₂ : Site → ZMod 3) :
    (xClauseOfVec eQubit u₁).toMatrix * (xClauseOfVec eQubit u₂).toMatrix =
    (xClauseOfVec eQubit u₂).toMatrix * (xClauseOfVec eQubit u₁).toMatrix := by
  apply commute_of_uglobal_conj_commute eQubit
  rw [uglobal_conj_xClauseOfVec, uglobal_conj_xClauseOfVec]
  have hcomm : ∀ (v₁ v₂ : Site → ZMod 3),
      shiftCfgMat (suppSites u₁) v₁ * shiftCfgMat (suppSites u₂) v₂ =
      shiftCfgMat (suppSites u₂) v₂ * shiftCfgMat (suppSites u₁) v₁ := by
    intro v₁ v₂
    rw [shiftCfgMat_mul, shiftCfgMat_mul, Finset.union_comm, add_comm]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hcomm]
  ext cfg₁ cfg₂
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem commute_zClause_xClause {Site : Type*} [Fintype Site] [DecidableEq Site] {N : ℕ}
    (eQubit : Fin N ≃ Site × Fin 3) (w u : Site → ZMod 3)
    (hortho : w ⬝ᵥ u = 0) :
    (zClauseOfVec eQubit w).toMatrix * (xClauseOfVec eQubit u).toMatrix =
    (xClauseOfVec eQubit u).toMatrix * (zClauseOfVec eQubit w).toMatrix := by
  apply commute_of_uglobal_conj_commute eQubit
  rw [uglobal_conj_zClauseOfVec, uglobal_conj_xClauseOfVec]
  let D := Matrix.diagonal fun cfg : Cfg Site =>
    if (∀ s ∈ suppSites w, (cfg s).isLeft) ∧
       (∑ s : Site, w s * getQutrit (cfg s)) ≠ 0 then (1 : ℂ) else 0
  have hcomm : ∀ k : ZMod 3,
      D * shiftCfgMat (suppSites u) (k • u) = shiftCfgMat (suppSites u) (k • u) * D := by
    intro k
    refine diagonal_commute_shiftCfgMat _ (suppSites u) (k • u) ?_
    intro cfg _
    by_cases hL_w : ∀ s ∈ suppSites w, (cfg s).isLeft
    · have hL_w' : ∀ s ∈ suppSites w, (shiftCfg (k • u) cfg s).isLeft := by
        intro s hs; rw [shiftCfg_isLeft]; exact hL_w s hs
      have hdot_eq :
          (∑ s : Site, w s * getQutrit (shiftCfg (k • u) cfg s)) =
          (∑ s : Site, w s * getQutrit (cfg s)) := by
        have hpt : ∀ s : Site,
            w s * getQutrit (shiftCfg (k • u) cfg s) =
              w s * getQutrit (cfg s) + k * (w s * u s) := by
          intro s
          by_cases hws : w s = 0
          · simp [hws]
          · have hsw : s ∈ suppSites w := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hws⟩
            have hl := hL_w s hsw
            rcases hcs : cfg s with c | d
            · unfold shiftCfg; simp only [hcs, getQutrit, Pi.smul_apply, smul_eq_mul]; ring
            · simp [hcs] at hl
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hwu : (∑ s : Site, w s * u s) = 0 := hortho
        rw [hwu, mul_zero, add_zero]
      simp only [shiftCfg_isLeft, hdot_eq]
    · rw [ite_eq_right (fun h => hL_w (fun s hs => by simpa using h.1 s hs)),
          ite_eq_right (fun h => hL_w h.1)]
  have hc0 := hcomm 0; simp only [zero_smul] at hc0
  have hc1 := hcomm 1; simp only [one_smul] at hc1
  have hc2 := hcomm 2
  change D * ((1 / 3 : ℂ) • ((2 : ℂ) • shiftCfgMat (suppSites u) 0 -
    shiftCfgMat (suppSites u) u - shiftCfgMat (suppSites u) ((2 : ZMod 3) • u))) =
    ((1 / 3 : ℂ) • ((2 : ℂ) • shiftCfgMat (suppSites u) 0 -
    shiftCfgMat (suppSites u) u - shiftCfgMat (suppSites u) ((2 : ZMod 3) • u))) * D
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hc0, hc1, hc2]

/-! ### Exact Nonnegative Integer Eigenvalues of Commuting Orthogonal Projector Sums -/

theorem commuting_projectors_eigenvalue_nat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (Ps : List (Matrix ι ι ℂ))
      (_hproj : ∀ P ∈ Ps, IsOrthogonalProjector P)
      (_hcomm : ∀ P ∈ Ps, ∀ Q ∈ Ps, P * Q = Q * P)
      {v : ι → ℂ} (_hv : v ≠ 0) {μ : ℂ}
      (_heig : Ps.sum *ᵥ v = μ • v),
      ∃ m : ℕ, m ≤ Ps.length ∧ μ = (m : ℂ) := by
  intro Ps
  induction Ps with
  | nil =>
      intro _ _ v hv μ heig
      rw [List.sum_nil, Matrix.zero_mulVec] at heig
      have hμ0 : μ = 0 := by
        obtain ⟨i, hi⟩ : ∃ i : ι, v i ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        have h := congrFun heig i
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_eq_mul] at h
        exact h.resolve_right hi
      exact ⟨0, le_refl 0, by simp [hμ0]⟩
  | cons P Ps' ih =>
      intro hproj hcomm v hv μ heig
      rw [List.sum_cons, Matrix.add_mulVec] at heig
      have hP : IsOrthogonalProjector P := hproj P List.mem_cons_self
      have hproj' : ∀ Q ∈ Ps', IsOrthogonalProjector Q :=
        fun Q hQ => hproj Q (List.mem_cons_of_mem P hQ)
      have hcomm' : ∀ Q₁ ∈ Ps', ∀ Q₂ ∈ Ps', Q₁ * Q₂ = Q₂ * Q₁ :=
        fun Q₁ h₁ Q₂ h₂ => hcomm Q₁ (List.mem_cons_of_mem P h₁) Q₂ (List.mem_cons_of_mem P h₂)
      have hP_sum : P * Ps'.sum = Ps'.sum * P := by
        clear heig ih hproj' hcomm'
        induction Ps' with
        | nil => simp
        | cons Q Qs ihQ =>
            rw [List.sum_cons, Matrix.mul_add, Matrix.add_mul,
                hcomm P List.mem_cons_self Q (List.mem_cons_of_mem P List.mem_cons_self),
                ihQ (fun R hR => hproj R (match hR with
                  | List.Mem.head _ => List.Mem.head _
                  | List.Mem.tail _ h => List.Mem.tail _ (List.Mem.tail _ h)))
                    (fun R₁ h₁ R₂ h₂ => hcomm R₁
                      (match h₁ with
                       | List.Mem.head _ => List.Mem.head _
                       | List.Mem.tail _ h => List.Mem.tail _ (List.Mem.tail _ h))
                      R₂
                      (match h₂ with
                       | List.Mem.head _ => List.Mem.head _
                       | List.Mem.tail _ h => List.Mem.tail _ (List.Mem.tail _ h)))]
      by_cases hv1 : P *ᵥ v ≠ 0
      · have heig1 : Ps'.sum *ᵥ (P *ᵥ v) = (μ - 1) • (P *ᵥ v) := by
          have hm := congrArg (fun w => P *ᵥ w) heig
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP.2,
              Matrix.mulVec_mulVec, hP_sum, ← Matrix.mulVec_mulVec] at hm
          ext i
          have hi := congrFun hm i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination hi
        obtain ⟨m', hm'_le, hμ'⟩ := ih hproj' hcomm' hv1 heig1
        refine ⟨m' + 1, Nat.succ_le_succ hm'_le, ?_⟩
        push_cast; linear_combination hμ'
      · push Not at hv1
        have heig2 : Ps'.sum *ᵥ v = μ • v := by
          rw [hv1, zero_add] at heig; exact heig
        obtain ⟨m', hm'_le, hμ'⟩ := ih hproj' hcomm' hv heig2
        exact ⟨m', le_trans hm'_le (Nat.le_succ _), hμ'⟩

end TruthMines.Results.TwoSidedNLTM
