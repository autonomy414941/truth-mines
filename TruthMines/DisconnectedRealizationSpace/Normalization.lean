import TruthMines.DisconnectedRealizationSpace.ChirotopeData

/-!
# Projective Frame Normalization, Continuous Parameter Map, and Cross-Product Induction

This module constructs the explicit projective normalization matrix `normMatrix X` (`N_X`) on
`RealizationSet chi12`, proves its `GL(3, ℝ)` equivariance `normMatrix (A * X) = normMatrix X * A⁻¹`
and continuity, extracts the `GL(3, ℝ)`-invariant continuous parameter map
`paramMap : RealizationSpace chi12 → ℝ × ℝ`, proves by iterated cross products that every column
of `normRealization X = N_X * X` is a nonzero scalar multiple of `paramVec k s t`, and deduces
from `[2, 11, 12] = (s - 1)^2 (s^2 - t + 1) (s t - s + 1) ≠ 0` that `sepPoly (s, t) = s t - s + 1`
never vanishes on `RealizationSet chi12` (or `RealizationSpace chi12`).
-/

open scoped Matrix

namespace TruthMines.DisconnectedRealizationSpace

/-! ### Helper lemmas for brackets on `RealizationSet chi12` -/

lemma bracket_ne_zero_of_chi12_ne_zero {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {i j k : Fin 12} (h : chi12 i j k ≠ 0) :
    bracket X i j k ≠ 0 := by
  intro h0
  have hs : realSign (bracket X i j k) = 0 := realSign_eq_zero_iff.mpr h0
  rcases hX with hpos | hneg
  · have hEq : realSign (bracket X i j k) = chi12 i j k := congrFun (congrFun (congrFun hpos i) j) k
    exact h (hEq.symm.trans hs)
  · have hEq : realSign (bracket X i j k) = -chi12 i j k := congrFun (congrFun (congrFun hneg i) j) k
    have : -chi12 i j k = 0 := hEq.symm.trans hs
    exact h (neg_eq_zero.mp this)

lemma bracket_eq_zero_of_chi12_eq_zero {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {i j k : Fin 12} (h : chi12 i j k = 0) :
    bracket X i j k = 0 := by
  apply realSign_eq_zero_iff.mp
  rcases hX with hpos | hneg
  · have hEq : realSign (bracket X i j k) = chi12 i j k := congrFun (congrFun (congrFun hpos i) j) k
    exact hEq.trans h
  · have hEq : realSign (bracket X i j k) = -chi12 i j k := congrFun (congrFun (congrFun hneg i) j) k
    rw [hEq, h, neg_zero]

lemma bracket_pos_of_pos_of_chi12_eq_one {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ PosRealizationSet chi12) {i j k : Fin 12} (h : chi12 i j k = 1) :
    0 < bracket X i j k := by
  apply realSign_eq_one_iff.mp
  have hEq : realSign (bracket X i j k) = chi12 i j k := congrFun (congrFun (congrFun hX i) j) k
  exact hEq.trans h

lemma bracket_neg_of_neg_of_chi12_eq_one {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : matrixChirotope X = -chi12) {i j k : Fin 12} (h : chi12 i j k = 1) :
    bracket X i j k < 0 := by
  apply realSign_eq_neg_one_iff.mp
  have hEq : realSign (bracket X i j k) = -chi12 i j k := congrFun (congrFun (congrFun hX i) j) k
  rw [hEq, h]

lemma bracket_cyclic_left {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (i j k : Fin n) :
    bracket X i j k = bracket X k i j := by
  rw [bracket_eq_det3, bracket_eq_det3]
  unfold det3; ring

/-! ### Explicit projective frame normalization `normMatrix X` (`N_X`) -/

/-- Explicit projective frame-normalizing `3 × 3` matrix `N_X` sending `x_1, x_2, x_3` to positive
multiples of `e_1, e_2, e_3` and `x_4` to `(1, 1, 1)`. -/
noncomputable def normMatrix (X : Matrix (Fin 3) (Fin 12) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    match r with
    | ⟨0, _⟩ => (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) c
    | ⟨1, _⟩ => (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) c
    | ⟨2, _⟩ => (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) c

/-- Normalized configuration `N_X * X`. -/
noncomputable def normRealization (X : Matrix (Fin 3) (Fin 12) ℝ) : Matrix (Fin 3) (Fin 12) ℝ :=
  normMatrix X * X

lemma normRealization_row0 (X : Matrix (Fin 3) (Fin 12) ℝ) (k : Fin 12) :
    normRealization X 0 k = bracket X k 1 2 / bracket X 3 1 2 := by
  unfold normRealization
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h0 : normMatrix X 0 0 = (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) 0 := rfl
  have h1 : normMatrix X 0 1 = (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) 1 := rfl
  have h2 : normMatrix X 0 2 = (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) 2 := rfl
  rw [h0, h1, h2, bracket_eq_det3 X k 1 2]
  unfold cross3 det3 col
  ring

lemma normRealization_row1 (X : Matrix (Fin 3) (Fin 12) ℝ) (k : Fin 12) :
    normRealization X 1 k = bracket X 0 k 2 / bracket X 0 3 2 := by
  unfold normRealization
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h0 : normMatrix X 1 0 = (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) 0 := rfl
  have h1 : normMatrix X 1 1 = (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) 1 := rfl
  have h2 : normMatrix X 1 2 = (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) 2 := rfl
  rw [h0, h1, h2, bracket_eq_det3 X 0 k 2]
  unfold cross3 det3 col
  ring

lemma normRealization_row2 (X : Matrix (Fin 3) (Fin 12) ℝ) (k : Fin 12) :
    normRealization X 2 k = bracket X 0 1 k / bracket X 0 1 3 := by
  unfold normRealization
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h0 : normMatrix X 2 0 = (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) 0 := rfl
  have h1 : normMatrix X 2 1 = (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) 1 := rfl
  have h2 : normMatrix X 2 2 = (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) 2 := rfl
  rw [h0, h1, h2, bracket_eq_det3 X 0 1 k]
  unfold cross3 det3 col
  ring

lemma normMatrix_det (X : Matrix (Fin 3) (Fin 12) ℝ) (h012 : bracket X 0 1 2 ≠ 0) :
    (normMatrix X).det =
      (bracket X 0 1 2) ^ 2 / (bracket X 3 1 2 * bracket X 0 3 2 * bracket X 0 1 3) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := X.submatrix id ![0, 1, 2]
  have hMdet : M.det = bracket X 0 1 2 := rfl
  have hprod : (normMatrix X * M).det =
      (bracket X 0 1 2 / bracket X 3 1 2) *
      (bracket X 0 1 2 / bracket X 0 3 2) *
      (bracket X 0 1 2 / bracket X 0 1 3) := by
    have hentry : ∀ r c : Fin 3, (normMatrix X * M) r c = normRealization X r (![0, 1, 2] c) := by
      intro r c
      have := congrFun (congrFun (submatrix_mul_cols (normMatrix X) X ![0, 1, 2]).symm r) c
      simpa [M, normRealization, Matrix.submatrix_apply] using this
    rw [Matrix.det_fin_three]
    simp only [hentry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      normRealization_row0, normRealization_row1, normRealization_row2]
    have h00 : bracket X 1 1 2 = 0 := by rw [bracket_eq_det3]; exact det3_self_left _ _
    have h02 : bracket X 2 1 2 = 0 := by rw [bracket_eq_det3]; exact det3_self_outer _ _
    have h10 : bracket X 0 0 2 = 0 := by rw [bracket_eq_det3]; exact det3_self_left _ _
    have h12 : bracket X 0 2 2 = 0 := by rw [bracket_eq_det3]; exact det3_self_right _ _
    have h20 : bracket X 0 1 0 = 0 := by rw [bracket_eq_det3]; exact det3_self_outer _ _
    have h21 : bracket X 0 1 1 = 0 := by rw [bracket_eq_det3]; exact det3_self_right _ _
    rw [h00, h02, h10, h12, h20, h21]
    ring
  rw [Matrix.det_mul, hMdet] at hprod
  have hcancel : (normMatrix X).det * bracket X 0 1 2 =
      ((bracket X 0 1 2) ^ 2 / (bracket X 3 1 2 * bracket X 0 3 2 * bracket X 0 1 3)) *
        bracket X 0 1 2 := by
    rw [hprod]; ring
  exact mul_right_cancel₀ h012 hcancel

lemma normMatrix_det_pos_of_pos {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ PosRealizationSet chi12) : 0 < (normMatrix X).det := by
  have h012 : 0 < bracket X 0 1 2 := bracket_pos_of_pos_of_chi12_eq_one hX chi12_012
  have h312 : 0 < bracket X 3 1 2 := bracket_pos_of_pos_of_chi12_eq_one hX chi12_312
  have h032 : 0 < bracket X 0 3 2 := bracket_pos_of_pos_of_chi12_eq_one hX chi12_032
  have h013 : 0 < bracket X 0 1 3 := bracket_pos_of_pos_of_chi12_eq_one hX chi12_013
  rw [normMatrix_det X h012.ne']
  positivity

lemma normMatrix_det_neg_of_neg {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : matrixChirotope X = -chi12) : (normMatrix X).det < 0 := by
  have h012 : bracket X 0 1 2 < 0 := bracket_neg_of_neg_of_chi12_eq_one hX chi12_012
  have h312 : bracket X 3 1 2 < 0 := bracket_neg_of_neg_of_chi12_eq_one hX chi12_312
  have h032 : bracket X 0 3 2 < 0 := bracket_neg_of_neg_of_chi12_eq_one hX chi12_032
  have h013 : bracket X 0 1 3 < 0 := bracket_neg_of_neg_of_chi12_eq_one hX chi12_013
  rw [normMatrix_det X h012.ne]
  have hnum : 0 < (bracket X 0 1 2) ^ 2 := sq_pos_of_ne_zero h012.ne
  have hden : bracket X 3 1 2 * bracket X 0 3 2 * bracket X 0 1 3 < 0 := by
    have h12 : 0 < bracket X 3 1 2 * bracket X 0 3 2 := mul_pos_of_neg_of_neg h312 h032
    exact mul_neg_of_pos_of_neg h12 h013
  exact div_neg_of_pos_of_neg hnum hden

lemma normMatrix_det_ne_zero {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) : (normMatrix X).det ≠ 0 := by
  rcases hX with hpos | hneg
  · exact (normMatrix_det_pos_of_pos hpos).ne'
  · exact (normMatrix_det_neg_of_neg hneg).ne

/-- For every `X ∈ RealizationSet chi12` (of either global sign `±chi12`), the normalized
configuration `N_X * X` has positive chirotope `+chi12`. -/
lemma normRealization_mem_posRealizationSet {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) : normRealization X ∈ PosRealizationSet chi12 := by
  unfold normRealization PosRealizationSet
  rcases hX with hpos | hneg
  · rw [Set.mem_ofPred_eq, matrixChirotope_mul_left_pos (normMatrix_det_pos_of_pos hpos), hpos]
  · rw [Set.mem_ofPred_eq, matrixChirotope_mul_left_neg (normMatrix_det_neg_of_neg hneg), hneg,
      neg_neg]

/-- `GL(3, ℝ)` invariance of `N_X * X`: `N_{AX} (A X) = N_X X` for all `A ∈ GL(3, ℝ)`. -/
lemma normRealization_mul_left {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    normRealization (A * X) = normRealization X := by
  have h312 : bracket X 3 1 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have h032 : bracket X 0 3 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have h013 : bracket X 0 1 3 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  ext r k
  fin_cases r
  · change normRealization (A * X) 0 k = normRealization X 0 k
    rw [normRealization_row0, normRealization_row0, bracket_mul_left, bracket_mul_left]
    field_simp [hA, h312]
  · change normRealization (A * X) 1 k = normRealization X 1 k
    rw [normRealization_row1, normRealization_row1, bracket_mul_left, bracket_mul_left]
    field_simp [hA, h032]
  · change normRealization (A * X) 2 k = normRealization X 2 k
    rw [normRealization_row2, normRealization_row2, bracket_mul_left, bracket_mul_left]
    field_simp [hA, h013]

/-- `GL(3, ℝ)` equivariance of `N_X`: `N_{AX} = N_X A⁻¹` for all `A ∈ GL(3, ℝ)`. -/
lemma normMatrix_mul_left {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    normMatrix (A * X) = normMatrix X * A⁻¹ := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := X.submatrix id ![0, 1, 2]
  have hMdet : M.det ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hsub : (normMatrix (A * X) * A) * M = normMatrix X * M := by
    have h1 := congrArg (fun Y : Matrix (Fin 3) (Fin 12) ℝ ↦ Y.submatrix id ![0, 1, 2])
      (normRealization_mul_left hX hA)
    unfold normRealization at h1
    rw [← Matrix.mul_assoc, submatrix_mul_cols, submatrix_mul_cols] at h1
    exact h1
  have hmulA : normMatrix (A * X) * A = normMatrix X := by
    calc normMatrix (A * X) * A = ((normMatrix (A * X) * A) * M) * M⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M huM, Matrix.mul_one]
      _ = (normMatrix X * M) * M⁻¹ := by rw [hsub]
      _ = normMatrix X := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M huM, Matrix.mul_one]
  calc normMatrix (A * X) = (normMatrix (A * X) * A) * A⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A huA, Matrix.mul_one]
    _ = normMatrix X * A⁻¹ := by rw [hmulA]

lemma normMatrix_matX1 : normMatrix matX1 = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [normMatrix, bracket_eq_det3, cross3, det3, col, matX1, colX1Int]

lemma normMatrix_matX2 : normMatrix matX2 = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [normMatrix, bracket_eq_det3, cross3, det3, col, matX2, colX2Int]

lemma continuous_normMatrix_on :
    Continuous (fun X : RealizationSet chi12 ↦ normMatrix X.1) := by
  have hcoord : ∀ (r : Fin 3) (c : Fin 12),
      Continuous (fun X : RealizationSet chi12 ↦ X.1 r c) := fun r c ↦
    (continuous_apply c).comp ((continuous_apply r).comp continuous_subtype_val)
  have hcross : ∀ (a b : Fin 12) (c : Fin 3),
      Continuous (fun X : RealizationSet chi12 ↦ cross3 (col X.1 a) (col X.1 b) c) :=
    fun a b c ↦ by
      fin_cases c
      · exact ((hcoord 1 a).mul (hcoord 2 b)).sub ((hcoord 2 a).mul (hcoord 1 b))
      · exact ((hcoord 2 a).mul (hcoord 0 b)).sub ((hcoord 0 a).mul (hcoord 2 b))
      · exact ((hcoord 0 a).mul (hcoord 1 b)).sub ((hcoord 1 a).mul (hcoord 0 b))
  have hbr : ∀ i j k : Fin 12,
      Continuous (fun X : RealizationSet chi12 ↦ bracket X.1 i j k) := fun i j k ↦
    (continuous_bracket i j k).comp continuous_subtype_val
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  fin_cases r
  · have hden : ∀ X : RealizationSet chi12, bracket X.1 3 1 2 ≠ 0 := fun X ↦
      bracket_ne_zero_of_chi12_ne_zero X.2 (by decide)
    exact ((hbr 3 1 2).inv₀ hden).mul (hcross 1 2 c)
  · have hden : ∀ X : RealizationSet chi12, bracket X.1 0 3 2 ≠ 0 := fun X ↦
      bracket_ne_zero_of_chi12_ne_zero X.2 (by decide)
    exact ((hbr 0 3 2).inv₀ hden).mul (hcross 2 0 c)
  · have hden : ∀ X : RealizationSet chi12, bracket X.1 0 1 3 ≠ 0 := fun X ↦
      bracket_ne_zero_of_chi12_ne_zero X.2 (by decide)
    exact ((hbr 0 1 3).inv₀ hden).mul (hcross 0 1 c)

lemma continuous_normRealization_on :
    Continuous (fun X : RealizationSet chi12 ↦ normRealization X.1) := by
  have hbr : ∀ i j k : Fin 12,
      Continuous (fun X : RealizationSet chi12 ↦ bracket X.1 i j k) := fun i j k ↦
    (continuous_bracket i j k).comp continuous_subtype_val
  refine continuous_pi fun r ↦ continuous_pi fun k ↦ ?_
  fin_cases r
  · change Continuous (fun X : RealizationSet chi12 ↦ normRealization X.1 0 k)
    simp_rw [normRealization_row0]
    exact (hbr k 1 2).div (hbr 3 1 2) (fun X ↦ bracket_ne_zero_of_chi12_ne_zero X.2 (by decide))
  · change Continuous (fun X : RealizationSet chi12 ↦ normRealization X.1 1 k)
    simp_rw [normRealization_row1]
    exact (hbr 0 k 2).div (hbr 0 3 2) (fun X ↦ bracket_ne_zero_of_chi12_ne_zero X.2 (by decide))
  · change Continuous (fun X : RealizationSet chi12 ↦ normRealization X.1 2 k)
    simp_rw [normRealization_row2]
    exact (hbr 0 1 k).div (hbr 0 1 3) (fun X ↦ bracket_ne_zero_of_chi12_ne_zero X.2 (by decide))

/-! ### Continuous `GL(3, ℝ)`-invariant parameter map `σ : R(χ) → ℝ × ℝ` -/

/-- Parameter extraction `(s(X), t(X))` from columns `5` and `6` (0-indexed `4` and `5`) of
`normRealization X`. -/
noncomputable def paramOfMatrix (X : Matrix (Fin 3) (Fin 12) ℝ) : ℝ × ℝ :=
  (normRealization X 1 4 / normRealization X 0 4,
   normRealization X 1 5 / normRealization X 0 5)

lemma normRealization_0_4_ne_zero {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) : normRealization X 0 4 ≠ 0 := by
  rw [normRealization_row0]
  have hnum : bracket X 4 1 2 ≠ 0 := by
    rw [← bracket_cyclic_left]; exact bracket_ne_zero_of_chi12_ne_zero hX chi12_124_ne
  have hden : bracket X 3 1 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  exact div_ne_zero hnum hden

lemma normRealization_0_5_ne_zero {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) : normRealization X 0 5 ≠ 0 := by
  rw [normRealization_row0]
  have hnum : bracket X 5 1 2 ≠ 0 := by
    rw [← bracket_cyclic_left]; exact bracket_ne_zero_of_chi12_ne_zero hX chi12_125_ne
  have hden : bracket X 3 1 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  exact div_ne_zero hnum hden

lemma paramOfMatrix_mul_left {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    paramOfMatrix (A * X) = paramOfMatrix X := by
  unfold paramOfMatrix
  rw [normRealization_mul_left hX hA]

lemma continuous_paramOfMatrix_on :
    Continuous (fun X : RealizationSet chi12 ↦ paramOfMatrix X.1) := by
  have hentry : ∀ (r : Fin 3) (k : Fin 12),
      Continuous (fun X : RealizationSet chi12 ↦ normRealization X.1 r k) := fun r k ↦
    (continuous_apply k).comp ((continuous_apply r).comp continuous_normRealization_on)
  refine Continuous.prodMk ?_ ?_
  · exact (hentry 1 4).div (hentry 0 4) (fun X ↦ normRealization_0_4_ne_zero X.2)
  · exact (hentry 1 5).div (hentry 0 5) (fun X ↦ normRealization_0_5_ne_zero X.2)

/-- Continuous parameter map `σ : RealizationSpace chi12 → ℝ × ℝ` on Tsukamoto's quotient space. -/
noncomputable def paramMap : RealizationSpace chi12 → ℝ × ℝ :=
  Quotient.lift (fun X : RealizationSet chi12 ↦ paramOfMatrix X.1)
    (by
      intro X Y h
      rcases h with ⟨A, hA, hAX⟩
      rw [← hAX, paramOfMatrix_mul_left X.2 hA])

theorem continuous_paramMap : Continuous paramMap :=
  continuous_paramOfMatrix_on.quotient_lift _

lemma paramOfMatrix_matX1 : paramOfMatrix matX1 = (-1, 3 / 2) := by
  unfold paramOfMatrix normRealization
  rw [normMatrix_matX1, Matrix.one_mul]
  ext <;> norm_num [matX1, colX1Int]

lemma paramOfMatrix_matX2 : paramOfMatrix matX2 = (-1, 5 / 2) := by
  unfold paramOfMatrix normRealization
  rw [normMatrix_matX2, Matrix.one_mul]
  ext <;> norm_num [matX2, colX2Int]

/-! ### Cross-product induction and non-vanishing of `g(s, t) = s * t - s + 1` -/

private lemma col_eq_smul_cross_of_lines {Y : Matrix (Fin 3) (Fin 12) ℝ}
    (hY : Y ∈ PosRealizationSet chi12)
    {a b c d e f1 f2 k : Fin 12}
    (habk : chi12 a b k = 0) (hcdk : chi12 c d k = 0)
    (habc : chi12 a b c ≠ 0) (hcde : chi12 c d e ≠ 0) (hf : chi12 f1 f2 k ≠ 0)
    {Pa Pb Pc Pd : Fin 3 → ℝ} {la lb lc ld : ℝ}
    (hla : la ≠ 0) (hlb : lb ≠ 0) (hlc : lc ≠ 0) (hld : ld ≠ 0)
    (ha : col Y a = la • Pa) (hb : col Y b = lb • Pb)
    (hc : col Y c = lc • Pc) (hd : col Y d = ld • Pd) :
    ∃ lk : ℝ, lk ≠ 0 ∧ col Y k = lk • cross3 (cross3 Pa Pb) (cross3 Pc Pd) := by
  have hY_rs : Y ∈ RealizationSet chi12 := Or.inl hY
  have h1 : dot3 (cross3 (col Y a) (col Y b)) (col Y k) = 0 := by
    rw [← det3_eq_dot3_cross3, ← bracket_eq_det3]
    exact bracket_eq_zero_of_chi12_eq_zero hY_rs habk
  have h2 : dot3 (cross3 (col Y c) (col Y d)) (col Y k) = 0 := by
    rw [← det3_eq_dot3_cross3, ← bracket_eq_det3]
    exact bracket_eq_zero_of_chi12_eq_zero hY_rs hcdk
  set wY : Fin 3 → ℝ := cross3 (cross3 (col Y a) (col Y b)) (cross3 (col Y c) (col Y d))
  have hwY_ne : wY ≠ 0 := by
    intro h0
    have hdot : dot3 (cross3 wY (col Y c)) (col Y e) =
        det3 (col Y a) (col Y b) (col Y c) * det3 (col Y c) (col Y d) (col Y e) :=
      dot3_cross3_double_cross_left (col Y a) (col Y b) (col Y c) (col Y d) (col Y e)
    rw [← bracket_eq_det3, ← bracket_eq_det3] at hdot
    have hlhs : dot3 (cross3 wY (col Y c)) (col Y e) = 0 := by
      rw [h0]; unfold dot3 cross3; simp
    have hrhs : bracket Y a b c * bracket Y c d e ≠ 0 :=
      mul_ne_zero (bracket_ne_zero_of_chi12_ne_zero hY_rs habc)
        (bracket_ne_zero_of_chi12_ne_zero hY_rs hcde)
    exact hrhs (hdot.symm.trans hlhs)
  have hcross0 : cross3 (col Y k) wY = 0 := cross3_double_cross_eq_zero_of_ortho h1 h2
  obtain ⟨μ, hμ⟩ := eq_smul_of_cross3_eq_zero hwY_ne hcross0
  have hcolk_ne : col Y k ≠ 0 := by
    intro h0
    have hbr := bracket_ne_zero_of_chi12_ne_zero hY_rs hf
    rw [bracket_eq_det3, h0, det3_zero_right] at hbr
    exact hbr rfl
  have hμ_ne : μ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hμ; exact hcolk_ne hμ
  have hwY_eq : wY = (la * lb * lc * ld) • cross3 (cross3 Pa Pb) (cross3 Pc Pd) := by
    dsimp only [wY]
    rw [ha, hb, hc, hd, cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
      cross3_smul_left, cross3_smul_left, cross3_smul_right, cross3_smul_right,
      smul_smul, smul_smul, smul_smul]
    congr 1; ring
  refine ⟨μ * (la * lb * lc * ld),
    mul_ne_zero hμ_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hla hlb) hlc) hld), ?_⟩
  rw [hμ, hwY_eq, smul_smul]

/-- Every column `k` of `normRealization X` is a nonzero scalar multiple of `paramVec k s t`,
where `(s, t) = paramOfMatrix X`. -/
theorem normRealization_col_eq_smul_paramVec {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) :
    ∀ k : Fin 12, ∃ l : ℝ, l ≠ 0 ∧
      col (normRealization X) k = l • paramVec k (paramOfMatrix X).1 (paramOfMatrix X).2 := by
  set Y := normRealization X
  set s := (paramOfMatrix X).1
  set t := (paramOfMatrix X).2
  have hY : Y ∈ PosRealizationSet chi12 := normRealization_mem_posRealizationSet hX
  have h012 : bracket X 0 1 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have h312 : bracket X 3 1 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have h032 : bracket X 0 3 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have h013 : bracket X 0 1 3 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  -- Frame columns 0, 1, 2, 3
  have hc0 : ∃ l : ℝ, l ≠ 0 ∧ col Y 0 = l • paramVec 0 s t := by
    refine ⟨bracket X 0 1 2 / bracket X 3 1 2, div_ne_zero h012 h312, ?_⟩
    ext r; fin_cases r
    · change normRealization X 0 0 = _; rw [normRealization_row0]; simp [paramVec]
    · change normRealization X 1 0 = _; rw [normRealization_row1, bracket_eq_det3, det3_self_left]; simp [paramVec]
    · change normRealization X 2 0 = _; rw [normRealization_row2, bracket_eq_det3, det3_self_outer]; simp [paramVec]
  have hc1 : ∃ l : ℝ, l ≠ 0 ∧ col Y 1 = l • paramVec 1 s t := by
    refine ⟨bracket X 0 1 2 / bracket X 0 3 2, div_ne_zero h012 h032, ?_⟩
    ext r; fin_cases r
    · change normRealization X 0 1 = _; rw [normRealization_row0, bracket_eq_det3, det3_self_left]; simp [paramVec]
    · change normRealization X 1 1 = _; rw [normRealization_row1]; simp [paramVec]
    · change normRealization X 2 1 = _; rw [normRealization_row2, bracket_eq_det3, det3_self_right]; simp [paramVec]
  have hc2 : ∃ l : ℝ, l ≠ 0 ∧ col Y 2 = l • paramVec 2 s t := by
    refine ⟨bracket X 0 1 2 / bracket X 0 1 3, div_ne_zero h012 h013, ?_⟩
    ext r; fin_cases r
    · change normRealization X 0 2 = _; rw [normRealization_row0, bracket_eq_det3, det3_self_outer]; simp [paramVec]
    · change normRealization X 1 2 = _; rw [normRealization_row1, bracket_eq_det3, det3_self_right]; simp [paramVec]
    · change normRealization X 2 2 = _; rw [normRealization_row2]; simp [paramVec]
  have hc3 : ∃ l : ℝ, l ≠ 0 ∧ col Y 3 = l • paramVec 3 s t := by
    refine ⟨1, one_ne_zero, ?_⟩
    ext r; fin_cases r
    · change normRealization X 0 3 = _; rw [normRealization_row0, div_self h312]; simp [paramVec]
    · change normRealization X 1 3 = _; rw [normRealization_row1, div_self h032]; simp [paramVec]
    · change normRealization X 2 3 = _; rw [normRealization_row2, div_self h013]; simp [paramVec]
  -- Free points 4 and 5 on line 01
  have hc4 : ∃ l : ℝ, l ≠ 0 ∧ col Y 4 = l • paramVec 4 s t := by
    have hY04 : Y 0 4 ≠ 0 := normRealization_0_4_ne_zero hX
    have hY24 : Y 2 4 = 0 := by
      change normRealization X 2 4 = 0
      rw [normRealization_row2, bracket_eq_zero_of_chi12_eq_zero hX chi12_014, zero_div]
    refine ⟨Y 0 4, hY04, ?_⟩
    ext r; fin_cases r
    · change Y 0 4 = Y 0 4 * 1; ring
    · change Y 1 4 = Y 0 4 * (Y 1 4 / Y 0 4); field_simp [hY04]
    · change Y 2 4 = Y 0 4 * 0; rw [hY24]; ring
  have hc5 : ∃ l : ℝ, l ≠ 0 ∧ col Y 5 = l • paramVec 5 s t := by
    have hY05 : Y 0 5 ≠ 0 := normRealization_0_5_ne_zero hX
    have hY25 : Y 2 5 = 0 := by
      change normRealization X 2 5 = 0
      rw [normRealization_row2, bracket_eq_zero_of_chi12_eq_zero hX chi12_015, zero_div]
    refine ⟨Y 0 5, hY05, ?_⟩
    ext r; fin_cases r
    · change Y 0 5 = Y 0 5 * 1; ring
    · change Y 1 5 = Y 0 5 * (Y 1 5 / Y 0 5); field_simp [hY05]
    · change Y 2 5 = Y 0 5 * 0; rw [hY25]; ring
  -- Iterated intersections for points 6..11
  obtain ⟨l0, hl0, h0⟩ := hc0
  obtain ⟨l1, hl1, h1⟩ := hc1
  obtain ⟨l2, hl2, h2⟩ := hc2
  obtain ⟨l3, hl3, h3⟩ := hc3
  obtain ⟨l4, hl4, h4⟩ := hc4
  obtain ⟨l5, hl5, h5⟩ := hc5
  have hc6 : ∃ l : ℝ, l ≠ 0 ∧ col Y 6 = l • paramVec 6 s t := by
    rw [paramVec_6_eq_cross]
    exact col_eq_smul_cross_of_lines hY chi12_026 chi12_136 chi12_021_ne chi12_130_ne
      chi12_016_ne hl0 hl2 hl1 hl3 h0 h2 h1 h3
  obtain ⟨l6, hl6, h6⟩ := hc6
  have hc7 : ∃ l : ℝ, l ≠ 0 ∧ col Y 7 = l • paramVec 7 s t := by
    rw [paramVec_7_eq_cross]
    exact col_eq_smul_cross_of_lines hY chi12_037 chi12_247 chi12_032_ne chi12_240_ne
      chi12_017_ne hl0 hl3 hl2 hl4 h0 h3 h2 h4
  obtain ⟨l7, hl7, h7⟩ := hc7
  have hc8 : ∃ l : ℝ, l ≠ 0 ∧ col Y 8 = l • paramVec 8 s t := by
    rw [paramVec_8_eq_cross]
    exact col_eq_smul_cross_of_lines hY chi12_128 chi12_678 chi12_126_ne chi12_671_ne
      chi12_018_ne hl1 hl2 hl6 hl7 h1 h2 h6 h7
  obtain ⟨l8, hl8, h8⟩ := hc8
  have hc9 : ∃ l : ℝ, l ≠ 0 ∧ col Y 9 = l • paramVec 9 s t := by
    rw [paramVec_9_eq_cross]
    exact col_eq_smul_cross_of_lines hY chi12_239 chi12_489 chi12_234_ne chi12_482_ne
      chi12_019_ne hl2 hl3 hl4 hl8 h2 h3 h4 h8
  obtain ⟨l9, hl9, h9⟩ := hc9
  have hc10 : ∃ l : ℝ, l ≠ 0 ∧ col Y 10 = l • paramVec 10 s t := by
    rw [paramVec_10_eq_cross]
    exact col_eq_smul_cross_of_lines hY chi12_34_10 chi12_58_10 chi12_345_ne chi12_583_ne
      chi12_01_10_ne hl3 hl4 hl5 hl8 h3 h4 h5 h8
  obtain ⟨l10, hl10, h10⟩ := hc10
  have hc11 : ∃ l : ℝ, l ≠ 0 ∧ col Y 11 = l • paramVec 11 s t := by
    rw [paramVec_11_eq_cross]
    exact col_eq_smul_cross_of_lines hY chi12_38_11 chi12_59_11 chi12_385_ne chi12_593_ne
      chi12_01_11_ne hl3 hl8 hl5 hl9 h3 h8 h5 h9
  obtain ⟨l11, hl11, h11⟩ := hc11
  intro k
  fin_cases k
  · exact ⟨l0, hl0, h0⟩
  · exact ⟨l1, hl1, h1⟩
  · exact ⟨l2, hl2, h2⟩
  · exact ⟨l3, hl3, h3⟩
  · exact ⟨l4, hl4, h4⟩
  · exact ⟨l5, hl5, h5⟩
  · exact ⟨l6, hl6, h6⟩
  · exact ⟨l7, hl7, h7⟩
  · exact ⟨l8, hl8, h8⟩
  · exact ⟨l9, hl9, h9⟩
  · exact ⟨l10, hl10, h10⟩
  · exact ⟨l11, hl11, h11⟩

/-- The separating factor `g(s, t) = s * t - s + 1` never vanishes on `RealizationSet chi12`. -/
theorem sepPoly_paramOfMatrix_ne_zero {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) : sepPoly (paramOfMatrix X) ≠ 0 := by
  set Y := normRealization X
  set s := (paramOfMatrix X).1
  set t := (paramOfMatrix X).2
  have hY : Y ∈ RealizationSet chi12 := Or.inl (normRealization_mem_posRealizationSet hX)
  obtain ⟨l1, _, h1⟩ := normRealization_col_eq_smul_paramVec hX 1
  obtain ⟨l10, _, h10⟩ := normRealization_col_eq_smul_paramVec hX 10
  obtain ⟨l11, _, h11⟩ := normRealization_col_eq_smul_paramVec hX 11
  have hbr : bracket Y 1 10 11 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hY chi12_1_10_11_ne
  rw [bracket_eq_det3, h1, h10, h11, det3_smul_left, det3_smul_mid, det3_smul_right,
    det3_paramVec_1_10_11] at hbr
  intro hg0
  have hst : s * t - s + 1 = 0 := hg0
  rw [hst, mul_zero, mul_zero, mul_zero, mul_zero] at hbr
  exact hbr rfl

/-- The separating factor `g ∘ σ` never vanishes on Tsukamoto's realization space `R(chi12)`. -/
theorem sepPoly_paramMap_ne_zero (x : RealizationSpace chi12) :
    sepPoly (paramMap x) ≠ 0 :=
  Quotient.inductionOn x fun X ↦ sepPoly_paramOfMatrix_ne_zero X.2

end TruthMines.DisconnectedRealizationSpace
