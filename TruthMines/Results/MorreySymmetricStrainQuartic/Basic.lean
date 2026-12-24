module

public import TruthMines.Results.MorreySymmetricStrainQuartic.Statement
public import TruthMines.Results.MorreyAnisotropicDM.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Matrix Algebra, Lift Equivalences, and `O(2)` Invariant Representation on `ℝ^{2×2}_Sym`

This module establishes:
1. Algebraic properties of `IsSymMat2`, `IsOrthogonalMat2`, `symPart`, `symGrad`, and `symRankOne`;
2. Equivalences between symmetric semi-convexity notions on `ℝ^{2×2}_Sym` and full-matrix notions
   applied to `X ↦ W(symPart X)` (`symmetricQuasiconvex_iff_quasiconvex_lift`,
   `symmetricRankOneConvex_iff_rankOneConvex_lift`), following
   [Gammer (`arXiv:2610.35216`, Lemma 2.3)](https://arxiv.org/abs/2610.35216);
3. Explicit `SO(2)` orthogonal diagonalization of symmetric `2 × 2` real matrices and the
   coordinate-free representation theorem `exists_symStrainQuartic_of_isO2Invariant`: every
   `O(2)`-conjugation-invariant homogeneous degree-4 polynomial on `ℝ^{2×2}_Sym` agrees on
   `ℝ^{2×2}_Sym` with `symStrainQuartic a b c` for some `a, b, c ∈ ℝ`.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory Set
open TruthMines.Results.MorreyAnisotropicDM

namespace TruthMines.Results.MorreySymmetricStrainQuartic

lemma isSymMat2_iff (S : Mat2) : IsSymMat2 S ↔ S 1 0 = S 0 1 := by
  constructor
  · intro h
    have h10 := congr_fun (congr_fun h 0) 1
    simpa [Matrix.transpose_apply] using h10
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, h]

lemma isSymMat2_symPart (X : Mat2) : IsSymMat2 (symPart X) := by
  rw [isSymMat2_iff]
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

lemma symPart_eq_self {S : Mat2} (hS : IsSymMat2 S) : symPart S = S := by
  have h10 := (isSymMat2_iff S).mp hS
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, symPart, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, h10] <;>
    ring

lemma symPart_add (X Y : Mat2) : symPart (X + Y) = symPart X + symPart Y := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

lemma symPart_smul (r : ℝ) (X : Mat2) : symPart (r • X) = r • symPart X := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- Equivalence of `SymmetricQuasiconvex W` on `ℝ^{2×2}_Sym` with Morrey `Quasiconvex` of the
full-gradient lift `X ↦ W(symPart X)` on `ℝ^{2×2}`
([Boussaid, Kreisbeck, and Schlömerkemper (`arXiv:1806.06434`, Definition 2.1 and
Proposition 2.2)](https://arxiv.org/abs/1806.06434);
[Gammer (`arXiv:2610.35216`, Lemma 2.3(iii))](https://arxiv.org/abs/2610.35216)). -/
theorem symmetricQuasiconvex_iff_quasiconvex_lift (W : Mat2 → ℝ) :
    SymmetricQuasiconvex W ↔ Quasiconvex (fun X => W (symPart X)) := by
  constructor
  · intro hsqc A φ hφ hsupp
    have hS : IsSymMat2 (symPart A) := isSymMat2_symPart A
    have hstep := hsqc (symPart A) hS φ hφ hsupp
    convert hstep using 2
    ext x
    dsimp [symGrad]
    rw [symPart_add]
  · intro hqc S hS φ hφ hsupp
    have hstep := hqc S φ hφ hsupp
    dsimp only at hstep
    rw [symPart_eq_self hS] at hstep
    refine hstep.trans (le_of_eq ?_)
    congr 1
    ext x
    dsimp [symGrad]
    rw [symPart_add, symPart_eq_self hS]

/-- Equivalence of `SymmetricRankOneConvex W` on `ℝ^{2×2}_Sym` with `RankOneConvex` of the
full-gradient lift `X ↦ W(symPart X)` on `ℝ^{2×2}`
([Boussaid, Kreisbeck, and Schlömerkemper (`arXiv:1806.06434`, Definition 2.1 and
Proposition 2.2)](https://arxiv.org/abs/1806.06434);
[Gammer (`arXiv:2610.35216`, Lemma 2.3(iv))](https://arxiv.org/abs/2610.35216)). -/
theorem symmetricRankOneConvex_iff_rankOneConvex_lift (W : Mat2 → ℝ) :
    SymmetricRankOneConvex W ↔ RankOneConvex (fun X => W (symPart X)) := by
  constructor
  · intro hsrc A a b
    have hS : IsSymMat2 (symPart A) := isSymMat2_symPart A
    have hstep := hsrc (symPart A) hS a b
    convert hstep using 1
    ext t
    dsimp [symRankOne]
    rw [symPart_add, symPart_smul]
  · intro hrc S hS a b
    have hstep := hrc S a b
    convert hstep using 1
    ext t
    dsimp [symRankOne]
    rw [symPart_add, symPart_smul, symPart_eq_self hS]

/-- Planar rotation matrix `R(c, s) = !![c, -s; s, c]`. -/
def rotMat (c s : ℝ) : Mat2 := !![c, -s; s, c]

lemma isOrthogonalMat2_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsOrthogonalMat2 (rotMat c s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rotMat, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · simp; nlinarith
  · simp; ring
  · simp; ring
  · simp; nlinarith

lemma isOrthogonalMat2_swap : IsOrthogonalMat2 !![(0 : ℝ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

lemma isSymMat2_conj {S : Mat2} (Q : Mat2) (hS : IsSymMat2 S) :
    IsSymMat2 (Q.transpose * S * Q) := by
  unfold IsSymMat2 at hS ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS, Matrix.mul_assoc]

lemma orthogonal_mul_transpose_eq_one {Q : Mat2} (hQ : IsOrthogonalMat2 Q) :
    Q * Q.transpose = 1 := by
  have h00 : (Q.transpose * Q) 0 0 = 1 := by rw [hQ]; rfl
  have h11 : (Q.transpose * Q) 1 1 = 1 := by rw [hQ]; rfl
  have h01 : (Q.transpose * Q) 0 1 = 0 := by rw [hQ]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h00 h11 h01
  have hdet2 : (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) ^ 2 = 1 := by
    calc (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) ^ 2
        = (Q 0 0 ^ 2 + Q 1 0 ^ 2) * (Q 0 1 ^ 2 + Q 1 1 ^ 2) -
          (Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1) ^ 2 := by ring
      _ = 1 * 1 - 0 ^ 2 := by
          have e1 : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by linarith
          have e2 : Q 0 1 ^ 2 + Q 1 1 ^ 2 = 1 := by linarith
          have e3 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by linarith
          rw [e1, e2, e3]
      _ = 1 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.one_apply]
  · simp
    nlinarith [sq_nonneg (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1)]
  · simp
    have hid : (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1) ^ 2 +
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) ^ 2 =
        (Q 0 0 ^ 2 + Q 0 1 ^ 2) * (Q 1 0 ^ 2 + Q 1 1 ^ 2) := by ring
    have hsum : (Q 0 0 ^ 2 + Q 0 1 ^ 2) + (Q 1 0 ^ 2 + Q 1 1 ^ 2) = 2 := by linarith
    have hprod_le : (Q 0 0 ^ 2 + Q 0 1 ^ 2) * (Q 1 0 ^ 2 + Q 1 1 ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg ((Q 0 0 ^ 2 + Q 0 1 ^ 2) - (Q 1 0 ^ 2 + Q 1 1 ^ 2))]
    nlinarith [sq_nonneg (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1)]
  · simp
    have hid : (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1) ^ 2 +
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) ^ 2 =
        (Q 0 0 ^ 2 + Q 0 1 ^ 2) * (Q 1 0 ^ 2 + Q 1 1 ^ 2) := by ring
    have hsum : (Q 0 0 ^ 2 + Q 0 1 ^ 2) + (Q 1 0 ^ 2 + Q 1 1 ^ 2) = 2 := by linarith
    have hprod_le : (Q 0 0 ^ 2 + Q 0 1 ^ 2) * (Q 1 0 ^ 2 + Q 1 1 ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg ((Q 0 0 ^ 2 + Q 0 1 ^ 2) - (Q 1 0 ^ 2 + Q 1 1 ^ 2))]
    nlinarith [sq_nonneg (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1)]
  · simp
    nlinarith [sq_nonneg (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1)]

lemma trace_conj_orthogonal {Q : Mat2} (hQ : IsOrthogonalMat2 Q) (X : Mat2) :
    (Q.transpose * X * Q).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, orthogonal_mul_transpose_eq_one hQ, Matrix.one_mul]

lemma det_conj_orthogonal {Q : Mat2} (hQ : IsOrthogonalMat2 Q) (X : Mat2) :
    (Q.transpose * X * Q).det = X.det := by
  have hdetQ : Q.det ^ 2 = 1 := by
    have h1 := congr_arg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    linarith
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc (Q.det * X.det) * Q.det = X.det * Q.det ^ 2 := by ring
    _ = X.det := by rw [hdetQ, mul_one]

lemma symStrainQuartic_conj_orthogonal (a b c : ℝ) {Q : Mat2} (hQ : IsOrthogonalMat2 Q)
    (S : Mat2) : symStrainQuartic a b c (Q.transpose * S * Q) = symStrainQuartic a b c S := by
  simp only [symStrainQuartic, trace_conj_orthogonal hQ, det_conj_orthogonal hQ]

/-- Every symmetric `2 × 2` real matrix can be diagonalized by a proper rotation
`rotMat c s ∈ SO(2)` (`c² + s² = 1`). -/
theorem exists_rotMat_diag_of_isSymMat2 {S : Mat2} (hS : IsSymMat2 S) :
    ∃ (c s x y : ℝ), c ^ 2 + s ^ 2 = 1 ∧
      (rotMat c s).transpose * S * rotMat c s = !![x, 0; 0, y] := by
  have h10 := (isSymMat2_iff S).mp hS
  set p : ℝ := S 0 0
  set q : ℝ := S 1 1
  set z : ℝ := S 0 1
  set r : ℝ := Real.sqrt ((p - q) ^ 2 + 4 * z ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (p - q) ^ 2 + 4 * z ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hrz : r = 0
  · have hz0 : z = 0 := by
      rw [hrz] at hr_sq
      nlinarith [sq_nonneg (p - q), sq_nonneg z]
    refine ⟨1, 0, p, q, by norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, p, q, z, h10, hz0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hrz)
    have habs_le : |p - q| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
    have hp_le : -(r) ≤ p - q ∧ p - q ≤ r := abs_le.mp habs_le
    set c : ℝ := Real.sqrt ((r + (p - q)) / (2 * r))
    set s_abs : ℝ := Real.sqrt ((r - (p - q)) / (2 * r))
    set s : ℝ := if 0 ≤ z then s_abs else -s_abs
    have hc2 : c ^ 2 = (r + (p - q)) / (2 * r) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    have hs2_abs : s_abs ^ 2 = (r - (p - q)) / (2 * r) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    have hs2 : s ^ 2 = (r - (p - q)) / (2 * r) := by
      dsimp [s]
      split_ifs <;> simp [hs2_abs]
    have hcs_sum : c ^ 2 + s ^ 2 = 1 := by
      rw [hc2, hs2]
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      field_simp; ring
    have hcs_diff : c ^ 2 - s ^ 2 = (p - q) / r := by
      rw [hc2, hs2]
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      field_simp; ring
    have hcs_prod : c * s = z / r := by
      have hprod_abs : c * s_abs = |z| / r := by
        dsimp [c, s_abs]
        rw [← Real.sqrt_mul (div_nonneg (by linarith) (by positivity))]
        have harg : ((r + (p - q)) / (2 * r)) * ((r - (p - q)) / (2 * r)) = (|z| / r) ^ 2 := by
          have hrne : r ≠ 0 := ne_of_gt hr_pos
          rw [div_pow, sq_abs]
          field_simp
          nlinarith [hr_sq]
        rw [harg, Real.sqrt_sq (div_nonneg (abs_nonneg z) hr_nn)]
      dsimp [s]
      split_ifs with hz_nn
      · rw [hprod_abs, abs_of_nonneg hz_nn]
      · push Not at hz_nn
        rw [mul_neg, hprod_abs, abs_of_neg hz_nn]
        ring
    have hoff : -c * s * p + (c ^ 2 - s ^ 2) * z + c * s * q = 0 := by
      have h1 : -c * s * p + (c ^ 2 - s ^ 2) * z + c * s * q =
          -(c * s) * (p - q) + (c ^ 2 - s ^ 2) * z := by ring
      rw [h1, hcs_prod, hcs_diff]
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      field_simp; ring
    set M := (rotMat c s).transpose * S * rotMat c s
    refine ⟨c, s, M 0 0, M 1 1, hcs_sum, ?_⟩
    have hoff01 : M 0 1 = 0 := by
      dsimp [M, rotMat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h10]
      dsimp [p, q, z] at hoff
      linarith
    have hoff10 : M 1 0 = 0 := by
      have hMsym := isSymMat2_conj (rotMat c s) hS
      rw [(isSymMat2_iff M).mp hMsym, hoff01]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hoff01
    · exact hoff10
    · rfl

/-- Coordinate-free `O(2)` representation theorem on `ℝ^{2×2}_Sym`: every `O(2)`-conjugation-
invariant homogeneous degree-4 polynomial on symmetric `2 × 2` matrices agrees on `ℝ^{2×2}_Sym`
with `symStrainQuartic a b c` for explicit `a, b, c ∈ ℝ`. -/
theorem exists_symStrainQuartic_of_isO2Invariant {W : Mat2 → ℝ}
    (hW : IsO2InvariantSymQuarticPoly W) :
    ∃ a b c : ℝ, ∀ S : Mat2, IsSymMat2 S → W S = symStrainQuartic a b c S := by
  rcases hW with ⟨⟨coeff, hpoly⟩, hinv⟩
  let c40 : ℝ := (coeff 4 0 + coeff 0 4) / 2
  let c31 : ℝ := (coeff 3 1 + coeff 1 3) / 2
  let c22 : ℝ := coeff 2 2
  refine ⟨c40, c31 - 4 * c40, c22 - 2 * c31 + 2 * c40, ?_⟩
  have hdiag : ∀ x y : ℝ, W !![x, 0; 0, y] =
      symStrainQuartic c40 (c31 - 4 * c40) (c22 - 2 * c31 + 2 * c40) !![x, 0; 0, y] := by
    intro x y
    let Dxy : Mat2 := !![x, 0; 0, y]
    let Dyx : Mat2 := !![y, 0; 0, x]
    let Qsw : Mat2 := !![(0 : ℝ), 1; 1, 0]
    have hDxy_sym : IsSymMat2 Dxy := by rw [isSymMat2_iff]; rfl
    have hDyx_sym : IsSymMat2 Dyx := by rw [isSymMat2_iff]; rfl
    have hconj_sw : Qsw.transpose * Dxy * Qsw = Dyx := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Qsw, Dxy, Dyx, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    have hW_eq_sw : W Dxy = W Dyx := by
      rw [← hconj_sw, hinv Qsw Dxy isOrthogonalMat2_swap hDxy_sym]
    have hsum_xy := hpoly Dxy hDxy_sym
    have hsum_yx := hpoly Dyx hDyx_sym
    simp only [Dxy, Dyx, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum_xy hsum_yx
    norm_num at hsum_xy hsum_yx
    have havg : W Dxy = (W Dxy + W Dyx) / 2 := by linarith
    rw [havg, hsum_xy, hsum_yx]
    simp only [symStrainQuartic, Matrix.trace_fin_two_of, Matrix.det_fin_two_of,
      c40, c31, c22]
    ring
  intro S hS
  obtain ⟨c, s, x, y, hcs, hrot⟩ := exists_rotMat_diag_of_isSymMat2 hS
  have hQ : IsOrthogonalMat2 (rotMat c s) := isOrthogonalMat2_rotMat hcs
  rw [← hinv (rotMat c s) S hQ hS, hrot, hdiag x y,
    ← hrot, symStrainQuartic_conj_orthogonal _ _ _ hQ S]

/-- Continuity of `symStrainQuarticLift a b c` on `ℝ^{2×2}`. -/
lemma continuous_symStrainQuarticLift (a b c : ℝ) :
    Continuous (symStrainQuarticLift a b c) := by
  have c00 : Continuous (fun X : Mat2 => X 0 0) := (continuous_apply 0).comp (continuous_apply 0)
  have c01 : Continuous (fun X : Mat2 => X 0 1) := (continuous_apply 1).comp (continuous_apply 0)
  have c10 : Continuous (fun X : Mat2 => X 1 0) := (continuous_apply 0).comp (continuous_apply 1)
  have c11 : Continuous (fun X : Mat2 => X 1 1) := (continuous_apply 1).comp (continuous_apply 1)
  have htr : Continuous (fun X : Mat2 => (symPart X).trace) := by
    have h : (fun X : Mat2 => (symPart X).trace) = fun X => X 0 0 + X 1 1 := by
      ext X
      simp only [symPart, Matrix.trace_fin_two, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      ring
    rw [h]
    exact c00.add c11
  have hdet : Continuous (fun X : Mat2 => (symPart X).det) := by
    have h : (fun X : Mat2 => (symPart X).det) =
        fun X => X 0 0 * X 1 1 - ((X 0 1 + X 1 0) / 2) ^ 2 := by
      ext X
      simp only [symPart, Matrix.det_fin_two, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      ring
    rw [h]
    exact (c00.mul c11).sub (((c01.add c10).div_const 2).pow 2)
  unfold symStrainQuarticLift symStrainQuartic
  exact ((continuous_const.mul (htr.pow 4)).add
    ((continuous_const.mul (htr.pow 2)).mul hdet)).add
    (continuous_const.mul (hdet.pow 2))

end TruthMines.Results.MorreySymmetricStrainQuartic
