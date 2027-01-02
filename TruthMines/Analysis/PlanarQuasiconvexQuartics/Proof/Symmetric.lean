module

public import TruthMines.Analysis.PlanarQuasiconvexQuartics.Statement
import TruthMines.Analysis.PlanarQuasiconvexQuartics.Proof.Anisotropic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Symmetric Strain Quartics on `ℝ^{2×2}_Sym`: Planar Symmetric Morrey Equivalence and `SQC \ PCS` Classification

Proof module establishing `O(2)` spectral diagonalization and invariant quartic representation on
`ℝ^{2×2}_Sym`, Bernstein-basis heat-flow dissipation along the extreme arc `E_t` (`t ∈ [1/3, 2/3]`),
and the closed-form semi-algebraic classifications of `SRC`, `SQC`, `SPC`, and `PCS` for
`TruthMines.Analysis.PlanarQuasiconvexQuartics.Statement`.
-/

noncomputable section

open Finset Matrix MeasureTheory Set

namespace TruthMines.Analysis.PlanarQuasiconvexQuartics

section Sym_Basic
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
end Sym_Basic

section Sym_HeatFlowCertificate
private lemma binQuad_nonneg {a b c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdisc : 0 ≤ 4 * a * c - b ^ 2) : 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  by_cases haz : a = 0
  · have hbz : b = 0 := by subst haz; nlinarith [sq_nonneg b]
    subst haz; subst hbz
    simpa using mul_nonneg hc (sq_nonneg y)
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    have hid : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
        (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    have hrhs : 0 ≤ (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg y))
    nlinarith

private lemma binQuad_sym_nonneg_of_pos {a b c x y : ℝ} (ha : 0 < a)
    (hdet : 0 ≤ a * c - b ^ 2) : 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  have hrhs : 0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))
  nlinarith

/-- The `3 × 3` diagonal-frame calibrated heat-flow quadratic block `vᵀ M(x, y, t) v` on
`(v₀, v₁, v₂) = (a₀, a₂, b₁)` for `E_t ∘ symPart`. -/
def heatFlowDiagBlock (t x y v₀ v₁ v₂ : ℝ) : ℝ :=
  let m00 := (3 * t * x + 3 * t * y - 2 * y) ^ 2 / 2
  let m01 := (3 * t * x + 3 * t * y - 2 * y) *
    (27 * t ^ 3 * x + 27 * t ^ 3 * y - 27 * t ^ 2 * x - 9 * t ^ 2 * y +
      6 * t * x + 12 * t * y + 4 * x - 8 * y) / 16
  let m02 := -3 * (3 * t * x + 3 * t * y - 2 * y) *
    (9 * t ^ 3 * x + 9 * t ^ 3 * y - 9 * t ^ 2 * x - 3 * t ^ 2 * y -
      6 * t * x - 4 * t * y + 4 * x) / 16
  let m11 := (t * x ^ 2 + 4 * t * x * y + t * y ^ 2 - 2 * x * y) / 2
  let m12 := (81 * t ^ 4 * x ^ 2 + 162 * t ^ 4 * x * y + 81 * t ^ 4 * y ^ 2 -
    81 * t ^ 3 * x ^ 2 - 162 * t ^ 3 * x * y - 81 * t ^ 3 * y ^ 2 +
    54 * t ^ 2 * x ^ 2 + 108 * t ^ 2 * x * y + 18 * t ^ 2 * y ^ 2 -
    16 * t * x ^ 2 - 88 * t * x * y - 4 * t * y ^ 2 + 24 * x * y) / 16
  let m22 := -t * (81 * t ^ 3 * x ^ 2 + 162 * t ^ 3 * x * y + 81 * t ^ 3 * y ^ 2 -
    81 * t ^ 2 * x ^ 2 - 162 * t ^ 2 * x * y - 81 * t ^ 2 * y ^ 2 +
    18 * t * x ^ 2 + 36 * t * x * y - 18 * t * y ^ 2 -
    4 * x ^ 2 + 8 * x * y + 8 * y ^ 2) / 8
  m00 * v₀ ^ 2 + 2 * m01 * v₀ * v₁ + 2 * m02 * v₀ * v₂ +
    m11 * v₁ ^ 2 + 2 * m12 * v₁ * v₂ + m22 * v₂ ^ 2

private def hfQ01 (t x y : ℝ) : ℝ :=
  (27 * t ^ 3 * x + 27 * t ^ 3 * y - 27 * t ^ 2 * x - 9 * t ^ 2 * y +
    6 * t * x + 12 * t * y + 4 * x - 8 * y) / 16

private def hfQ02 (t x y : ℝ) : ℝ :=
  -3 * (9 * t ^ 3 * x + 9 * t ^ 3 * y - 9 * t ^ 2 * x - 3 * t ^ 2 * y -
    6 * t * x - 4 * t * y + 4 * x) / 16

private def hfS11 (t x y : ℝ) : ℝ :=
  (t * x ^ 2 + 4 * t * x * y + t * y ^ 2 - 2 * x * y) / 2 - 2 * (hfQ01 t x y) ^ 2

private def hfS12 (t x y : ℝ) : ℝ :=
  (81 * t ^ 4 * x ^ 2 + 162 * t ^ 4 * x * y + 81 * t ^ 4 * y ^ 2 -
    81 * t ^ 3 * x ^ 2 - 162 * t ^ 3 * x * y - 81 * t ^ 3 * y ^ 2 +
    54 * t ^ 2 * x ^ 2 + 108 * t ^ 2 * x * y + 18 * t ^ 2 * y ^ 2 -
    16 * t * x ^ 2 - 88 * t * x * y - 4 * t * y ^ 2 + 24 * x * y) / 16 -
    2 * hfQ01 t x y * hfQ02 t x y

private def hfS22 (t x y : ℝ) : ℝ :=
  -t * (81 * t ^ 3 * x ^ 2 + 162 * t ^ 3 * x * y + 81 * t ^ 3 * y ^ 2 -
    81 * t ^ 2 * x ^ 2 - 162 * t ^ 2 * x * y - 81 * t ^ 2 * y ^ 2 +
    18 * t * x ^ 2 + 36 * t * x * y - 18 * t * y ^ 2 -
    4 * x ^ 2 + 8 * x * y + 8 * y ^ 2) / 8 - 2 * (hfQ02 t x y) ^ 2

private def hfA0 (t : ℝ) : ℝ :=
  -729 * t ^ 6 + 1458 * t ^ 5 - 1053 * t ^ 4 + 108 * t ^ 3 + 180 * t ^ 2 + 16 * t - 16

private def hfB0 (t : ℝ) : ℝ :=
  -1458 * t ^ 6 + 1944 * t ^ 5 - 1458 * t ^ 4 + 972 * t ^ 3 - 504 * t ^ 2 + 256 * t - 64

private def hfC0 (t : ℝ) : ℝ :=
  -729 * t ^ 6 + 486 * t ^ 5 - 729 * t ^ 4 + 648 * t ^ 3 - 288 * t ^ 2 + 256 * t - 64

private def hfA2 (t : ℝ) : ℝ :=
  -243 * t ^ 5 + 405 * t ^ 4 - 378 * t ^ 3 + 54 * t ^ 2 + 72 * t - 8

private def hfB2 (t : ℝ) : ℝ :=
  -486 * t ^ 5 + 486 * t ^ 4 - 648 * t ^ 3 + 432 * t ^ 2 - 36 * t - 8

private def hfC2 (t : ℝ) : ℝ :=
  -243 * t ^ 5 + 81 * t ^ 4 - 378 * t ^ 3 + 270 * t ^ 2 + 84 * t - 32

/-- Kernel-checked nonnegativity of the `3 × 3` calibrated heat-flow block across all
`t ∈ [1 / 3, 2 / 3]` and all `(x, y, v₀, v₁, v₂) ∈ ℝ⁵`, proved purely via Bernstein-basis
nonnegativity and Schur-complement completion of squares. -/
theorem heatFlowDiagBlock_nonneg {t : ℝ} (ht₁ : 1 / 3 ≤ t) (ht₂ : t ≤ 2 / 3)
    (x y v₀ v₁ v₂ : ℝ) : 0 ≤ heatFlowDiagBlock t x y v₀ v₁ v₂ := by
  have hs₁ : 0 ≤ 3 * t - 1 := by linarith
  have hs₂ : 0 ≤ 2 - 3 * t := by linarith
  have ht_pos : 0 < t := by linarith
  have hdecomp : heatFlowDiagBlock t x y v₀ v₁ v₂ =
      ((3 * t * x + 3 * t * y - 2 * y) * v₀ + 2 * hfQ01 t x y * v₁ + 2 * hfQ02 t x y * v₂) ^ 2 / 2 +
      (hfS11 t x y * v₁ ^ 2 + 2 * hfS12 t x y * v₁ * v₂ + hfS22 t x y * v₂ ^ 2) := by
    dsimp [heatFlowDiagBlock, hfQ01, hfQ02, hfS11, hfS12, hfS22]
    ring
  rw [hdecomp]
  refine add_nonneg (by positivity) ?_
  have hA2 : 0 ≤ hfA2 t := by
    have hid : hfA2 t =
        40 * (3 * t - 1) ^ 4 * (2 - 3 * t) + 122 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 +
        140 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 + 69 * (3 * t - 1) * (2 - 3 * t) ^ 4 +
        12 * (2 - 3 * t) ^ 5 := by dsimp [hfA2]; ring
    rw [hid]; positivity
  have hC2 : 0 ≤ hfC2 t := by
    have hid : hfC2 t =
        16 * (3 * t - 1) ^ 5 + 148 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
        322 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 + 284 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
        105 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 12 * (2 - 3 * t) ^ 5 := by dsimp [hfC2]; ring
    rw [hid]; positivity
  have hdisc2 : 0 ≤ 4 * hfA2 t * hfC2 t - (hfB2 t) ^ 2 := by
    have hid : 4 * hfA2 t * hfC2 t - (hfB2 t) ^ 2 =
        2560 * (3 * t - 1) ^ 9 * (2 - 3 * t) + 25712 * (3 * t - 1) ^ 8 * (2 - 3 * t) ^ 2 +
        103520 * (3 * t - 1) ^ 7 * (2 - 3 * t) ^ 3 + 226256 * (3 * t - 1) ^ 6 * (2 - 3 * t) ^ 4 +
        299712 * (3 * t - 1) ^ 5 * (2 - 3 * t) ^ 5 + 250640 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 6 +
        132192 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 7 + 42160 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 8 +
        7296 * (3 * t - 1) * (2 - 3 * t) ^ 9 + 512 * (2 - 3 * t) ^ 10 := by
      dsimp [hfA2, hfB2, hfC2]; ring
    rw [hid]; positivity
  have hQ2 : 0 ≤ hfA2 t * x ^ 2 + hfB2 t * x * y + hfC2 t * y ^ 2 :=
    binQuad_nonneg hA2 hC2 hdisc2
  have hdetS : 0 ≤ hfS11 t x y * hfS22 t x y - (hfS12 t x y) ^ 2 := by
    have hid : 64 * (hfS11 t x y * hfS22 t x y - (hfS12 t x y) ^ 2) =
        t * (3 * t - 1) * (x - y) ^ 2 * (hfA2 t * x ^ 2 + hfB2 t * x * y + hfC2 t * y ^ 2) := by
      dsimp [hfS11, hfS12, hfS22, hfQ01, hfQ02, hfA2, hfB2, hfC2]; ring
    have hrhs : 0 ≤ t * (3 * t - 1) * (x - y) ^ 2 *
        (hfA2 t * x ^ 2 + hfB2 t * x * y + hfC2 t * y ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt ht_pos) hs₁) (sq_nonneg (x - y))) hQ2
    linarith
  have hA0 : 0 < hfA0 t := by
    have hid : 3 * hfA0 t =
        80 * (3 * t - 1) ^ 6 + 464 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
        1036 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 1164 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
        677 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 184 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
        16 * (2 - 3 * t) ^ 6 := by dsimp [hfA0]; ring
    by_cases hs1p : 0 < 3 * t - 1
    · have h1 : 0 < 80 * (3 * t - 1) ^ 6 := by positivity
      have h2 : 0 ≤ 464 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
          1036 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 1164 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
          677 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 184 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
          16 * (2 - 3 * t) ^ 6 := by positivity
      linarith
    · have ht13 : t = 1 / 3 := by linarith
      rw [ht13] at hid ⊢
      norm_num at hid
      linarith
  have hC0 : 0 ≤ hfC0 t := by
    have hid : 3 * hfC0 t =
        80 * (3 * t - 1) ^ 6 + 704 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
        1768 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 2016 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
        1133 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 280 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
        16 * (2 - 3 * t) ^ 6 := by dsimp [hfC0]; ring
    have hrhs : 0 ≤ 80 * (3 * t - 1) ^ 6 + 704 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
        1768 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 2016 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
        1133 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 280 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
        16 * (2 - 3 * t) ^ 6 := by positivity
    linarith
  have hdisc0 : 0 ≤ 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 := by
    have hid : 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 =
        t * (3 * t - 1) * (4096 * (3 * t - 1) ^ 5 + 36864 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
          95232 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 + 102912 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
          49152 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 8192 * (2 - 3 * t) ^ 5) := by
      dsimp [hfA0, hfB0, hfC0]; ring
    rw [hid]; positivity
  have hS11_id : 128 * hfS11 t x y = hfA0 t * x ^ 2 + hfB0 t * x * y + hfC0 t * y ^ 2 := by
    dsimp [hfS11, hfQ01, hfA0, hfB0, hfC0]; ring
  have hS11 : 0 ≤ hfS11 t x y := by
    have := binQuad_nonneg (le_of_lt hA0) hC0 hdisc0 (x := x) (y := y)
    linarith
  by_cases hS11z : hfS11 t x y = 0
  · have hS12z : hfS12 t x y = 0 := by
      rw [hS11z, zero_mul, zero_sub] at hdetS
      nlinarith [sq_nonneg (hfS12 t x y)]
    rw [hS11z, hS12z]
    simp only [zero_mul, mul_zero, zero_add]
    by_cases ht13 : t = 1 / 3
    · have hS22_13 : hfS22 (1 / 3) x y = (x - y) ^ 2 / 24 := by
        dsimp [hfS22, hfQ02]; ring
      rw [ht13, hS22_13]; positivity
    · have hs1p : 0 < 3 * t - 1 := lt_of_le_of_ne hs₁ (fun h => ht13 (by linarith))
      have hdisc0p : 0 < 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 := by
        have hid : 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 =
            t * (3 * t - 1) * (4096 * (3 * t - 1) ^ 5 + 36864 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
              95232 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 +
              102912 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
              49152 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 8192 * (2 - 3 * t) ^ 5) := by
          dsimp [hfA0, hfB0, hfC0]; ring
        rw [hid]
        have hp1 : 0 < 4096 * (3 * t - 1) ^ 5 := by positivity
        have hp2 : 0 ≤ 36864 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
            95232 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 +
            102912 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
            49152 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 8192 * (2 - 3 * t) ^ 5 := by positivity
        exact mul_pos (mul_pos ht_pos hs1p) (by linarith)
      have hy0 : y = 0 := by
        have hid4 : 4 * hfA0 t * (128 * hfS11 t x y) =
            (2 * hfA0 t * x + hfB0 t * y) ^ 2 + (4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2) * y ^ 2 := by
          rw [hS11_id]; ring
        rw [hS11z, mul_zero] at hid4
        by_contra hy_ne
        have hy2p : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
        have : 0 < (4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2) * y ^ 2 := mul_pos hdisc0p hy2p
        nlinarith [sq_nonneg (2 * hfA0 t * x + hfB0 t * y)]
      have hx0 : x = 0 := by
        rw [hS11z, hy0] at hS11_id
        simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hS11_id
        by_contra hx_ne
        have hx2p : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
        nlinarith [mul_pos hA0 hx2p]
      have hS22z : hfS22 t 0 0 = 0 := by dsimp [hfS22, hfQ02]; ring
      rw [hx0, hy0, hS22z, zero_mul]
  · exact binQuad_sym_nonneg_of_pos (lt_of_le_of_ne hS11 (Ne.symm hS11z)) hdetS

/-- Kernel-checked weighted sum-of-squares decomposition (with six nonnegative polynomial groups)
proving the Dacorogna supporting-hyperplane inequality for `Polyconvex (E_t ∘ symPart)` across all
`t ∈ [1 / 2, 2 / 3]` and all `X, X₀ ∈ ℝ^{2×2}` (in trace/shear/curl coordinates `tr₀, z₀₁, z₀₂` and
increments `ht, hz₁, hz₂, hom`). -/
theorem polyconvex_extremeLift_subgradient_nonneg {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (tr₀ ht z₀₁ z₀₂ hz₁ hz₂ hom : ℝ) :
    let trX := tr₀ + ht
    let z₀_sq := z₀₁ ^ 2 + z₀₂ ^ 2
    let zX_sq := (z₀₁ + hz₁) ^ 2 + (z₀₂ + hz₂) ^ 2
    let hz_sq := hz₁ ^ 2 + hz₂ ^ 2
    let dot := z₀₁ * hz₁ + z₀₂ * hz₂
    let e16 := fun (tr z2 : ℝ) =>
      (3 * t - 1) * (2 * t - 1) * tr ^ 4 + 2 * (3 * t - 1) * tr ^ 2 * z2 + (1 - t) * z2 ^ 2
    let de16 := (4 * (3 * t - 1) * (2 * t - 1) * tr₀ ^ 3 + 4 * (3 * t - 1) * tr₀ * z₀_sq) * ht +
      (4 * (3 * t - 1) * tr₀ ^ 2 + 4 * (1 - t) * z₀_sq) * dot
    let mu16 := 8 * (3 * t - 1) * (3 * t - 2) * tr₀ ^ 2 + 8 * (3 * t - 2) * z₀_sq
    let det_diff4 := ht ^ 2 - hz_sq + 4 * hom ^ 2
    0 ≤ e16 trX zX_sq - e16 tr₀ z₀_sq - de16 - (mu16 / 4) * det_diff4 := by
  intro trX z₀_sq zX_sq hz_sq dot e16 de16 mu16 det_diff4
  have hid : e16 trX zX_sq - e16 tr₀ z₀_sq - de16 - (mu16 / 4) * det_diff4 =
      2 * ((2 * t - 1) * ht ^ 2 + (1 - t) * hz_sq + (3 * t - 1) * tr₀ * ht + dot) ^ 2 +
      2 * ((ht * z₀₁ + (3 * t - 1) * tr₀ * hz₁ + t * ht * hz₁) ^ 2 +
           (ht * z₀₂ + (3 * t - 1) * tr₀ * hz₂ + t * ht * hz₂) ^ 2) +
      2 * (2 * t - 1) * (z₀₁ * hz₂ - z₀₂ * hz₁) ^ 2 +
      (2 * t - 1) * (1 - t) * (ht ^ 4 + hz_sq ^ 2) +
      (2 * t * (1 - t) + 2 * (2 * t - 1) ^ 2) * ht ^ 2 * hz_sq +
      (8 * (3 * t - 1) * (2 - 3 * t) * tr₀ ^ 2 + 8 * (2 - 3 * t) * z₀_sq) * hom ^ 2 := by
    dsimp [trX, z₀_sq, zX_sq, hz_sq, dot, e16, de16, mu16, det_diff4]
    ring
  rw [hid]
  have h2t1 : 0 ≤ 2 * t - 1 := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have h3t1 : 0 ≤ 3 * t - 1 := by linarith
  have h23t : 0 ≤ 2 - 3 * t := by linarith
  have hz₀_nn : 0 ≤ z₀_sq := by dsimp [z₀_sq]; positivity
  have hhz_nn : 0 ≤ hz_sq := by dsimp [hz_sq]; positivity
  positivity
end Sym_HeatFlowCertificate

section Sym_HeatFlow
/-- Full-gradient lift `E_t ∘ symPart` on `ℝ^{2×2}` of the extreme boundary family
`E_t(S) = (3 t² / 8) (Tr S)⁴ - t (Tr S)² det S + (1 - t) (det S)²`. -/
def extremeSymStrainQuarticLift (t : ℝ) (X : Mat2) : ℝ :=
  symStrainQuarticLift (3 * t ^ 2 / 8) (-t) (1 - t) X

/-- Squared traceless symmetric shear norm `(X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`. -/
def shearSq (X : Mat2) : ℝ :=
  shearDiag X ^ 2 + shearOff X ^ 2

/-- Symmetric bilinear polarization of `shearSq`. -/
def shearDot (X V : Mat2) : ℝ :=
  shearDiag X * shearDiag V + shearOff X * shearOff V

lemma extremeSymStrainQuarticLift_eq_coords (t : ℝ) (X : Mat2) :
    extremeSymStrainQuarticLift t X =
      ((3 * t - 1) * (2 * t - 1) * divTrace X ^ 4 +
        2 * (3 * t - 1) * divTrace X ^ 2 * shearSq X +
        (1 - t) * shearSq X ^ 2) / 16 := by
  simp only [extremeSymStrainQuarticLift, symStrainQuarticLift, symStrainQuartic, symPart,
    divTrace, shearSq, shearDiag, shearOff, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- First directional derivative `(d/ds)|_{s=0}` of `(A (Tr X)⁴ + B (Tr X)² |ζ(X)|² + C |ζ(X)|⁴) / 16`. -/
def liftDerivABC (A B C : ℝ) (X V : Mat2) : ℝ :=
  (4 * A * divTrace X ^ 3 * divTrace V +
    2 * B * (divTrace X * divTrace V * shearSq X + divTrace X ^ 2 * shearDot X V) +
    4 * C * shearSq X * shearDot X V) / 16

/-- Second directional derivative `(d²/ds²)|_{s=0}` of
`(A (Tr X)⁴ + B (Tr X)² |ζ(X)|² + C |ζ(X)|⁴) / 16`. -/
def liftHessABC (A B C : ℝ) (X V : Mat2) : ℝ :=
  (12 * A * divTrace X ^ 2 * divTrace V ^ 2 +
    2 * B * (divTrace V ^ 2 * shearSq X + 4 * divTrace X * divTrace V * shearDot X V +
      divTrace X ^ 2 * shearSq V) +
    4 * C * (shearSq X * shearSq V + 2 * shearDot X V ^ 2)) / 16

/-- First directional derivative `(d/ds)|_{s=0} extremeSymStrainQuarticLift t (X + s V)`. -/
def extremeLiftDeriv (t : ℝ) (X V : Mat2) : ℝ :=
  liftDerivABC ((3 * t - 1) * (2 * t - 1)) (2 * (3 * t - 1)) (1 - t) X V

/-- Second directional derivative `(d²/ds²)|_{s=0} extremeSymStrainQuarticLift t (X + s V)`. -/
def extremeLiftHessQuad (t : ℝ) (X V : Mat2) : ℝ :=
  liftHessABC ((3 * t - 1) * (2 * t - 1)) (2 * (3 * t - 1)) (1 - t) X V

/-- Polynomial weights on `anisoNullPair : Fin 11 → NullJacPair` realizing
`k₁(t) N₁ + k₂(t) N₂ + k₃(t) N₃ + k₄(t) N₄`. -/
def extremeNullCoeff (t : ℝ) (r : Fin 11) : ℝ :=
  if r = 0 then (3 * t - 1) / 4
  else if r = 1 then -(3 * t - 1) / 4
  else if r = 4 then -(3 * t - 2) / 8
  else if r = 5 then (3 * t - 2) / 8
  else if r = 8 then -(3 * t - 2) * (3 * t - 1) * (3 * t ^ 2 + 1) / 8
  else if r = 10 then (3 * t - 2) * (3 * t - 1) / 8
  else 0

private lemma hasDerivAt_congr_local {f g : ℝ → ℝ} {f' g' s₀ : ℝ}
    (hg : HasDerivAt g g' s₀) (hf : ∀ s, f s = g s) (hf' : f' = g') :
    HasDerivAt f f' s₀ := by
  have hfg : f = g := funext hf
  subst hfg hf'
  exact hg

private lemma hasDerivAt_coords {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ ∧
    HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ ∧
    HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ ∧
    HasDerivAt (fun s => shearSq (Y s)) (2 * shearDot (Y s₀) V) s₀ := by
  have hd : HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (hY 0 0) (hY 1 1)) (fun s => by simp [divTrace]) rfl
  have hzr : HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.sub (hY 0 0) (hY 1 1)) (fun s => by simp [shearDiag]) rfl
  have hzi : HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (hY 0 1) (hY 1 0)) (fun s => by simp [shearOff]) rfl
  have hsq : HasDerivAt (fun s => shearSq (Y s)) (2 * shearDot (Y s₀) V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (hzr.pow 2) (hzi.pow 2)) (fun s => by simp [shearSq])
      (by simp [shearDot]; ring)
  exact ⟨hd, hzr, hzi, hsq⟩

lemma hasDerivAt_liftABC (A B C : ℝ) {f : Mat2 → ℝ}
    (hf : ∀ X, f X = (A * divTrace X ^ 4 + B * divTrace X ^ 2 * shearSq X + C * shearSq X ^ 2) / 16)
    {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => f (Y s)) (liftDerivABC A B C (Y s₀) V) s₀ := by
  obtain ⟨hd, _, _, hsq⟩ := hasDerivAt_coords hY
  have h1 := (hd.pow 4).const_mul A
  have h2 := (HasDerivAt.mul (hd.pow 2) hsq).const_mul B
  have h3 := (hsq.pow 2).const_mul C
  exact hasDerivAt_congr_local (((HasDerivAt.add h1 h2).add h3).div_const 16)
    (fun s => by rw [hf (Y s)]; simp; ring)
    (by simp [liftDerivABC]; ring)

lemma hasDerivAt_liftDerivABC (A B C : ℝ) {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀)
    (hW : ∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) :
    HasDerivAt (fun s => liftDerivABC A B C (Y s) (W s))
      (liftHessABC A B C (Y s₀) (W s₀) + liftDerivABC A B C (Y s₀) W') s₀ := by
  obtain ⟨hdY, hzrY, hziY, hsqY⟩ := hasDerivAt_coords hY
  obtain ⟨hdW, hzrW, hziW, _⟩ := hasDerivAt_coords hW
  have hdot : HasDerivAt (fun s => shearDot (Y s) (W s))
      (shearSq (W s₀) + shearDot (Y s₀) W') s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (HasDerivAt.mul hzrY hzrW) (HasDerivAt.mul hziY hziW))
      (fun s => by simp [shearDot])
      (by simp [shearSq, shearDot]; ring)
  have hA := (HasDerivAt.mul (hdY.pow 3) hdW).const_mul (4 * A)
  have hB1 := HasDerivAt.mul (HasDerivAt.mul hdY hdW) hsqY
  have hB2 := HasDerivAt.mul (hdY.pow 2) hdot
  have hB := (HasDerivAt.add hB1 hB2).const_mul (2 * B)
  have hC := (HasDerivAt.mul hsqY hdot).const_mul (4 * C)
  exact hasDerivAt_congr_local (((HasDerivAt.add hA hB).add hC).div_const 16)
    (fun s => by simp [liftDerivABC]; ring)
    (by simp [liftHessABC, liftDerivABC]; ring)

private lemma cont_entry (i j : Fin 2) : Continuous (fun X : Mat2 => X i j) := by
  have h1 : Continuous (fun X : Fin 2 → Fin 2 → ℝ => X i) := continuous_apply i
  have h2 : Continuous (fun r : Fin 2 → ℝ => r j) := continuous_apply j
  exact h2.comp h1

lemma continuous_liftDerivABC (A B C : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => liftDerivABC A B C p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) := (cont_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) := (cont_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) := (cont_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) := (cont_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) := (cont_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) := (cont_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) := (cont_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) := (cont_entry 1 1).comp continuous_snd
  have dX := x00.add x11
  have dV := v00.add v11
  have z2X := ((x00.sub x11).pow 2).add ((x01.add x10).pow 2)
  have zDot := ((x00.sub x11).mul (v00.sub v11)).add ((x01.add x10).mul (v01.add v10))
  unfold liftDerivABC divTrace shearSq shearDot shearDiag shearOff
  exact ((((continuous_const.mul (dX.pow 3)).mul dV).add
    (continuous_const.mul (((dX.mul dV).mul z2X).add ((dX.pow 2).mul zDot)))).add
    ((continuous_const.mul z2X).mul zDot)).div_const 16

lemma continuous_liftHessABC (A B C : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => liftHessABC A B C p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) := (cont_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) := (cont_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) := (cont_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) := (cont_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) := (cont_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) := (cont_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) := (cont_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) := (cont_entry 1 1).comp continuous_snd
  have dX := x00.add x11
  have dV := v00.add v11
  have z2X := ((x00.sub x11).pow 2).add ((x01.add x10).pow 2)
  have z2V := ((v00.sub v11).pow 2).add ((v01.add v10).pow 2)
  have zDot := ((x00.sub x11).mul (v00.sub v11)).add ((x01.add x10).mul (v01.add v10))
  unfold liftHessABC divTrace shearSq shearDot shearDiag shearOff
  exact ((((continuous_const.mul (dX.pow 2)).mul (dV.pow 2)).add
    (continuous_const.mul ((((dV.pow 2).mul z2X).add
      (((continuous_const.mul dX).mul dV).mul zDot)).add ((dX.pow 2).mul z2V)))).add
    (continuous_const.mul ((z2X.mul z2V).add (continuous_const.mul (zDot.pow 2))))).div_const 16

/-- Pointwise calibrated dissipation of `extremeSymStrainQuarticLift t`. -/
def extremeCalibratedDiss (t : ℝ) (X D₁ D₂ : Mat2) : ℝ :=
  extremeLiftHessQuad t X D₁ + extremeLiftHessQuad t X D₂ +
    ∑ r : Fin 11, extremeNullCoeff t r * evalNullPair (anisoNullPair r) X D₁ D₂

private lemma extremeCalibratedDiss_expand (t : ℝ) (X D₁ D₂ : Mat2) :
    extremeCalibratedDiss t X D₁ D₂ =
      extremeLiftHessQuad t X D₁ + extremeLiftHessQuad t X D₂ +
        ((3 * t - 1) / 4 * (evalNullPair (anisoNullPair 0) X D₁ D₂ -
            evalNullPair (anisoNullPair 1) X D₁ D₂) -
         (3 * t - 2) / 8 * (evalNullPair (anisoNullPair 4) X D₁ D₂ -
            evalNullPair (anisoNullPair 5) X D₁ D₂) -
         (3 * t - 2) * (3 * t - 1) * (3 * t ^ 2 + 1) / 8 *
            evalNullPair (anisoNullPair 8) X D₁ D₂ +
         (3 * t - 2) * (3 * t - 1) / 8 *
            evalNullPair (anisoNullPair 10) X D₁ D₂) := by
  unfold extremeCalibratedDiss
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, extremeNullCoeff]
  norm_num
  ring

private lemma coords_conj_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (V : Mat2) :
    divTrace ((rotMat c s).transpose * V * rotMat c s) = divTrace V ∧
    curlSkew ((rotMat c s).transpose * V * rotMat c s) = curlSkew V ∧
    shearDiag ((rotMat c s).transpose * V * rotMat c s) =
      (c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V ∧
    shearOff ((rotMat c s).transpose * V * rotMat c s) =
      -2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V ∧
    shearSq ((rotMat c s).transpose * V * rotMat c s) = shearSq V := by
  set V' := (rotMat c s).transpose * V * rotMat c s
  have h1 : divTrace V' = (c ^ 2 + s ^ 2) * divTrace V := by
    simp only [V', rotMat, divTrace, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2 : curlSkew V' = (c ^ 2 + s ^ 2) * curlSkew V := by
    simp only [V', rotMat, curlSkew, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h3 : shearDiag V' = (c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V := by
    simp only [V', rotMat, shearDiag, shearOff, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have h4 : shearOff V' = -2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V := by
    simp only [V', rotMat, shearDiag, shearOff, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [h1, h2, hcs, one_mul, one_mul]
  refine ⟨rfl, rfl, h3, h4, ?_⟩
  unfold shearSq
  rw [h3, h4]
  calc ((c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V) ^ 2 +
        (-2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V) ^ 2
      = (c ^ 2 + s ^ 2) ^ 2 * (shearDiag V ^ 2 + shearOff V ^ 2) := by ring
    _ = shearDiag V ^ 2 + shearOff V ^ 2 := by rw [hcs]; ring

private lemma shearDot_conj_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (X V : Mat2) :
    shearDot ((rotMat c s).transpose * X * rotMat c s)
      ((rotMat c s).transpose * V * rotMat c s) = shearDot X V := by
  obtain ⟨_, _, h3X, h4X, _⟩ := coords_conj_rotMat hcs X
  obtain ⟨_, _, h3V, h4V, _⟩ := coords_conj_rotMat hcs V
  unfold shearDot
  rw [h3X, h4X, h3V, h4V]
  calc ((c ^ 2 - s ^ 2) * shearDiag X + 2 * c * s * shearOff X) *
        ((c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V) +
      (-2 * c * s * shearDiag X + (c ^ 2 - s ^ 2) * shearOff X) *
        (-2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V)
      = (c ^ 2 + s ^ 2) ^ 2 * (shearDiag X * shearDiag V + shearOff X * shearOff V) := by ring
    _ = shearDiag X * shearDiag V + shearOff X * shearOff V := by rw [hcs]; ring

private def rotJet1 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  (rotMat c s).transpose * (c • D₁ + s • D₂) * rotMat c s

private def rotJet2 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  (rotMat c s).transpose * ((-s) • D₁ + c • D₂) * rotMat c s

private lemma isCurlFreeJet_rotJet (c s : ℝ) {D₁ D₂ : Mat2} (hcf : IsCurlFreeJet D₁ D₂) :
    IsCurlFreeJet (rotJet1 c s D₁ D₂) (rotJet2 c s D₁ D₂) := by
  rcases hcf with ⟨h0, h1⟩
  constructor <;>
  · simp only [rotJet1, rotJet2, rotMat, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1]
    ring

private lemma extremeCalibratedDiss_rot_eq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (t : ℝ) (X D₁ D₂ : Mat2) :
    extremeCalibratedDiss t ((rotMat c s).transpose * X * rotMat c s)
      (rotJet1 c s D₁ D₂) (rotJet2 c s D₁ D₂) =
    extremeCalibratedDiss t X D₁ D₂ := by
  set X' := (rotMat c s).transpose * X * rotMat c s
  set W₁ := (rotMat c s).transpose * D₁ * rotMat c s
  set W₂ := (rotMat c s).transpose * D₂ * rotMat c s
  have hJ1 : rotJet1 c s D₁ D₂ = c • W₁ + s • W₂ := by
    dsimp [rotJet1, W₁, W₂]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  have hJ2 : rotJet2 c s D₁ D₂ = (-s) • W₁ + c • W₂ := by
    dsimp [rotJet2, W₁, W₂]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  rw [extremeCalibratedDiss_expand, extremeCalibratedDiss_expand, hJ1, hJ2]
  have hlin : ∀ (A B : Mat2) (a b : ℝ),
      divTrace (a • A + b • B) = a * divTrace A + b * divTrace B ∧
      curlSkew (a • A + b • B) = a * curlSkew A + b * curlSkew B ∧
      shearDiag (a • A + b • B) = a * shearDiag A + b * shearDiag B ∧
      shearOff (a • A + b • B) = a * shearOff A + b * shearOff B := by
    intro A B a b
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [divTrace, curlSkew, shearDiag, shearOff, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
  obtain ⟨hd1, hw1, hzr1, hzi1⟩ := hlin W₁ W₂ c s
  obtain ⟨hd2, hw2, hzr2, hzi2⟩ := hlin W₁ W₂ (-s) c
  obtain ⟨hdX, hwX, hzrX, hziX, hsqX⟩ := coords_conj_rotMat hcs X
  obtain ⟨hdW1, hwW1, hzrW1, hziW1, hsqW1⟩ := coords_conj_rotMat hcs D₁
  obtain ⟨hdW2, hwW2, hzrW2, hziW2, hsqW2⟩ := coords_conj_rotMat hcs D₂
  have hdot1 := shearDot_conj_rotMat hcs X D₁
  have hdot2 := shearDot_conj_rotMat hcs X D₂
  have hHess_dom : extremeLiftHessQuad t X' (c • W₁ + s • W₂) +
      extremeLiftHessQuad t X' ((-s) • W₁ + c • W₂) =
      extremeLiftHessQuad t X D₁ + extremeLiftHessQuad t X D₂ := by
    have hstep1 : extremeLiftHessQuad t X' (c • W₁ + s • W₂) +
        extremeLiftHessQuad t X' ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * (extremeLiftHessQuad t X' W₁ + extremeLiftHessQuad t X' W₂) := by
      unfold extremeLiftHessQuad liftHessABC shearSq shearDot
      rw [hd1, hzr1, hzi1, hd2, hzr2, hzi2]
      ring
    rw [hstep1, hcs, one_mul]
    unfold extremeLiftHessQuad liftHessABC
    rw [hdX, hsqX, hdW1, hsqW1, hdW2, hsqW2, hdot1, hdot2]
  have hCS : (c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2 = 1 := by
    calc (c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hcs]; ring
  have hP01 : evalNullPair (anisoNullPair 0) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
      evalNullPair (anisoNullPair 1) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 0) X D₁ D₂ - evalNullPair (anisoNullPair 1) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 0) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
        evalNullPair (anisoNullPair 1) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * (evalNullPair (anisoNullPair 0) X' W₁ W₂ -
          evalNullPair (anisoNullPair 1) X' W₁ W₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_d2, d_zi_d2]
      rw [hd1, hzr1, hzi1, hd2, hzr2, hzi2]
      ring
    rw [hs1, hcs, one_mul]
    have hs2 : evalNullPair (anisoNullPair 0) X' W₁ W₂ -
        evalNullPair (anisoNullPair 1) X' W₁ W₂ =
        ((c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2) *
          (evalNullPair (anisoNullPair 0) X D₁ D₂ - evalNullPair (anisoNullPair 1) X D₁ D₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_d2, d_zi_d2]
      rw [hdX, hzrX, hziX, hdW1, hzrW1, hziW1, hdW2, hzrW2, hziW2]
      ring
    rw [hs2, hCS, one_mul]
  have hP45 : evalNullPair (anisoNullPair 4) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
      evalNullPair (anisoNullPair 5) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 4) X D₁ D₂ - evalNullPair (anisoNullPair 5) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 4) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
        evalNullPair (anisoNullPair 5) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * (evalNullPair (anisoNullPair 4) X' W₁ W₂ -
          evalNullPair (anisoNullPair 5) X' W₁ W₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_z2, d_zi_z2]
      rw [hzr1, hzi1, hzr2, hzi2]
      ring
    rw [hs1, hcs, one_mul]
    have hs2 : evalNullPair (anisoNullPair 4) X' W₁ W₂ -
        evalNullPair (anisoNullPair 5) X' W₁ W₂ =
        ((c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2) ^ 2 *
          (evalNullPair (anisoNullPair 4) X D₁ D₂ - evalNullPair (anisoNullPair 5) X D₁ D₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_z2, d_zi_z2]
      rw [hzrX, hziX, hzrW1, hziW1, hzrW2, hziW2]
      ring
    rw [hs2, hCS]; ring
  have hP8 : evalNullPair (anisoNullPair 8) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 8) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 8) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * evalNullPair (anisoNullPair 8) X' W₁ W₂ := by
      dsimp only [evalNullPair, anisoNullPair, d_d3]
      rw [hd1, hw1, hd2, hw2]
      ring
    rw [hs1, hcs, one_mul]
    dsimp only [evalNullPair, anisoNullPair, d_d3]
    rw [hdX, hdW1, hwW1, hdW2, hwW2]
  have hP10 : evalNullPair (anisoNullPair 10) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 10) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 10) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * evalNullPair (anisoNullPair 10) X' W₁ W₂ := by
      dsimp only [evalNullPair, anisoNullPair, d_d_z2]
      rw [hd1, hw1, hzr1, hzi1, hd2, hw2, hzr2, hzi2]
      ring
    rw [hs1, hcs, one_mul]
    have hsqX' : shearDiag X' ^ 2 + shearOff X' ^ 2 = shearDiag X ^ 2 + shearOff X ^ 2 := hsqX
    have hd1' : shearDiag X' * shearDiag W₁ + shearOff X' * shearOff W₁ =
        shearDiag X * shearDiag D₁ + shearOff X * shearOff D₁ := hdot1
    have hd2' : shearDiag X' * shearDiag W₂ + shearOff X' * shearOff W₂ =
        shearDiag X * shearDiag D₂ + shearOff X * shearOff D₂ := hdot2
    dsimp only [evalNullPair, anisoNullPair, d_d_z2]
    rw [hdX, hdW1, hwW1, hdW2, hwW2, hsqX', hd1', hd2']
  rw [hHess_dom, hP01, hP45, hP8, hP10]

private lemma extremeCalibratedDiss_diag_slice (t : ℝ) (X D₁ D₂ : Mat2)
    (hzi0 : shearOff X = 0) (hcf : IsCurlFreeJet D₁ D₂) :
    extremeCalibratedDiss t X D₁ D₂ =
      heatFlowDiagBlock t (X 0 0) (X 1 1) (D₁ 0 0) (D₂ 0 1) (D₁ 1 1) +
      heatFlowDiagBlock t (X 1 1) (X 0 0) (D₂ 1 1) (D₁ 1 0) (D₁ 0 1) := by
  rcases hcf with ⟨hcf0, hcf1⟩
  have hx10 : X 1 0 = -X 0 1 := by
    unfold shearOff at hzi0
    linarith
  rw [extremeCalibratedDiss_expand]
  dsimp only [extremeLiftHessQuad, liftHessABC, evalNullPair, anisoNullPair,
    d_zr_d2, d_zi_d2, d_zr_z2, d_zi_z2, d_d3, d_d_z2,
    divTrace, curlSkew, shearSq, shearDot, shearDiag, shearOff,
    heatFlowDiagBlock]
  rw [hcf0, hcf1, hx10]
  ring

/-- Pointwise nonnegativity of the calibrated periodic heat-flow dissipation of
`extremeSymStrainQuarticLift t` across all `t ∈ [1 / 3, 2 / 3]`, all `X ∈ ℝ^{2×2}`, and all
curl-free 1-jets `(D₁, D₂)`. -/
theorem extremeCalibratedDiss_nonneg {t : ℝ} (ht₁ : 1 / 3 ≤ t) (ht₂ : t ≤ 2 / 3)
    (X D₁ D₂ : Mat2) (hcf : IsCurlFreeJet D₁ D₂) :
    0 ≤ extremeCalibratedDiss t X D₁ D₂ := by
  obtain ⟨c, s, x, y, hcs, hdiagS⟩ := exists_rotMat_diag_of_isSymMat2 (isSymMat2_symPart X)
  let Q := rotMat c s
  let X' := Q.transpose * X * Q
  have hzi0 : shearOff X' = 0 := by
    have hsym_conj : Q.transpose * symPart X * Q = symPart X' := by
      dsimp [X', symPart]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, Fin.sum_univ_two]
      ring
    rw [hsym_conj] at hdiagS
    have h01 := congr_fun (congr_fun hdiagS 0) 1
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    unfold shearOff
    linarith
  rw [← extremeCalibratedDiss_rot_eq hcs t X D₁ D₂,
    extremeCalibratedDiss_diag_slice t X' (rotJet1 c s D₁ D₂) (rotJet2 c s D₁ D₂) hzi0
      (isCurlFreeJet_rotJet c s hcf)]
  exact add_nonneg
    (heatFlowDiagBlock_nonneg ht₁ ht₂ _ _ _ _ _)
    (heatFlowDiagBlock_nonneg ht₁ ht₂ _ _ _ _ _)

/-- **Morrey Quasiconvexity on the Extreme Boundary Arc `E_t` (`t ∈ [1 / 3, 2 / 3]`)**:
For every `t ∈ [1 / 3, 2 / 3]`, `extremeSymStrainQuarticLift t` is Morrey quasiconvex on
`ℝ^{2×2}`. -/
theorem quasiconvex_extremeSymStrainQuarticLift {t : ℝ} (ht₁ : 1 / 3 ≤ t) (ht₂ : t ≤ 2 / 3) :
    Quasiconvex (extremeSymStrainQuarticLift t) := by
  refine quasiconvex_of_anisoNullPair_heatFlow (extremeNullCoeff t)
    (continuous_symStrainQuarticLift (3 * t ^ 2 / 8) (-t) (1 - t))
    (continuous_liftDerivABC _ _ _)
    (fun X V₁ V₂ => by
      simp only [liftDerivABC, divTrace, shearSq, shearDot, shearDiag, shearOff, Matrix.add_apply]
      ring)
    (fun hY => hasDerivAt_liftABC _ _ _ (extremeSymStrainQuarticLift_eq_coords t) hY)
    (continuous_liftHessABC _ _ _)
    (fun hY hW => hasDerivAt_liftDerivABC _ _ _ hY hW)
    (fun X D₁ D₂ hcf => extremeCalibratedDiss_nonneg ht₁ ht₂ X D₁ D₂ hcf)
end Sym_HeatFlow

section Sym_AlgebraicClassification
/-! ### 1. Closure of `Quasiconvex` and `Polyconvex` under nonnegative combinations -/

lemma symStrainQuarticLift_eq_coords (a b c : ℝ) (X : Mat2) :
    symStrainQuarticLift a b c X =
      ((16 * a + 4 * b + c) * divTrace X ^ 4 +
        (-4 * b - 2 * c) * divTrace X ^ 2 * shearSq X +
        c * shearSq X ^ 2) / 16 := by
  simp only [symStrainQuarticLift, symStrainQuartic, symPart, divTrace, shearSq, shearDiag,
    shearOff, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

lemma quasiconvex_nonneg_comb {f₁ f₂ : Mat2 → ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (hq₁ : Quasiconvex f₁) (hq₂ : Quasiconvex f₂) :
    Quasiconvex (fun X => w₁ * f₁ X + w₂ * f₂ X) := by
  intro A φ hφ hsupp
  have hJ_cont : Continuous (fun x => A + jac φ x) := by
    refine continuous_const.add (continuous_pi fun i => continuous_pi fun j => ?_)
    dsimp [jac]
    have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    have hev : Continuous (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L (Pi.single j 1)) :=
      ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1) |>.continuous
    exact (continuous_apply i).comp (hev.comp hfd)
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : unitSquare ⊆ Set.pi Set.univ fun _ : Fin 2 => Set.Icc (0 : ℝ) 1 :=
    fun x hx i hi => Set.Ioo_subset_Icc_self (hx i hi)
  have hi₁ : IntegrableOn (fun x => w₁ * f₁ (A + jac φ x)) unitSquare volume :=
    (((continuous_const.mul (hc₁.comp hJ_cont)).continuousOn.integrableOn_compact hK).mono_set hsub)
  have hi₂ : IntegrableOn (fun x => w₂ * f₂ (A + jac φ x)) unitSquare volume :=
    (((continuous_const.mul (hc₂.comp hJ_cont)).continuousOn.integrableOn_compact hK).mono_set hsub)
  rw [MeasureTheory.integral_add hi₁ hi₂,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hq₁ A φ hφ hsupp) hw₁)
    (mul_le_mul_of_nonneg_left (hq₂ A φ hφ hsupp) hw₂)

lemma polyconvex_nonneg_comb {f₁ f₂ : Mat2 → ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hp₁ : Polyconvex f₁) (hp₂ : Polyconvex f₂) :
    Polyconvex (fun X => w₁ * f₁ X + w₂ * f₂ X) := by
  rcases hp₁ with ⟨g₁, hg₁, hf₁⟩
  rcases hp₂ with ⟨g₂, hg₂, hf₂⟩
  refine ⟨fun p => w₁ * g₁ p + w₂ * g₂ p, ?_, fun X => by dsimp only; rw [hf₁ X, hf₂ X]⟩
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ α β hα hβ hαβ
  have h1 := hg₁.2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
  have h2 := hg₂.2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith

lemma polyconvex_of_convexOn {f : Mat2 → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Polyconvex f := by
  refine ⟨fun p => f p.1, ⟨convex_univ, ?_⟩, fun _ => rfl⟩
  intro x _ y _ α β hα hβ hαβ
  exact hf.2 (Set.mem_univ x.1) (Set.mem_univ y.1) hα hβ hαβ

/-! ### 2. Convex sub-cone (`A, B, C ≥ 0`, `B² ≤ 36 A C`) -/

private lemma liftHessABC_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdisc : B ^ 2 ≤ 36 * A * C) (X V : Mat2) :
    0 ≤ liftHessABC A B C X V := by
  have hid : 16 * liftHessABC A B C X V =
      2 * B * ((divTrace V * shearDiag X + divTrace X * shearDiag V) ^ 2 +
        (divTrace V * shearOff X + divTrace X * shearOff V) ^ 2) +
      4 * C * (shearDiag X * shearOff V - shearOff X * shearDiag V) ^ 2 +
      (12 * A * (divTrace X * divTrace V) ^ 2 +
        4 * B * (divTrace X * divTrace V) * shearDot X V +
        12 * C * shearDot X V ^ 2) := by
    unfold liftHessABC shearSq shearDot
    ring
  have hq : 0 ≤ 12 * A * (divTrace X * divTrace V) ^ 2 +
      4 * B * (divTrace X * divTrace V) * shearDot X V +
      12 * C * shearDot X V ^ 2 := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by subst hA0; nlinarith [sq_nonneg B]
      subst hA0; subst hB0
      have : 0 ≤ 12 * C * shearDot X V ^ 2 := by positivity
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hidq : 3 * A * (12 * A * (divTrace X * divTrace V) ^ 2 +
          4 * B * (divTrace X * divTrace V) * shearDot X V + 12 * C * shearDot X V ^ 2) =
          (6 * A * (divTrace X * divTrace V) + B * shearDot X V) ^ 2 +
          (36 * A * C - B ^ 2) * shearDot X V ^ 2 := by ring
      have hrhs : 0 ≤ (6 * A * (divTrace X * divTrace V) + B * shearDot X V) ^ 2 +
          (36 * A * C - B ^ 2) * shearDot X V ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      nlinarith
  have htot : 0 ≤ 16 * liftHessABC A B C X V := by
    rw [hid]
    have t1 : 0 ≤ 2 * B * ((divTrace V * shearDiag X + divTrace X * shearDiag V) ^ 2 +
        (divTrace V * shearOff X + divTrace X * shearOff V) ^ 2) := by positivity
    have t3 : 0 ≤ 4 * C * (shearDiag X * shearOff V - shearOff X * shearDiag V) ^ 2 := by positivity
    linarith
  linarith

lemma convexOn_and_quasiconvex_of_ABC {a b c : ℝ}
    (hA : 0 ≤ 16 * a + 4 * b + c) (hB : 0 ≤ -4 * b - 2 * c) (hC : 0 ≤ c)
    (hdisc : (-4 * b - 2 * c) ^ 2 ≤ 36 * (16 * a + 4 * b + c) * c) :
    ConvexOn ℝ Set.univ (symStrainQuarticLift a b c) ∧
    Polyconvex (symStrainQuarticLift a b c) ∧
    Quasiconvex (symStrainQuarticLift a b c) := by
  set A := 16 * a + 4 * b + c
  set B := -4 * b - 2 * c
  set C := c
  have hcvx : ConvexOn ℝ Set.univ (symStrainQuarticLift a b c) := by
    -- Reduce general convex combinations on `Mat2` to 1D lines via `quartic_convexOn_univ_iff`.
    refine ⟨convex_univ, ?_⟩
    intro X _ Y _ w₁ w₂ hw₁ hw₂ hw
    let V := Y - X
    set c₄ : ℝ := symStrainQuarticLift a b c V
    set c₃ : ℝ := liftDerivABC A B C V X
    set c₂ : ℝ := liftHessABC A B C X V / 2
    set c₁ : ℝ := liftDerivABC A B C X V
    set c₀ : ℝ := symStrainQuarticLift a b c X
    have hline : ∀ s : ℝ, symStrainQuarticLift a b c (X + s • V) =
        c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀ := by
      intro s
      simp only [c₄, c₃, c₂, c₁, c₀, symStrainQuarticLift_eq_coords, A, B, C,
        liftDerivABC, liftHessABC, divTrace, shearSq, shearDot, shearDiag, shearOff,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1d : ConvexOn ℝ Set.univ (fun s : ℝ => symStrainQuarticLift a b c (X + s • V)) := by
      have hrw : (fun s : ℝ => symStrainQuarticLift a b c (X + s • V)) =
          fun s : ℝ => c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀ := funext hline
      rw [hrw, quartic_convexOn_univ_iff]
      intro s
      have hshift : 6 * c₄ * s ^ 2 + 3 * c₃ * s + c₂ = liftHessABC A B C (X + s • V) V / 2 := by
        simp only [c₄, c₃, c₂, symStrainQuarticLift_eq_coords, A, B, C, liftDerivABC, liftHessABC,
          divTrace, shearSq, shearDot, shearDiag, shearOff, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      rw [hshift]
      exact div_nonneg (liftHessABC_nonneg hA hB hC hdisc (X + s • V) V) (by norm_num)
    have hstep := h1d.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hw₁ hw₂ hw
    have h0 : X + (0 : ℝ) • V = X := by simp
    have h1 : X + (1 : ℝ) • V = Y := by simp [V]
    have hcomb : X + (w₁ • (0 : ℝ) + w₂ • (1 : ℝ)) • V = w₁ • X + w₂ • Y := by
      have hw1 : w₁ = 1 - w₂ := by linarith
      ext i j
      simp only [V, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hw1]; ring
    dsimp only at hstep
    rw [hcomb, h0, h1] at hstep
    exact hstep
  have hpc : Polyconvex (symStrainQuarticLift a b c) := polyconvex_of_convexOn hcvx
  have hqc : Quasiconvex (symStrainQuarticLift a b c) := by
    refine quasiconvex_of_anisoNullPair_heatFlow (fun _ => 0)
      (continuous_symStrainQuarticLift a b c)
      (continuous_liftDerivABC A B C)
      (fun X V₁ V₂ => by
        simp only [liftDerivABC, divTrace, shearSq, shearDot, shearDiag, shearOff,
          Matrix.add_apply]
        ring)
      (fun hY => hasDerivAt_liftABC A B C (symStrainQuarticLift_eq_coords a b c) hY)
      (continuous_liftHessABC A B C)
      (fun hY hW => hasDerivAt_liftDerivABC A B C hY hW)
      (fun X D₁ D₂ _ => ?_)
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    exact add_nonneg (liftHessABC_nonneg hA hB hC hdisc X D₁)
      (liftHessABC_nonneg hA hB hC hdisc X D₂)
  exact ⟨hcvx, hpc, hqc⟩

lemma convexSubcone_of_srcRegion_le {a b c : ℝ} (h : SymStrainSRCRegion a b c)
    (hb2c : b + 2 * c ≤ 0) :
    ConvexOn ℝ Set.univ (symStrainQuarticLift a b c) ∧
    Polyconvex (symStrainQuarticLift a b c) ∧
    Quasiconvex (symStrainQuarticLift a b c) := by
  rcases h with ⟨ha, hb, hc, h2bc, _, himp⟩
  have hcvx_ineq := himp hb2c
  have hB : 0 ≤ -4 * b - 2 * c := by linarith
  have hdisc : (-4 * b - 2 * c) ^ 2 ≤ 36 * (16 * a + 4 * b + c) * c := by
    have hid : 36 * (16 * a + 4 * b + c) * c - (-4 * b - 2 * c) ^ 2 =
        16 * (36 * a * c - (b ^ 2 - 8 * b * c - 2 * c ^ 2)) := by ring
    linarith
  have hA : 0 ≤ 16 * a + 4 * b + c := by
    by_cases hc0 : c = 0
    · subst hc0
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      subst hb0
      linarith
    · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      nlinarith [sq_nonneg (-4 * b - 2 * c)]
  exact convexOn_and_quasiconvex_of_ABC hA hB hc hdisc

/-! ### 3. Sufficiency: `SymStrainSRCRegion → Quasiconvex (symStrainQuarticLift a b c)` -/

theorem srcRegion_imp_quasiconvex_lift {a b c : ℝ} (h : SymStrainSRCRegion a b c) :
    Quasiconvex (symStrainQuarticLift a b c) := by
  by_cases hb2c : b + 2 * c ≤ 0
  · exact (convexSubcone_of_srcRegion_le h hb2c).2.2
  · push Not at hb2c
    rcases h with ⟨ha, hb, hc, h2bc, h3b2, _⟩
    have hb_neg : b < 0 := by
      by_contra hbn
      have hb0 : b = 0 := le_antisymm hb (not_lt.mp hbn)
      subst hb0
      linarith
    have hcb_pos : 0 < c - b := by linarith
    set t : ℝ := -b / (c - b)
    set δ : ℝ := a - 3 * b ^ 2 / (8 * (c - b))
    have ht₁ : 1 / 3 ≤ t := by
      dsimp [t]
      rw [le_div_iff₀ hcb_pos]
      linarith
    have ht₂ : t ≤ 2 / 3 := by
      dsimp [t]
      rw [div_le_iff₀ hcb_pos]
      linarith
    have hδ : 0 ≤ δ := by
      dsimp [δ]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have htr_qc : Quasiconvex (symStrainQuarticLift 1 0 0) :=
      (convexOn_and_quasiconvex_of_ABC (a := 1) (b := 0) (c := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    have hcomb := quasiconvex_nonneg_comb hδ (le_of_lt hcb_pos)
      (continuous_symStrainQuarticLift 1 0 0)
      (continuous_symStrainQuarticLift (3 * t ^ 2 / 8) (-t) (1 - t))
      htr_qc (quasiconvex_extremeSymStrainQuarticLift ht₁ ht₂)
    convert hcomb using 1
    ext X
    dsimp [extremeSymStrainQuarticLift, symStrainQuarticLift, symStrainQuartic, δ, t]
    have hcb_ne : c - b ≠ 0 := ne_of_gt hcb_pos
    field_simp
    ring

/-! ### 4. Sharp necessity: `SymmetricRankOneConvex → SymStrainSRCRegion` -/

theorem symmetricRankOneConvex_imp_srcRegion {a b c : ℝ}
    (hsrc : SymmetricRankOneConvex (symStrainQuartic a b c)) :
    SymStrainSRCRegion a b c := by
  have hsym0 : IsSymMat2 (0 : Mat2) := by rw [isSymMat2_iff]; rfl
  have hsymI : IsSymMat2 !![(1 : ℝ), 0; 0, 1] := by rw [isSymMat2_iff]; rfl
  -- 1) `0 ≤ a` from `S = 0, p = ![1, 0], q = ![1, 0]`:
  have ha : 0 ≤ a := by
    have h1 := hsrc 0 hsym0 ![1, 0] ![1, 0]
    have hexp : (fun s : ℝ => symStrainQuartic a b c (0 + s • symRankOne ![1, 0] ![1, 0])) =
        fun s : ℝ => a * s ^ 4 + 0 * s ^ 3 + 0 * s ^ 2 + 0 * s + 0 := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 1
    linarith
  -- 2) `0 ≤ c` from `S = 0, p = ![1, 0], q = ![0, 2]`:
  have hc : 0 ≤ c := by
    have h1 := hsrc 0 hsym0 ![1, 0] ![0, 2]
    have hexp : (fun s : ℝ => symStrainQuartic a b c (0 + s • symRankOne ![1, 0] ![0, 2])) =
        fun s : ℝ => c * s ^ 4 + 0 * s ^ 3 + 0 * s ^ 2 + 0 * s + 0 := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 1
    linarith
  -- 3) `2 * b + c ≤ 0` (and hence `b ≤ 0`) from `S = I₂, p = ![1, 0], q = ![0, 2]`:
  have h2bc : 2 * b + c ≤ 0 := by
    have h1 := hsrc !![(1 : ℝ), 0; 0, 1] hsymI ![1, 0] ![0, 2]
    have hexp : (fun s : ℝ => symStrainQuartic a b c
        (!![(1 : ℝ), 0; 0, 1] + s • symRankOne ![1, 0] ![0, 2])) =
        fun s : ℝ => c * s ^ 4 + 0 * s ^ 3 + (-4 * b - 2 * c) * s ^ 2 + 0 * s +
          (16 * a + 4 * b + c) := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 0
    linarith
  have hb : b ≤ 0 := by linarith
  -- 4) `3 * b ^ 2 ≤ 8 * a * (c - b)` from `S = diag(x, y), p = ![1, 0], q = ![1, 0]`:
  have hdiag10 : ∀ x y : ℝ,
      0 ≤ 6 * a * x ^ 2 + (12 * a + 3 * b) * x * y + (6 * a + 2 * b + c) * y ^ 2 := by
    intro x y
    have hsymD : IsSymMat2 !![x, 0; 0, y] := by rw [isSymMat2_iff]; rfl
    have h1 := hsrc !![x, 0; 0, y] hsymD ![1, 0] ![1, 0]
    have hexp : (fun s : ℝ => symStrainQuartic a b c
        (!![x, 0; 0, y] + s • symRankOne ![1, 0] ![1, 0])) =
        fun s : ℝ => a * s ^ 4 + (4 * a * (x + y) + b * y) * s ^ 3 +
          (6 * a * x ^ 2 + (12 * a + 3 * b) * x * y + (6 * a + 2 * b + c) * y ^ 2) * s ^ 2 +
          (4 * a * (x + y) ^ 3 + 2 * b * (x + y) * x * y + b * (x + y) ^ 2 * y +
            2 * c * x * y ^ 2) * s +
          (a * (x + y) ^ 4 + b * (x + y) ^ 2 * (x * y) + c * (x * y) ^ 2) := by
      ext s
      simp only [symStrainQuartic, symRankOne, symPart, rankOne, Matrix.trace_fin_two,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have := h1 0
    linarith
  have h3b2 : 3 * b ^ 2 ≤ 8 * a * (c - b) := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_contra hbn
        have hlt : b < 0 := lt_of_le_of_ne hb hbn
        have htest := hdiag10 ((2 * b + c - 1) / (3 * b)) 1
        have hmul : 3 * b * ((2 * b + c - 1) / (3 * b)) = 2 * b + c - 1 := by
          have hb3 : 3 * b ≠ 0 := by linarith
          field_simp
        nlinarith
      subst hb0
      norm_num
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have htest := hdiag10 (-(12 * a + 3 * b)) (12 * a)
      have hid : 6 * a * (-(12 * a + 3 * b)) ^ 2 +
          (12 * a + 3 * b) * (-(12 * a + 3 * b)) * (12 * a) +
          (6 * a + 2 * b + c) * (12 * a) ^ 2 =
          18 * a * (8 * a * (c - b) - 3 * b ^ 2) := by ring
      rw [hid] at htest
      nlinarith
  -- 5) When `b + 2 * c ≤ 0`, test general diagonal rank-one `symRankOne ![√u, √v] ![√u, -√v]`:
  refine ⟨ha, hb, hc, h2bc, h3b2, fun hb2c => ?_⟩
  have hTq_test : ∀ (T q hT : ℝ), |hT| ≤ 1 →
      0 ≤ ((6 * (16 * a + 4 * b + c) * hT ^ 2 + (-4 * b - 2 * c)) * T ^ 2 +
        4 * (-4 * b - 2 * c) * hT * T * q +
        ((-4 * b - 2 * c) * hT ^ 2 + 6 * c) * q ^ 2) := by
    intro T q hT hhT
    have hbd := abs_le.mp hhT
    set u : ℝ := (1 + hT) / 2
    set v : ℝ := (1 - hT) / 2
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    let p_v : Fin 2 → ℝ := ![Real.sqrt u, Real.sqrt v]
    let q_v : Fin 2 → ℝ := ![Real.sqrt u, -Real.sqrt v]
    let S₀ : Mat2 := !![(T + q) / 2, 0; 0, (T - q) / 2]
    have hS₀ : IsSymMat2 S₀ := by rw [isSymMat2_iff]; rfl
    have h1 := hsrc S₀ hS₀ p_v q_v
    have hru : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
    have hrv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv
    have hB_eq : symRankOne p_v q_v = !![u, 0; 0, -v] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, symRankOne, symPart, rankOne, p_v, q_v,
          Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      · linarith [hru]
      · ring
      · ring
      · linarith [hrv]
    rw [hB_eq] at h1
    set A := 16 * a + 4 * b + c
    set B := -4 * b - 2 * c
    set C := c
    set r₄ : ℝ := (A * hT ^ 4 + B * hT ^ 2 + C) / 16
    set r₃ : ℝ := (4 * A * T * hT ^ 3 + 2 * B * (T * hT + hT ^ 2 * q) + 4 * C * q) / 16
    set r₂ : ℝ := ((6 * A * hT ^ 2 + B) * T ^ 2 + 4 * B * hT * T * q +
      (B * hT ^ 2 + 6 * C) * q ^ 2) / 16
    set r₁ : ℝ := (4 * A * T ^ 3 * hT + 2 * B * (T * hT * q ^ 2 + T ^ 2 * q) + 4 * C * q ^ 3) / 16
    set r₀ : ℝ := (A * T ^ 4 + B * T ^ 2 * q ^ 2 + C * q ^ 4) / 16
    have hexp : (fun s : ℝ => symStrainQuartic a b c (S₀ + s • !![u, 0; 0, -v])) =
        fun s : ℝ => r₄ * s ^ 4 + r₃ * s ^ 3 + r₂ * s ^ 2 + r₁ * s + r₀ := by
      ext s
      simp only [symStrainQuartic, S₀, u, v, r₄, r₃, r₂, r₁, r₀, A, B, C,
        Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at h1
    have h0 := h1 0
    dsimp [r₂, A, B, C] at h0
    linarith
  by_cases hc0 : c = 0
  · subst hc0
    by_cases hb0 : b = 0
    · subst hb0; norm_num
    · exfalso
      have hb_lt : b < 0 := lt_of_le_of_ne hb hb0
      set A := 16 * a + 4 * b
      set B := -4 * b
      have hBp : 0 < B := by dsimp [B]; linarith
      set hT : ℝ := min (1 / 2) (Real.sqrt (B / (4 * (|A| + 1))))
      have hhT_pos : 0 < hT := lt_min (by norm_num)
        (Real.sqrt_pos.mpr (div_pos hBp (by positivity)))
      have hhT_le1 : |hT| ≤ 1 := by
        rw [abs_of_pos hhT_pos]
        exact le_trans (min_le_left _ _) (by norm_num)
      have hhT_sq : hT ^ 2 ≤ B / (4 * (|A| + 1)) := by
        calc hT ^ 2 ≤ (Real.sqrt (B / (4 * (|A| + 1)))) ^ 2 := by
              have hle := min_le_right (1 / 2) (Real.sqrt (B / (4 * (|A| + 1))))
              nlinarith [Real.sqrt_nonneg (B / (4 * (|A| + 1)))]
          _ = B / (4 * (|A| + 1)) := Real.sq_sqrt (le_of_lt (div_pos hBp (by positivity)))
      have hAhT : 6 * A * hT ^ 2 < 2 * B := by
        have h1 : A ≤ |A| + 1 := by linarith [le_abs_self A]
        have h2 : 6 * A * hT ^ 2 ≤ 6 * (|A| + 1) * (B / (4 * (|A| + 1))) := by
          calc 6 * A * hT ^ 2 ≤ 6 * (|A| + 1) * hT ^ 2 := by nlinarith [sq_nonneg hT]
            _ ≤ 6 * (|A| + 1) * (B / (4 * (|A| + 1))) :=
                mul_le_mul_of_nonneg_left hhT_sq (by positivity)
        have h3 : 6 * (|A| + 1) * (B / (4 * (|A| + 1))) = 3 * B / 2 := by
          have hne : |A| + 1 ≠ 0 := by positivity
          field_simp; ring
        linarith
      have htest := hTq_test (-(2 * B * hT ^ 2)) (4 * B * hT) hT hhT_le1
      have hid : ((6 * (16 * a + 4 * b + 0) * hT ^ 2 + (-4 * b - 2 * 0)) * (-(2 * B * hT ^ 2)) ^ 2 +
          4 * (-4 * b - 2 * 0) * hT * (-(2 * B * hT ^ 2)) * (4 * B * hT) +
          ((-4 * b - 2 * 0) * hT ^ 2 + 6 * 0) * (4 * B * hT) ^ 2) =
          4 * B ^ 2 * hT ^ 4 * (6 * A * hT ^ 2 - 3 * B) := by
        dsimp [A, B]; ring
      rw [hid] at htest
      have hpos_fac : 0 < 4 * B ^ 2 * hT ^ 4 := by positivity
      nlinarith
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hb_lt : b < 0 := by linarith
    have hcb_pos : 0 < c - b := by linarith
    set A := 16 * a + 4 * b + c
    set B := -4 * b - 2 * c
    have hBp : 0 < B := by dsimp [B]; linarith
    have hA_ge_c : c ≤ A := by
      have h1 : 0 ≤ 8 * (c - b) * (A - c) := by
        calc 8 * (c - b) * (A - c)
            = 16 * (8 * a * (c - b) - 3 * b ^ 2) + 16 * (-b) * (-b - 2 * c) := by
                dsimp [A]; ring
          _ ≥ 0 := by nlinarith
      nlinarith
    have hAp : 0 < A := lt_of_lt_of_le hcp hA_ge_c
    set w : ℝ := Real.sqrt (c / A)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (div_pos hcp hAp)
    have hw_sq : w ^ 2 = c / A := Real.sq_sqrt (le_of_lt (div_pos hcp hAp))
    have hw_le1 : w ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one hAp).mpr hA_ge_c)
    set hT : ℝ := Real.sqrt w
    have hhT_pos : 0 < hT := Real.sqrt_pos.mpr hw_pos
    have hhT_sq : hT ^ 2 = w := Real.sq_sqrt (le_of_lt hw_pos)
    have hhT_le1 : |hT| ≤ 1 := by
      rw [abs_of_pos hhT_pos, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hw_le1
    set M_TT := 6 * A * hT ^ 2 + B
    set M_Tq := 4 * B * hT
    set M_qq := B * hT ^ 2 + 6 * c
    have hM_TT_pos : 0 < M_TT := by dsimp [M_TT]; positivity
    have htest := hTq_test (-M_Tq) (2 * M_TT) hT hhT_le1
    have hid_disc : M_TT * (-M_Tq) ^ 2 + M_Tq * (-M_Tq) * (2 * M_TT) + M_qq * (2 * M_TT) ^ 2 =
        M_TT * (4 * M_TT * M_qq - M_Tq ^ 2) := by ring
    dsimp [M_TT, M_Tq, M_qq, A, B] at hid_disc htest
    have hdisc_nn : 0 ≤ 4 * (6 * A * hT ^ 2 + B) * (B * hT ^ 2 + 6 * c) - (4 * B * hT) ^ 2 := by
      dsimp [A, B]; nlinarith
    have hdisc_w : 4 * (6 * A * hT ^ 2 + B) * (B * hT ^ 2 + 6 * c) - (4 * B * hT) ^ 2 =
        12 * (2 * A * B * w ^ 2 + (12 * A * c - B ^ 2) * w + 2 * B * c) := by
      have hw4 : hT ^ 4 = w ^ 2 := by calc hT ^ 4 = (hT ^ 2) ^ 2 := by ring
        _ = w ^ 2 := by rw [hhT_sq]
      calc 4 * (6 * A * hT ^ 2 + B) * (B * hT ^ 2 + 6 * c) - (4 * B * hT) ^ 2
          = 12 * (2 * A * B * hT ^ 4 + (12 * A * c - B ^ 2) * hT ^ 2 + 2 * B * c) := by ring
        _ = 12 * (2 * A * B * w ^ 2 + (12 * A * c - B ^ 2) * w + 2 * B * c) := by
            rw [hw4, hhT_sq]
    rw [hdisc_w, hw_sq] at hdisc_nn
    have hA_ne : A ≠ 0 := ne_of_gt hAp
    set rAC := Real.sqrt (A * c)
    have hrAC_pos : 0 < rAC := Real.sqrt_pos.mpr (mul_pos hAp hcp)
    have hrAC_sq : rAC ^ 2 = A * c := Real.sq_sqrt (le_of_lt (mul_pos hAp hcp))
    have hAw : A * w = rAC := by
      dsimp [w, rAC]
      have h1 : A = Real.sqrt (A ^ 2) := (Real.sqrt_sq (le_of_lt hAp)).symm
      calc A * Real.sqrt (c / A) = Real.sqrt (A ^ 2) * Real.sqrt (c / A) := by rw [← h1]
        _ = Real.sqrt (A ^ 2 * (c / A)) := (Real.sqrt_mul (sq_nonneg A) _).symm
        _ = Real.sqrt (A * c) := by congr 1; field_simp
    have hAc_cancel : 2 * A * B * (c / A) = 2 * B * c := by
      field_simp
    rw [hAc_cancel] at hdisc_nn
    have hmulA : 0 ≤ A * (12 * (2 * B * c + (12 * A * c - B ^ 2) * w + 2 * B * c)) :=
      mul_nonneg (le_of_lt hAp) hdisc_nn
    have hfacA : A * (12 * (2 * B * c + (12 * A * c - B ^ 2) * w + 2 * B * c)) =
        12 * rAC * (6 * rAC - B) * (2 * rAC + B) := by
      calc A * (12 * (2 * B * c + (12 * A * c - B ^ 2) * w + 2 * B * c))
          = 12 * (4 * B * (A * c) + (12 * (A * c) - B ^ 2) * (A * w)) := by ring
        _ = 12 * (4 * B * rAC ^ 2 + (12 * rAC ^ 2 - B ^ 2) * rAC) := by rw [← hrAC_sq, hAw]
        _ = 12 * rAC * (6 * rAC - B) * (2 * rAC + B) := by ring
    rw [hfacA] at hmulA
    have hpos2 : 0 < 12 * rAC * (2 * rAC + B) := by positivity
    have h6_ge : B ≤ 6 * rAC := by
      by_contra hlt
      have hneg : 6 * rAC - B < 0 := by linarith
      have : 12 * rAC * (6 * rAC - B) * (2 * rAC + B) < 0 := by
        calc 12 * rAC * (6 * rAC - B) * (2 * rAC + B)
            = (12 * rAC * (2 * rAC + B)) * (6 * rAC - B) := by ring
          _ < 0 := mul_neg_of_pos_of_neg hpos2 hneg
      linarith
    have h36 : B ^ 2 ≤ 36 * A * c := by
      have hB_nn : 0 ≤ B := le_of_lt hBp
      calc B ^ 2 ≤ (6 * rAC) ^ 2 := sq_le_sq' (by linarith) h6_ge
        _ = 36 * rAC ^ 2 := by ring
        _ = 36 * A * c := by rw [hrAC_sq]; ring
    have hid16 : 36 * A * c - B ^ 2 = 16 * (36 * a * c - (b ^ 2 - 8 * b * c - 2 * c ^ 2)) := by
      dsimp [A, B]; ring
    linarith

/-! ### 5. Polyconvexity of `E_t ∘ symPart` for `t ∈ [1 / 2, 2 / 3]` and sharp `SPC` / `PCS` -/

private def cofBilin (X₀ V : Mat2) : ℝ :=
  X₀ 0 0 * V 1 1 + X₀ 1 1 * V 0 0 - X₀ 0 1 * V 1 0 - X₀ 1 0 * V 0 1

private def extremeMu (t : ℝ) (X₀ : Mat2) : ℝ :=
  ((3 * t - 1) * (3 * t - 2) * divTrace X₀ ^ 2 + (3 * t - 2) * shearSq X₀) / 2

private def extremeSubgradAffine (t : ℝ) (X₀ : Mat2) (p : Mat2 × ℝ) : ℝ :=
  extremeSymStrainQuarticLift t X₀ +
    extremeLiftDeriv t X₀ (p.1 - X₀) +
    extremeMu t X₀ * (p.2 - X₀.det - cofBilin X₀ (p.1 - X₀))

private lemma extremeSubgradAffine_convexOn (t : ℝ) (X₀ : Mat2) :
    ConvexOn ℝ Set.univ (extremeSubgradAffine t X₀) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨X₁, d₁⟩ _ ⟨X₂, d₂⟩ _ α β hα hβ hαβ
  have hβ_eq : β = 1 - α := by linarith
  have heq : extremeSubgradAffine t X₀ (α • (X₁, d₁) + β • (X₂, d₂)) =
      α • extremeSubgradAffine t X₀ (X₁, d₁) + β • extremeSubgradAffine t X₀ (X₂, d₂) := by
    dsimp only [extremeSubgradAffine, extremeLiftDeriv, liftDerivABC, cofBilin, divTrace,
      shearDot, shearDiag, shearOff, Prod.smul_mk, Prod.mk_add_mk]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hβ_eq]
    ring
  exact le_of_eq heq

private lemma extremeSubgradAffine_self (t : ℝ) (X : Mat2) :
    extremeSubgradAffine t X (X, X.det) = extremeSymStrainQuarticLift t X := by
  simp [extremeSubgradAffine, extremeLiftDeriv, liftDerivABC, cofBilin, divTrace, shearDot,
    shearDiag, shearOff]

private lemma extremeSubgradAffine_le_on_det {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (X₀ X : Mat2) :
    extremeSubgradAffine t X₀ (X, X.det) ≤ extremeSymStrainQuarticLift t X := by
  have hcert := polyconvex_extremeLift_subgradient_nonneg ht₁ ht₂
    (divTrace X₀) (divTrace X - divTrace X₀)
    (shearDiag X₀) (shearOff X₀)
    (shearDiag X - shearDiag X₀) (shearOff X - shearOff X₀)
    ((curlSkew X - curlSkew X₀) / 2)
  dsimp only at hcert
  have hid : 16 * (extremeSymStrainQuarticLift t X - extremeSubgradAffine t X₀ (X, X.det)) =
      ((3 * t - 1) * (2 * t - 1) * (divTrace X₀ + (divTrace X - divTrace X₀)) ^ 4 +
        2 * (3 * t - 1) * (divTrace X₀ + (divTrace X - divTrace X₀)) ^ 2 *
          ((shearDiag X₀ + (shearDiag X - shearDiag X₀)) ^ 2 +
           (shearOff X₀ + (shearOff X - shearOff X₀)) ^ 2) +
        (1 - t) * ((shearDiag X₀ + (shearDiag X - shearDiag X₀)) ^ 2 +
           (shearOff X₀ + (shearOff X - shearOff X₀)) ^ 2) ^ 2) -
      ((3 * t - 1) * (2 * t - 1) * divTrace X₀ ^ 4 +
        2 * (3 * t - 1) * divTrace X₀ ^ 2 * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) +
        (1 - t) * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) ^ 2) -
      ((4 * (3 * t - 1) * (2 * t - 1) * divTrace X₀ ^ 3 +
          4 * (3 * t - 1) * divTrace X₀ * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2)) *
            (divTrace X - divTrace X₀) +
        (4 * (3 * t - 1) * divTrace X₀ ^ 2 + 4 * (1 - t) * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2)) *
          (shearDiag X₀ * (shearDiag X - shearDiag X₀) +
           shearOff X₀ * (shearOff X - shearOff X₀))) -
      ((8 * (3 * t - 1) * (3 * t - 2) * divTrace X₀ ^ 2 +
          8 * (3 * t - 2) * (shearDiag X₀ ^ 2 + shearOff X₀ ^ 2)) / 4) *
        ((divTrace X - divTrace X₀) ^ 2 -
          ((shearDiag X - shearDiag X₀) ^ 2 + (shearOff X - shearOff X₀) ^ 2) +
          4 * ((curlSkew X - curlSkew X₀) / 2) ^ 2) := by
    rw [extremeSymStrainQuarticLift_eq_coords t X]
    unfold extremeSubgradAffine
    rw [extremeSymStrainQuarticLift_eq_coords t X₀]
    simp only [extremeLiftDeriv, liftDerivABC, extremeMu, cofBilin, divTrace, curlSkew, shearSq,
      shearDot, shearDiag, shearOff, Matrix.det_fin_two, Matrix.sub_apply]
    ring
  linarith

private lemma subgrad_coercive_scalar_bound {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (trX zX₁ zX₂ tr₀ z₀₁ z₀₂ K : ℝ) (hK : 0 ≤ K) :
    8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) * K -
      2 * ((2 * t - 1) * (trX - tr₀) ^ 2 + (1 - t) * ((zX₁ - z₀₁) ^ 2 + (zX₂ - z₀₂) ^ 2) +
        (3 * t - 1) * tr₀ * (trX - tr₀) + z₀₁ * (zX₁ - z₀₁) + z₀₂ * (zX₂ - z₀₂)) ^ 2 ≤
      2 * ((3 * t - 1) ^ 2 * trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) ^ 2 +
        8 * K * (trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) + 1024 * K ^ 2 := by
  set ht := trX - tr₀
  set hz₁ := zX₁ - z₀₁
  set hz₂ := zX₂ - z₀₂
  set R := ht ^ 2 + hz₁ ^ 2 + hz₂ ^ 2
  set MX := (3 * t - 1) ^ 2 * trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2
  set L₁ := (2 * t - 1) * ht ^ 2 + (1 - t) * (hz₁ ^ 2 + hz₂ ^ 2) +
    (3 * t - 1) * tr₀ * ht + z₀₁ * hz₁ + z₀₂ * hz₂
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hL1_simp : -L₁ = t * R - ((3 * t - 1) * trX * ht + zX₁ * hz₁ + zX₂ * hz₂) := by
    dsimp [L₁, R, ht, hz₁, hz₂]; ring
  have hB_le : (3 * t - 1) * trX * ht + zX₁ * hz₁ + zX₂ * hz₂ ≤ (t / 2) * R + MX / (2 * t) := by
    have ht_pos : 0 < t := by linarith
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hsq : 0 ≤ (t * ht - (3 * t - 1) * trX) ^ 2 +
        (t * hz₁ - zX₁) ^ 2 + (t * hz₂ - zX₂) ^ 2 := by positivity
    have hid : ((t * ht - (3 * t - 1) * trX) ^ 2 +
        (t * hz₁ - zX₁) ^ 2 + (t * hz₂ - zX₂) ^ 2) / (2 * t) =
        (t / 2) * R + MX / (2 * t) - ((3 * t - 1) * trX * ht + zX₁ * hz₁ + zX₂ * hz₂) := by
      dsimp [R, MX]; field_simp; ring
    have hdiv : 0 ≤ ((t * ht - (3 * t - 1) * trX) ^ 2 +
        (t * hz₁ - zX₁) ^ 2 + (t * hz₂ - zX₂) ^ 2) / (2 * t) :=
      div_nonneg hsq (by positivity)
    linarith
  have hMX_div : MX / (2 * t) ≤ MX := by
    have hMX_nn : 0 ≤ MX := by dsimp [MX]; positivity
    exact div_le_self hMX_nn (by linarith)
  have hR_lb : R / 4 - MX ≤ -L₁ := by
    rw [hL1_simp]
    have htR : (1 / 4 : ℝ) * R ≤ (t / 2) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hR_nn
    linarith
  have h2L1_lb : R ^ 2 / 16 - 2 * MX ^ 2 ≤ 2 * L₁ ^ 2 := by
    by_cases hpos : 0 ≤ R / 4 - MX
    · have hsq_le : (R / 4 - MX) ^ 2 ≤ (-L₁) ^ 2 :=
        sq_le_sq' (by linarith) hR_lb
      have h1 : R ^ 2 / 16 - 2 * MX ^ 2 ≤ 2 * (R / 4 - MX) ^ 2 := by
        have := sq_nonneg (R / 4 - 2 * MX)
        linarith
      have h2 : (-L₁) ^ 2 = L₁ ^ 2 := by ring
      linarith
    · have h1 : R / 4 < MX := by linarith
      have hMX_nn : 0 ≤ MX := by dsimp [MX]; positivity
      have h2 : (R / 4) ^ 2 ≤ MX ^ 2 := sq_le_sq' (by linarith) (le_of_lt h1)
      have h2' : (R / 4) ^ 2 = R ^ 2 / 16 := by ring
      have h3 : 0 ≤ L₁ ^ 2 := sq_nonneg L₁
      linarith [sq_nonneg MX]
  have hmu_le : 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) ≤
      8 * (trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) + 8 * R := by
    have h23t_le : 8 * (2 - 3 * t) ≤ 4 := by linarith
    have h23t_nn : 0 ≤ 8 * (2 - 3 * t) := by linarith
    have h3t1_le : 3 * t - 1 ≤ 1 := by linarith
    have hsum_nn : 0 ≤ (3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2 := by
      have : 0 ≤ 3 * t - 1 := by linarith
      positivity
    have hstep1 : 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) ≤
        4 * (tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) := by
      have htr : (3 * t - 1) * tr₀ ^ 2 ≤ 1 * tr₀ ^ 2 :=
        mul_le_mul_of_nonneg_right h3t1_le (sq_nonneg tr₀)
      calc 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2)
          ≤ 4 * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) :=
            mul_le_mul_of_nonneg_right h23t_le hsum_nn
        _ ≤ 4 * (tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) := by linarith
    have htr0 : tr₀ ^ 2 ≤ 2 * trX ^ 2 + 2 * ht ^ 2 := by
      have : 2 * trX ^ 2 + 2 * ht ^ 2 - tr₀ ^ 2 = (trX + ht) ^ 2 := by dsimp [ht]; ring
      linarith [sq_nonneg (trX + ht)]
    have hz01 : z₀₁ ^ 2 ≤ 2 * zX₁ ^ 2 + 2 * hz₁ ^ 2 := by
      have : 2 * zX₁ ^ 2 + 2 * hz₁ ^ 2 - z₀₁ ^ 2 = (zX₁ + hz₁) ^ 2 := by dsimp [hz₁]; ring
      linarith [sq_nonneg (zX₁ + hz₁)]
    have hz02 : z₀₂ ^ 2 ≤ 2 * zX₂ ^ 2 + 2 * hz₂ ^ 2 := by
      have : 2 * zX₂ ^ 2 + 2 * hz₂ ^ 2 - z₀₂ ^ 2 = (zX₂ + hz₂) ^ 2 := by dsimp [hz₂]; ring
      linarith [sq_nonneg (zX₂ + hz₂)]
    have hR_def : R = ht ^ 2 + hz₁ ^ 2 + hz₂ ^ 2 := rfl
    linarith
  have hmulK : 8 * (2 - 3 * t) * ((3 * t - 1) * tr₀ ^ 2 + z₀₁ ^ 2 + z₀₂ ^ 2) * K ≤
      (8 * (trX ^ 2 + zX₁ ^ 2 + zX₂ ^ 2) + 8 * R) * K :=
    mul_le_mul_of_nonneg_right hmu_le hK
  have hRK : 8 * R * K - R ^ 2 / 16 ≤ 1024 * K ^ 2 := by
    have hidK : 1024 * K ^ 2 - (8 * R * K - R ^ 2 / 16) =
        (R / 4 - 16 * K) ^ 2 + 768 * K ^ 2 := by ring
    have hnnK : 0 ≤ (R / 4 - 16 * K) ^ 2 + 768 * K ^ 2 := by positivity
    linarith
  linarith

private lemma extremeSubgradAffine_bddAbove {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (p : Mat2 × ℝ) :
    BddAbove (Set.range fun X₀ : Mat2 => extremeSubgradAffine t X₀ p) := by
  let X := p.1
  let d := p.2
  let K : ℝ := |d - X.det|
  let MX : ℝ := (3 * t - 1) ^ 2 * divTrace X ^ 2 + shearDiag X ^ 2 + shearOff X ^ 2
  refine ⟨extremeSymStrainQuarticLift t X +
    (2 * MX ^ 2 + 8 * K * (divTrace X ^ 2 + shearDiag X ^ 2 + shearOff X ^ 2) +
      1024 * K ^ 2) / 16, ?_⟩
  rintro y ⟨X₀, rfl⟩
  have h2L1 : 2 * ((2 * t - 1) * (divTrace X - divTrace X₀) ^ 2 +
      (1 - t) * ((shearDiag X - shearDiag X₀) ^ 2 + (shearOff X - shearOff X₀) ^ 2) +
      (3 * t - 1) * divTrace X₀ * (divTrace X - divTrace X₀) +
      shearDiag X₀ * (shearDiag X - shearDiag X₀) +
      shearOff X₀ * (shearOff X - shearOff X₀)) ^ 2 ≤
      16 * (extremeSymStrainQuarticLift t X - extremeSubgradAffine t X₀ (X, X.det)) := by
    let tr₀ := divTrace X₀
    let ht := divTrace X - divTrace X₀
    let z₀₁ := shearDiag X₀
    let z₀₂ := shearOff X₀
    let hz₁ := shearDiag X - shearDiag X₀
    let hz₂ := shearOff X - shearOff X₀
    let hom := (curlSkew X - curlSkew X₀) / 2
    let hz_sq := hz₁ ^ 2 + hz₂ ^ 2
    let z₀_sq := z₀₁ ^ 2 + z₀₂ ^ 2
    let dot := z₀₁ * hz₁ + z₀₂ * hz₂
    let L₁ : ℝ := (2 * t - 1) * ht ^ 2 + (1 - t) * hz_sq + (3 * t - 1) * tr₀ * ht + dot
    have hid : 16 * (extremeSymStrainQuarticLift t X - extremeSubgradAffine t X₀ (X, X.det)) =
        2 * L₁ ^ 2 +
        (2 * ((ht * z₀₁ + (3 * t - 1) * tr₀ * hz₁ + t * ht * hz₁) ^ 2 +
             (ht * z₀₂ + (3 * t - 1) * tr₀ * hz₂ + t * ht * hz₂) ^ 2) +
        2 * (2 * t - 1) * (z₀₁ * hz₂ - z₀₂ * hz₁) ^ 2 +
        (2 * t - 1) * (1 - t) * (ht ^ 4 + hz_sq ^ 2) +
        (2 * t * (1 - t) + 2 * (2 * t - 1) ^ 2) * ht ^ 2 * hz_sq +
        (8 * (3 * t - 1) * (2 - 3 * t) * tr₀ ^ 2 + 8 * (2 - 3 * t) * z₀_sq) * hom ^ 2) := by
      dsimp only [L₁, tr₀, ht, z₀₁, z₀₂, hz₁, hz₂, hom, hz_sq, z₀_sq, dot]
      rw [extremeSymStrainQuarticLift_eq_coords t X]
      unfold extremeSubgradAffine
      rw [extremeSymStrainQuarticLift_eq_coords t X₀]
      simp only [extremeLiftDeriv, liftDerivABC, extremeMu, cofBilin, divTrace, curlSkew, shearSq,
        shearDot, shearDiag, shearOff, Matrix.det_fin_two, Matrix.sub_apply]
      ring
    have h2t1 : 0 ≤ 2 * t - 1 := by linarith
    have h1t : 0 ≤ 1 - t := by linarith
    have h3t1 : 0 ≤ 3 * t - 1 := by linarith
    have h23t : 0 ≤ 2 - 3 * t := by linarith
    have hz₀_nn : 0 ≤ z₀_sq := by dsimp [z₀_sq]; positivity
    have hhz_nn : 0 ≤ hz_sq := by dsimp [hz_sq]; positivity
    have hrest : 0 ≤ 2 * ((ht * z₀₁ + (3 * t - 1) * tr₀ * hz₁ + t * ht * hz₁) ^ 2 +
           (ht * z₀₂ + (3 * t - 1) * tr₀ * hz₂ + t * ht * hz₂) ^ 2) +
        2 * (2 * t - 1) * (z₀₁ * hz₂ - z₀₂ * hz₁) ^ 2 +
        (2 * t - 1) * (1 - t) * (ht ^ 4 + hz_sq ^ 2) +
        (2 * t * (1 - t) + 2 * (2 * t - 1) ^ 2) * ht ^ 2 * hz_sq +
        (8 * (3 * t - 1) * (2 - 3 * t) * tr₀ ^ 2 + 8 * (2 - 3 * t) * z₀_sq) * hom ^ 2 := by
      positivity
    linarith
  have haff_shift : extremeSubgradAffine t X₀ p =
      extremeSubgradAffine t X₀ (X, X.det) + extremeMu t X₀ * (d - X.det) := by
    dsimp [extremeSubgradAffine, X, d]
    ring
  have hmu_id : -16 * extremeMu t X₀ =
      8 * (2 - 3 * t) * ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) := by
    unfold extremeMu shearSq
    ring
  have hshift_le : 16 * (extremeMu t X₀ * (d - X.det)) ≤
      8 * (2 - 3 * t) *
        ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) * K := by
    have habs : -(d - X.det) ≤ K := neg_le_abs _
    have hnn : 0 ≤ 8 * (2 - 3 * t) *
        ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) := by
      have : 0 ≤ 2 - 3 * t := by linarith
      have : 0 ≤ 3 * t - 1 := by linarith
      positivity
    calc 16 * (extremeMu t X₀ * (d - X.det))
        = (-16 * extremeMu t X₀) * (-(d - X.det)) := by ring
      _ = 8 * (2 - 3 * t) *
            ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) *
            (-(d - X.det)) := by rw [hmu_id]
      _ ≤ 8 * (2 - 3 * t) *
            ((3 * t - 1) * divTrace X₀ ^ 2 + shearDiag X₀ ^ 2 + shearOff X₀ ^ 2) * K :=
          mul_le_mul_of_nonneg_left habs hnn
  have hscal := subgrad_coercive_scalar_bound ht₁ ht₂
    (divTrace X) (shearDiag X) (shearOff X)
    (divTrace X₀) (shearDiag X₀) (shearOff X₀) K (abs_nonneg _)
  have h16 : 16 * extremeSubgradAffine t X₀ p ≤
      16 * extremeSymStrainQuarticLift t X +
        (2 * MX ^ 2 + 8 * K * (divTrace X ^ 2 + shearDiag X ^ 2 + shearOff X ^ 2) +
          1024 * K ^ 2) := by
    rw [haff_shift]
    dsimp only [MX]
    linarith
  linarith

/-- For every `t ∈ [1 / 2, 2 / 3]`, `extremeSymStrainQuarticLift t` is Ball-polyconvex on
`ℝ^{2×2}`. -/
theorem polyconvex_extremeSymStrainQuarticLift {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3) :
    Polyconvex (extremeSymStrainQuarticLift t) := by
  let g : Mat2 × ℝ → ℝ := fun p =>
    sSup (Set.range fun X₀ : Mat2 => extremeSubgradAffine t X₀ p)
  refine ⟨g, ⟨convex_univ, ?_⟩, fun X => ?_⟩
  · intro x _ y _ α β hα hβ hαβ
    dsimp [g]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro z ⟨X₀, rfl⟩
    have haff := (extremeSubgradAffine_convexOn t X₀).2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
    have hx_le : extremeSubgradAffine t X₀ x ≤ g x :=
      le_csSup (extremeSubgradAffine_bddAbove ht₁ ht₂ x) ⟨X₀, rfl⟩
    have hy_le : extremeSubgradAffine t X₀ y ≤ g y :=
      le_csSup (extremeSubgradAffine_bddAbove ht₁ ht₂ y) ⟨X₀, rfl⟩
    simp only [smul_eq_mul] at haff ⊢
    nlinarith
  · apply le_antisymm
    · rw [← extremeSubgradAffine_self t X]
      exact le_csSup (extremeSubgradAffine_bddAbove ht₁ ht₂ (X, X.det)) ⟨X, rfl⟩
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro z ⟨X₀, rfl⟩
      exact extremeSubgradAffine_le_on_det ht₁ ht₂ X₀ X

/-- Sufficiency for `SymmetricPolyconvex`: whenever `SymStrainSRCRegion a b c` and
`0 ≤ 16 a + 4 b + c`, `symStrainQuartic a b c` is symmetrically polyconvex (`Polyconvex` of
`symStrainQuarticLift a b c`). -/
theorem srcRegion_and_nonneg_imp_symmetricPolyconvex {a b c : ℝ}
    (hsrc : SymStrainSRCRegion a b c) (h16 : 0 ≤ 16 * a + 4 * b + c) :
    SymmetricPolyconvex (symStrainQuartic a b c) := by
  change Polyconvex (symStrainQuarticLift a b c)
  by_cases hb2c : b + 2 * c ≤ 0
  · exact (convexSubcone_of_srcRegion_le hsrc hb2c).2.1
  · push Not at hb2c
    rcases hsrc with ⟨ha, hb, hc, h2bc, h3b2, _⟩
    have hb_neg : b < 0 := by
      by_contra hbn
      have hb0 : b = 0 := le_antisymm hb (not_lt.mp hbn)
      subst hb0; linarith
    have htr_pc : Polyconvex (symStrainQuarticLift 1 0 0) :=
      (convexOn_and_quasiconvex_of_ABC (a := 1) (b := 0) (c := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    by_cases hcb_le : c ≤ -b
    · have hcb_pos : 0 < c - b := by linarith
      set t : ℝ := -b / (c - b)
      set δ : ℝ := a - 3 * b ^ 2 / (8 * (c - b))
      have ht₁ : 1 / 2 ≤ t := by
        dsimp [t]; rw [le_div_iff₀ hcb_pos]; linarith
      have ht₂ : t ≤ 2 / 3 := by
        dsimp [t]; rw [div_le_iff₀ hcb_pos]; linarith
      have hδ : 0 ≤ δ := by
        dsimp [δ]; rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
      have hcomb := polyconvex_nonneg_comb hδ (le_of_lt hcb_pos) htr_pc
        (polyconvex_extremeSymStrainQuarticLift ht₁ ht₂)
      convert hcomb using 1
      ext X
      dsimp [extremeSymStrainQuarticLift, symStrainQuarticLift, symStrainQuartic, δ, t]
      have hcb_ne : c - b ≠ 0 := ne_of_gt hcb_pos
      field_simp; ring
    · push Not at hcb_le
      -- Here `-b < c ≤ -2 b` and `0 ≤ 16 a + 4 b + c`: decompose into `(Tr X)⁴`, `E_{1/2}`, and
      -- `symStrainQuarticLift (1/16) (-1/2) 1` (`= shearSq X ^ 2 / 16`):
      have hsh_pc : Polyconvex (symStrainQuarticLift (1 / 16) (-1 / 2) 1) :=
        (convexOn_and_quasiconvex_of_ABC (a := 1 / 16) (b := -1 / 2) (c := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
      have hehalf_pc : Polyconvex (extremeSymStrainQuarticLift (1 / 2)) :=
        polyconvex_extremeSymStrainQuarticLift (le_refl _) (by norm_num)
      have hpc1 := polyconvex_nonneg_comb
        (show 0 ≤ (16 * a + 4 * b + c) / 16 by linarith)
        (show 0 ≤ 2 * (-2 * b - c) by linarith)
        htr_pc hehalf_pc
      have hpc2 := polyconvex_nonneg_comb zero_le_one
        (show 0 ≤ 2 * (b + c) by linarith)
        hpc1 hsh_pc
      convert hpc2 using 1
      ext X
      rw [symStrainQuarticLift_eq_coords a b c X,
        symStrainQuarticLift_eq_coords 1 0 0 X,
        extremeSymStrainQuarticLift_eq_coords (1 / 2) X,
        symStrainQuarticLift_eq_coords (1 / 16) (-1 / 2) 1 X]
      ring

/-- Necessity of `0 ≤ 16 a + 4 b + c` for `PolyconvexAtSym (symStrainQuartic a b c)` whenever
`0 ≤ a`, proved via a two-step symmetric `(S, det S)`-Jensen witness around `(I₂, 1)`. -/
theorem polyconvexAtSym_imp_nonneg_at_id {a b c : ℝ} (ha : 0 ≤ a)
    (hpcs : PolyconvexAtSym (symStrainQuartic a b c)) :
    0 ≤ 16 * a + 4 * b + c := by
  by_contra hneg
  have hlt : 16 * a + 4 * b + c < 0 := lt_of_not_ge hneg
  rcases hpcs with ⟨F, ⟨g, hg, hFg⟩, hFS⟩
  set m : ℝ := -(16 * a + 4 * b + c)
  have hm_pos : 0 < m := by dsimp [m]; linarith
  set R : ℝ := 2 + (16 * a + 1) / m
  have hR_gt1 : 1 < R := by
    have hdiv_nn : 0 ≤ (16 * a + 1) / m := div_nonneg (by linarith) (le_of_lt hm_pos)
    dsimp [R]; linarith
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  have hRp1 : 0 < R + 1 := by linarith
  let A₁ : Mat2 := !![2 * R / (R + 1), 0; 0, 0]
  let A₂ : Mat2 := !![0, 0; 0, 2 * R / (R + 1)]
  let A₃ : Mat2 := !![R, 0; 0, R]
  let I₂ : Mat2 := !![(1 : ℝ), 0; 0, 1]
  have hsym1 : IsSymMat2 A₁ := by rw [isSymMat2_iff]; rfl
  have hsym2 : IsSymMat2 A₂ := by rw [isSymMat2_iff]; rfl
  have hsym3 : IsSymMat2 A₃ := by rw [isSymMat2_iff]; rfl
  have hsymI : IsSymMat2 I₂ := by rw [isSymMat2_iff]; rfl
  have hdet1 : A₁.det = 0 := by simp [A₁, Matrix.det_fin_two]
  have hdet2 : A₂.det = 0 := by simp [A₂, Matrix.det_fin_two]
  have hdet3 : A₃.det = R ^ 2 := by simp [A₃, Matrix.det_fin_two]; ring
  have hdetI : I₂.det = 1 := by simp [I₂, Matrix.det_fin_two]
  -- Step 1: midpoint of `(A₁, 0)` and `(A₂, 0)`
  let Amid : Mat2 := !![R / (R + 1), 0; 0, R / (R + 1)]
  have hstep1 := hg.2 (Set.mem_univ (A₁, A₁.det)) (Set.mem_univ (A₂, A₂.det))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt1 : (1 / 2 : ℝ) • (A₁, A₁.det) + (1 / 2 : ℝ) • (A₂, A₂.det) = (Amid, 0) := by
    rw [hdet1, hdet2]
    refine Prod.ext ?_ (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₁, A₂, Amid] <;> ring
  rw [hpt1, ← hFg A₁, ← hFg A₂, hFS A₁ hsym1, hFS A₂ hsym2] at hstep1
  simp only [smul_eq_mul] at hstep1
  have hW1 : symStrainQuartic a b c A₁ = a * (2 * R / (R + 1)) ^ 4 := by
    simp [symStrainQuartic, A₁, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hW2 : symStrainQuartic a b c A₂ = a * (2 * R / (R + 1)) ^ 4 := by
    simp [symStrainQuartic, A₂, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hfrac_le : 2 * R / (R + 1) ≤ 2 := by
    rw [div_le_iff₀ hRp1]; linarith
  have hfrac_nn : 0 ≤ 2 * R / (R + 1) := by positivity
  have hpow4_le : (2 * R / (R + 1)) ^ 4 ≤ 16 := by
    have hsq_le : (2 * R / (R + 1)) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg ((2 * R / (R + 1)) ^ 2)]
  have hg_mid : g (Amid, 0) ≤ 16 * a := by
    rw [hW1, hW2] at hstep1
    nlinarith
  -- Step 2: convex combination of `(Amid, 0)` and `(A₃, R²)` with weights `(R² - 1)/R²` and `1/R²`
  set w₁ : ℝ := (R ^ 2 - 1) / R ^ 2
  set w₂ : ℝ := 1 / R ^ 2
  have hw₁ : 0 ≤ w₁ := div_nonneg (by nlinarith) (by positivity)
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw12 : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    have hRne : R ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR_pos)
    field_simp; ring
  have hstep2 := hg.2 (Set.mem_univ (Amid, (0 : ℝ))) (Set.mem_univ (A₃, A₃.det)) hw₁ hw₂ hw12
  have hpt2 : w₁ • (Amid, (0 : ℝ)) + w₂ • (A₃, A₃.det) = (I₂, I₂.det) := by
    rw [hdet3, hdetI]
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    have hRp1_ne : R + 1 ≠ 0 := ne_of_gt hRp1
    refine Prod.ext ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Prod.smul_fst, Prod.fst_add, Amid, A₃, I₂, w₁, w₂,
          Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      · field_simp; ring
      · ring
      · ring
      · field_simp; ring
    · dsimp [w₁, w₂]; simp [hRne]
  rw [hpt2, ← hFg A₃, ← hFg I₂, hFS A₃ hsym3, hFS I₂ hsymI] at hstep2
  simp only [smul_eq_mul] at hstep2
  have hWI : symStrainQuartic a b c I₂ = -m := by
    simp only [symStrainQuartic, I₂, m, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hW3 : w₂ * symStrainQuartic a b c A₃ = -m * R ^ 2 := by
    dsimp [w₂]
    have h3 : symStrainQuartic a b c A₃ = -m * R ^ 4 := by
      simp only [symStrainQuartic, A₃, m, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [h3]
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    field_simp
  have hw1_le1 : w₁ ≤ 1 := by linarith
  have hmid_bound : w₁ * g (Amid, 0) ≤ 16 * a := by
    calc w₁ * g (Amid, 0) ≤ w₁ * (16 * a) := mul_le_mul_of_nonneg_left hg_mid hw₁
      _ ≤ 1 * (16 * a) := mul_le_mul_of_nonneg_right hw1_le1 (by linarith)
      _ = 16 * a := one_mul _
  rw [hWI, hW3] at hstep2
  have hR_ge : 2 + (16 * a + 1) / m = R := rfl
  have hmR : m * R = 2 * m + 16 * a + 1 := by
    rw [← hR_ge]
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    field_simp; ring
  have hmR2 : m * R ^ 2 > m + 16 * a := by
    have hR2_gt_R : R < R ^ 2 := by nlinarith
    have : m * R < m * R ^ 2 := mul_lt_mul_of_pos_left hR2_gt_R hm_pos
    linarith
  linarith
end Sym_AlgebraicClassification

public theorem symmetricRankOneConvex_symStrainQuartic_iff_proof :
    Claim.symmetricRankOneConvex_symStrainQuartic_iff := by
  intro a b c
  constructor
  · exact symmetricRankOneConvex_imp_srcRegion
  · intro hreg
    rw [symmetricRankOneConvex_iff_rankOneConvex_lift]
    exact Quasiconvex.rankOneConvex (continuous_symStrainQuarticLift a b c)
      (srcRegion_imp_quasiconvex_lift hreg)

public theorem symmetricQuasiconvex_symStrainQuartic_iff_proof :
    Claim.symmetricQuasiconvex_symStrainQuartic_iff := by
  intro a b c
  have hlift : Quasiconvex (symStrainQuarticLift a b c) ↔ SymStrainSRCRegion a b c := by
    constructor
    · intro hqc
      apply symmetricRankOneConvex_imp_srcRegion
      rw [symmetricRankOneConvex_iff_rankOneConvex_lift]
      exact Quasiconvex.rankOneConvex (continuous_symStrainQuarticLift a b c) hqc
    · exact srcRegion_imp_quasiconvex_lift
  exact ⟨(symmetricQuasiconvex_iff_quasiconvex_lift _).trans hlift, hlift⟩

public theorem symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant_proof :
    Claim.symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant := by
  intro W hW
  obtain ⟨a, b, c, heq⟩ := exists_symStrainQuartic_of_isO2Invariant hW
  have hsqc_eq : SymmetricQuasiconvex W ↔ SymmetricQuasiconvex (symStrainQuartic a b c) := by
    constructor
    · intro h S hS φ hφ hsupp
      have hpt : ∀ x, W (S + symGrad φ x) = symStrainQuartic a b c (S + symGrad φ x) := fun x =>
        heq _ (by
          rw [isSymMat2_iff] at hS ⊢
          have hg := (isSymMat2_iff _).mp (isSymMat2_symPart (jac φ x))
          dsimp [symGrad]
          simp [hS, hg])
      simpa only [← heq S hS, ← hpt] using h S hS φ hφ hsupp
    · intro h S hS φ hφ hsupp
      have hpt : ∀ x, W (S + symGrad φ x) = symStrainQuartic a b c (S + symGrad φ x) := fun x =>
        heq _ (by
          rw [isSymMat2_iff] at hS ⊢
          have hg := (isSymMat2_iff _).mp (isSymMat2_symPart (jac φ x))
          dsimp [symGrad]
          simp [hS, hg])
      simpa only [heq S hS, hpt] using h S hS φ hφ hsupp
  have hsrc_eq : SymmetricRankOneConvex W ↔ SymmetricRankOneConvex (symStrainQuartic a b c) := by
    constructor
    · intro h S hS u v
      have hpt : (fun s : ℝ => symStrainQuartic a b c (S + s • symRankOne u v)) =
          fun s : ℝ => W (S + s • symRankOne u v) := by
        ext s
        symm
        refine heq _ ?_
        rw [isSymMat2_iff] at hS ⊢
        have hr := (isSymMat2_iff _).mp (isSymMat2_symPart (rankOne u v))
        dsimp [symRankOne]
        simp [hS, hr]
      rw [hpt]
      exact h S hS u v
    · intro h S hS u v
      have hpt : (fun s : ℝ => W (S + s • symRankOne u v)) =
          fun s : ℝ => symStrainQuartic a b c (S + s • symRankOne u v) := by
        ext s
        refine heq _ ?_
        rw [isSymMat2_iff] at hS ⊢
        have hr := (isSymMat2_iff _).mp (isSymMat2_symPart (rankOne u v))
        dsimp [symRankOne]
        simp [hS, hr]
      rw [hpt]
      exact h S hS u v
  rw [hsqc_eq, hsrc_eq, (symmetricQuasiconvex_symStrainQuartic_iff_proof a b c).1,
    symmetricRankOneConvex_symStrainQuartic_iff_proof a b c]

public theorem symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff_proof :
    Claim.symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff := by
  intro a b c
  have hspc_pcs : SymmetricPolyconvex (symStrainQuartic a b c) →
      PolyconvexAtSym (symStrainQuartic a b c) := by
    intro hpc
    refine ⟨symStrainQuarticLift a b c, hpc, fun S hS => ?_⟩
    dsimp [symStrainQuarticLift]
    rw [symPart_eq_self hS]
  have hspc : SymmetricPolyconvex (symStrainQuartic a b c) ↔
      SymStrainSRCRegion a b c ∧ 0 ≤ 16 * a + 4 * b + c := by
    constructor
    · intro hpc
      have hrc : RankOneConvex (symStrainQuarticLift a b c) := Polyconvex.rankOneConvex hpc
      have hsrc : SymmetricRankOneConvex (symStrainQuartic a b c) :=
        (symmetricRankOneConvex_iff_rankOneConvex_lift _).mpr hrc
      have hreg := symmetricRankOneConvex_imp_srcRegion hsrc
      exact ⟨hreg, polyconvexAtSym_imp_nonneg_at_id hreg.1 (hspc_pcs hpc)⟩
    · rintro ⟨hreg, h16⟩
      exact srcRegion_and_nonneg_imp_symmetricPolyconvex hreg h16
  refine ⟨hspc, fun hsqc => ?_⟩
  have hreg : SymStrainSRCRegion a b c :=
    ((symmetricQuasiconvex_symStrainQuartic_iff_proof a b c).1).mp hsqc
  constructor
  · exact polyconvexAtSym_imp_nonneg_at_id hreg.1
  · intro h16
    exact hspc_pcs (srcRegion_and_nonneg_imp_symmetricPolyconvex hreg h16)

end TruthMines.Analysis.PlanarQuasiconvexQuartics
