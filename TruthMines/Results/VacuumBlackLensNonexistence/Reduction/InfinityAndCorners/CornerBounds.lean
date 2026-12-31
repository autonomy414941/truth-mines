module

public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.HarmonicArea
public import TruthMines.Results.WeylBlackLens.Statement.Fields
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unified Corner Half-Disk Covering and Logarithmic Current Bounds

Both smooth axis-axis corners (in adapted Bochner coordinates `(p, q)`) and nondegenerate horizon
poles (in resolved `(u, v) = (√ρ, t)` collar coordinates) produce a `3 × 3` symmetric Killing Gram
matrix of the factored form

`M(u, v) = !![u² a₀₀, u² v² a₀₁, u² a₀₂; u² v² a₀₁, v² a₁₁, v² a₁₂; u² a₀₂, v² a₁₂, a₂₂]`

with `det M = u² v² D_in(u, v)` (`D_in < 0`), doubled area `y = 2 u v √(-D_in)`, and harmonic
conjugate `dx = sgn · *_q dy` for a smooth positive-definite orbit-space metric `q` with
`q₀₁ = 0` on `{u = 0} ∪ {v = 0}`.

This file proves the algebraic cancellation identities for `u (∂_u M) M⁻¹` and `v (∂_v M) M⁻¹`,
the half-disk covering lemma `{0 < y, rad x₀ (y, x) < ρ} ⊆ Φ((0, δ')²)`, uniform bounds on the
logarithmic currents `(w.U, w.V)`, boundary metric continuity toward `(0, x₀)`, and a compact
covering helper for discharging `away_currentBound` and `nondeg_currentBound`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

/-! ## 1. Pure Matrix Algebra for Factored Corner Gram Matrices -/

/-- Factored `3 × 3` symmetric Killing Gram matrix in corner coordinates `(u, v)`. -/
def scaledCornerMat (a00 a01 a02 a11 a12 a22 u v : ℝ) : Mat :=
  !![u ^ 2 * a00, u ^ 2 * v ^ 2 * a01, u ^ 2 * a02;
     u ^ 2 * v ^ 2 * a01, v ^ 2 * a11, v ^ 2 * a12;
     u ^ 2 * a02, v ^ 2 * a12, a22]

/-- Smooth inner determinant `D_in` satisfying `(scaledCornerMat ...).det = u² v² D_in`. -/
def scaledCornerInnerDet (a00 a01 a02 a11 a12 a22 u v : ℝ) : ℝ :=
  a00 * a11 * a22 - v ^ 2 * a00 * a12 ^ 2 - u ^ 2 * a11 * a02 ^ 2 +
    2 * u ^ 2 * v ^ 2 * a01 * a02 * a12 - u ^ 2 * v ^ 2 * a01 ^ 2 * a22

/-- Polynomial matrix `C_adj = diag(u², v², 1) · (D_in · M⁻¹)`. -/
def scaledCornerCAdj (a00 a01 a02 a11 a12 a22 u v : ℝ) : Mat :=
  let c00 := a11 * a22 - v ^ 2 * a12 ^ 2
  let c01 := a02 * a12 - a01 * a22
  let c02 := v ^ 2 * a01 * a12 - a11 * a02
  let c11 := a00 * a22 - u ^ 2 * a02 ^ 2
  let c12 := u ^ 2 * a01 * a02 - a00 * a12
  let c22 := a00 * a11 - u ^ 2 * v ^ 2 * a01 ^ 2
  !![c00, u ^ 2 * c01, u ^ 2 * c02;
     v ^ 2 * c01, c11, v ^ 2 * c12;
     c02, c12, c22]

/-- `u`-derivative of `scaledCornerMat` given coefficient derivatives `da_rs`. -/
def scaledCornerDMu (a00 a01 a02 _a11 _a12 _a22 da00 da01 da02 da11 da12 da22 u v : ℝ) : Mat :=
  !![u * (2 * a00 + u * da00), u * v ^ 2 * (2 * a01 + u * da01), u * (2 * a02 + u * da02);
     u * v ^ 2 * (2 * a01 + u * da01), v ^ 2 * da11, v ^ 2 * da12;
     u * (2 * a02 + u * da02), v ^ 2 * da12, da22]

/-- `v`-derivative of `scaledCornerMat` given coefficient derivatives `da_rs`. -/
def scaledCornerDMv (_a00 a01 _a02 a11 a12 _a22 da00 da01 da02 da11 da12 da22 u v : ℝ) : Mat :=
  !![u ^ 2 * da00, u ^ 2 * v * (2 * a01 + v * da01), u ^ 2 * da02;
     u ^ 2 * v * (2 * a01 + v * da01), v * (2 * a11 + v * da11), v * (2 * a12 + v * da12);
     u ^ 2 * da02, v * (2 * a12 + v * da12), da22]

/-- Polynomial factor `B_u` satisfying `B_u * diag(u², v², 1) = u • dM_u`. -/
def scaledCornerBu (a00 a01 a02 _a11 _a12 _a22 da00 da01 da02 da11 da12 da22 u v : ℝ) : Mat :=
  !![2 * a00 + u * da00, u ^ 2 * (2 * a01 + u * da01), u ^ 2 * (2 * a02 + u * da02);
     v ^ 2 * (2 * a01 + u * da01), u * da11, u * v ^ 2 * da12;
     2 * a02 + u * da02, u * da12, u * da22]

/-- Polynomial factor `B_v` satisfying `B_v * diag(u², v², 1) = v • dM_v`. -/
def scaledCornerBv (_a00 a01 _a02 a11 a12 _a22 da00 da01 da02 da11 da12 da22 u v : ℝ) : Mat :=
  !![v * da00, u ^ 2 * (2 * a01 + v * da01), u ^ 2 * v * da02;
     v ^ 2 * (2 * a01 + v * da01), 2 * a11 + v * da11, v ^ 2 * (2 * a12 + v * da12);
     v * da02, 2 * a12 + v * da12, v * da22]

theorem scaledCornerMat_symm (a00 a01 a02 a11 a12 a22 u v : ℝ) :
    (scaledCornerMat a00 a01 a02 a11 a12 a22 u v)ᵀ =
      scaledCornerMat a00 a01 a02 a11 a12 a22 u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledCornerMat]

theorem scaledCornerMat_det (a00 a01 a02 a11 a12 a22 u v : ℝ) :
    (scaledCornerMat a00 a01 a02 a11 a12 a22 u v).det =
      u ^ 2 * v ^ 2 * scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v := by
  rw [Matrix.det_fin_three]
  simp [scaledCornerMat, scaledCornerInnerDet]
  ring

theorem scaledCornerCAdj_mul_mat (a00 a01 a02 a11 a12 a22 u v : ℝ) :
    scaledCornerCAdj a00 a01 a02 a11 a12 a22 u v *
      scaledCornerMat a00 a01 a02 a11 a12 a22 u v =
    scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v • Matrix.diagonal ![u ^ 2, v ^ 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaledCornerCAdj, scaledCornerMat, scaledCornerInnerDet, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal] <;> ring

theorem scaledCornerBu_mul_diag (a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v : ℝ) :
    scaledCornerBu a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v *
      Matrix.diagonal ![u ^ 2, v ^ 2, 1] =
    u • scaledCornerDMu a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaledCornerBu, scaledCornerDMu, Matrix.mul_apply, Matrix.diagonal] <;> ring

theorem scaledCornerBv_mul_diag (a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v : ℝ) :
    scaledCornerBv a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v *
      Matrix.diagonal ![u ^ 2, v ^ 2, 1] =
    v • scaledCornerDMv a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaledCornerBv, scaledCornerDMv, Matrix.mul_apply, Matrix.diagonal] <;> ring

theorem scaledCorner_u_dMu_mul_inv (a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hD : scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v ≠ 0) :
    u • (scaledCornerDMu a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v *
        (scaledCornerMat a00 a01 a02 a11 a12 a22 u v)⁻¹) =
      (scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v)⁻¹ •
        (scaledCornerBu a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v *
          scaledCornerCAdj a00 a01 a02 a11 a12 a22 u v) := by
  set M := scaledCornerMat a00 a01 a02 a11 a12 a22 u v
  set D := scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v
  set Bu := scaledCornerBu a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v
  set C := scaledCornerCAdj a00 a01 a02 a11 a12 a22 u v
  set dMu := scaledCornerDMu a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, scaledCornerMat_det]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)) hD
  have hprod : (Bu * C) * M = D • (u • dMu) := by
    rw [Matrix.mul_assoc, scaledCornerCAdj_mul_mat, Matrix.mul_smul, scaledCornerBu_mul_diag]
  have h1 : (Bu * C) * M * M⁻¹ = (D • (u • dMu)) * M⁻¹ := congrArg (· * M⁻¹) hprod
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.smul_mul,
    Matrix.smul_mul] at h1
  have h2 := congrArg (D⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hD, one_smul] at h2
  exact h2.symm

theorem scaledCorner_v_dMv_mul_inv (a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hD : scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v ≠ 0) :
    v • (scaledCornerDMv a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v *
        (scaledCornerMat a00 a01 a02 a11 a12 a22 u v)⁻¹) =
      (scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v)⁻¹ •
        (scaledCornerBv a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v *
          scaledCornerCAdj a00 a01 a02 a11 a12 a22 u v) := by
  set M := scaledCornerMat a00 a01 a02 a11 a12 a22 u v
  set D := scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v
  set Bv := scaledCornerBv a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v
  set C := scaledCornerCAdj a00 a01 a02 a11 a12 a22 u v
  set dMv := scaledCornerDMv a00 a01 a02 a11 a12 a22 da00 da01 da02 da11 da12 da22 u v
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, scaledCornerMat_det]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)) hD
  have hprod : (Bv * C) * M = D • (v • dMv) := by
    rw [Matrix.mul_assoc, scaledCornerCAdj_mul_mat, Matrix.mul_smul, scaledCornerBv_mul_diag]
  have h1 : (Bv * C) * M * M⁻¹ = (D • (v • dMv)) * M⁻¹ := congrArg (· * M⁻¹) hprod
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.smul_mul,
    Matrix.smul_mul] at h1
  have h2 := congrArg (D⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hD, one_smul] at h2
  exact h2.symm

/-- Elementary lower bound on a `2 × 2` positive-definite quadratic form:
`∑ α β, Q α β * w α * w β ≥ (det Q / (Q 0 0 + Q 1 1)) * (w 0 ^ 2 + w 1 ^ 2)`. -/
theorem IsPosDef2.quad_ge_eigMin {Q : BaseMat} (hQ : IsPosDef2 Q) (w : Fin 2 → ℝ) :
    (Q.det / (Q 0 0 + Q 1 1)) * (w 0 ^ 2 + w 1 ^ 2) ≤
      ∑ α : Fin 2, ∑ β : Fin 2, Q α β * w α * w β := by
  have h00 : 0 < Q 0 0 := hQ.pos00
  have h11 : 0 < Q 1 1 := hQ.pos11
  have hdet : 0 < Q.det := hQ.det_pos
  have htr : 0 < Q 0 0 + Q 1 1 := add_pos h00 h11
  set lam := Q.det / (Q 0 0 + Q 1 1)
  have hlam_lt00 : lam < Q 0 0 := by
    rw [div_lt_iff₀ htr]
    have hdet_eq : Q.det = Q 0 0 * Q 1 1 - Q 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, hQ.entry_symm]; ring
    nlinarith [sq_nonneg (Q 0 1)]
  have hlam_lt11 : lam < Q 1 1 := by
    rw [div_lt_iff₀ htr]
    have hdet_eq : Q.det = Q 0 0 * Q 1 1 - Q 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, hQ.entry_symm]; ring
    nlinarith [sq_nonneg (Q 0 1)]
  have hsub : IsPosDef2 (Q - lam • (1 : BaseMat)) := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hQ.entry_symm]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    · rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, mul_zero, sub_zero, hQ.entry_symm]
      have hdet_eq : Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1 = Q.det := by
        rw [Matrix.det_fin_two, hQ.entry_symm]
      have hmul : lam * (Q 0 0 + Q 1 1) = Q.det := div_mul_cancel₀ _ htr.ne'
      have hlam_pos : 0 < lam := div_pos hdet htr
      nlinarith [sq_pos_of_pos hlam_pos]
  have hq := hsub.quad_nonneg w
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    smul_eq_mul, mul_one, mul_zero, sub_zero] at hq ⊢
  linarith

/-! ## 2. Unified Corner Slice Model -/

/-- Unified `2D` slice model around an axis-axis corner or a nondegenerate horizon pole `(0, x0)`.
The coefficients `a_rs` and orbit-space metric `q` are `C²` on an open neighborhood `U` of
`[0, δ]²`, `x` is continuous on `[0, δ]²` with `x(0, 0) = x0`, and on `(0, δ)²` the pair
`(y, x)` satisfies `∂_a x = sgn · (*_q dy)_a` and pulls back `w.g` to `Pᵀ M P`. -/
structure CornerSliceModel (w : Weyl) (x0 : ℝ) where
  δ : ℝ
  δ_pos : 0 < δ
  U : Set Plane
  U_open : IsOpen U
  box_sub : Icc 0 δ ×ˢ Icc 0 δ ⊆ U
  P : Mat
  P_det_ne : P.det ≠ 0
  a00 : Plane → ℝ
  a01 : Plane → ℝ
  a02 : Plane → ℝ
  a11 : Plane → ℝ
  a12 : Plane → ℝ
  a22 : Plane → ℝ
  a00_sm : ContDiffOn ℝ 2 a00 U
  a01_sm : ContDiffOn ℝ 2 a01 U
  a02_sm : ContDiffOn ℝ 2 a02 U
  a11_sm : ContDiffOn ℝ 2 a11 U
  a12_sm : ContDiffOn ℝ 2 a12 U
  a22_sm : ContDiffOn ℝ 2 a22 U
  innerDet_neg : ∀ z ∈ Icc 0 δ ×ˢ Icc 0 δ,
    scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 < 0
  q : Plane → BaseMat
  q_sm : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun z => q z i j) U
  q_posDef : ∀ z ∈ Icc 0 δ ×ˢ Icc 0 δ, IsPosDef2 (q z)
  q01_u0 : ∀ v ∈ Icc 0 δ, q (0, v) 0 1 = 0
  q01_v0 : ∀ u ∈ Icc 0 δ, q (u, 0) 0 1 = 0
  x : Plane → ℝ
  x_cont : ContinuousOn x (Icc 0 δ ×ˢ Icc 0 δ)
  x_zero : x (0, 0) = x0
  x_diff : ∀ z ∈ Ioo 0 δ ×ˢ Ioo 0 δ, DifferentiableAt ℝ x z
  sgn : ℝ
  sgn_pm : sgn = 1 ∨ sgn = -1
  hodge_eq : ∀ z ∈ Ioo 0 δ ×ˢ Ioo 0 δ, ∀ a : Fin 2,
    partialP a x z =
      sgn * hodgeStar q (fun z' => 2 * z'.1 * z'.2 *
        Real.sqrt (-(scaledCornerInnerDet (a00 z') (a01 z') (a02 z')
          (a11 z') (a12 z') (a22 z') z'.1 z'.2))) z a
  gram_eq : ∀ z ∈ Ioo 0 δ ×ˢ Ioo 0 δ,
    w.g (2 * z.1 * z.2 * Real.sqrt (-(scaledCornerInnerDet (a00 z) (a01 z) (a02 z)
          (a11 z) (a12 z) (a22 z) z.1 z.2)), x z) =
      Pᵀ * scaledCornerMat (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 * P

namespace CornerSliceModel

variable {w : Weyl} {x0 : ℝ} (C : CornerSliceModel w x0)

def box : Set Plane := Icc 0 C.δ ×ˢ Icc 0 C.δ
def openBox : Set Plane := Ioo 0 C.δ ×ˢ Ioo 0 C.δ

def M (z : Plane) : Mat :=
  scaledCornerMat (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2

def D_in (z : Plane) : ℝ :=
  scaledCornerInnerDet (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2

def hArea (z : Plane) : ℝ :=
  2 * Real.sqrt (-C.D_in z)

def y (z : Plane) : ℝ :=
  z.1 * z.2 * C.hArea z

def Φ (z : Plane) : Plane := (C.y z, C.x z)

lemma y_eq (z : Plane) :
    C.y z = 2 * z.1 * z.2 * Real.sqrt (-C.D_in z) := by
  simp only [y, hArea]; ring

lemma gram_eq_Φ {z : Plane} (hz : z ∈ C.openBox) :
    w.g (C.Φ z) = C.Pᵀ * C.M z * C.P := by
  rw [Φ, C.y_eq z]
  exact C.gram_eq z hz

lemma sgn_sq : C.sgn ^ 2 = 1 := by
  rcases C.sgn_pm with h | h <;> rw [h] <;> norm_num

lemma sgn_mul_sgn : C.sgn * C.sgn = 1 := by
  rcases C.sgn_pm with h | h <;> rw [h] <;> norm_num

lemma abs_sgn : |C.sgn| = 1 := by
  rcases C.sgn_pm with h | h <;> rw [h] <;> norm_num

lemma hArea_pos {z : Plane} (hz : z ∈ C.box) : 0 < C.hArea z := by
  have hD : 0 < -C.D_in z := neg_pos.mpr (C.innerDet_neg z hz)
  exact mul_pos two_pos (Real.sqrt_pos.mpr hD)

lemma y_pos {z : Plane} (hz : z ∈ C.openBox) : 0 < C.y z := by
  have hbox : z ∈ C.box := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  exact mul_pos (mul_pos hz.1.1 hz.2.1) (C.hArea_pos hbox)

lemma y_nonneg {z : Plane} (hz : z ∈ C.box) : 0 ≤ C.y z :=
  mul_nonneg (mul_nonneg hz.1.1 hz.2.1) (C.hArea_pos hz).le

lemma D_in_contDiffOn : ContDiffOn ℝ 2 C.D_in C.U := by
  unfold D_in scaledCornerInnerDet
  have h1 : ContDiffOn ℝ 2 (fun z : Plane => z.1) C.U := contDiff_fst.contDiffOn
  have h2 : ContDiffOn ℝ 2 (fun z : Plane => z.2) C.U := contDiff_snd.contDiffOn
  exact (((((C.a00_sm.mul C.a11_sm).mul C.a22_sm).sub
    (((h2.pow 2).mul C.a00_sm).mul (C.a12_sm.pow 2))).sub
    (((h1.pow 2).mul C.a11_sm).mul (C.a02_sm.pow 2))).add
    (((((contDiffOn_const (c := (2 : ℝ)).mul (h1.pow 2)).mul (h2.pow 2)).mul
      C.a01_sm).mul C.a02_sm).mul C.a12_sm)).sub
    ((((h1.pow 2).mul (h2.pow 2)).mul (C.a01_sm.pow 2)).mul C.a22_sm)

lemma y_fun_eq : (fun z' : Plane => 2 * z'.1 * z'.2 *
    Real.sqrt (-scaledCornerInnerDet (C.a00 z') (C.a01 z') (C.a02 z')
      (C.a11 z') (C.a12 z') (C.a22 z') z'.1 z'.2)) = C.y :=
  funext fun z' => (C.y_eq z').symm

lemma hArea_contDiffAt {z : Plane} (hz : z ∈ C.box) : ContDiffAt ℝ 2 C.hArea z := by
  have hD_at : ContDiffAt ℝ 2 (fun w => -C.D_in w) z :=
    (C.D_in_contDiffOn.contDiffAt (C.U_open.mem_nhds (C.box_sub hz))).neg
  have hpos : 0 < -C.D_in z := neg_pos.mpr (C.innerDet_neg z hz)
  exact contDiffAt_const.mul (contDiffAt_sqrt_comp hD_at hpos)

lemma y_contDiffAt {z : Plane} (hz : z ∈ C.box) : ContDiffAt ℝ 2 C.y z :=
  ((contDiffAt_fst.mul contDiffAt_snd).mul (C.hArea_contDiffAt hz))

lemma partialP_y_0 {z : Plane} (hz : z ∈ C.box) :
    partialP 0 C.y z = z.2 * (C.hArea z + z.1 * partialP 0 C.hArea z) := by
  have hh : DifferentiableAt ℝ C.hArea z := (C.hArea_contDiffAt hz).differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ (fun w : Plane => w.1) z := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun w : Plane => w.2) z := differentiableAt_snd
  have hp1 : partialP 0 (fun w : Plane => w.1) z = 1 := by
    simp [partialP, dir, hasFDerivAt_fst.fderiv]
  have hp2 : partialP 0 (fun w : Plane => w.2) z = 0 := by
    simp [partialP, dir, hasFDerivAt_snd.fderiv]
  have hy_def : C.y = fun w => (w.1 * w.2) * C.hArea w := rfl
  rw [hy_def, partialP_mul 0 (f := fun w => w.1 * w.2) (g := C.hArea) (h1.mul h2) hh,
    partialP_mul 0 (f := fun w => w.1) (g := fun w => w.2) h1 h2, hp1, hp2]
  ring

lemma partialP_y_1 {z : Plane} (hz : z ∈ C.box) :
    partialP 1 C.y z = z.1 * (C.hArea z + z.2 * partialP 1 C.hArea z) := by
  have hh : DifferentiableAt ℝ C.hArea z := (C.hArea_contDiffAt hz).differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ (fun w : Plane => w.1) z := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun w : Plane => w.2) z := differentiableAt_snd
  have hp1 : partialP 1 (fun w : Plane => w.1) z = 0 := by
    simp [partialP, dir, hasFDerivAt_fst.fderiv]
  have hp2 : partialP 1 (fun w : Plane => w.2) z = 1 := by
    simp [partialP, dir, hasFDerivAt_snd.fderiv]
  have hy_def : C.y = fun w => (w.1 * w.2) * C.hArea w := rfl
  rw [hy_def, partialP_mul 1 (f := fun w => w.1 * w.2) (g := C.hArea) (h1.mul h2) hh,
    partialP_mul 1 (f := fun w => w.1) (g := fun w => w.2) h1 h2, hp1, hp2]
  ring

lemma partialP_hArea_contAt (a : Fin 2) {z : Plane} (hz : z ∈ C.box) :
    ContinuousAt (partialP a C.hArea) z := by
  have hfd : ContinuousAt (fderiv ℝ C.hArea) z :=
    ((C.hArea_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (dir a)).continuous.continuousAt).comp hfd

lemma partialP_y_contAt (a : Fin 2) {z : Plane} (hz : z ∈ C.box) :
    ContinuousAt (partialP a C.y) z := by
  have hfd : ContinuousAt (fderiv ℝ C.y) z :=
    ((C.y_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (dir a)).continuous.continuousAt).comp hfd

lemma q_contAt (i j : Fin 2) {z : Plane} (hz : z ∈ C.box) :
    ContinuousAt (fun w => C.q w i j) z :=
  ((C.q_sm i j).contDiffAt (C.U_open.mem_nhds (C.box_sub hz))).continuousAt

lemma q_det_contAt {z : Plane} (hz : z ∈ C.box) :
    ContinuousAt (fun w => (C.q w).det) z := by
  have hfun : (fun w => (C.q w).det) =
      fun w => C.q w 0 0 * C.q w 1 1 - C.q w 0 1 * C.q w 1 0 := by
    funext w; exact Matrix.det_fin_two (C.q w)
  rw [hfun]
  exact ((C.q_contAt 0 0 hz).mul (C.q_contAt 1 1 hz)).sub
    ((C.q_contAt 0 1 hz).mul (C.q_contAt 1 0 hz))

lemma hodgeStar_y_contAt (a : Fin 2) {z : Plane} (hz : z ∈ C.box) :
    ContinuousAt (fun w => hodgeStar C.q C.y w a) z := by
  have hdet_pos : 0 < (C.q z).det := (C.q_posDef z hz).det_pos
  have hdet_ne : (C.q z).det ≠ 0 := hdet_pos.ne'
  have hsqrt : ContinuousAt (fun w => Real.sqrt (C.q w).det) z :=
    Real.continuous_sqrt.continuousAt.comp (C.q_det_contAt hz)
  have hinv_eq : ∀ w, (C.q w)⁻¹ 0 0 = C.q w 1 1 / (C.q w).det ∧
      (C.q w)⁻¹ 0 1 = -C.q w 0 1 / (C.q w).det ∧
      (C.q w)⁻¹ 1 0 = -C.q w 1 0 / (C.q w).det ∧
      (C.q w)⁻¹ 1 1 = C.q w 0 0 / (C.q w).det := by
    intro w
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.smul_apply, div_eq_inv_mul]
  fin_cases a
  · have hfun : (fun w => hodgeStar C.q C.y w 0) = fun w =>
        -Real.sqrt (C.q w).det *
          ((-C.q w 1 0 / (C.q w).det) * partialP 0 C.y w +
           (C.q w 0 0 / (C.q w).det) * partialP 1 C.y w) := by
      funext w
      simp only [hodgeStar, (hinv_eq w).2.2.1, (hinv_eq w).2.2.2]
    change ContinuousAt (fun w => hodgeStar C.q C.y w 0) z
    rw [hfun]
    exact hsqrt.neg.mul
      ((((C.q_contAt 1 0 hz).neg.div (C.q_det_contAt hz) hdet_ne).mul (C.partialP_y_contAt 0 hz)).add
       (((C.q_contAt 0 0 hz).div (C.q_det_contAt hz) hdet_ne).mul (C.partialP_y_contAt 1 hz)))
  · have hfun : (fun w => hodgeStar C.q C.y w 1) = fun w =>
        Real.sqrt (C.q w).det *
          ((C.q w 1 1 / (C.q w).det) * partialP 0 C.y w +
           (-C.q w 0 1 / (C.q w).det) * partialP 1 C.y w) := by
      funext w
      simp only [hodgeStar, (hinv_eq w).1, (hinv_eq w).2.1]
    change ContinuousAt (fun w => hodgeStar C.q C.y w 1) z
    rw [hfun]
    exact hsqrt.mul
      ((((C.q_contAt 1 1 hz).div (C.q_det_contAt hz) hdet_ne).mul (C.partialP_y_contAt 0 hz)).add
       (((C.q_contAt 0 1 hz).neg.div (C.q_det_contAt hz) hdet_ne).mul (C.partialP_y_contAt 1 hz)))

lemma hodgeStar_y_contOn (a : Fin 2) :
    ContinuousOn (fun w => hodgeStar C.q C.y w a) C.box :=
  fun _ hz => (C.hodgeStar_y_contAt a hz).continuousWithinAt

lemma hodgeStar_on_u_zero {v : ℝ} (hv : v ∈ Icc 0 C.δ) :
    hodgeStar C.q C.y (0, v) 1 =
      Real.sqrt (C.q (0, v) 1 1 / C.q (0, v) 0 0) * (v * C.hArea (0, v)) := by
  have hmem : ((0, v) : Plane) ∈ C.box := ⟨⟨le_rfl, C.δ_pos.le⟩, hv⟩
  have hQ := C.q_posDef (0, v) hmem
  have h01 : C.q (0, v) 0 1 = 0 := C.q01_u0 v hv
  have h10 : C.q (0, v) 1 0 = 0 := hQ.entry_symm.trans h01
  have h00 : 0 < C.q (0, v) 0 0 := hQ.pos00
  have h11 : 0 < C.q (0, v) 1 1 := hQ.pos11
  have hdet : (C.q (0, v)).det = C.q (0, v) 0 0 * C.q (0, v) 1 1 := by
    rw [Matrix.det_fin_two, h01, h10]; ring
  have hp0 : partialP 0 C.y (0, v) = v * C.hArea (0, v) := by
    rw [C.partialP_y_0 hmem]; ring
  have hp1 : partialP 1 C.y (0, v) = 0 := by
    rw [C.partialP_y_1 hmem]; ring
  rw [hodgeStar, hQ.inv_entry_00, hQ.inv_entry_01, h01, hdet, hp0, hp1]
  have hsqrt : Real.sqrt (C.q (0, v) 0 0 * C.q (0, v) 1 1) *
      (C.q (0, v) 1 1 / (C.q (0, v) 0 0 * C.q (0, v) 1 1)) =
      Real.sqrt (C.q (0, v) 1 1 / C.q (0, v) 0 0) := by
    rw [Real.sqrt_mul h00.le, Real.sqrt_div h11.le]
    have hs0 : Real.sqrt (C.q (0, v) 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00).ne'
    have hs1 : Real.sqrt (C.q (0, v) 1 1) ≠ 0 := (Real.sqrt_pos.mpr h11).ne'
    have hsq0 : Real.sqrt (C.q (0, v) 0 0) ^ 2 = C.q (0, v) 0 0 := Real.sq_sqrt h00.le
    have hsq1 : Real.sqrt (C.q (0, v) 1 1) ^ 2 = C.q (0, v) 1 1 := Real.sq_sqrt h11.le
    field_simp [h00.ne', h11.ne', hs0, hs1]
    nlinarith [hsq0, hsq1]
  calc
    Real.sqrt (C.q (0, v) 0 0 * C.q (0, v) 1 1) *
        (C.q (0, v) 1 1 / (C.q (0, v) 0 0 * C.q (0, v) 1 1) * (v * C.hArea (0, v)) +
         -0 / (C.q (0, v) 0 0 * C.q (0, v) 1 1) * 0)
      = (Real.sqrt (C.q (0, v) 0 0 * C.q (0, v) 1 1) *
          (C.q (0, v) 1 1 / (C.q (0, v) 0 0 * C.q (0, v) 1 1))) * (v * C.hArea (0, v)) := by ring
    _ = Real.sqrt (C.q (0, v) 1 1 / C.q (0, v) 0 0) * (v * C.hArea (0, v)) := by rw [hsqrt]

lemma hodgeStar_on_v_zero {u : ℝ} (hu : u ∈ Icc 0 C.δ) :
    hodgeStar C.q C.y (u, 0) 0 =
      -(Real.sqrt (C.q (u, 0) 0 0 / C.q (u, 0) 1 1) * (u * C.hArea (u, 0))) := by
  have hmem : ((u, 0) : Plane) ∈ C.box := ⟨hu, ⟨le_rfl, C.δ_pos.le⟩⟩
  have hQ := C.q_posDef (u, 0) hmem
  have h01 : C.q (u, 0) 0 1 = 0 := C.q01_v0 u hu
  have h10 : C.q (u, 0) 1 0 = 0 := hQ.entry_symm.trans h01
  have h00 : 0 < C.q (u, 0) 0 0 := hQ.pos00
  have h11 : 0 < C.q (u, 0) 1 1 := hQ.pos11
  have hdet : (C.q (u, 0)).det = C.q (u, 0) 0 0 * C.q (u, 0) 1 1 := by
    rw [Matrix.det_fin_two, h01, h10]; ring
  have hp0 : partialP 0 C.y (u, 0) = 0 := by
    rw [C.partialP_y_0 hmem]; ring
  have hp1 : partialP 1 C.y (u, 0) = u * C.hArea (u, 0) := by
    rw [C.partialP_y_1 hmem]; ring
  rw [hodgeStar, hQ.inv_entry_10, hQ.inv_entry_11, h01, hdet, hp0, hp1]
  have hsqrt : Real.sqrt (C.q (u, 0) 0 0 * C.q (u, 0) 1 1) *
      (C.q (u, 0) 0 0 / (C.q (u, 0) 0 0 * C.q (u, 0) 1 1)) =
      Real.sqrt (C.q (u, 0) 0 0 / C.q (u, 0) 1 1) := by
    rw [Real.sqrt_mul h00.le, Real.sqrt_div h00.le]
    have hs0 : Real.sqrt (C.q (u, 0) 0 0) ≠ 0 := (Real.sqrt_pos.mpr h00).ne'
    have hs1 : Real.sqrt (C.q (u, 0) 1 1) ≠ 0 := (Real.sqrt_pos.mpr h11).ne'
    have hsq0 : Real.sqrt (C.q (u, 0) 0 0) ^ 2 = C.q (u, 0) 0 0 := Real.sq_sqrt h00.le
    have hsq1 : Real.sqrt (C.q (u, 0) 1 1) ^ 2 = C.q (u, 0) 1 1 := Real.sq_sqrt h11.le
    field_simp [h00.ne', h11.ne', hs0, hs1]
    nlinarith [hsq0, hsq1]
  calc
    -Real.sqrt (C.q (u, 0) 0 0 * C.q (u, 0) 1 1) *
        (-0 / (C.q (u, 0) 0 0 * C.q (u, 0) 1 1) * 0 +
         C.q (u, 0) 0 0 / (C.q (u, 0) 0 0 * C.q (u, 0) 1 1) * (u * C.hArea (u, 0)))
      = -((Real.sqrt (C.q (u, 0) 0 0 * C.q (u, 0) 1 1) *
          (C.q (u, 0) 0 0 / (C.q (u, 0) 0 0 * C.q (u, 0) 1 1))) * (u * C.hArea (u, 0))) := by ring
    _ = -(Real.sqrt (C.q (u, 0) 0 0 / C.q (u, 0) 1 1) * (u * C.hArea (u, 0))) := by rw [hsqrt]

lemma x_sub_horiz {u v : ℝ} (hu : u ∈ Icc 0 C.δ) (hv : v ∈ Icc 0 C.δ) :
    C.x (u, v) - C.x (0, v) = ∫ s in (0 : ℝ)..u, C.sgn * hodgeStar C.q C.y (s, v) 0 := by
  have hopen : ∀ u' ∈ Ioo 0 C.δ, ∀ v' ∈ Ioo 0 C.δ,
      C.x (u', v') - C.x (0, v') = ∫ s in (0 : ℝ)..u', C.sgn * hodgeStar C.q C.y (s, v') 0 := by
    intro u' hu' v' hv'
    have hftc : ∀ a ∈ Ioo 0 u',
        C.x (u', v') - C.x (a, v') = ∫ s in a..u', C.sgn * hodgeStar C.q C.y (s, v') 0 := by
      intro a ha
      have hderiv : ∀ s ∈ uIcc a u',
          HasDerivAt (fun t => C.x (t, v')) (C.sgn * hodgeStar C.q C.y (s, v') 0) s := by
        intro s hs
        rw [uIcc_of_le ha.2.le] at hs
        have hmem : ((s, v') : Plane) ∈ C.openBox :=
          ⟨⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hu'.2⟩, hv'⟩
        have hd := C.x_diff (s, v') hmem
        have hline : HasDerivAt (fun t : ℝ => ((t, v') : Plane)) (dir 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s v')
        have hcomp := hd.hasFDerivAt.comp_hasDerivAt s hline
        have hval : fderiv ℝ C.x (s, v') (dir 0) = C.sgn * hodgeStar C.q C.y (s, v') 0 := by
          have h := C.hodge_eq (s, v') hmem 0
          rw [C.y_fun_eq] at h
          exact h
        rwa [hval] at hcomp
      have hint : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (s, v') 0) volume a u' := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ha.2.le]
        refine continuousOn_const.mul ((C.hodgeStar_y_contOn 0).comp
          (continuousOn_id.prodMk continuousOn_const) ?_)
        intro s hs
        exact ⟨⟨le_trans ha.1.le hs.1, le_trans hs.2 hu'.2.le⟩, Ioo_subset_Icc_self hv'⟩
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
    have hlim_lhs : Tendsto (fun a => C.x (u', v') - C.x (a, v')) (𝓝[>] 0)
        (𝓝 (C.x (u', v') - C.x (0, v'))) := by
      have h0 : ContinuousWithinAt (fun t => C.x (t, v')) (Icc 0 C.δ) 0 :=
        (C.x_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨ht, Ioo_subset_Icc_self hv'⟩)) 0 ⟨le_rfl, C.δ_pos.le⟩
      have hmem : Icc 0 C.δ ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Iio C.δ, isOpen_Iio, C.δ_pos, fun t ht => ⟨ht.2.le, ht.1.le⟩⟩
      exact tendsto_const_nhds.sub (h0.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)))
    have hlim_rhs : Tendsto (fun a => ∫ s in a..u', C.sgn * hodgeStar C.q C.y (s, v') 0) (𝓝[>] 0)
        (𝓝 (∫ s in (0 : ℝ)..u', C.sgn * hodgeStar C.q C.y (s, v') 0)) := by
      have hcont_f : ContinuousOn (fun s => C.sgn * hodgeStar C.q C.y (s, v') 0) (Icc 0 u') := by
        refine continuousOn_const.mul ((C.hodgeStar_y_contOn 0).comp
          (continuousOn_id.prodMk continuousOn_const) ?_)
        intro s hs; exact ⟨⟨hs.1, le_trans hs.2 hu'.2.le⟩, Ioo_subset_Icc_self hv'⟩
      have hprim : ContinuousOn (fun a => ∫ s in a..u', C.sgn * hodgeStar C.q C.y (s, v') 0) (Icc 0 u') := by
        have hi_full : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (s, v') 0) volume 0 u' := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hu'.1.le]
          exact hcont_f
        have h1 : ContinuousOn (fun a => ∫ s in (0 : ℝ)..a, C.sgn * hodgeStar C.q C.y (s, v') 0) (Icc 0 u') := by
          have h1' := intervalIntegral.continuousOn_primitive_interval' hi_full Set.left_mem_uIcc
          rwa [uIcc_of_le hu'.1.le] at h1'
        have heq : EqOn (fun a => ∫ s in a..u', C.sgn * hodgeStar C.q C.y (s, v') 0)
            (fun a => (∫ s in (0 : ℝ)..u', C.sgn * hodgeStar C.q C.y (s, v') 0) -
              (∫ s in (0 : ℝ)..a, C.sgn * hodgeStar C.q C.y (s, v') 0)) (Icc 0 u') := by
          intro a ha
          have hi1 : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (s, v') 0) volume 0 a :=
            (hcont_f.mono (by rw [uIcc_of_le ha.1]; exact Icc_subset_Icc_right ha.2)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (s, v') 0) volume a u' :=
            (hcont_f.mono (by rw [uIcc_of_le ha.2]; exact Icc_subset_Icc_left ha.1)).intervalIntegrable
          linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        exact (continuousOn_const.sub h1).congr heq
      have hmem : Icc 0 u' ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Iio u', isOpen_Iio, hu'.1, fun t ht => ⟨ht.2.le, ht.1.le⟩⟩
      exact (hprim 0 ⟨le_rfl, hu'.1.le⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
    have hev : (fun a => C.x (u', v') - C.x (a, v')) =ᶠ[𝓝[>] 0]
        (fun a => ∫ s in a..u', C.sgn * hodgeStar C.q C.y (s, v') 0) := by
      have hmem : Ioo 0 u' ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hu'.1
      filter_upwards [hmem] with a ha
      exact hftc a ha
    exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  -- Extend from `openBox` to `box` by continuity of both sides
  have hcont_lhs : ContinuousOn (fun z : Plane => C.x z - C.x (0, z.2)) C.box :=
    C.x_cont.sub (C.x_cont.comp (continuousOn_const.prodMk continuousOn_snd)
      (fun z hz => ⟨⟨le_rfl, C.δ_pos.le⟩, hz.2⟩))
  have hcont_rhs : ContinuousOn
      (fun z : Plane => ∫ s in (0 : ℝ)..z.1, C.sgn * hodgeStar C.q C.y (s, z.2) 0) C.box := by
    -- Uniform continuity of integrand on compact `C.box`
    have huc : UniformContinuousOn (fun w : Plane => C.sgn * hodgeStar C.q C.y w 0) C.box :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuousOn_const.mul (C.hodgeStar_y_contOn 0))
    have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ C.box, |C.sgn * hodgeStar C.q C.y w 0| ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (continuousOn_const.mul (C.hodgeStar_y_contOn 0))
      exact ⟨max B 0, le_max_right _ _, fun w hw => le_trans (hB w hw) (le_max_left _ _)⟩
    obtain ⟨B, hB0, hB⟩ := hbd
    intro z hz
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hε1 : 0 < ε / (2 * (C.δ + 1)) := div_pos hε (by positivity [C.δ_pos])
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hη_uc⟩ := huc (ε / (2 * (C.δ + 1))) hε1
    refine ⟨min η (ε / (2 * (B + 1))), lt_min hη (div_pos hε (by positivity)), ?_⟩
    intro z' hz' hdist
    have hdist_max : max |z'.1 - z.1| |z'.2 - z.2| < min η (ε / (2 * (B + 1))) := by
      simpa [Prod.dist_eq, Real.dist_eq] using hdist
    have hdist1 : |z'.1 - z.1| < ε / (2 * (B + 1)) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist_max (min_le_right _ _))
    have hdist2 : |z'.2 - z.2| < η :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist_max (min_le_left _ _))
    let f : ℝ → ℝ → ℝ := fun v0 s => C.sgn * hodgeStar C.q C.y (s, v0) 0
    have hint : ∀ v0 ∈ Icc 0 C.δ, ∀ a b : ℝ, a ∈ Icc 0 C.δ → b ∈ Icc 0 C.δ →
        IntervalIntegrable (f v0) volume a b := by
      intro v0 hv0 a b ha hb
      refine (continuousOn_const.mul ((C.hodgeStar_y_contOn 0).comp
        (continuousOn_id.prodMk continuousOn_const) ?_)).intervalIntegrable
      intro s hs
      have hs' : s ∈ Icc 0 C.δ := by
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le hab] at hs; exact ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩
        · rw [uIcc_of_ge hab] at hs; exact ⟨le_trans hb.1 hs.1, le_trans hs.2 ha.2⟩
      exact ⟨hs', hv0⟩
    have hsplit : (∫ s in (0 : ℝ)..z'.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z.2 s) =
        ((∫ s in (0 : ℝ)..z'.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z'.2 s)) +
        ((∫ s in (0 : ℝ)..z.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z.2 s)) := by ring
    rw [Real.dist_eq, hsplit]
    have hterm1 : |(∫ s in (0 : ℝ)..z'.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z'.2 s)| ≤
        B * |z'.1 - z.1| := by
      have hsub : (∫ s in (0 : ℝ)..z'.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z'.2 s) =
          ∫ s in z.1..z'.1, f z'.2 s := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint z'.2 hz'.2 0 z.1 ⟨le_rfl, C.δ_pos.le⟩ hz.1)
          (hint z'.2 hz'.2 z.1 z'.1 hz.1 hz'.1)]
      rw [hsub]
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := f z'.2) (a := z.1) (b := z'.1) (C := B) (fun s hs => by
          have hs' : s ∈ Icc 0 C.δ := by
            rcases le_total z.1 z'.1 with hab | hab
            · rw [uIoc_of_le hab] at hs; exact ⟨le_trans hz.1.1 hs.1.le, le_trans hs.2 hz'.1.2⟩
            · rw [uIoc_of_ge hab] at hs; exact ⟨le_trans hz'.1.1 hs.1.le, le_trans hs.2 hz.1.2⟩
          exact hB (s, z'.2) ⟨hs', hz'.2⟩)
    have hterm2 : |(∫ s in (0 : ℝ)..z.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z.2 s)| ≤
        (ε / (2 * (C.δ + 1))) * |z.1 - 0| := by
      rw [← intervalIntegral.integral_sub (hint z'.2 hz'.2 0 z.1 ⟨le_rfl, C.δ_pos.le⟩ hz.1)
        (hint z.2 hz.2 0 z.1 ⟨le_rfl, C.δ_pos.le⟩ hz.1)]
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s => f z'.2 s - f z.2 s) (a := (0 : ℝ)) (b := z.1) (C := ε / (2 * (C.δ + 1))) (fun s hs => by
          rw [uIoc_of_le hz.1.1] at hs
          have hs' : s ∈ Icc 0 C.δ := ⟨hs.1.le, le_trans hs.2 hz.1.2⟩
          have hd : dist ((s, z'.2) : Plane) ((s, z.2) : Plane) < η := by
            simpa [Prod.dist_eq, Real.dist_eq] using hdist2
          simpa [Real.norm_eq_abs, Real.dist_eq] using
            (hη_uc (s, z'.2) ⟨hs', hz'.2⟩ (s, z.2) ⟨hs', hz.2⟩ hd).le)
    have h1_lt : B * |z'.1 - z.1| < ε / 2 := by
      have hB1 : 0 < B + 1 := by linarith
      calc B * |z'.1 - z.1| ≤ (B + 1) * |z'.1 - z.1| := by nlinarith [abs_nonneg (z'.1 - z.1)]
        _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_left hdist1 hB1
        _ = ε / 2 := by field_simp [hB1.ne']
    have h2_lt : (ε / (2 * (C.δ + 1))) * |z.1 - 0| < ε / 2 := by
      have hd1 : 0 < C.δ + 1 := by linarith [C.δ_pos]
      have hz1 : |z.1 - 0| ≤ C.δ := by rw [sub_zero, abs_of_nonneg hz.1.1]; exact hz.1.2
      calc (ε / (2 * (C.δ + 1))) * |z.1 - 0|
          ≤ (ε / (2 * (C.δ + 1))) * C.δ := mul_le_mul_of_nonneg_left hz1 hε1.le
        _ < (ε / (2 * (C.δ + 1))) * (C.δ + 1) := mul_lt_mul_of_pos_left (by linarith) hε1
        _ = ε / 2 := by field_simp [hd1.ne']
    calc |(∫ s in (0 : ℝ)..z'.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z'.2 s) +
            ((∫ s in (0 : ℝ)..z.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z.2 s))|
        ≤ |(∫ s in (0 : ℝ)..z'.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z'.2 s)| +
          |(∫ s in (0 : ℝ)..z.1, f z'.2 s) - (∫ s in (0 : ℝ)..z.1, f z.2 s)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hcl : ((u, v) : Plane) ∈ closure C.openBox := by
    change (u, v) ∈ closure (Ioo 0 C.δ ×ˢ Ioo 0 C.δ)
    rw [closure_prod_eq, closure_Ioo C.δ_pos.ne]
    exact ⟨hu, hv⟩
  have hsub_cl : C.openBox ⊆ C.box := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hseq : ∀ z ∈ C.openBox,
      C.x z - C.x (0, z.2) = ∫ s in (0 : ℝ)..z.1, C.sgn * hodgeStar C.q C.y (s, z.2) 0 :=
    fun z hz => hopen z.1 hz.1 z.2 hz.2
  have hmem : ((u, v) : Plane) ∈ C.box := ⟨hu, hv⟩
  have hlim1 : Tendsto (fun z : Plane => C.x z - C.x (0, z.2)) (𝓝[C.openBox] (u, v))
      (𝓝 (C.x (u, v) - C.x (0, v))) :=
    (hcont_lhs (u, v) hmem).tendsto.mono_left (nhdsWithin_mono _ hsub_cl)
  have hlim2 : Tendsto
      (fun z : Plane => ∫ s in (0 : ℝ)..z.1, C.sgn * hodgeStar C.q C.y (s, z.2) 0)
      (𝓝[C.openBox] (u, v))
      (𝓝 (∫ s in (0 : ℝ)..u, C.sgn * hodgeStar C.q C.y (s, v) 0)) :=
    (hcont_rhs (u, v) hmem).tendsto.mono_left (nhdsWithin_mono _ hsub_cl)
  have : NeBot (𝓝[C.openBox] (u, v)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique (hlim1.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hseq)) hlim2

lemma x_sub_vert {u v : ℝ} (hu : u ∈ Icc 0 C.δ) (hv : v ∈ Icc 0 C.δ) :
    C.x (u, v) - C.x (u, 0) = ∫ s in (0 : ℝ)..v, C.sgn * hodgeStar C.q C.y (u, s) 1 := by
  have hopen : ∀ u' ∈ Ioo 0 C.δ, ∀ v' ∈ Ioo 0 C.δ,
      C.x (u', v') - C.x (u', 0) = ∫ s in (0 : ℝ)..v', C.sgn * hodgeStar C.q C.y (u', s) 1 := by
    intro u' hu' v' hv'
    have hftc : ∀ a ∈ Ioo 0 v',
        C.x (u', v') - C.x (u', a) = ∫ s in a..v', C.sgn * hodgeStar C.q C.y (u', s) 1 := by
      intro a ha
      have hderiv : ∀ s ∈ uIcc a v',
          HasDerivAt (fun t => C.x (u', t)) (C.sgn * hodgeStar C.q C.y (u', s) 1) s := by
        intro s hs
        rw [uIcc_of_le ha.2.le] at hs
        have hmem : ((u', s) : Plane) ∈ C.openBox :=
          ⟨hu', ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hv'.2⟩⟩
        have hd := C.x_diff (u', s) hmem
        have hline : HasDerivAt (fun t : ℝ => ((u', t) : Plane)) (dir 1) s :=
          (hasDerivAt_const s u').prodMk (hasDerivAt_id s)
        have hcomp := hd.hasFDerivAt.comp_hasDerivAt s hline
        have hval : fderiv ℝ C.x (u', s) (dir 1) = C.sgn * hodgeStar C.q C.y (u', s) 1 := by
          have h := C.hodge_eq (u', s) hmem 1
          rw [C.y_fun_eq] at h
          exact h
        rwa [hval] at hcomp
      have hint : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (u', s) 1) volume a v' := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ha.2.le]
        refine continuousOn_const.mul ((C.hodgeStar_y_contOn 1).comp
          (continuousOn_const.prodMk continuousOn_id) ?_)
        intro s hs
        exact ⟨Ioo_subset_Icc_self hu', ⟨le_trans ha.1.le hs.1, le_trans hs.2 hv'.2.le⟩⟩
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
    have hlim_lhs : Tendsto (fun a => C.x (u', v') - C.x (u', a)) (𝓝[>] 0)
        (𝓝 (C.x (u', v') - C.x (u', 0))) := by
      have h0 : ContinuousWithinAt (fun t => C.x (u', t)) (Icc 0 C.δ) 0 :=
        (C.x_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Ioo_subset_Icc_self hu', ht⟩)) 0 ⟨le_rfl, C.δ_pos.le⟩
      have hmem : Icc 0 C.δ ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Iio C.δ, isOpen_Iio, C.δ_pos, fun t ht => ⟨ht.2.le, ht.1.le⟩⟩
      exact tendsto_const_nhds.sub (h0.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)))
    have hlim_rhs : Tendsto (fun a => ∫ s in a..v', C.sgn * hodgeStar C.q C.y (u', s) 1) (𝓝[>] 0)
        (𝓝 (∫ s in (0 : ℝ)..v', C.sgn * hodgeStar C.q C.y (u', s) 1)) := by
      have hcont_f : ContinuousOn (fun s => C.sgn * hodgeStar C.q C.y (u', s) 1) (Icc 0 v') := by
        refine continuousOn_const.mul ((C.hodgeStar_y_contOn 1).comp
          (continuousOn_const.prodMk continuousOn_id) ?_)
        intro s hs; exact ⟨Ioo_subset_Icc_self hu', ⟨hs.1, le_trans hs.2 hv'.2.le⟩⟩
      have hprim : ContinuousOn (fun a => ∫ s in a..v', C.sgn * hodgeStar C.q C.y (u', s) 1) (Icc 0 v') := by
        have hi_full : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (u', s) 1) volume 0 v' := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hv'.1.le]
          exact hcont_f
        have h1 : ContinuousOn (fun a => ∫ s in (0 : ℝ)..a, C.sgn * hodgeStar C.q C.y (u', s) 1) (Icc 0 v') := by
          have h1' := intervalIntegral.continuousOn_primitive_interval' hi_full Set.left_mem_uIcc
          rwa [uIcc_of_le hv'.1.le] at h1'
        have heq : EqOn (fun a => ∫ s in a..v', C.sgn * hodgeStar C.q C.y (u', s) 1)
            (fun a => (∫ s in (0 : ℝ)..v', C.sgn * hodgeStar C.q C.y (u', s) 1) -
              (∫ s in (0 : ℝ)..a, C.sgn * hodgeStar C.q C.y (u', s) 1)) (Icc 0 v') := by
          intro a ha
          have hi1 : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (u', s) 1) volume 0 a :=
            (hcont_f.mono (by rw [uIcc_of_le ha.1]; exact Icc_subset_Icc_right ha.2)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun s => C.sgn * hodgeStar C.q C.y (u', s) 1) volume a v' :=
            (hcont_f.mono (by rw [uIcc_of_le ha.2]; exact Icc_subset_Icc_left ha.1)).intervalIntegrable
          linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        exact (continuousOn_const.sub h1).congr heq
      have hmem : Icc 0 v' ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Iio v', isOpen_Iio, hv'.1, fun t ht => ⟨ht.2.le, ht.1.le⟩⟩
      exact (hprim 0 ⟨le_rfl, hv'.1.le⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
    have hev : (fun a => C.x (u', v') - C.x (u', a)) =ᶠ[𝓝[>] 0]
        (fun a => ∫ s in a..v', C.sgn * hodgeStar C.q C.y (u', s) 1) := by
      filter_upwards [Ioo_mem_nhdsGT hv'.1] with a ha
      exact hftc a ha
    exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  have hcont_lhs : ContinuousOn (fun z : Plane => C.x z - C.x (z.1, 0)) C.box :=
    C.x_cont.sub (C.x_cont.comp (continuousOn_fst.prodMk continuousOn_const)
      (fun z hz => ⟨hz.1, ⟨le_rfl, C.δ_pos.le⟩⟩))
  have hcont_rhs : ContinuousOn
      (fun z : Plane => ∫ s in (0 : ℝ)..z.2, C.sgn * hodgeStar C.q C.y (z.1, s) 1) C.box := by
    have huc : UniformContinuousOn (fun w : Plane => C.sgn * hodgeStar C.q C.y w 1) C.box :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuousOn_const.mul (C.hodgeStar_y_contOn 1))
    obtain ⟨B0, hB0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuousOn_const.mul (C.hodgeStar_y_contOn 1))
    let B := max B0 0
    have hB : ∀ w ∈ C.box, |C.sgn * hodgeStar C.q C.y w 1| ≤ B :=
      fun w hw => le_trans (hB0 w hw) (le_max_left _ _)
    intro z hz
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hε1 : 0 < ε / (2 * (C.δ + 1)) := div_pos hε (by positivity [C.δ_pos])
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hη_uc⟩ := huc (ε / (2 * (C.δ + 1))) hε1
    refine ⟨min η (ε / (2 * (B + 1))), lt_min hη (div_pos hε (by positivity [le_max_right B0 0])), ?_⟩
    intro z' hz' hdist
    have hdist_max : max |z'.1 - z.1| |z'.2 - z.2| < min η (ε / (2 * (B + 1))) := by
      simpa [Prod.dist_eq, Real.dist_eq] using hdist
    have hdist1 : |z'.1 - z.1| < η :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist_max (min_le_left _ _))
    have hdist2 : |z'.2 - z.2| < ε / (2 * (B + 1)) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist_max (min_le_right _ _))
    let f : ℝ → ℝ → ℝ := fun u0 s => C.sgn * hodgeStar C.q C.y (u0, s) 1
    have hint : ∀ u0 ∈ Icc 0 C.δ, ∀ a b : ℝ, a ∈ Icc 0 C.δ → b ∈ Icc 0 C.δ →
        IntervalIntegrable (f u0) volume a b := by
      intro u0 hu0 a b ha hb
      refine (continuousOn_const.mul ((C.hodgeStar_y_contOn 1).comp
        (continuousOn_const.prodMk continuousOn_id) ?_)).intervalIntegrable
      intro s hs
      have hs' : s ∈ Icc 0 C.δ := by
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le hab] at hs; exact ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩
        · rw [uIcc_of_ge hab] at hs; exact ⟨le_trans hb.1 hs.1, le_trans hs.2 ha.2⟩
      exact ⟨hu0, hs'⟩
    have hsplit : (∫ s in (0 : ℝ)..z'.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z.1 s) =
        ((∫ s in (0 : ℝ)..z'.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z'.1 s)) +
        ((∫ s in (0 : ℝ)..z.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z.1 s)) := by ring
    rw [Real.dist_eq, hsplit]
    have hterm1 : |(∫ s in (0 : ℝ)..z'.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z'.1 s)| ≤
        B * |z'.2 - z.2| := by
      have hsub : (∫ s in (0 : ℝ)..z'.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z'.1 s) =
          ∫ s in z.2..z'.2, f z'.1 s := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint z'.1 hz'.1 0 z.2 ⟨le_rfl, C.δ_pos.le⟩ hz.2)
          (hint z'.1 hz'.1 z.2 z'.2 hz.2 hz'.2)]
      rw [hsub]
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := f z'.1) (a := z.2) (b := z'.2) (C := B) (fun s hs => by
          have hs' : s ∈ Icc 0 C.δ := by
            rcases le_total z.2 z'.2 with hab | hab
            · rw [uIoc_of_le hab] at hs; exact ⟨le_trans hz.2.1 hs.1.le, le_trans hs.2 hz'.2.2⟩
            · rw [uIoc_of_ge hab] at hs; exact ⟨le_trans hz'.2.1 hs.1.le, le_trans hs.2 hz.2.2⟩
          exact hB (z'.1, s) ⟨hz'.1, hs'⟩)
    have hterm2 : |(∫ s in (0 : ℝ)..z.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z.1 s)| ≤
        (ε / (2 * (C.δ + 1))) * |z.2 - 0| := by
      rw [← intervalIntegral.integral_sub (hint z'.1 hz'.1 0 z.2 ⟨le_rfl, C.δ_pos.le⟩ hz.2)
        (hint z.1 hz.1 0 z.2 ⟨le_rfl, C.δ_pos.le⟩ hz.2)]
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s => f z'.1 s - f z.1 s) (a := (0 : ℝ)) (b := z.2) (C := ε / (2 * (C.δ + 1))) (fun s hs => by
          rw [uIoc_of_le hz.2.1] at hs
          have hs' : s ∈ Icc 0 C.δ := ⟨hs.1.le, le_trans hs.2 hz.2.2⟩
          have hd : dist ((z'.1, s) : Plane) ((z.1, s) : Plane) < η := by
            simpa [Prod.dist_eq, Real.dist_eq] using hdist1
          simpa [Real.norm_eq_abs, Real.dist_eq] using
            (hη_uc (z'.1, s) ⟨hz'.1, hs'⟩ (z.1, s) ⟨hz.1, hs'⟩ hd).le)
    have hB1 : 0 < B + 1 := by linarith [le_max_right B0 0]
    have h1_lt : B * |z'.2 - z.2| < ε / 2 := by
      calc B * |z'.2 - z.2| ≤ (B + 1) * |z'.2 - z.2| := by nlinarith [abs_nonneg (z'.2 - z.2)]
        _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_left hdist2 hB1
        _ = ε / 2 := by field_simp [hB1.ne']
    have h2_lt : (ε / (2 * (C.δ + 1))) * |z.2 - 0| < ε / 2 := by
      have hd1 : 0 < C.δ + 1 := by linarith [C.δ_pos]
      have hz2 : |z.2 - 0| ≤ C.δ := by rw [sub_zero, abs_of_nonneg hz.2.1]; exact hz.2.2
      calc (ε / (2 * (C.δ + 1))) * |z.2 - 0|
          ≤ (ε / (2 * (C.δ + 1))) * C.δ := mul_le_mul_of_nonneg_left hz2 hε1.le
        _ < (ε / (2 * (C.δ + 1))) * (C.δ + 1) := mul_lt_mul_of_pos_left (by linarith) hε1
        _ = ε / 2 := by field_simp [hd1.ne']
    calc |(∫ s in (0 : ℝ)..z'.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z'.1 s) +
            ((∫ s in (0 : ℝ)..z.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z.1 s))|
        ≤ |(∫ s in (0 : ℝ)..z'.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z'.1 s)| +
          |(∫ s in (0 : ℝ)..z.2, f z'.1 s) - (∫ s in (0 : ℝ)..z.2, f z.1 s)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hcl : ((u, v) : Plane) ∈ closure C.openBox := by
    change (u, v) ∈ closure (Ioo 0 C.δ ×ˢ Ioo 0 C.δ)
    rw [closure_prod_eq, closure_Ioo C.δ_pos.ne]
    exact ⟨hu, hv⟩
  have hsub_cl : C.openBox ⊆ C.box := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hseq : ∀ z ∈ C.openBox,
      C.x z - C.x (z.1, 0) = ∫ s in (0 : ℝ)..z.2, C.sgn * hodgeStar C.q C.y (z.1, s) 1 :=
    fun z hz => hopen z.1 hz.1 z.2 hz.2
  have hmem : ((u, v) : Plane) ∈ C.box := ⟨hu, hv⟩
  have hlim1 : Tendsto (fun z : Plane => C.x z - C.x (z.1, 0)) (𝓝[C.openBox] (u, v))
      (𝓝 (C.x (u, v) - C.x (u, 0))) :=
    (hcont_lhs (u, v) hmem).tendsto.mono_left (nhdsWithin_mono _ hsub_cl)
  have hlim2 : Tendsto
      (fun z : Plane => ∫ s in (0 : ℝ)..z.2, C.sgn * hodgeStar C.q C.y (z.1, s) 1)
      (𝓝[C.openBox] (u, v))
      (𝓝 (∫ s in (0 : ℝ)..v, C.sgn * hodgeStar C.q C.y (u, s) 1)) :=
    (hcont_rhs (u, v) hmem).tendsto.mono_left (nhdsWithin_mono _ hsub_cl)
  have : NeBot (𝓝[C.openBox] (u, v)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique (hlim1.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hseq)) hlim2

lemma x_on_u_zero {v : ℝ} (hv : v ∈ Icc 0 C.δ) :
    C.x (0, v) = x0 + ∫ s in (0 : ℝ)..v,
      C.sgn * (Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s))) := by
  have h := C.x_sub_vert ⟨le_rfl, C.δ_pos.le⟩ hv
  rw [C.x_zero, sub_eq_iff_eq_add'] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hv.1] at hs
  rw [C.hodgeStar_on_u_zero ⟨hs.1, le_trans hs.2 hv.2⟩]

lemma x_on_v_zero {u : ℝ} (hu : u ∈ Icc 0 C.δ) :
    C.x (u, 0) = x0 - ∫ s in (0 : ℝ)..u,
      C.sgn * (Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0))) := by
  have h := C.x_sub_horiz hu ⟨le_rfl, C.δ_pos.le⟩
  rw [C.x_zero, sub_eq_iff_eq_add'] at h
  rw [h]
  have hneg : (∫ s in (0 : ℝ)..u, C.sgn * hodgeStar C.q C.y (s, 0) 0) =
      -(∫ s in (0 : ℝ)..u, C.sgn * (Real.sqrt (C.q (s, 0) 0 0 / C.q (s, 0) 1 1) * (s * C.hArea (s, 0)))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hu.1] at hs
    rw [C.hodgeStar_on_v_zero ⟨hs.1, le_trans hs.2 hu.2⟩]
    ring
  rw [hneg]; ring

/-! ### 2.1 Quadratic Radius Lower Bound and Jacobian Lower Bound -/

/-- On a shrunk box `[0, δ']²`, the corner map `Φ = (y, x)` satisfies a uniform quadratic radial
lower bound `rad x0 (Φ z) ≥ c_rad · (u² + v²)` and a uniform quadratic Jacobian determinant bound
`|det J(y, x)| ≥ c_J · (u² + v²)` on `(0, δ')²`. -/
theorem exists_rad_and_jac_bounds :
    ∃ δ' c_rad c_J : ℝ, 0 < δ' ∧ δ' ≤ C.δ ∧ 0 < c_rad ∧ 0 < c_J ∧
      (∀ z ∈ Icc 0 δ' ×ˢ Icc 0 δ', c_rad * (z.1 ^ 2 + z.2 ^ 2) ≤ rad x0 (C.Φ z)) ∧
      (∀ z ∈ Ioo 0 δ' ×ˢ Ioo 0 δ',
        c_J * (z.1 ^ 2 + z.2 ^ 2) ≤ |(weylJacobian C.y C.x z).det|) := by
  have h00_mem : ((0, 0) : Plane) ∈ C.box := ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨le_rfl, C.δ_pos.le⟩⟩
  set h0 := C.hArea (0, 0)
  have hh0 : 0 < h0 := C.hArea_pos h00_mem
  have hQ0 := C.q_posDef (0, 0) h00_mem
  set q00 := C.q (0, 0) 0 0
  set q11 := C.q (0, 0) 1 1
  have hq00 : 0 < q00 := hQ0.pos00
  have hq11 : 0 < q11 := hQ0.pos11
  have hq01_0 : C.q (0, 0) 0 1 = 0 := C.q01_u0 0 ⟨le_rfl, C.δ_pos.le⟩
  have hq10_0 : C.q (0, 0) 1 0 = 0 := hQ0.entry_symm.trans hq01_0
  set c0 := Real.sqrt (q00 / q11) * h0
  set c1 := Real.sqrt (q11 / q00) * h0
  have hc0 : 0 < c0 := mul_pos (Real.sqrt_pos.mpr (div_pos hq00 hq11)) hh0
  have hc1 : 0 < c1 := mul_pos (Real.sqrt_pos.mpr (div_pos hq11 hq00)) hh0
  have hc0c1 : c0 * c1 = h0 ^ 2 := by
    have hmul : Real.sqrt (q00 / q11) * Real.sqrt (q11 / q00) = 1 := by
      rw [← Real.sqrt_mul (div_pos hq00 hq11).le]
      have : (q00 / q11) * (q11 / q00) = 1 := by field_simp [hq00.ne', hq11.ne']
      rw [this, Real.sqrt_one]
    calc c0 * c1 = (Real.sqrt (q00 / q11) * Real.sqrt (q11 / q00)) * h0 ^ 2 := by ring
      _ = h0 ^ 2 := by rw [hmul, one_mul]
  set m := min (c0 / 2) (c1 / 2)
  have hm : 0 < m := lt_min (half_pos hc0) (half_pos hc1)
  set ε := m / 8
  have hε : 0 < ε := by positivity
  -- Continuous auxiliary functions around `(0, 0)`
  have hA_cont : ContinuousAt C.hArea (0, 0) := (C.hArea_contDiffAt h00_mem).continuousAt
  have hB0_cont : ContinuousAt (fun z : Plane => C.hArea z + z.1 * partialP 0 C.hArea z) (0, 0) :=
    hA_cont.add (continuousAt_fst.mul (C.partialP_hArea_contAt 0 h00_mem))
  have hB1_cont : ContinuousAt (fun z : Plane => C.hArea z + z.2 * partialP 1 C.hArea z) (0, 0) :=
    hA_cont.add (continuousAt_snd.mul (C.partialP_hArea_contAt 1 h00_mem))
  have hdet0_ne : (C.q (0, 0)).det ≠ 0 := hQ0.det_ne_zero
  have hdet0_pos : 0 < (C.q (0, 0)).det := hQ0.det_pos
  have hsqrtq_cont : ContinuousAt (fun z : Plane => Real.sqrt (C.q z).det) (0, 0) :=
    Real.continuous_sqrt.continuousAt.comp (C.q_det_contAt h00_mem)
  -- `g1(z) = -√(det q) * (-q 1 0 / det q) * (hArea + u * ∂_0 hArea)` vanishes at `(0, 0)`
  let g1 : Plane → ℝ := fun z =>
    -Real.sqrt (C.q z).det * ((-C.q z 1 0 / (C.q z).det) * (C.hArea z + z.1 * partialP 0 C.hArea z))
  have hg1_cont : ContinuousAt g1 (0, 0) :=
    hsqrtq_cont.neg.mul
      (((C.q_contAt 1 0 h00_mem).neg.div (C.q_det_contAt h00_mem) hdet0_ne).mul hB0_cont)
  have hg1_0 : g1 (0, 0) = 0 := by simp [g1, hq10_0]
  -- `g2(z) = -√(det q) * (q 0 0 / det q) * (hArea + v * ∂_1 hArea)` equals `-c0` at `(0, 0)`
  let g2 : Plane → ℝ := fun z =>
    -Real.sqrt (C.q z).det * ((C.q z 0 0 / (C.q z).det) * (C.hArea z + z.2 * partialP 1 C.hArea z))
  have hg2_cont : ContinuousAt g2 (0, 0) :=
    hsqrtq_cont.neg.mul
      (((C.q_contAt 0 0 h00_mem).div (C.q_det_contAt h00_mem) hdet0_ne).mul hB1_cont)
  have hg2_0 : g2 (0, 0) = -c0 := by
    have hdet0 : (C.q (0, 0)).det = q00 * q11 := by
      rw [Matrix.det_fin_two, hq01_0, hq10_0]; ring
    have hsqrt_eq : Real.sqrt (q00 * q11) * (q00 / (q00 * q11)) = Real.sqrt (q00 / q11) := by
      rw [Real.sqrt_mul hq00.le, Real.sqrt_div hq00.le]
      have hs0 : Real.sqrt q00 ≠ 0 := (Real.sqrt_pos.mpr hq00).ne'
      have hs1 : Real.sqrt q11 ≠ 0 := (Real.sqrt_pos.mpr hq11).ne'
      have hsq0 : Real.sqrt q00 ^ 2 = q00 := Real.sq_sqrt hq00.le
      have hsq1 : Real.sqrt q11 ^ 2 = q11 := Real.sq_sqrt hq11.le
      field_simp [hq00.ne', hq11.ne', hs0, hs1]; nlinarith [hsq0, hsq1]
    simp only [g2, hdet0, zero_mul, add_zero]
    calc -Real.sqrt (q00 * q11) * (q00 / (q00 * q11) * h0)
        = -(Real.sqrt (q00 * q11) * (q00 / (q00 * q11))) * h0 := by ring
      _ = -c0 := by rw [hsqrt_eq]; ring
  -- `g3(z) = √(q 1 1 / q 0 0) * hArea` equals `c1` at `(0, 0)`
  let g3 : Plane → ℝ := fun z => Real.sqrt (C.q z 1 1 / C.q z 0 0) * C.hArea z
  have hg3_cont : ContinuousAt g3 (0, 0) :=
    (Real.continuous_sqrt.continuousAt.comp
      ((C.q_contAt 1 1 h00_mem).div (C.q_contAt 0 0 h00_mem) hq00.ne')).mul hA_cont
  have hg3_0 : g3 (0, 0) = c1 := rfl
  -- `gJ(z) = √(det q) * ((1 / det q) / ((q 1 1 + q 0 0) / det q)) = √(det q) / (q 0 0 + q 1 1)`
  let gJ : Plane → ℝ := fun z => Real.sqrt (C.q z).det / (C.q z 0 0 + C.q z 1 1)
  have htr0 : 0 < q00 + q11 := add_pos hq00 hq11
  have hgJ_cont : ContinuousAt gJ (0, 0) :=
    hsqrtq_cont.div ((C.q_contAt 0 0 h00_mem).add (C.q_contAt 1 1 h00_mem)) htr0.ne'
  set L_J := gJ (0, 0)
  have hLJ : 0 < L_J := div_pos (Real.sqrt_pos.mpr hdet0_pos) htr0
  -- Collect all local estimates in a neighborhood of `(0, 0)`
  have hev1 : ∀ᶠ z in 𝓝 ((0, 0) : Plane), h0 / 2 ≤ C.hArea z :=
    (hA_cont.eventually (Ici_mem_nhds (by linarith : h0 / 2 < h0)))
  have hev2 : ∀ᶠ z in 𝓝 ((0, 0) : Plane), h0 / 2 ≤ C.hArea z + z.1 * partialP 0 C.hArea z :=
    (hB0_cont.eventually (Ici_mem_nhds (by simp [h0]; linarith : h0 / 2 < h0 + 0 * partialP 0 C.hArea (0, 0))))
  have hev3 : ∀ᶠ z in 𝓝 ((0, 0) : Plane), h0 / 2 ≤ C.hArea z + z.2 * partialP 1 C.hArea z :=
    (hB1_cont.eventually (Ici_mem_nhds (by simp [h0]; linarith : h0 / 2 < h0 + 0 * partialP 1 C.hArea (0, 0))))
  have hev4 : ∀ᶠ z in 𝓝 ((0, 0) : Plane), |g1 z| ≤ ε := by
    have h := hg1_cont.tendsto.eventually (Metric.closedBall_mem_nhds (g1 (0, 0)) hε)
    filter_upwards [h] with z hz
    change dist (g1 z) (g1 (0, 0)) ≤ ε at hz
    rw [Real.dist_eq, hg1_0, sub_zero] at hz
    exact hz
  have hev5 : ∀ᶠ z in 𝓝 ((0, 0) : Plane), |g2 z - (-c0)| ≤ ε := by
    have h := hg2_cont.tendsto.eventually (Metric.closedBall_mem_nhds (g2 (0, 0)) hε)
    filter_upwards [h] with z hz
    change dist (g2 z) (g2 (0, 0)) ≤ ε at hz
    rw [Real.dist_eq, hg2_0] at hz
    exact hz
  have hev6 : ∀ᶠ z in 𝓝 ((0, 0) : Plane), |g3 z - c1| ≤ ε := by
    have h := hg3_cont.tendsto.eventually (Metric.closedBall_mem_nhds (g3 (0, 0)) hε)
    filter_upwards [h] with z hz
    change dist (g3 z) (g3 (0, 0)) ≤ ε at hz
    rw [Real.dist_eq, hg3_0] at hz
    exact hz
  have hev7 : ∀ᶠ z in 𝓝 ((0, 0) : Plane), L_J / 2 ≤ gJ z :=
    (hgJ_cont.eventually (Ici_mem_nhds (by linarith : L_J / 2 < L_J)))
  have hev_all := hev1.and (hev2.and (hev3.and (hev4.and (hev5.and (hev6.and hev7)))))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r, hr, hr_prop⟩ := hev_all
  set δ' := min C.δ (r / 2)
  have hδ'_pos : 0 < δ' := lt_min C.δ_pos (half_pos hr)
  have hδ'_le : δ' ≤ C.δ := min_le_left _ _
  have hbox_sub : ∀ z ∈ Icc 0 δ' ×ˢ Icc 0 δ', dist z (0, 0) < r ∧ z ∈ C.box := by
    intro z hz
    refine ⟨?_, ⟨⟨hz.1.1, le_trans hz.1.2 hδ'_le⟩, ⟨hz.2.1, le_trans hz.2.2 hδ'_le⟩⟩⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
    exact lt_of_le_of_lt (max_le hz.1.2 hz.2.2) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  refine ⟨δ', m / 6, (L_J / 2) * (h0 / 2) ^ 2, hδ'_pos, hδ'_le, by positivity, by positivity, ?_, ?_⟩
  · -- Quadratic radius lower bound
    intro z hz
    obtain ⟨hdist_z, hbox_z⟩ := hbox_sub z hz
    have hp_z := hr_prop hdist_z
    have hy_ge : (h0 / 2) * z.1 * z.2 ≤ C.y z := by
      unfold y
      have h1 : h0 / 2 ≤ C.hArea z := hp_z.1
      have huv : 0 ≤ z.1 * z.2 := mul_nonneg hz.1.1 hz.2.1
      nlinarith
    -- Express `C.sgn * (C.x z - x0)` via the two boundary/horizontal integrals
    have hx_split : C.sgn * (C.x z - x0) =
        (∫ s in (0 : ℝ)..z.1, hodgeStar C.q C.y (s, z.2) 0) +
        (∫ s in (0 : ℝ)..z.2, hodgeStar C.q C.y (0, s) 1) := by
      have h1 := C.x_sub_horiz hbox_z.1 hbox_z.2
      have h2 := C.x_sub_vert ⟨le_rfl, C.δ_pos.le⟩ hbox_z.2
      rw [C.x_zero] at h2
      have hsum : C.x z - x0 =
          (∫ s in (0 : ℝ)..z.1, C.sgn * hodgeStar C.q C.y (s, z.2) 0) +
          (∫ s in (0 : ℝ)..z.2, C.sgn * hodgeStar C.q C.y (0, s) 1) := by linarith
      rw [hsum, mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1 <;> refine intervalIntegral.integral_congr fun s _ => by
        rw [← mul_assoc, C.sgn_mul_sgn, one_mul]
    have hint_id : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := fun t => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s : ℝ => s)
        (fun s _ => by
          have hd := ((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2
          convert hd using 1
          · funext u; simp [pow_two]
          · dsimp; ring)
        (continuous_id.intervalIntegrable 0 t)
      simpa using h
    -- Bound horizontal integral error against `-c0 * z.1 ^ 2 / 2`
    have hint_h1 : IntervalIntegrable (fun s => hodgeStar C.q C.y (s, z.2) 0) volume 0 z.1 := by
      refine ((C.hodgeStar_y_contOn 0).comp (continuousOn_id.prodMk continuousOn_const) ?_).intervalIntegrable
      intro s hs
      rw [uIcc_of_le hz.1.1] at hs
      exact ⟨⟨hs.1, le_trans hs.2 hbox_z.1.2⟩, hbox_z.2⟩
    have hint_h2 : IntervalIntegrable (fun s => -c0 * s) volume 0 z.1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 z.1
    have herr_h : |(∫ s in (0 : ℝ)..z.1, hodgeStar C.q C.y (s, z.2) 0) - (-c0 * z.1 ^ 2 / 2)| ≤
        ε * (z.1 * z.2 + z.1 ^ 2 / 2) := by
      have hlin : ∫ s in (0 : ℝ)..z.1, (-c0 * s) = -c0 * z.1 ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, hint_id]; ring
      rw [← hlin, ← intervalIntegral.integral_sub hint_h1 hint_h2]
      have hbound : ∀ s ∈ uIoc (0 : ℝ) z.1,
          |hodgeStar C.q C.y (s, z.2) 0 - -c0 * s| ≤ ε * z.2 + ε * s := by
        intro s hs
        rw [uIoc_of_le hz.1.1] at hs
        have hsz : ((s, z.2) : Plane) ∈ Icc 0 δ' ×ˢ Icc 0 δ' :=
          ⟨⟨hs.1.le, le_trans hs.2 hz.1.2⟩, hz.2⟩
        obtain ⟨hd_s, hbox_s⟩ := hbox_sub (s, z.2) hsz
        have hps := hr_prop hd_s
        have hQ := C.q_posDef (s, z.2) hbox_s
        have hhs_eq : hodgeStar C.q C.y (s, z.2) 0 = g1 (s, z.2) * z.2 + g2 (s, z.2) * s := by
          rw [hodgeStar, hQ.inv_entry_10, hQ.inv_entry_11, C.partialP_y_0 hbox_s,
            C.partialP_y_1 hbox_s]
          change -Real.sqrt (C.q (s, z.2)).det *
              ((-C.q (s, z.2) 0 1 / (C.q (s, z.2)).det) *
                  (z.2 * (C.hArea (s, z.2) + s * partialP 0 C.hArea (s, z.2))) +
                (C.q (s, z.2) 0 0 / (C.q (s, z.2)).det) *
                  (s * (C.hArea (s, z.2) + z.2 * partialP 1 C.hArea (s, z.2)))) =
            -Real.sqrt (C.q (s, z.2)).det *
                (-C.q (s, z.2) 1 0 / (C.q (s, z.2)).det *
                  (C.hArea (s, z.2) + s * partialP 0 C.hArea (s, z.2))) * z.2 +
              -Real.sqrt (C.q (s, z.2)).det *
                (C.q (s, z.2) 0 0 / (C.q (s, z.2)).det *
                  (C.hArea (s, z.2) + z.2 * partialP 1 C.hArea (s, z.2))) * s
          rw [hQ.entry_symm]
          ring
        rw [hhs_eq]
        have hsplit : g1 (s, z.2) * z.2 + g2 (s, z.2) * s - -c0 * s =
            g1 (s, z.2) * z.2 + (g2 (s, z.2) - -c0) * s := by ring
        rw [hsplit]
        have ha1 : |g1 (s, z.2)| ≤ ε := hps.2.2.2.1
        have ha2 : |g2 (s, z.2) - -c0| ≤ ε := hps.2.2.2.2.1
        generalize g1 (s, z.2) = b1 at ha1 ⊢
        generalize g2 (s, z.2) - -c0 = b2 at ha2 ⊢
        calc |b1 * z.2 + b2 * s|
            ≤ |b1 * z.2| + |b2 * s| := abs_add_le _ _
          _ = |b1| * z.2 + |b2| * s := by
              rw [abs_mul, abs_mul, abs_of_nonneg hz.2.1, abs_of_nonneg hs.1.le]
          _ ≤ ε * z.2 + ε * s := add_le_add (mul_le_mul_of_nonneg_right ha1 hz.2.1)
              (mul_le_mul_of_nonneg_right ha2 hs.1.le)
      have hint_rhs : IntervalIntegrable (fun s => ε * z.2 + ε * s) volume 0 z.1 :=
        (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 z.1
      have hle := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s => hodgeStar C.q C.y (s, z.2) 0 - -c0 * s) hz.1.1
        (Filter.Eventually.of_forall fun s hs => by
          rw [Real.norm_eq_abs]
          exact hbound s (by rwa [uIoc_of_le hz.1.1])) hint_rhs
      have hrhs_val : ∫ s in (0 : ℝ)..z.1, (ε * z.2 + ε * s) = ε * (z.1 * z.2 + z.1 ^ 2 / 2) := by
        have hi1 : IntervalIntegrable (fun _ : ℝ => ε * z.2) volume 0 z.1 :=
          continuous_const.intervalIntegrable 0 z.1
        have hi2 : IntervalIntegrable (fun s : ℝ => ε * s) volume 0 z.1 :=
          (continuous_const.mul continuous_id).intervalIntegrable 0 z.1
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          hint_id, smul_eq_mul]
        ring
      simpa [Real.norm_eq_abs, hrhs_val] using hle
    -- Bound vertical integral error against `c1 * z.2 ^ 2 / 2`
    have hint_v1 : IntervalIntegrable (fun s => hodgeStar C.q C.y (0, s) 1) volume 0 z.2 := by
      refine ((C.hodgeStar_y_contOn 1).comp (continuousOn_const.prodMk continuousOn_id) ?_).intervalIntegrable
      intro s hs
      rw [uIcc_of_le hz.2.1] at hs
      exact ⟨⟨le_rfl, C.δ_pos.le⟩, ⟨hs.1, le_trans hs.2 hbox_z.2.2⟩⟩
    have hint_v2 : IntervalIntegrable (fun s => c1 * s) volume 0 z.2 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 z.2
    have herr_v : |(∫ s in (0 : ℝ)..z.2, hodgeStar C.q C.y (0, s) 1) - (c1 * z.2 ^ 2 / 2)| ≤
        ε * (z.2 ^ 2 / 2) := by
      have hlin : ∫ s in (0 : ℝ)..z.2, (c1 * s) = c1 * z.2 ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, hint_id]; ring
      rw [← hlin, ← intervalIntegral.integral_sub hint_v1 hint_v2]
      have hbound : ∀ s ∈ uIoc (0 : ℝ) z.2,
          |hodgeStar C.q C.y (0, s) 1 - c1 * s| ≤ ε * s := by
        intro s hs
        rw [uIoc_of_le hz.2.1] at hs
        have h0s : ((0, s) : Plane) ∈ Icc 0 δ' ×ˢ Icc 0 δ' :=
          ⟨⟨le_rfl, hδ'_pos.le⟩, ⟨hs.1.le, le_trans hs.2 hz.2.2⟩⟩
        obtain ⟨hd_s, hbox_s⟩ := hbox_sub (0, s) h0s
        have hps := hr_prop hd_s
        rw [C.hodgeStar_on_u_zero hbox_s.2]
        have hEq : Real.sqrt (C.q (0, s) 1 1 / C.q (0, s) 0 0) * (s * C.hArea (0, s)) - c1 * s =
            (g3 (0, s) - c1) * s := by dsimp only [g3]; ring
        have ha3 : |g3 (0, s) - c1| ≤ ε := hps.2.2.2.2.2.1
        rw [hEq]
        generalize g3 (0, s) - c1 = b3 at ha3 ⊢
        rw [abs_mul, abs_of_nonneg hs.1.le]
        exact mul_le_mul_of_nonneg_right ha3 hs.1.le
      have hint_rhs : IntervalIntegrable (fun s => ε * s) volume 0 z.2 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 z.2
      have hle := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s => hodgeStar C.q C.y (0, s) 1 - c1 * s) hz.2.1
        (Filter.Eventually.of_forall fun s hs => by
          rw [Real.norm_eq_abs]
          exact hbound s (by rwa [uIoc_of_le hz.2.1])) hint_rhs
      have hrhs_val : ∫ s in (0 : ℝ)..z.2, (ε * s) = ε * (z.2 ^ 2 / 2) := by
        rw [intervalIntegral.integral_const_mul, hint_id]
      simpa [Real.norm_eq_abs, hrhs_val] using hle
    -- Combine both integral errors
    set A := c1 / 2 * z.2 ^ 2 - c0 / 2 * z.1 ^ 2
    have hx_err : |C.sgn * (C.x z - x0) - A| ≤ ε * (z.1 ^ 2 + z.2 ^ 2) := by
      have hdecomp : C.sgn * (C.x z - x0) - A =
          ((∫ s in (0 : ℝ)..z.1, hodgeStar C.q C.y (s, z.2) 0) - (-c0 * z.1 ^ 2 / 2)) +
          ((∫ s in (0 : ℝ)..z.2, hodgeStar C.q C.y (0, s) 1) - (c1 * z.2 ^ 2 / 2)) := by
        rw [hx_split]; simp only [A]; ring
      rw [hdecomp]
      have htri := abs_add_le
        ((∫ s in (0 : ℝ)..z.1, hodgeStar C.q C.y (s, z.2) 0) - (-c0 * z.1 ^ 2 / 2))
        ((∫ s in (0 : ℝ)..z.2, hodgeStar C.q C.y (0, s) 1) - (c1 * z.2 ^ 2 / 2))
      have h2uv : z.1 * z.2 ≤ (z.1 ^ 2 + z.2 ^ 2) / 2 := by
        have hsq : 0 ≤ (z.1 - z.2) ^ 2 := sq_nonneg (z.1 - z.2)
        have hexp : (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := by ring
        linarith only [hsq, hexp]
      have hmul_uv : ε * (z.1 * z.2) ≤ ε * ((z.1 ^ 2 + z.2 ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2uv hε.le
      have hrhs_eq : ε * (z.1 * z.2 + z.1 ^ 2 / 2) + ε * (z.2 ^ 2 / 2) =
          ε * (z.1 * z.2) + ε * ((z.1 ^ 2 + z.2 ^ 2) / 2) := by ring
      have htot_eq : ε * ((z.1 ^ 2 + z.2 ^ 2) / 2) + ε * ((z.1 ^ 2 + z.2 ^ 2) / 2) =
          ε * (z.1 ^ 2 + z.2 ^ 2) := by ring
      linarith only [htri, herr_h, herr_v, hmul_uv, hrhs_eq, htot_eq]
    have hx_abs : |A| - ε * (z.1 ^ 2 + z.2 ^ 2) ≤ |C.x z - x0| := by
      have h1 : |C.sgn * (C.x z - x0)| = |C.x z - x0| := by
        rw [abs_mul, C.abs_sgn, one_mul]
      have h2 : |A| - |C.sgn * (C.x z - x0)| ≤ |A - C.sgn * (C.x z - x0)| :=
        abs_sub_abs_le_abs_sub A (C.sgn * (C.x z - x0))
      have hcomm : |A - C.sgn * (C.x z - x0)| = |C.sgn * (C.x z - x0) - A| := abs_sub_comm _ _
      linarith only [h1, h2, hcomm, hx_err]
    -- Pure algebraic identity `(c1/2 v² - c0/2 u²)² + h0² u² v² = (c1/2 v² + c0/2 u²)²`
    have hsum_ge : m * (z.1 ^ 2 + z.2 ^ 2) ≤ 2 * C.y z + |A| := by
      have hm_le : m * (z.1 ^ 2 + z.2 ^ 2) ≤ c1 / 2 * z.2 ^ 2 + c0 / 2 * z.1 ^ 2 := by
        have hm0 : m ≤ c0 / 2 := min_le_left _ _
        have hm1 : m ≤ c1 / 2 := min_le_right _ _
        have heq : m * (z.1 ^ 2 + z.2 ^ 2) = m * z.2 ^ 2 + m * z.1 ^ 2 := by ring
        rw [heq]
        exact add_le_add
          (mul_le_mul_of_nonneg_right hm1 (sq_nonneg z.2))
          (mul_le_mul_of_nonneg_right hm0 (sq_nonneg z.1))
      have hsq_id : (c1 / 2 * z.2 ^ 2 + c0 / 2 * z.1 ^ 2) ^ 2 =
          A ^ 2 + (h0 * z.1 * z.2) ^ 2 := by
        have hdiff : (c1 / 2 * z.2 ^ 2 + c0 / 2 * z.1 ^ 2) ^ 2 - A ^ 2 =
            (c0 * c1) * (z.1 * z.2) ^ 2 := by dsimp only [A]; ring
        rw [hc0c1] at hdiff
        have hpow : h0 ^ 2 * (z.1 * z.2) ^ 2 = (h0 * z.1 * z.2) ^ 2 := by ring
        linarith
      have h2y : h0 * z.1 * z.2 ≤ 2 * C.y z := by linarith
      have h2y_nn : 0 ≤ h0 * z.1 * z.2 := mul_nonneg (mul_nonneg hh0.le hz.1.1) hz.2.1
      have hcy_nn : 0 ≤ C.y z := C.y_nonneg hbox_z
      have hsq_y : (h0 * z.1 * z.2) ^ 2 ≤ (2 * C.y z) ^ 2 :=
        pow_le_pow_left₀ h2y_nn h2y 2
      have hsq_A : A ^ 2 = |A| ^ 2 := (sq_abs A).symm
      have hlhs_nn : 0 ≤ m * (z.1 ^ 2 + z.2 ^ 2) :=
        mul_nonneg hm.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have h1 : (m * (z.1 ^ 2 + z.2 ^ 2)) ^ 2 ≤ (2 * C.y z + |A|) ^ 2 := by
        calc (m * (z.1 ^ 2 + z.2 ^ 2)) ^ 2
            ≤ (c1 / 2 * z.2 ^ 2 + c0 / 2 * z.1 ^ 2) ^ 2 :=
              pow_le_pow_left₀ hlhs_nn hm_le 2
          _ = |A| ^ 2 + (h0 * z.1 * z.2) ^ 2 := by rw [hsq_id, hsq_A]
          _ ≤ |A| ^ 2 + (2 * C.y z) ^ 2 := add_le_add le_rfl hsq_y
          _ ≤ (2 * C.y z + |A|) ^ 2 := by
              have hcross : 0 ≤ 4 * C.y z * |A| := mul_nonneg (mul_nonneg (by norm_num) hcy_nn) (abs_nonneg A)
              linarith [show (2 * C.y z + |A|) ^ 2 = |A| ^ 2 + (2 * C.y z) ^ 2 + 4 * C.y z * |A| by ring]
      have hrhs_nn : 0 ≤ 2 * C.y z + |A| := add_nonneg (mul_nonneg two_pos.le hcy_nn) (abs_nonneg A)
      exact le_of_sq_le_sq h1 hrhs_nn
    have hrad_ge : 2 * C.y z + |C.x z - x0| ≤ 3 * rad x0 (C.Φ z) := by
      have hy_le : C.y z ≤ rad x0 (C.Φ z) := by
        unfold rad Φ
        have hnn : 0 ≤ C.y z := C.y_nonneg hbox_z
        calc C.y z = Real.sqrt (C.y z ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt (C.y z ^ 2 + (C.x z - x0) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (C.x z - x0)])
      have hx_le : |C.x z - x0| ≤ rad x0 (C.Φ z) := by
        unfold rad Φ
        calc |C.x z - x0| = Real.sqrt ((C.x z - x0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (C.y z ^ 2 + (C.x z - x0) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (C.y z)])
      linarith
    have huv_nn : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hm_nn : 0 ≤ m * (z.1 ^ 2 + z.2 ^ 2) := mul_nonneg hm.le huv_nn
    have hε_eq : ε * (z.1 ^ 2 + z.2 ^ 2) = (1 / 8 : ℝ) * (m * (z.1 ^ 2 + z.2 ^ 2)) := by
      dsimp only [ε]; ring
    have h6_eq : m / 6 * (z.1 ^ 2 + z.2 ^ 2) = (1 / 6 : ℝ) * (m * (z.1 ^ 2 + z.2 ^ 2)) := by ring
    linarith only [hx_abs, hsum_ge, hrad_ge, hm_nn, hε_eq, h6_eq]
  · -- Quadratic Jacobian determinant lower bound
    intro z hz
    have hz_cl : z ∈ Icc 0 δ' ×ˢ Icc 0 δ' := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    obtain ⟨hdist_z, hbox_z⟩ := hbox_sub z hz_cl
    have hp_z := hr_prop hdist_z
    have hopen_z : z ∈ C.openBox :=
      ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 hδ'_le⟩, ⟨hz.2.1, lt_of_lt_of_le hz.2.2 hδ'_le⟩⟩
    have hQ := C.q_posDef z hbox_z
    -- Apply `conjugate_conformality` to `x' = C.sgn * C.x`
    let x' : Plane → ℝ := fun w => C.sgn * C.x w
    have hconj' : ∀ a : Fin 2, partialP a x' z = hodgeStar C.q C.y z a := by
      intro a
      have hx_diff := C.x_diff z hopen_z
      have h1 : partialP a x' z = C.sgn * partialP a C.x z := partialP_const_mul a C.sgn hx_diff
      rw [h1, C.hodge_eq z hopen_z a, C.y_fun_eq, ← mul_assoc, C.sgn_mul_sgn, one_mul]
    have hconf := conjugate_conformality hQ hconj'
    have hdet_x' : (weylJacobian C.y x' z).det = C.sgn * (weylJacobian C.y C.x z).det := by
      have hx0 : partialP 0 x' z = C.sgn * partialP 0 C.x z := partialP_const_mul 0 C.sgn (C.x_diff z hopen_z)
      have hx1 : partialP 1 x' z = C.sgn * partialP 1 C.x z := partialP_const_mul 1 C.sgn (C.x_diff z hopen_z)
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [weylJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1]
      ring
    have habs_det : |(weylJacobian C.y C.x z).det| = Real.sqrt (C.q z).det * gradNormSq C.q C.y z := by
      have hpos_rhs : 0 ≤ Real.sqrt (C.q z).det * gradNormSq C.q C.y z := by
        refine mul_nonneg (Real.sqrt_nonneg _) ?_
        exact hQ.inv_posDef.quad_nonneg (fun a => partialP a C.y z)
      have h1 : |(weylJacobian C.y x' z).det| = |(weylJacobian C.y C.x z).det| := by
        rw [hdet_x', abs_mul, C.abs_sgn, one_mul]
      rw [← h1, hconf.2.2.1, abs_of_nonneg hpos_rhs]
    rw [habs_det]
    have hgrad_lb : ((C.q z)⁻¹.det / ((C.q z)⁻¹ 0 0 + (C.q z)⁻¹ 1 1)) *
        (partialP 0 C.y z ^ 2 + partialP 1 C.y z ^ 2) ≤ gradNormSq C.q C.y z := by
      have hQi := hQ.inv_posDef
      have htrA : 0 < (C.q z)⁻¹ 0 0 + (C.q z)⁻¹ 1 1 := add_pos hQi.pos00 hQi.pos11
      have hsymA : (C.q z)⁻¹ 1 0 = (C.q z)⁻¹ 0 1 := by
        have h := congrFun (congrFun hQi.symm 0) 1
        simpa [Matrix.transpose_apply] using h
      rw [div_mul_eq_mul_div, div_le_iff₀ htrA]
      have hid : gradNormSq C.q C.y z * ((C.q z)⁻¹ 0 0 + (C.q z)⁻¹ 1 1) -
          (C.q z)⁻¹.det * (partialP 0 C.y z ^ 2 + partialP 1 C.y z ^ 2) =
          ((C.q z)⁻¹ 0 0 * partialP 0 C.y z + (C.q z)⁻¹ 0 1 * partialP 1 C.y z) ^ 2 +
          ((C.q z)⁻¹ 0 1 * partialP 0 C.y z + (C.q z)⁻¹ 1 1 * partialP 1 C.y z) ^ 2 := by
        simp only [gradNormSq, Matrix.det_fin_two, Fin.sum_univ_two, hsymA]
        ring
      have hnn : 0 ≤ ((C.q z)⁻¹ 0 0 * partialP 0 C.y z + (C.q z)⁻¹ 0 1 * partialP 1 C.y z) ^ 2 +
          ((C.q z)⁻¹ 0 1 * partialP 0 C.y z + (C.q z)⁻¹ 1 1 * partialP 1 C.y z) ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith only [hid, hnn]
    have hdet_inv : (C.q z)⁻¹.det = (C.q z).det⁻¹ := by simp
    have htr_inv : (C.q z)⁻¹ 0 0 + (C.q z)⁻¹ 1 1 = (C.q z 0 0 + C.q z 1 1) / (C.q z).det := by
      rw [hQ.inv_entry_00, hQ.inv_entry_11]; ring
    have heig_eq : Real.sqrt (C.q z).det * ((C.q z)⁻¹.det / ((C.q z)⁻¹ 0 0 + (C.q z)⁻¹ 1 1)) = gJ z := by
      rw [hdet_inv, htr_inv]
      have hd_ne : (C.q z).det ≠ 0 := hQ.det_ne_zero
      have htr_ne : C.q z 0 0 + C.q z 1 1 ≠ 0 := (add_pos hQ.pos00 hQ.pos11).ne'
      simp only [gJ]
      field_simp [hd_ne, htr_ne]
    have hp0_ge : (h0 / 2) * z.2 ≤ partialP 0 C.y z := by
      rw [C.partialP_y_0 hbox_z, mul_comm (h0 / 2)]
      exact mul_le_mul_of_nonneg_left hp_z.2.1 hz.2.1.le
    have hp1_ge : (h0 / 2) * z.1 ≤ partialP 1 C.y z := by
      rw [C.partialP_y_1 hbox_z, mul_comm (h0 / 2)]
      exact mul_le_mul_of_nonneg_left hp_z.2.2.1 hz.1.1.le
    have hsq_ge : (h0 / 2) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) ≤
        partialP 0 C.y z ^ 2 + partialP 1 C.y z ^ 2 := by
      have hnn0 : 0 ≤ (h0 / 2) * z.2 := mul_nonneg (half_pos hh0).le hz.2.1.le
      have hnn1 : 0 ≤ (h0 / 2) * z.1 := mul_nonneg (half_pos hh0).le hz.1.1.le
      have hs0 := pow_le_pow_left₀ hnn0 hp0_ge 2
      have hs1 := pow_le_pow_left₀ hnn1 hp1_ge 2
      have heq : (h0 / 2) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) =
          ((h0 / 2) * z.2) ^ 2 + ((h0 / 2) * z.1) ^ 2 := by ring
      rw [heq]
      exact add_le_add hs0 hs1
    have hgJ_ge : L_J / 2 ≤ gJ z := hp_z.2.2.2.2.2.2
    have hmul1 : gJ z * (partialP 0 C.y z ^ 2 + partialP 1 C.y z ^ 2) ≤
        Real.sqrt (C.q z).det * gradNormSq C.q C.y z := by
      rw [← heig_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hgrad_lb (Real.sqrt_nonneg _)
    have hsq_nn : 0 ≤ partialP 0 C.y z ^ 2 + partialP 1 C.y z ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hLJ2_nn : 0 ≤ L_J / 2 := (half_pos hLJ).le
    calc (L_J / 2) * (h0 / 2) ^ 2 * (z.1 ^ 2 + z.2 ^ 2)
        = (L_J / 2) * ((h0 / 2) ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) := by ring
      _ ≤ (L_J / 2) * (partialP 0 C.y z ^ 2 + partialP 1 C.y z ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_ge hLJ2_nn
      _ ≤ gJ z * (partialP 0 C.y z ^ 2 + partialP 1 C.y z ^ 2) :=
          mul_le_mul_of_nonneg_right hgJ_ge hsq_nn
      _ ≤ Real.sqrt (C.q z).det * gradNormSq C.q C.y z := hmul1

/-! ### 2.2 Strict Differentiability and Half-Disk Covering of `Φ` -/

/-- Continuous linear map on `Plane` represented by a `2 × 2` matrix `A`. -/
def linOfMat2 (A : BaseMat) : Plane →L[ℝ] Plane :=
  ((A 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (A 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((A 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (A 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma linOfMat2_apply (A : BaseMat) (v : Plane) :
    linOfMat2 A v = (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2) := by
  simp [linOfMat2]

lemma linOfMat2_bijective_of_det_ne_zero {A : BaseMat} (hdet : A.det ≠ 0) :
    Function.Bijective (linOfMat2 A) := by
  set d : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0
  have hd : d ≠ 0 := by rwa [Matrix.det_fin_two] at hdet
  let B : BaseMat := d⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hleft : ∀ v : Plane, linOfMat2 B (linOfMat2 A v) = v := by
    intro ⟨a, b⟩
    simp only [linOfMat2_apply, B, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    ext <;> (dsimp only; field_simp [hd]; dsimp only [d]; ring)
  have hright : ∀ v : Plane, linOfMat2 A (linOfMat2 B v) = v := by
    intro ⟨a, b⟩
    simp only [linOfMat2_apply, B, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    ext <;> (dsimp only; field_simp [hd]; dsimp only [d]; ring)
  exact Function.bijective_iff_has_inverse.mpr ⟨linOfMat2 B, hleft, hright⟩

lemma x_hasFDerivAt_open {z : Plane} (hz : z ∈ C.openBox) :
    HasFDerivAt C.x
      ((C.sgn * hodgeStar C.q C.y z 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (C.sgn * hodgeStar C.q C.y z 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hfd : HasFDerivAt C.x (fderiv ℝ C.x z) z := (C.x_diff z hz).hasFDerivAt
  convert hfd using 1
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  have hdecomp : ((a, b) : Plane) = a • dir 0 + b • dir 1 := by
    ext <;> simp [dir]
  conv_rhs => rw [hdecomp]
  rw [map_add, map_smul, map_smul]
  have h0 : fderiv ℝ C.x z (dir 0) = C.sgn * hodgeStar C.q C.y z 0 := by
    have h := C.hodge_eq z hz 0
    rw [C.y_fun_eq] at h
    exact h
  have h1 : fderiv ℝ C.x z (dir 1) = C.sgn * hodgeStar C.q C.y z 1 := by
    have h := C.hodge_eq z hz 1
    rw [C.y_fun_eq] at h
    exact h
  rw [h0, h1]
  simp [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mul_comm]

lemma x_contDiffAt_open {z : Plane} (hz : z ∈ C.openBox) :
    ContDiffAt ℝ 1 C.x z := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun w =>
      (C.sgn * hodgeStar C.q C.y w 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (C.sgn * hodgeStar C.q C.y w 1) • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, ?_⟩
  · exact ⟨C.openBox, (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz,
      fun w hw => C.x_hasFDerivAt_open hw⟩
  · rw [Nat.cast_zero, contDiffAt_zero]
    have hsub : C.openBox ⊆ C.box := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    refine ⟨C.openBox, (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz, ?_⟩
    have hfst : ContinuousOn (fun _ : Plane => ContinuousLinearMap.fst ℝ ℝ ℝ) C.openBox :=
      continuousOn_const
    have hsnd : ContinuousOn (fun _ : Plane => ContinuousLinearMap.snd ℝ ℝ ℝ) C.openBox :=
      continuousOn_const
    exact ((continuousOn_const.mul ((C.hodgeStar_y_contOn 0).mono hsub)).smul hfst).add
      ((continuousOn_const.mul ((C.hodgeStar_y_contOn 1).mono hsub)).smul hsnd)

lemma Φ_hasStrictFDerivAt {z : Plane} (hz : z ∈ C.openBox) :
    HasStrictFDerivAt C.Φ (linOfMat2 (weylJacobian C.y C.x z)) z := by
  have hbox_z : z ∈ C.box := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hy_s : HasStrictFDerivAt C.y (fderiv ℝ C.y z) z :=
    ContDiffAt.hasStrictFDerivAt (C.y_contDiffAt hbox_z) (by norm_num)
  have hx_s : HasStrictFDerivAt C.x (fderiv ℝ C.x z) z :=
    ContDiffAt.hasStrictFDerivAt (C.x_contDiffAt_open hz) (by norm_num)
  have hΦ_s : HasStrictFDerivAt C.Φ ((fderiv ℝ C.y z).prod (fderiv ℝ C.x z)) z :=
    hy_s.prodMk hx_s
  convert hΦ_s using 1
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  have hdecomp : ((a, b) : Plane) = a • dir 0 + b • dir 1 := by
    ext <;> simp [dir]
  rw [linOfMat2_apply]
  change (weylJacobian C.y C.x z 0 0 * a + weylJacobian C.y C.x z 0 1 * b,
      weylJacobian C.y C.x z 1 0 * a + weylJacobian C.y C.x z 1 1 * b) =
    (fderiv ℝ C.y z (a, b), fderiv ℝ C.x z (a, b))
  conv_rhs => rw [hdecomp]
  simp only [weylJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    partialP, map_add, map_smul, smul_eq_mul]
  ext <;> ring

lemma Φ_contOn_box : ContinuousOn C.Φ C.box :=
  ContinuousOn.prodMk (fun _ hz => (C.y_contDiffAt hz).continuousAt.continuousWithinAt) C.x_cont

/-- Every interior Weyl point `(y, x)` (`0 < y`) inside a sufficiently small half-disk
`rad x0 (y, x) < r_loc` lies in the image `C.Φ '' (Ioo 0 δ' ×ˢ Ioo 0 δ')`. -/
theorem halfDisk_subset_image :
    ∃ δ' r_loc c_rad c_J : ℝ, 0 < δ' ∧ δ' ≤ C.δ ∧ 0 < r_loc ∧ 0 < c_rad ∧ 0 < c_J ∧
      (∀ z ∈ Icc 0 δ' ×ˢ Icc 0 δ', c_rad * (z.1 ^ 2 + z.2 ^ 2) ≤ rad x0 (C.Φ z)) ∧
      (∀ z ∈ Ioo 0 δ' ×ˢ Ioo 0 δ',
        c_J * (z.1 ^ 2 + z.2 ^ 2) ≤ |(weylJacobian C.y C.x z).det|) ∧
      ∀ p : Plane, 0 < p.1 → rad x0 p < r_loc →
        ∃ z ∈ Ioo 0 δ' ×ˢ Ioo 0 δ', C.Φ z = p := by
  obtain ⟨δ', c_rad, c_J, hδ'_pos, hδ'_le, hc_rad, hc_J, hrad_lb, hjac_lb⟩ :=
    C.exists_rad_and_jac_bounds
  let r_loc : ℝ := c_rad * δ' ^ 2
  have hr_loc : 0 < r_loc := mul_pos hc_rad (sq_pos_of_pos hδ'_pos)
  let O : Set Plane := Ioo 0 δ' ×ˢ Ioo 0 δ'
  let K : Set Plane := Icc 0 δ' ×ˢ Icc 0 δ'
  let D : Set Plane := {p : Plane | 0 < p.1 ∧ rad x0 p < r_loc}
  have hO_sub_openBox : O ⊆ C.openBox := fun z hz =>
    ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 hδ'_le⟩, ⟨hz.2.1, lt_of_lt_of_le hz.2.2 hδ'_le⟩⟩
  have hK_sub_box : K ⊆ C.box := fun z hz =>
    ⟨⟨hz.1.1, le_trans hz.1.2 hδ'_le⟩, ⟨hz.2.1, le_trans hz.2.2 hδ'_le⟩⟩
  have hO_sub_K : O ⊆ K := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  -- 1. `D` is convex, hence preconnected
  have hD_conv : Convex ℝ D := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · change 0 < a * p.1 + b * q.1
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hq.1
      · have h1 : 0 < a * p.1 := mul_pos ha' hp.1
        have h2 : 0 ≤ b * q.1 := mul_nonneg hb hq.1.le
        linarith
    · change rad x0 (a * p.1 + b * q.1, a * p.2 + b * q.2) < r_loc
      have hrad_p_nn : 0 ≤ rad x0 p := Real.sqrt_nonneg _
      have hrad_q_nn : 0 ≤ rad x0 q := Real.sqrt_nonneg _
      have hcs : p.1 * q.1 + (p.2 - x0) * (q.2 - x0) ≤ rad x0 p * rad x0 q := by
        have hsq_p : rad x0 p ^ 2 = p.1 ^ 2 + (p.2 - x0) ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hsq_q : rad x0 q ^ 2 = q.1 ^ 2 + (q.2 - x0) ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hprod : (p.1 * q.1 + (p.2 - x0) * (q.2 - x0)) ^ 2 ≤ (rad x0 p * rad x0 q) ^ 2 := by
          have : (rad x0 p * rad x0 q) ^ 2 = (p.1 ^ 2 + (p.2 - x0) ^ 2) * (q.1 ^ 2 + (q.2 - x0) ^ 2) := by
            rw [mul_pow, hsq_p, hsq_q]
          rw [this]
          nlinarith [sq_nonneg (p.1 * (q.2 - x0) - (p.2 - x0) * q.1)]
        nlinarith [mul_nonneg hrad_p_nn hrad_q_nn]
      have hsq_le : (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2 - x0) ^ 2 ≤
          (a * rad x0 p + b * rad x0 q) ^ 2 := by
        have hx : a * p.2 + b * q.2 - x0 = a * (p.2 - x0) + b * (q.2 - x0) := by
          calc a * p.2 + b * q.2 - x0 = a * p.2 + b * q.2 - (a + b) * x0 := by rw [hab, one_mul]
            _ = a * (p.2 - x0) + b * (q.2 - x0) := by ring
        rw [hx]
        have hsq_p : rad x0 p ^ 2 = p.1 ^ 2 + (p.2 - x0) ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hsq_q : rad x0 q ^ 2 = q.1 ^ 2 + (q.2 - x0) ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hab_nn : 0 ≤ 2 * a * b := by positivity
        have h1 : (a * rad x0 p + b * rad x0 q) ^ 2 =
            a ^ 2 * rad x0 p ^ 2 + 2 * a * b * (rad x0 p * rad x0 q) + b ^ 2 * rad x0 q ^ 2 := by ring
        have h2 : (a * p.1 + b * q.1) ^ 2 + (a * (p.2 - x0) + b * (q.2 - x0)) ^ 2 =
            a ^ 2 * (p.1 ^ 2 + (p.2 - x0) ^ 2) + 2 * a * b * (p.1 * q.1 + (p.2 - x0) * (q.2 - x0)) +
            b ^ 2 * (q.1 ^ 2 + (q.2 - x0) ^ 2) := by ring
        rw [h1, h2, hsq_p, hsq_q]
        linarith [mul_le_mul_of_nonneg_left hcs hab_nn]
      have htri : rad x0 (a * p.1 + b * q.1, a * p.2 + b * q.2) ≤ a * rad x0 p + b * rad x0 q := by
        unfold rad
        exact Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg ha hrad_p_nn) (mul_nonneg hb hrad_q_nn), hsq_le⟩
      have hlt : a * rad x0 p + b * rad x0 q < r_loc := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · rw [zero_add] at hab; rw [hab]; simpa using hq.2
        · nlinarith [hp.2, hq.2]
      exact lt_of_le_of_lt htri hlt
  have hD_preconn : IsPreconnected D := hD_conv.isPreconnected
  -- 2. `C.Φ '' O` is open (local diffeomorphism at every `z ∈ O`)
  have hU_open : IsOpen (C.Φ '' O) := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨z, hz, rfl⟩
    have hpos_sum : 0 < z.1 ^ 2 + z.2 ^ 2 := add_pos (sq_pos_of_pos hz.1.1) (sq_pos_of_pos hz.2.1)
    have hdet_ne : (weylJacobian C.y C.x z).det ≠ 0 := by
      have hge := hjac_lb z hz
      have hpos : 0 < |(weylJacobian C.y C.x z).det| := lt_of_lt_of_le (mul_pos hc_J hpos_sum) hge
      exact abs_pos.mp hpos
    have hbij := linOfMat2_bijective_of_det_ne_zero hdet_ne
    let eL : Plane ≃L[ℝ] Plane :=
      (LinearEquiv.ofBijective (linOfMat2 (weylJacobian C.y C.x z)).toLinearMap hbij).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt C.Φ (eL : Plane →L[ℝ] Plane) z := by
      convert C.Φ_hasStrictFDerivAt (hO_sub_openBox hz) using 1
      ext <;> rfl
    let ψ := hstrict.toOpenPartialHomeomorph C.Φ
    have hz_src : z ∈ ψ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hO_open : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
    have hV_open : IsOpen (ψ '' (O ∩ ψ.source)) :=
      ψ.isOpen_image_of_subset_source (hO_open.inter ψ.open_source) inter_subset_right
    have hΦz_mem : C.Φ z ∈ ψ '' (O ∩ ψ.source) :=
      ⟨z, ⟨hz, hz_src⟩, rfl⟩
    have hV_sub : ψ '' (O ∩ ψ.source) ⊆ C.Φ '' O := by
      rintro q ⟨w, ⟨hwO, _⟩, rfl⟩
      exact ⟨w, hwO, rfl⟩
    exact Filter.mem_of_superset (hV_open.mem_nhds hΦz_mem) hV_sub
  -- 3. `(C.Φ '' K)ᶜ` is open (`K` is compact and `C.Φ` is continuous on `K`)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hΦK_closed : IsClosed (C.Φ '' K) :=
    (hK_compact.image_of_continuousOn (C.Φ_contOn_box.mono hK_sub_box)).isClosed
  -- 4. `D ⊆ (C.Φ '' O) ∪ (C.Φ '' K)ᶜ`
  have hD_sub : D ⊆ (C.Φ '' O) ∪ (C.Φ '' K)ᶜ := by
    intro p hp
    by_cases hmem : p ∈ C.Φ '' K
    · left
      rcases hmem with ⟨z, hzK, rfl⟩
      refine ⟨z, ?_, rfl⟩
      have hu_pos : 0 < z.1 := by
        rcases eq_or_lt_of_le hzK.1.1 with hu0 | hu_pos
        · exfalso
          have hy0 : C.y z = 0 := by simp [y, ← hu0]
          have : 0 < C.y z := hp.1
          linarith
        · exact hu_pos
      have hv_pos : 0 < z.2 := by
        rcases eq_or_lt_of_le hzK.2.1 with hv0 | hv_pos
        · exfalso
          have hy0 : C.y z = 0 := by simp [y, ← hv0]
          have : 0 < C.y z := hp.1
          linarith
        · exact hv_pos
      have hu_lt : z.1 < δ' := by
        rcases eq_or_lt_of_le hzK.1.2 with hu_eq | hu_lt
        · exfalso
          have hlb := hrad_lb z hzK
          have hsq : δ' ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by rw [hu_eq]; nlinarith [sq_nonneg z.2]
          have hge : r_loc ≤ rad x0 (C.Φ z) :=
            le_trans (mul_le_mul_of_nonneg_left hsq hc_rad.le) hlb
          exact not_lt_of_ge hge hp.2
        · exact hu_lt
      have hv_lt : z.2 < δ' := by
        rcases eq_or_lt_of_le hzK.2.2 with hv_eq | hv_lt
        · exfalso
          have hlb := hrad_lb z hzK
          have hsq : δ' ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by rw [hv_eq]; nlinarith [sq_nonneg z.1]
          have hge : r_loc ≤ rad x0 (C.Φ z) :=
            le_trans (mul_le_mul_of_nonneg_left hsq hc_rad.le) hlb
          exact not_lt_of_ge hge hp.2
        · exact hv_lt
      exact ⟨⟨hu_pos, hu_lt⟩, ⟨hv_pos, hv_lt⟩⟩
    · exact Or.inr hmem
  -- 5. `(D ∩ C.Φ '' O).Nonempty`
  have hnonempty : (D ∩ (C.Φ '' O)).Nonempty := by
    have h00_K : ((0, 0) : Plane) ∈ K := ⟨⟨le_rfl, hδ'_pos.le⟩, ⟨le_rfl, hδ'_pos.le⟩⟩
    have hcont_diag : ContinuousWithinAt (fun t : ℝ => rad x0 (C.Φ (t, t))) (Icc 0 δ') 0 := by
      have hΦ_diag : ContinuousWithinAt (fun t : ℝ => C.Φ (t, t)) (Icc 0 δ') 0 := by
        have hcomp := (C.Φ_contOn_box.mono hK_sub_box).comp
          (continuousOn_id.prodMk continuousOn_id) (fun t ht => ⟨ht, ht⟩)
        exact hcomp 0 ⟨le_rfl, hδ'_pos.le⟩
      have hrad_cont : Continuous (rad x0) :=
        Real.continuous_sqrt.comp ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2))
      exact hrad_cont.continuousAt.comp_continuousWithinAt hΦ_diag
    have hval0 : rad x0 (C.Φ (0, 0)) = 0 := by
      simp [rad, Φ, y, C.x_zero]
    have hev : ∀ᶠ t in 𝓝[Icc 0 δ'] (0 : ℝ), rad x0 (C.Φ (t, t)) < r_loc :=
      hcont_diag.tendsto.eventually
        (Iio_mem_nhds (show rad x0 (C.Φ (0, 0)) < r_loc by rw [hval0]; exact hr_loc))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hη_ball⟩ := hev
    let t : ℝ := min (δ' / 2) (η / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ'_pos) (half_pos hη)
    have ht_lt_δ : t < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'_pos)
    have ht_lt_η : t < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have ht_K : t ∈ Icc 0 δ' := ⟨ht_pos.le, ht_lt_δ.le⟩
    have ht_dist : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_η
    have hrad_lt : rad x0 (C.Φ (t, t)) < r_loc := hη_ball ht_dist ht_K
    have htt_O : ((t, t) : Plane) ∈ O := ⟨⟨ht_pos, ht_lt_δ⟩, ⟨ht_pos, ht_lt_δ⟩⟩
    have hy_pos : 0 < C.y (t, t) := C.y_pos (hO_sub_openBox htt_O)
    exact ⟨C.Φ (t, t), ⟨hy_pos, hrad_lt⟩, ⟨(t, t), htt_O, rfl⟩⟩
  -- 6. Preconnectedness implies `D ⊆ C.Φ '' O`
  have hD_sub_im : D ⊆ C.Φ '' O := by
    intro p hp
    by_contra hp_not
    have hdisj : D ∩ ((C.Φ '' O) ∩ (C.Φ '' K)ᶜ) = ∅ := by
      ext q; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ hqO hqK
      exact hqK (image_mono hO_sub_K hqO)
    have hp_compl : p ∈ D ∩ (C.Φ '' K)ᶜ := by
      rcases hD_sub hp with h1 | h2
      · exact (hp_not h1).elim
      · exact ⟨hp, h2⟩
    have hne := hD_preconn (C.Φ '' O) (C.Φ '' K)ᶜ hU_open hΦK_closed.isOpen_compl
      hD_sub hnonempty ⟨p, hp_compl⟩
    rw [hdisj] at hne
    exact hne.ne_empty rfl
  exact ⟨δ', r_loc, c_rad, c_J, hδ'_pos, hδ'_le, hr_loc, hc_rad, hc_J, hrad_lb, hjac_lb,
    fun p hp1 hrad => hD_sub_im ⟨hp1, hrad⟩⟩

/-! ### 2.3 Uniform Half-Disk Bounds on the Logarithmic Currents `(w.U, w.V)` -/

private lemma hasDerivAt_shift_left {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z.1 + t, z.2)) (partialP 0 f z) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => (z.1 + t, z.2)) (dir 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add z.1).prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (z.1 + (0 : ℝ), z.2) := by
    rw [add_zero]; exact hf.hasFDerivAt
  exact hf0.comp_hasDerivAt (0 : ℝ) hγ

private lemma hasDerivAt_shift_right {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z.1, z.2 + t)) (partialP 1 f z) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => (z.1, z.2 + t)) (dir 1) 0 :=
    (hasDerivAt_const (0 : ℝ) z.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add z.2)
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (z.1, z.2 + (0 : ℝ)) := by
    rw [add_zero]; exact hf.hasFDerivAt
  exact hf0.comp_hasDerivAt (0 : ℝ) hγ

private lemma hasDerivAt_M_u {z : Plane} (hz : z ∈ C.box) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => C.M (z.1 + t, z.2) i j)
      (scaledCornerDMu (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
        (partialP 0 C.a00 z) (partialP 0 C.a01 z) (partialP 0 C.a02 z)
        (partialP 0 C.a11 z) (partialP 0 C.a12 z) (partialP 0 C.a22 z) z.1 z.2 i j) 0 := by
  have hmem : z ∈ C.U := C.box_sub hz
  have h00 := hasDerivAt_shift_left ((C.a00_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h01 := hasDerivAt_shift_left ((C.a01_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h02 := hasDerivAt_shift_left ((C.a02_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h11 := hasDerivAt_shift_left ((C.a11_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h12 := hasDerivAt_shift_left ((C.a12_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h22 := hasDerivAt_shift_left ((C.a22_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have hu : HasDerivAt (fun t : ℝ => z.1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.1
  have hu2 : HasDerivAt (fun t : ℝ => (z.1 + t) ^ 2) (2 * z.1) 0 := by
    have h := hu.mul hu
    convert h using 1
    · funext t; simp [pow_two]
    · ring
  fin_cases i <;> fin_cases j
  · have h := hu2.mul h00
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]; ring
  · have h := (hu2.mul_const (z.2 ^ 2)).mul h01
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]; ring
  · have h := hu2.mul h02
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]; ring
  · have h := (hu2.mul_const (z.2 ^ 2)).mul h01
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]; ring
  · have h := h11.const_mul (z.2 ^ 2)
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]
  · have h := h12.const_mul (z.2 ^ 2)
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]
  · have h := hu2.mul h02
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]; ring
  · have h := h12.const_mul (z.2 ^ 2)
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]
  · convert h22 using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMu]

private lemma hasDerivAt_M_v {z : Plane} (hz : z ∈ C.box) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => C.M (z.1, z.2 + t) i j)
      (scaledCornerDMv (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
        (partialP 1 C.a00 z) (partialP 1 C.a01 z) (partialP 1 C.a02 z)
        (partialP 1 C.a11 z) (partialP 1 C.a12 z) (partialP 1 C.a22 z) z.1 z.2 i j) 0 := by
  have hmem : z ∈ C.U := C.box_sub hz
  have h00 := hasDerivAt_shift_right ((C.a00_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h01 := hasDerivAt_shift_right ((C.a01_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h02 := hasDerivAt_shift_right ((C.a02_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h11 := hasDerivAt_shift_right ((C.a11_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h12 := hasDerivAt_shift_right ((C.a12_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have h22 := hasDerivAt_shift_right ((C.a22_sm.contDiffAt (C.U_open.mem_nhds hmem)).differentiableAt (by norm_num))
  have hv : HasDerivAt (fun t : ℝ => z.2 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.2
  have hv2 : HasDerivAt (fun t : ℝ => (z.2 + t) ^ 2) (2 * z.2) 0 := by
    have h := hv.mul hv
    convert h using 1
    · funext t; simp [pow_two]
    · ring
  fin_cases i <;> fin_cases j
  · have h := h00.const_mul (z.1 ^ 2)
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]
  · have h := (hv2.const_mul (z.1 ^ 2)).mul h01
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]; ring
  · have h := h02.const_mul (z.1 ^ 2)
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]
  · have h := (hv2.const_mul (z.1 ^ 2)).mul h01
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]; ring
  · have h := hv2.mul h11
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]; ring
  · have h := hv2.mul h12
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]; ring
  · have h := h02.const_mul (z.1 ^ 2)
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]
  · have h := hv2.mul h12
    convert h using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]; ring
  · convert h22 using 1
    · funext t; simp [M, scaledCornerMat]
    · simp [scaledCornerDMv]

private def mat3Eval (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by
      rw [one_mul, Real.norm_eq_abs, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp only [Real.rpow_two]
      have hle : |A i j| ^ 2 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖A a b‖ ^ 2 := by
        have h1 : |A i j| ^ 2 ≤ ∑ b : Fin 3, ‖A i b‖ ^ 2 := by
          simpa [Real.norm_eq_abs] using
            Finset.single_le_sum (f := fun b : Fin 3 => ‖A i b‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : (∑ b : Fin 3, ‖A i b‖ ^ 2) ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖A a b‖ ^ 2 :=
          Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, ‖A a b‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact le_trans h1 h2
      exact (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr hle)

private lemma exists_frobenius_bound_of_continuousOn_entries {K : Set Plane} (hK : IsCompact K)
    {F : Plane → Mat} (hF : ∀ i j : Fin 3, ContinuousOn (fun z => F z i j) K) :
    ∃ M : ℝ, ∀ z ∈ K, ‖F z‖ ≤ M := by
  have hex : ∀ p : Fin 3 × Fin 3, ∃ m : ℝ, ∀ z ∈ K, ‖F z p.1 p.2‖ ≤ m :=
    fun p => hK.exists_bound_of_continuousOn (hF p.1 p.2)
  choose mOf hmOf using hex
  let B : ℝ := ∑ p : Fin 3 × Fin 3, max (mOf p) 0
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun p _ => le_max_right _ _
  refine ⟨3 * B, fun z hz => ?_⟩
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  have hle_entry : ∀ i j : Fin 3, ‖F z i j‖ ≤ B := fun i j =>
    le_trans (hmOf (i, j) z hz)
      (le_trans (le_max_left _ _) (Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 => max (mOf p) 0)
        (fun p _ => le_max_right _ _) (Finset.mem_univ (i, j))))
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖F z i j‖ ^ 2 ≤ (3 * B) ^ 2 := by
    have h1 : ∀ i : Fin 3, ∑ j : Fin 3, ‖F z i j‖ ^ 2 ≤ 3 * B ^ 2 := fun i => by
      have hterm : ∀ j : Fin 3, ‖F z i j‖ ^ 2 ≤ B ^ 2 := fun j =>
        sq_le_sq' (by linarith [norm_nonneg (F z i j), hle_entry i j]) (hle_entry i j)
      calc ∑ j : Fin 3, ‖F z i j‖ ^ 2 ≤ ∑ _j : Fin 3, B ^ 2 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = 3 * B ^ 2 := by simp
    calc ∑ i : Fin 3, ∑ j : Fin 3, ‖F z i j‖ ^ 2 ≤ ∑ _i : Fin 3, 3 * B ^ 2 :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = (3 * B) ^ 2 := by simp; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

private lemma contOn_box_of_sm {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f C.U) :
    ContinuousOn f C.box :=
  fun _ hz => (hf.contDiffAt (C.U_open.mem_nhds (C.box_sub hz))).continuousAt.continuousWithinAt

private lemma contOn_box_partialP {a : Fin 2} {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f C.U) :
    ContinuousOn (partialP a f) C.box := by
  intro z hz
  have hfd : ContinuousAt (fderiv ℝ f) z :=
    ((hf.contDiffAt (C.U_open.mem_nhds (C.box_sub hz))).fderiv_right (m := 1) (by norm_num)).continuousAt
  exact (((ContinuousLinearMap.apply ℝ ℝ (dir a)).continuous.continuousAt).comp hfd).continuousWithinAt

private lemma CAdj_contOn_box (i j : Fin 3) :
    ContinuousOn (fun z =>
      scaledCornerCAdj (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2 i j) C.box := by
  have ha00 := C.contOn_box_of_sm C.a00_sm; have ha01 := C.contOn_box_of_sm C.a01_sm
  have ha02 := C.contOn_box_of_sm C.a02_sm; have ha11 := C.contOn_box_of_sm C.a11_sm
  have ha12 := C.contOn_box_of_sm C.a12_sm; have ha22 := C.contOn_box_of_sm C.a22_sm
  fin_cases i <;> fin_cases j <;> simp only [scaledCornerCAdj, Matrix.of_apply] <;> fun_prop

private lemma Bu_contOn_box (i j : Fin 3) :
    ContinuousOn (fun z =>
      scaledCornerBu (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
        (partialP 0 C.a00 z) (partialP 0 C.a01 z) (partialP 0 C.a02 z)
        (partialP 0 C.a11 z) (partialP 0 C.a12 z) (partialP 0 C.a22 z) z.1 z.2 i j) C.box := by
  have ha00 := C.contOn_box_of_sm C.a00_sm; have ha01 := C.contOn_box_of_sm C.a01_sm
  have ha02 := C.contOn_box_of_sm C.a02_sm; have ha11 := C.contOn_box_of_sm C.a11_sm
  have ha12 := C.contOn_box_of_sm C.a12_sm; have ha22 := C.contOn_box_of_sm C.a22_sm
  have hd00 := C.contOn_box_partialP (a := 0) C.a00_sm; have hd01 := C.contOn_box_partialP (a := 0) C.a01_sm
  have hd02 := C.contOn_box_partialP (a := 0) C.a02_sm; have hd11 := C.contOn_box_partialP (a := 0) C.a11_sm
  have hd12 := C.contOn_box_partialP (a := 0) C.a12_sm; have hd22 := C.contOn_box_partialP (a := 0) C.a22_sm
  fin_cases i <;> fin_cases j <;> simp only [scaledCornerBu, Matrix.of_apply] <;> fun_prop

private lemma Bv_contOn_box (i j : Fin 3) :
    ContinuousOn (fun z =>
      scaledCornerBv (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
        (partialP 1 C.a00 z) (partialP 1 C.a01 z) (partialP 1 C.a02 z)
        (partialP 1 C.a11 z) (partialP 1 C.a12 z) (partialP 1 C.a22 z) z.1 z.2 i j) C.box := by
  have ha00 := C.contOn_box_of_sm C.a00_sm; have ha01 := C.contOn_box_of_sm C.a01_sm
  have ha02 := C.contOn_box_of_sm C.a02_sm; have ha11 := C.contOn_box_of_sm C.a11_sm
  have ha12 := C.contOn_box_of_sm C.a12_sm; have ha22 := C.contOn_box_of_sm C.a22_sm
  have hd00 := C.contOn_box_partialP (a := 1) C.a00_sm; have hd01 := C.contOn_box_partialP (a := 1) C.a01_sm
  have hd02 := C.contOn_box_partialP (a := 1) C.a02_sm; have hd11 := C.contOn_box_partialP (a := 1) C.a11_sm
  have hd12 := C.contOn_box_partialP (a := 1) C.a12_sm; have hd22 := C.contOn_box_partialP (a := 1) C.a22_sm
  fin_cases i <;> fin_cases j <;> simp only [scaledCornerBv, Matrix.of_apply] <;> fun_prop

include C in
/-- Uniform norm bound on the logarithmic currents `(w.U, w.V)` on a small open half-disk
`{0 < p.1, rad x0 p < r_loc}` around `(0, x0)`. -/
theorem halfDisk_currentBound
    (hgram : ∀ q : Plane, 0 < q.1 → HasFDerivAt w.g
      (jet (q.1⁻¹ • (w.U q * w.g q)) (q.1⁻¹ • (w.V q * w.g q))) q) :
    ∃ r_loc M_loc : ℝ, 0 < r_loc ∧
      ∀ p : Plane, 0 < p.1 → rad x0 p < r_loc →
        ‖w.U p‖ ≤ M_loc ∧ ‖w.V p‖ ≤ M_loc := by
  obtain ⟨δ', r_loc, c_rad, c_J, hδ'_pos, hδ'_le, hr_loc, _, hc_J, _, hjac_lb, hcover⟩ :=
    C.halfDisk_subset_image
  let K : Set Plane := Icc 0 δ' ×ˢ Icc 0 δ'
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub_box : K ⊆ C.box := fun z hz =>
    ⟨⟨hz.1.1, le_trans hz.1.2 hδ'_le⟩, ⟨hz.2.1, le_trans hz.2.2 hδ'_le⟩⟩
  have hO_sub_openBox : Ioo 0 δ' ×ˢ Ioo 0 δ' ⊆ C.openBox := fun z hz =>
    ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 hδ'_le⟩, ⟨hz.2.1, lt_of_lt_of_le hz.2.2 hδ'_le⟩⟩
  -- Define continuous matrix functions `R_u, R_v` on `K` representing `u * dMu * M⁻¹` and `v * dMv * M⁻¹`
  let Ru : Plane → Mat := fun z =>
    C.Pᵀ * ((C.D_in z)⁻¹ • (scaledCornerBu (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
      (partialP 0 C.a00 z) (partialP 0 C.a01 z) (partialP 0 C.a02 z)
      (partialP 0 C.a11 z) (partialP 0 C.a12 z) (partialP 0 C.a22 z) z.1 z.2 *
      scaledCornerCAdj (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2)) * (C.Pᵀ)⁻¹
  let Rv : Plane → Mat := fun z =>
    C.Pᵀ * ((C.D_in z)⁻¹ • (scaledCornerBv (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
      (partialP 1 C.a00 z) (partialP 1 C.a01 z) (partialP 1 C.a02 z)
      (partialP 1 C.a11 z) (partialP 1 C.a12 z) (partialP 1 C.a22 z) z.1 z.2 *
      scaledCornerCAdj (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2)) * (C.Pᵀ)⁻¹
  have hD_inv_cont : ContinuousOn (fun z => (C.D_in z)⁻¹) K :=
    (C.D_in_contDiffOn.continuousOn.mono (fun z hz => C.box_sub (hK_sub_box hz))).inv₀
      (fun z hz => (C.innerDet_neg z (hK_sub_box hz)).ne)
  have hCAdj_cont : ∀ i j : Fin 3, ContinuousOn (fun z =>
      scaledCornerCAdj (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2 i j) K :=
    fun i j => (C.CAdj_contOn_box i j).mono hK_sub_box
  have hBu_cont : ∀ i j : Fin 3, ContinuousOn (fun z =>
      scaledCornerBu (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
        (partialP 0 C.a00 z) (partialP 0 C.a01 z) (partialP 0 C.a02 z)
        (partialP 0 C.a11 z) (partialP 0 C.a12 z) (partialP 0 C.a22 z) z.1 z.2 i j) K :=
    fun i j => (C.Bu_contOn_box i j).mono hK_sub_box
  have hBv_cont : ∀ i j : Fin 3, ContinuousOn (fun z =>
      scaledCornerBv (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
        (partialP 1 C.a00 z) (partialP 1 C.a01 z) (partialP 1 C.a02 z)
        (partialP 1 C.a11 z) (partialP 1 C.a12 z) (partialP 1 C.a22 z) z.1 z.2 i j) K :=
    fun i j => (C.Bv_contOn_box i j).mono hK_sub_box
  have hmul_cont : ∀ {F G : Plane → Mat},
      (∀ i j, ContinuousOn (fun z => F z i j) K) →
      (∀ i j, ContinuousOn (fun z => G z i j) K) →
      ∀ i j, ContinuousOn (fun z => (F z * G z) i j) K := fun {F G} hF hG i j => by
    have h : (fun z => (F z * G z) i j) = fun z => ∑ k : Fin 3, F z i k * G z k j := by
      funext z; simp [Matrix.mul_apply]
    rw [h]
    exact continuousOn_finsetSum _ fun k _ => (hF i k).mul (hG k j)
  have hRu_cont : ∀ i j : Fin 3, ContinuousOn (fun z => Ru z i j) K := by
    have hprod := hmul_cont hBu_cont hCAdj_cont
    have hsc : ∀ i j, ContinuousOn (fun z => ((C.D_in z)⁻¹ • (scaledCornerBu (C.a00 z) (C.a01 z) (C.a02 z)
        (C.a11 z) (C.a12 z) (C.a22 z) (partialP 0 C.a00 z) (partialP 0 C.a01 z) (partialP 0 C.a02 z)
        (partialP 0 C.a11 z) (partialP 0 C.a12 z) (partialP 0 C.a22 z) z.1 z.2 *
        scaledCornerCAdj (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2)) i j) K :=
      fun i j => hD_inv_cont.mul (hprod i j)
    exact hmul_cont (hmul_cont (fun _ _ => continuousOn_const) hsc) (fun _ _ => continuousOn_const)
  have hRv_cont : ∀ i j : Fin 3, ContinuousOn (fun z => Rv z i j) K := by
    have hprod := hmul_cont hBv_cont hCAdj_cont
    have hsc : ∀ i j, ContinuousOn (fun z => ((C.D_in z)⁻¹ • (scaledCornerBv (C.a00 z) (C.a01 z) (C.a02 z)
        (C.a11 z) (C.a12 z) (C.a22 z) (partialP 1 C.a00 z) (partialP 1 C.a01 z) (partialP 1 C.a02 z)
        (partialP 1 C.a11 z) (partialP 1 C.a12 z) (partialP 1 C.a22 z) z.1 z.2 *
        scaledCornerCAdj (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z) z.1 z.2)) i j) K :=
      fun i j => hD_inv_cont.mul (hprod i j)
    exact hmul_cont (hmul_cont (fun _ _ => continuousOn_const) hsc) (fun _ _ => continuousOn_const)
  obtain ⟨M_Ru, hM_Ru⟩ := exists_frobenius_bound_of_continuousOn_entries hK_compact hRu_cont
  obtain ⟨M_Rv, hM_Rv⟩ := exists_frobenius_bound_of_continuousOn_entries hK_compact hRv_cont
  -- Uniform bounds on `hArea`, `∂_a hArea`, and `√(det q) * |q⁻¹ i j|` on `K`
  have hhA_cont : ContinuousOn C.hArea K :=
    fun z hz => (C.hArea_contDiffAt (hK_sub_box hz)).continuousAt.continuousWithinAt
  have hphA0_cont : ContinuousOn (partialP 0 C.hArea) K :=
    fun z hz => (C.partialP_hArea_contAt 0 (hK_sub_box hz)).continuousWithinAt
  have hphA1_cont : ContinuousOn (partialP 1 C.hArea) K :=
    fun z hz => (C.partialP_hArea_contAt 1 (hK_sub_box hz)).continuousWithinAt
  obtain ⟨M_hA, hM_hA⟩ := hK_compact.exists_bound_of_continuousOn hhA_cont
  obtain ⟨M_dh0, hM_dh0⟩ := hK_compact.exists_bound_of_continuousOn hphA0_cont
  obtain ⟨M_dh1, hM_dh1⟩ := hK_compact.exists_bound_of_continuousOn hphA1_cont
  have hqinv_cont : ∀ i j : Fin 2, ContinuousOn (fun z => Real.sqrt (C.q z).det * (C.q z)⁻¹ i j) K := by
    intro i j z hz
    have hbox_z := hK_sub_box hz
    have hdet_ne : (C.q z).det ≠ 0 := (C.q_posDef z hbox_z).det_ne_zero
    have hsqrt : ContinuousAt (fun w => Real.sqrt (C.q w).det) z :=
      Real.continuous_sqrt.continuousAt.comp (C.q_det_contAt hbox_z)
    have hinv : ContinuousAt (fun w => (C.q w)⁻¹ i j) z := by
      have hfun : (fun w => (C.q w)⁻¹ i j) = fun w =>
          ((Matrix.adjugate (C.q w)) i j) / (C.q w).det := by
        funext w; simp [Matrix.inv_def, Matrix.smul_apply, div_eq_inv_mul]
      rw [hfun]
      have hadj : ContinuousAt (fun w => (Matrix.adjugate (C.q w)) i j) z := by
        fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
        · exact C.q_contAt 1 1 hbox_z
        · exact (C.q_contAt 0 1 hbox_z).neg
        · exact (C.q_contAt 1 0 hbox_z).neg
        · exact C.q_contAt 0 0 hbox_z
      exact hadj.div (C.q_det_contAt hbox_z) hdet_ne
    exact (hsqrt.mul hinv).continuousWithinAt
  obtain ⟨M_q00, hM_q00⟩ := hK_compact.exists_bound_of_continuousOn (hqinv_cont 0 0)
  obtain ⟨M_q01, hM_q01⟩ := hK_compact.exists_bound_of_continuousOn (hqinv_cont 0 1)
  obtain ⟨M_q10, hM_q10⟩ := hK_compact.exists_bound_of_continuousOn (hqinv_cont 1 0)
  obtain ⟨M_q11, hM_q11⟩ := hK_compact.exists_bound_of_continuousOn (hqinv_cont 1 1)
  -- Explicit nonneg constants
  set A_h := max M_hA 0
  set A_dy := max M_hA 0 + δ' * max M_dh0 (max M_dh1 0)
  set A_q := max (max M_q00 M_q01) (max M_q10 (max M_q11 0))
  set A_R := max M_Ru (max M_Rv 0)
  have hA_h_nn : 0 ≤ A_h := le_max_right _ _
  have hA_dy_nn : 0 ≤ A_dy := add_nonneg (le_max_right _ _) (mul_nonneg hδ'_pos.le (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hA_q_nn : 0 ≤ A_q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hA_R_nn : 0 ≤ A_R := le_trans (le_max_right _ _) (le_max_right _ _)
  let M_loc : ℝ := (2 * A_q * A_dy + A_dy) * A_h * A_R * 2 / c_J
  refine ⟨r_loc, M_loc, hr_loc, fun p hp1 hrad => ?_⟩
  obtain ⟨z, hzO, rfl⟩ := hcover p hp1 hrad
  have hz_openBox : z ∈ C.openBox := hO_sub_openBox hzO
  have hzK : z ∈ K := ⟨Ioo_subset_Icc_self hzO.1, Ioo_subset_Icc_self hzO.2⟩
  have hz_box : z ∈ C.box := hK_sub_box hzK
  have hy_pos : 0 < C.y z := C.y_pos hz_openBox
  have hdetM_ne : (C.M z).det ≠ 0 := by
    rw [M, scaledCornerMat_det]
    have hD_ne : C.D_in z ≠ 0 := (C.innerDet_neg z hz_box).ne
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hzO.1.1.ne') (pow_ne_zero 2 hzO.2.1.ne')) hD_ne
  have hdetPT_ne : C.Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact C.P_det_ne
  -- Differentiate `w.g (C.Φ (z.1 + t, z.2)) = C.Pᵀ * C.M (z.1 + t, z.2) * C.P` at `t = 0`
  have heq_u : (partialP 0 C.y z) • w.U (C.Φ z) + (partialP 0 C.x z) • w.V (C.Φ z) =
      (z.2 * C.hArea z) • Ru z := by
    have hΦ_u : HasDerivAt (fun t : ℝ => C.Φ (z.1 + t, z.2))
        (partialP 0 C.y z, partialP 0 C.x z) 0 :=
      (hasDerivAt_shift_left ((C.y_contDiffAt hz_box).differentiableAt (by norm_num))).prodMk
        (hasDerivAt_shift_left (C.x_diff z hz_openBox))
    have hwg_u : HasDerivAt (fun t : ℝ => w.g (C.Φ (z.1 + t, z.2)))
        (((C.y z)⁻¹ * partialP 0 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
          ((C.y z)⁻¹ * partialP 0 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z))) 0 := by
      have hgram' : HasFDerivAt w.g
          (jet ((C.y z)⁻¹ • (w.U (C.Φ z) * w.g (C.Φ z)))
               ((C.y z)⁻¹ • (w.V (C.Φ z) * w.g (C.Φ z)))) (C.Φ (z.1 + 0, z.2)) := by
        simpa [Φ] using hgram (C.Φ z) hy_pos
      have hfd := hgram'.comp_hasDerivAt (0 : ℝ) hΦ_u
      have hjet : jet ((C.y z)⁻¹ • (w.U (C.Φ z) * w.g (C.Φ z)))
            ((C.y z)⁻¹ • (w.V (C.Φ z) * w.g (C.Φ z))) (partialP 0 C.y z, partialP 0 C.x z) =
          ((C.y z)⁻¹ * partialP 0 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
            ((C.y z)⁻¹ * partialP 0 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z)) := by
        simp [jet, smul_smul, mul_comm]
      rw [← hjet]
      exact hfd
    have hopen_O : IsOpen C.openBox := isOpen_Ioo.prod isOpen_Ioo
    have hev_u : (fun t : ℝ => w.g (C.Φ (z.1 + t, z.2))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => C.Pᵀ * C.M (z.1 + t, z.2) * C.P) := by
      have hcont : ContinuousAt (fun t : ℝ => (z.1 + t, z.2)) 0 :=
        (continuousAt_const.add continuousAt_id).prodMk continuousAt_const
      filter_upwards [hcont.preimage_mem_nhds (hopen_O.mem_nhds (by simpa using hz_openBox))] with t ht
      exact C.gram_eq_Φ ht
    let dMu : Mat := scaledCornerDMu (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
      (partialP 0 C.a00 z) (partialP 0 C.a01 z) (partialP 0 C.a02 z)
      (partialP 0 C.a11 z) (partialP 0 C.a12 z) (partialP 0 C.a22 z) z.1 z.2
    have hmat_eq : ((C.y z)⁻¹ * partialP 0 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
        ((C.y z)⁻¹ * partialP 0 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z)) =
        C.Pᵀ * dMu * C.P := by
      ext i j
      have hL : HasDerivAt (fun t : ℝ => w.g (C.Φ (z.1 + t, z.2)) i j)
          ((((C.y z)⁻¹ * partialP 0 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
            ((C.y z)⁻¹ * partialP 0 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z))) i j) 0 := by
        exact (mat3Eval i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hwg_u
      have hR : HasDerivAt (fun t : ℝ => (C.Pᵀ * C.M (z.1 + t, z.2) * C.P) i j)
          ((C.Pᵀ * dMu * C.P) i j) 0 := by
        have hsum : (fun t : ℝ => (C.Pᵀ * C.M (z.1 + t, z.2) * C.P) i j) =
            fun t => ∑ k : Fin 3, ∑ l : Fin 3, C.Pᵀ i k * C.M (z.1 + t, z.2) k l * C.P l j := by
          funext t
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        have hsum_d : (C.Pᵀ * dMu * C.P) i j =
            ∑ k : Fin 3, ∑ l : Fin 3, C.Pᵀ i k * dMu k l * C.P l j := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hsum, hsum_d]
        exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
          ((C.hasDerivAt_M_u hz_box k l).const_mul (C.Pᵀ i k)).mul_const (C.P l j)
      have hev_ij : (fun t : ℝ => w.g (C.Φ (z.1 + t, z.2)) i j) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ => (C.Pᵀ * C.M (z.1 + t, z.2) * C.P) i j) :=
        hev_u.mono fun t ht => congrFun (congrFun ht i) j
      exact hL.unique (hR.congr_of_eventuallyEq hev_ij)
    have hwg_eq : w.g (C.Φ z) = C.Pᵀ * C.M z * C.P := by
      exact C.gram_eq_Φ hz_openBox
    set Qinv : Mat := C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹
    have hmul_inv : (w.g (C.Φ z)) * Qinv = 1 := by
      rw [hwg_eq]
      dsimp only [Qinv]
      have hP_inv : C.P * C.P⁻¹ = 1 := Matrix.mul_nonsing_inv C.P (isUnit_iff_ne_zero.mpr C.P_det_ne)
      have hM_inv : C.M z * (C.M z)⁻¹ = 1 := Matrix.mul_nonsing_inv (C.M z) (isUnit_iff_ne_zero.mpr hdetM_ne)
      have hPT_inv : C.Pᵀ * (C.Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv C.Pᵀ (isUnit_iff_ne_zero.mpr hdetPT_ne)
      calc C.Pᵀ * C.M z * C.P * (C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹)
          = C.Pᵀ * C.M z * (C.P * C.P⁻¹) * (C.M z)⁻¹ * (C.Pᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C.Pᵀ * (C.M z * (C.M z)⁻¹) * (C.Pᵀ)⁻¹ := by rw [hP_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = C.Pᵀ * (C.Pᵀ)⁻¹ := by rw [hM_inv, Matrix.mul_one]
        _ = 1 := hPT_inv
    have hstep := congrArg (fun X => (C.y z) • (X * Qinv)) hmat_eq
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hmul_inv, Matrix.mul_one, Matrix.mul_one, smul_add, smul_smul, smul_smul] at hstep
    have hc0 : C.y z * ((C.y z)⁻¹ * partialP 0 C.y z) = partialP 0 C.y z := by
      field_simp [hy_pos.ne']
    have hc1 : C.y z * ((C.y z)⁻¹ * partialP 0 C.x z) = partialP 0 C.x z := by
      field_simp [hy_pos.ne']
    rw [hc0, hc1] at hstep
    rw [hstep]
    have hP_inv : C.P * C.P⁻¹ = 1 := Matrix.mul_nonsing_inv C.P (isUnit_iff_ne_zero.mpr C.P_det_ne)
    have hcancel : (C.Pᵀ * dMu * C.P) * (C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹) =
        C.Pᵀ * (dMu * (C.M z)⁻¹) * (C.Pᵀ)⁻¹ := by
      calc (C.Pᵀ * dMu * C.P) * (C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹)
          = C.Pᵀ * dMu * (C.P * C.P⁻¹) * (C.M z)⁻¹ * (C.Pᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C.Pᵀ * (dMu * (C.M z)⁻¹) * (C.Pᵀ)⁻¹ := by rw [hP_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hcancel]
    have halg := scaledCorner_u_dMu_mul_inv (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
      (partialP 0 C.a00 z) (partialP 0 C.a01 z) (partialP 0 C.a02 z)
      (partialP 0 C.a11 z) (partialP 0 C.a12 z) (partialP 0 C.a22 z)
      z.1 z.2 hzO.1.1.ne' hzO.2.1.ne' (C.innerDet_neg z hz_box).ne
    change C.y z • (C.Pᵀ * (dMu * (C.M z)⁻¹) * (C.Pᵀ)⁻¹) = (z.2 * C.hArea z) • Ru z
    have hy_fac : C.y z = (z.2 * C.hArea z) * z.1 := by unfold y; ring
    rw [hy_fac, mul_smul]
    congr 1
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    dsimp only [dMu, M, Ru, D_in]
    rw [halg]
  -- Differentiate `w.g (C.Φ (z.1, z.2 + t)) = C.Pᵀ * C.M (z.1, z.2 + t) * C.P` at `t = 0`
  have heq_v : (partialP 1 C.y z) • w.U (C.Φ z) + (partialP 1 C.x z) • w.V (C.Φ z) =
      (z.1 * C.hArea z) • Rv z := by
    have hΦ_v : HasDerivAt (fun t : ℝ => C.Φ (z.1, z.2 + t))
        (partialP 1 C.y z, partialP 1 C.x z) 0 :=
      (hasDerivAt_shift_right ((C.y_contDiffAt hz_box).differentiableAt (by norm_num))).prodMk
        (hasDerivAt_shift_right (C.x_diff z hz_openBox))
    have hwg_v : HasDerivAt (fun t : ℝ => w.g (C.Φ (z.1, z.2 + t)))
        (((C.y z)⁻¹ * partialP 1 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
          ((C.y z)⁻¹ * partialP 1 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z))) 0 := by
      have hgram' : HasFDerivAt w.g
          (jet ((C.y z)⁻¹ • (w.U (C.Φ z) * w.g (C.Φ z)))
               ((C.y z)⁻¹ • (w.V (C.Φ z) * w.g (C.Φ z)))) (C.Φ (z.1, z.2 + 0)) := by
        simpa [Φ] using hgram (C.Φ z) hy_pos
      have hfd := hgram'.comp_hasDerivAt (0 : ℝ) hΦ_v
      have hjet : jet ((C.y z)⁻¹ • (w.U (C.Φ z) * w.g (C.Φ z)))
            ((C.y z)⁻¹ • (w.V (C.Φ z) * w.g (C.Φ z))) (partialP 1 C.y z, partialP 1 C.x z) =
          ((C.y z)⁻¹ * partialP 1 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
            ((C.y z)⁻¹ * partialP 1 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z)) := by
        simp [jet, smul_smul, mul_comm]
      rw [← hjet]
      exact hfd
    have hopen_O : IsOpen C.openBox := isOpen_Ioo.prod isOpen_Ioo
    have hev_v : (fun t : ℝ => w.g (C.Φ (z.1, z.2 + t))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => C.Pᵀ * C.M (z.1, z.2 + t) * C.P) := by
      have hcont : ContinuousAt (fun t : ℝ => (z.1, z.2 + t)) 0 :=
        continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
      filter_upwards [hcont.preimage_mem_nhds (hopen_O.mem_nhds (by simpa using hz_openBox))] with t ht
      exact C.gram_eq_Φ ht
    let dMv : Mat := scaledCornerDMv (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
      (partialP 1 C.a00 z) (partialP 1 C.a01 z) (partialP 1 C.a02 z)
      (partialP 1 C.a11 z) (partialP 1 C.a12 z) (partialP 1 C.a22 z) z.1 z.2
    have hmat_eq : ((C.y z)⁻¹ * partialP 1 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
        ((C.y z)⁻¹ * partialP 1 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z)) =
        C.Pᵀ * dMv * C.P := by
      ext i j
      have hL : HasDerivAt (fun t : ℝ => w.g (C.Φ (z.1, z.2 + t)) i j)
          ((((C.y z)⁻¹ * partialP 1 C.y z) • (w.U (C.Φ z) * w.g (C.Φ z)) +
            ((C.y z)⁻¹ * partialP 1 C.x z) • (w.V (C.Φ z) * w.g (C.Φ z))) i j) 0 := by
        exact (mat3Eval i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hwg_v
      have hR : HasDerivAt (fun t : ℝ => (C.Pᵀ * C.M (z.1, z.2 + t) * C.P) i j)
          ((C.Pᵀ * dMv * C.P) i j) 0 := by
        have hsum : (fun t : ℝ => (C.Pᵀ * C.M (z.1, z.2 + t) * C.P) i j) =
            fun t => ∑ k : Fin 3, ∑ l : Fin 3, C.Pᵀ i k * C.M (z.1, z.2 + t) k l * C.P l j := by
          funext t
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        have hsum_d : (C.Pᵀ * dMv * C.P) i j =
            ∑ k : Fin 3, ∑ l : Fin 3, C.Pᵀ i k * dMv k l * C.P l j := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hsum, hsum_d]
        exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
          ((C.hasDerivAt_M_v hz_box k l).const_mul (C.Pᵀ i k)).mul_const (C.P l j)
      have hev_ij : (fun t : ℝ => w.g (C.Φ (z.1, z.2 + t)) i j) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ => (C.Pᵀ * C.M (z.1, z.2 + t) * C.P) i j) :=
        hev_v.mono fun t ht => congrFun (congrFun ht i) j
      exact hL.unique (hR.congr_of_eventuallyEq hev_ij)
    have hwg_eq : w.g (C.Φ z) = C.Pᵀ * C.M z * C.P := by
      exact C.gram_eq_Φ hz_openBox
    set Qinv : Mat := C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹
    have hmul_inv : (w.g (C.Φ z)) * Qinv = 1 := by
      rw [hwg_eq]
      dsimp only [Qinv]
      have hP_inv : C.P * C.P⁻¹ = 1 := Matrix.mul_nonsing_inv C.P (isUnit_iff_ne_zero.mpr C.P_det_ne)
      have hM_inv : C.M z * (C.M z)⁻¹ = 1 := Matrix.mul_nonsing_inv (C.M z) (isUnit_iff_ne_zero.mpr hdetM_ne)
      have hPT_inv : C.Pᵀ * (C.Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv C.Pᵀ (isUnit_iff_ne_zero.mpr hdetPT_ne)
      calc C.Pᵀ * C.M z * C.P * (C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹)
          = C.Pᵀ * C.M z * (C.P * C.P⁻¹) * (C.M z)⁻¹ * (C.Pᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C.Pᵀ * (C.M z * (C.M z)⁻¹) * (C.Pᵀ)⁻¹ := by rw [hP_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = C.Pᵀ * (C.Pᵀ)⁻¹ := by rw [hM_inv, Matrix.mul_one]
        _ = 1 := hPT_inv
    have hstep := congrArg (fun X => (C.y z) • (X * Qinv)) hmat_eq
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hmul_inv, Matrix.mul_one, Matrix.mul_one, smul_add, smul_smul, smul_smul] at hstep
    have hc0 : C.y z * ((C.y z)⁻¹ * partialP 1 C.y z) = partialP 1 C.y z := by
      field_simp [hy_pos.ne']
    have hc1 : C.y z * ((C.y z)⁻¹ * partialP 1 C.x z) = partialP 1 C.x z := by
      field_simp [hy_pos.ne']
    rw [hc0, hc1] at hstep
    rw [hstep]
    have hP_inv : C.P * C.P⁻¹ = 1 := Matrix.mul_nonsing_inv C.P (isUnit_iff_ne_zero.mpr C.P_det_ne)
    have hcancel : (C.Pᵀ * dMv * C.P) * (C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹) =
        C.Pᵀ * (dMv * (C.M z)⁻¹) * (C.Pᵀ)⁻¹ := by
      calc (C.Pᵀ * dMv * C.P) * (C.P⁻¹ * (C.M z)⁻¹ * (C.Pᵀ)⁻¹)
          = C.Pᵀ * dMv * (C.P * C.P⁻¹) * (C.M z)⁻¹ * (C.Pᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C.Pᵀ * (dMv * (C.M z)⁻¹) * (C.Pᵀ)⁻¹ := by rw [hP_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hcancel]
    have halg := scaledCorner_v_dMv_mul_inv (C.a00 z) (C.a01 z) (C.a02 z) (C.a11 z) (C.a12 z) (C.a22 z)
      (partialP 1 C.a00 z) (partialP 1 C.a01 z) (partialP 1 C.a02 z)
      (partialP 1 C.a11 z) (partialP 1 C.a12 z) (partialP 1 C.a22 z)
      z.1 z.2 hzO.1.1.ne' hzO.2.1.ne' (C.innerDet_neg z hz_box).ne
    change C.y z • (C.Pᵀ * (dMv * (C.M z)⁻¹) * (C.Pᵀ)⁻¹) = (z.1 * C.hArea z) • Rv z
    have hy_fac : C.y z = (z.1 * C.hArea z) * z.2 := by unfold y; ring
    rw [hy_fac, mul_smul]
    congr 1
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    dsimp only [dMv, M, Rv, D_in]
    rw [halg]
  -- Cramer's rule and uniform `(u² + v²)` cancellation
  set J := weylJacobian C.y C.x z
  have hdetJ_eq : J.det = partialP 0 C.y z * partialP 1 C.x z - partialP 1 C.y z * partialP 0 C.x z := by
    simp [J, weylJacobian, Matrix.det_fin_two]
  have hdetJ_lb : c_J * (z.1 ^ 2 + z.2 ^ 2) ≤ |J.det| := hjac_lb z hzO
  have hsum_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := add_pos (sq_pos_of_pos hzO.1.1) (sq_pos_of_pos hzO.2.1)
  have hdetJ_pos : 0 < |J.det| := lt_of_lt_of_le (mul_pos hc_J hsum_pos) hdetJ_lb
  have hdetJ_ne : J.det ≠ 0 := abs_pos.mp hdetJ_pos
  have hcramerU : J.det • w.U (C.Φ z) =
      (partialP 1 C.x z * (z.2 * C.hArea z)) • Ru z - (partialP 0 C.x z * (z.1 * C.hArea z)) • Rv z := by
    have h1 := congrArg (partialP 1 C.x z • ·) heq_u
    have h2 := congrArg (partialP 0 C.x z • ·) heq_v
    have hsub := congrArg₂ (· - ·) h1 h2
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul] at hsub
    rw [← hsub, hdetJ_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcramerV : J.det • w.V (C.Φ z) =
      -(partialP 1 C.y z * (z.2 * C.hArea z)) • Ru z + (partialP 0 C.y z * (z.1 * C.hArea z)) • Rv z := by
    ext i j
    have hu_ij := congrFun (congrFun heq_u i) j
    have hv_ij := congrFun (congrFun heq_v i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hu_ij hv_ij ⊢
    rw [hdetJ_eq]
    have hlin : (partialP 0 C.y z * partialP 1 C.x z - partialP 1 C.y z * partialP 0 C.x z) * w.V (C.Φ z) i j =
        partialP 0 C.y z * (partialP 1 C.y z * w.U (C.Φ z) i j + partialP 1 C.x z * w.V (C.Φ z) i j) -
        partialP 1 C.y z * (partialP 0 C.y z * w.U (C.Φ z) i j + partialP 0 C.x z * w.V (C.Φ z) i j) := by ring
    rw [hlin, hu_ij, hv_ij]
    ring
  -- Bound `|∂_0 y| ≤ A_dy * v`, `|∂_1 y| ≤ A_dy * u`, `|∂_a x| ≤ A_q * A_dy * (u + v)`
  have hhA_le : |C.hArea z| ≤ A_h := le_trans (by simpa [Real.norm_eq_abs] using hM_hA z hzK) (le_max_left _ _)
  have hhA_nn : 0 ≤ C.hArea z := (C.hArea_pos hz_box).le
  have hhA_le' : C.hArea z ≤ A_h := le_trans (le_abs_self _) hhA_le
  have hdy0_le : |partialP 0 C.y z| ≤ A_dy * z.2 := by
    rw [C.partialP_y_0 hz_box, abs_mul, abs_of_pos hzO.2.1]
    have hdh0 : |partialP 0 C.hArea z| ≤ max M_dh0 (max M_dh1 0) :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_dh0 z hzK) (le_max_left _ _)
    have htri : |C.hArea z + z.1 * partialP 0 C.hArea z| ≤ A_dy := by
      calc |C.hArea z + z.1 * partialP 0 C.hArea z|
          ≤ |C.hArea z| + |z.1 * partialP 0 C.hArea z| := abs_add_le _ _
        _ = |C.hArea z| + z.1 * |partialP 0 C.hArea z| := by rw [abs_mul, abs_of_pos hzO.1.1]
        _ ≤ max M_hA 0 + δ' * max M_dh0 (max M_dh1 0) :=
            add_le_add hhA_le (mul_le_mul hzO.1.2.le hdh0 (abs_nonneg _) hδ'_pos.le)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right htri hzO.2.1.le
  have hdy1_le : |partialP 1 C.y z| ≤ A_dy * z.1 := by
    rw [C.partialP_y_1 hz_box, abs_mul, abs_of_pos hzO.1.1]
    have hdh1 : |partialP 1 C.hArea z| ≤ max M_dh0 (max M_dh1 0) :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_dh1 z hzK) (le_trans (le_max_left _ _) (le_max_right _ _))
    have htri : |C.hArea z + z.2 * partialP 1 C.hArea z| ≤ A_dy := by
      calc |C.hArea z + z.2 * partialP 1 C.hArea z|
          ≤ |C.hArea z| + |z.2 * partialP 1 C.hArea z| := abs_add_le _ _
        _ = |C.hArea z| + z.2 * |partialP 1 C.hArea z| := by rw [abs_mul, abs_of_pos hzO.2.1]
        _ ≤ max M_hA 0 + δ' * max M_dh0 (max M_dh1 0) :=
            add_le_add hhA_le (mul_le_mul hzO.2.2.le hdh1 (abs_nonneg _) hδ'_pos.le)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right htri hzO.1.1.le
  have hdx0_le : |partialP 0 C.x z| ≤ A_q * A_dy * (z.1 + z.2) := by
    have heq := C.hodge_eq z hz_openBox 0
    have heq' : partialP 0 C.x z = C.sgn * hodgeStar C.q C.y z 0 := by rw [C.y_fun_eq] at heq; exact heq
    rw [heq', abs_mul, C.abs_sgn, one_mul, hodgeStar, neg_mul, abs_neg]
    have h10 : |Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 0| ≤ A_q :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_q10 z hzK) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h11 : |Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 1| ≤ A_q :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_q11 z hzK) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    calc |Real.sqrt (C.q z).det * ((C.q z)⁻¹ 1 0 * partialP 0 C.y z + (C.q z)⁻¹ 1 1 * partialP 1 C.y z)|
        = |(Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 0) * partialP 0 C.y z +
            (Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 1) * partialP 1 C.y z| := by congr 1; ring
      _ ≤ |(Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 0) * partialP 0 C.y z| +
            |(Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 1) * partialP 1 C.y z| := abs_add_le _ _
      _ = |Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 0| * |partialP 0 C.y z| +
            |Real.sqrt (C.q z).det * (C.q z)⁻¹ 1 1| * |partialP 1 C.y z| := by
            congr 1 <;> exact abs_mul _ _
      _ ≤ A_q * (A_dy * z.2) + A_q * (A_dy * z.1) :=
            add_le_add (mul_le_mul h10 hdy0_le (abs_nonneg _) hA_q_nn)
              (mul_le_mul h11 hdy1_le (abs_nonneg _) hA_q_nn)
      _ = A_q * A_dy * (z.1 + z.2) := by ring
  have hdx1_le : |partialP 1 C.x z| ≤ A_q * A_dy * (z.1 + z.2) := by
    have heq := C.hodge_eq z hz_openBox 1
    have heq' : partialP 1 C.x z = C.sgn * hodgeStar C.q C.y z 1 := by rw [C.y_fun_eq] at heq; exact heq
    rw [heq', abs_mul, C.abs_sgn, one_mul, hodgeStar]
    have h00 : |Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 0| ≤ A_q :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_q00 z hzK) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h01 : |Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 1| ≤ A_q :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_q01 z hzK) (le_trans (le_max_right _ _) (le_max_left _ _))
    calc |Real.sqrt (C.q z).det * ((C.q z)⁻¹ 0 0 * partialP 0 C.y z + (C.q z)⁻¹ 0 1 * partialP 1 C.y z)|
        = |(Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 0) * partialP 0 C.y z +
            (Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 1) * partialP 1 C.y z| := by congr 1; ring
      _ ≤ |(Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 0) * partialP 0 C.y z| +
            |(Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 1) * partialP 1 C.y z| := abs_add_le _ _
      _ = |Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 0| * |partialP 0 C.y z| +
            |Real.sqrt (C.q z).det * (C.q z)⁻¹ 0 1| * |partialP 1 C.y z| := by
            congr 1 <;> exact abs_mul _ _
      _ ≤ A_q * (A_dy * z.2) + A_q * (A_dy * z.1) :=
            add_le_add (mul_le_mul h00 hdy0_le (abs_nonneg _) hA_q_nn)
              (mul_le_mul h01 hdy1_le (abs_nonneg _) hA_q_nn)
      _ = A_q * A_dy * (z.1 + z.2) := by ring
  have hRu_le : ‖Ru z‖ ≤ A_R := le_trans (hM_Ru z hzK) (le_max_left _ _)
  have hRv_le : ‖Rv z‖ ≤ A_R := le_trans (hM_Rv z hzK) (le_trans (le_max_left _ _) (le_max_right _ _))
  have huv_le : (z.1 + z.2) ^ 2 ≤ 2 * (z.1 ^ 2 + z.2 ^ 2) := by nlinarith [sq_nonneg (z.1 - z.2)]
  have h2uv : 2 * (z.1 * z.2) ≤ z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg (z.1 - z.2)]
  have hz1_nn : 0 ≤ z.1 := hzO.1.1.le
  have hz2_nn : 0 ≤ z.2 := hzO.2.1.le
  have hU_bd : ‖w.U (C.Φ z)‖ ≤ M_loc := by
    have hnorm : |J.det| * ‖w.U (C.Φ z)‖ ≤
        (2 * A_q * A_dy + A_dy) * A_h * A_R * 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      calc |J.det| * ‖w.U (C.Φ z)‖
          = ‖J.det • w.U (C.Φ z)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖(partialP 1 C.x z * (z.2 * C.hArea z)) • Ru z -
              (partialP 0 C.x z * (z.1 * C.hArea z)) • Rv z‖ := by rw [hcramerU]
        _ ≤ ‖(partialP 1 C.x z * (z.2 * C.hArea z)) • Ru z‖ +
              ‖(partialP 0 C.x z * (z.1 * C.hArea z)) • Rv z‖ := norm_sub_le _ _
        _ = |partialP 1 C.x z| * (z.2 * C.hArea z) * ‖Ru z‖ +
              |partialP 0 C.x z| * (z.1 * C.hArea z) * ‖Rv z‖ := by
              simp only [norm_smul, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg hz1_nn, abs_of_nonneg hz2_nn, abs_of_nonneg hhA_nn]
        _ ≤ (A_q * A_dy * (z.1 + z.2)) * (z.2 * A_h) * A_R +
              (A_q * A_dy * (z.1 + z.2)) * (z.1 * A_h) * A_R := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul hdx1_le (mul_le_mul_of_nonneg_left hhA_le' hz2_nn)
                  (mul_nonneg hz2_nn hhA_nn) (by positivity)) hRu_le (norm_nonneg _) (by positivity)
              · exact mul_le_mul (mul_le_mul hdx0_le (mul_le_mul_of_nonneg_left hhA_le' hz1_nn)
                  (mul_nonneg hz1_nn hhA_nn) (by positivity)) hRv_le (norm_nonneg _) (by positivity)
        _ = A_q * A_dy * A_h * A_R * (z.1 + z.2) ^ 2 := by ring
        _ ≤ A_q * A_dy * A_h * A_R * (2 * (z.1 ^ 2 + z.2 ^ 2)) :=
              mul_le_mul_of_nonneg_left huv_le (by positivity)
        _ ≤ (2 * A_q * A_dy + A_dy) * A_h * A_R * 2 * (z.1 ^ 2 + z.2 ^ 2) := by
              have : 0 ≤ (A_q * A_dy + A_dy) * A_h * A_R * 2 * (z.1 ^ 2 + z.2 ^ 2) := by positivity
              linarith
    have hmul_le : (c_J * (z.1 ^ 2 + z.2 ^ 2)) * ‖w.U (C.Φ z)‖ ≤
        ((2 * A_q * A_dy + A_dy) * A_h * A_R * 2) * (z.1 ^ 2 + z.2 ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_right hdetJ_lb (norm_nonneg _)) hnorm
    have hcJ_le : c_J * ‖w.U (C.Φ z)‖ ≤ (2 * A_q * A_dy + A_dy) * A_h * A_R * 2 := by
      have : (c_J * ‖w.U (C.Φ z)‖) * (z.1 ^ 2 + z.2 ^ 2) ≤
          ((2 * A_q * A_dy + A_dy) * A_h * A_R * 2) * (z.1 ^ 2 + z.2 ^ 2) := by linarith
      exact le_of_mul_le_mul_right this hsum_pos
    exact (le_div_iff₀ hc_J).mpr (by linarith)
  have hV_bd : ‖w.V (C.Φ z)‖ ≤ M_loc := by
    have hnorm : |J.det| * ‖w.V (C.Φ z)‖ ≤
        (2 * A_q * A_dy + A_dy) * A_h * A_R * 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      calc |J.det| * ‖w.V (C.Φ z)‖
          = ‖J.det • w.V (C.Φ z)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖-(partialP 1 C.y z * (z.2 * C.hArea z)) • Ru z +
              (partialP 0 C.y z * (z.1 * C.hArea z)) • Rv z‖ := by rw [hcramerV]
        _ ≤ ‖-(partialP 1 C.y z * (z.2 * C.hArea z)) • Ru z‖ +
              ‖(partialP 0 C.y z * (z.1 * C.hArea z)) • Rv z‖ := norm_add_le _ _
        _ = |partialP 1 C.y z| * (z.2 * C.hArea z) * ‖Ru z‖ +
              |partialP 0 C.y z| * (z.1 * C.hArea z) * ‖Rv z‖ := by
              simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul,
                abs_of_nonneg hz1_nn, abs_of_nonneg hz2_nn, abs_of_nonneg hhA_nn]
        _ ≤ (A_dy * z.1) * (z.2 * A_h) * A_R + (A_dy * z.2) * (z.1 * A_h) * A_R := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul hdy1_le (mul_le_mul_of_nonneg_left hhA_le' hz2_nn)
                  (mul_nonneg hz2_nn hhA_nn) (by positivity)) hRu_le (norm_nonneg _) (by positivity)
              · exact mul_le_mul (mul_le_mul hdy0_le (mul_le_mul_of_nonneg_left hhA_le' hz1_nn)
                  (mul_nonneg hz1_nn hhA_nn) (by positivity)) hRv_le (norm_nonneg _) (by positivity)
        _ = A_dy * A_h * A_R * (2 * (z.1 * z.2)) := by ring
        _ ≤ A_dy * A_h * A_R * (z.1 ^ 2 + z.2 ^ 2) :=
              mul_le_mul_of_nonneg_left h2uv (by positivity)
        _ ≤ (2 * A_q * A_dy + A_dy) * A_h * A_R * 2 * (z.1 ^ 2 + z.2 ^ 2) := by
              have : 0 ≤ (4 * A_q * A_dy + A_dy) * A_h * A_R * (z.1 ^ 2 + z.2 ^ 2) := by positivity
              linarith
    have hmul_le : (c_J * (z.1 ^ 2 + z.2 ^ 2)) * ‖w.V (C.Φ z)‖ ≤
        ((2 * A_q * A_dy + A_dy) * A_h * A_R * 2) * (z.1 ^ 2 + z.2 ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_right hdetJ_lb (norm_nonneg _)) hnorm
    have hcJ_le : c_J * ‖w.V (C.Φ z)‖ ≤ (2 * A_q * A_dy + A_dy) * A_h * A_R * 2 := by
      have : (c_J * ‖w.V (C.Φ z)‖) * (z.1 ^ 2 + z.2 ^ 2) ≤
          ((2 * A_q * A_dy + A_dy) * A_h * A_R * 2) * (z.1 ^ 2 + z.2 ^ 2) := by linarith
      exact le_of_mul_le_mul_right this hsum_pos
    exact (le_div_iff₀ hc_J).mpr (by linarith)
  exact ⟨hU_bd, hV_bd⟩

/-! ### 2.4 Boundary Metric Matching and Axis Continuity at `(0, x0)` -/

lemma M_contOn_box : ContinuousOn C.M C.box := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j => ?_
  change Continuous (C.box.domRestrict (fun z => C.M z i j))
  rw [← continuousOn_iff_continuous_domRestrict]
  have hcont : ∀ (f : Plane → ℝ), ContDiffOn ℝ 2 f C.U → ContinuousOn f C.box := fun f hf z hz =>
    (hf.contDiffAt (C.U_open.mem_nhds (C.box_sub hz))).continuousAt.continuousWithinAt
  have ha00 := hcont C.a00 C.a00_sm; have ha01 := hcont C.a01 C.a01_sm
  have ha02 := hcont C.a02 C.a02_sm; have ha11 := hcont C.a11 C.a11_sm
  have ha12 := hcont C.a12 C.a12_sm; have ha22 := hcont C.a22 C.a22_sm
  fin_cases i <;> fin_cases j <;> simp only [M, scaledCornerMat, Matrix.of_apply] <;> fun_prop

/-- Along the `u = 0` boundary ray, if `w.g` is continuous at `(0, C.x (0, v))`, then
`w.g (0, C.x (0, v)) = C.Pᵀ * C.M (0, v) * C.P`. -/
theorem axis_metric_on_u_zero {v : ℝ} (hv : v ∈ Ioo 0 C.δ)
    (hcont : ContinuousAt w.g (0, C.x (0, v))) :
    w.g (0, C.x (0, v)) = C.Pᵀ * C.M (0, v) * C.P := by
  have hmem0 : ((0, v) : Plane) ∈ C.box := ⟨⟨le_rfl, C.δ_pos.le⟩, Ioo_subset_Icc_self hv⟩
  have htend_z : Tendsto (fun t : ℝ => ((t, v) : Plane)) (𝓝[>] 0) (𝓝 (0, v)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
  have htend_box : Tendsto (fun t : ℝ => ((t, v) : Plane)) (𝓝[>] 0) (𝓝[C.box] (0, v)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_z ?_
    filter_upwards [Ioo_mem_nhdsGT C.δ_pos] with t ht
    exact ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hv⟩
  have hΦ0 : C.Φ (0, v) = (0, C.x (0, v)) := by simp [Φ, y]
  have htend_Φ : Tendsto (fun t : ℝ => C.Φ (t, v)) (𝓝[>] 0) (𝓝 (0, C.x (0, v))) := by
    rw [← hΦ0]
    exact (C.Φ_contOn_box (0, v) hmem0).tendsto.comp htend_box
  have hL : Tendsto (fun t : ℝ => w.g (C.Φ (t, v))) (𝓝[>] 0) (𝓝 (w.g (0, C.x (0, v)))) :=
    hcont.tendsto.comp htend_Φ
  have hR : Tendsto (fun t : ℝ => C.Pᵀ * C.M (t, v) * C.P) (𝓝[>] 0) (𝓝 (C.Pᵀ * C.M (0, v) * C.P)) := by
    have hM := (C.M_contOn_box (0, v) hmem0).tendsto.comp htend_box
    exact (tendsto_const_nhds.mul hM).mul tendsto_const_nhds
  have hev : (fun t : ℝ => w.g (C.Φ (t, v))) =ᶠ[𝓝[>] 0] (fun t : ℝ => C.Pᵀ * C.M (t, v) * C.P) := by
    filter_upwards [Ioo_mem_nhdsGT C.δ_pos] with t ht
    exact C.gram_eq_Φ ⟨ht, hv⟩
  exact tendsto_nhds_unique (hL.congr' hev) hR

/-- Along the `v = 0` boundary ray, if `w.g` is continuous at `(0, C.x (u, 0))`, then
`w.g (0, C.x (u, 0)) = C.Pᵀ * C.M (u, 0) * C.P`. -/
theorem axis_metric_on_v_zero {u : ℝ} (hu : u ∈ Ioo 0 C.δ)
    (hcont : ContinuousAt w.g (0, C.x (u, 0))) :
    w.g (0, C.x (u, 0)) = C.Pᵀ * C.M (u, 0) * C.P := by
  have hmem0 : ((u, 0) : Plane) ∈ C.box := ⟨Ioo_subset_Icc_self hu, ⟨le_rfl, C.δ_pos.le⟩⟩
  have htend_z : Tendsto (fun t : ℝ => ((u, t) : Plane)) (𝓝[>] 0) (𝓝 (u, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have htend_box : Tendsto (fun t : ℝ => ((u, t) : Plane)) (𝓝[>] 0) (𝓝[C.box] (u, 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_z ?_
    filter_upwards [Ioo_mem_nhdsGT C.δ_pos] with t ht
    exact ⟨Ioo_subset_Icc_self hu, Ioo_subset_Icc_self ht⟩
  have hΦ0 : C.Φ (u, 0) = (0, C.x (u, 0)) := by simp [Φ, y]
  have htend_Φ : Tendsto (fun t : ℝ => C.Φ (u, t)) (𝓝[>] 0) (𝓝 (0, C.x (u, 0))) := by
    rw [← hΦ0]
    exact (C.Φ_contOn_box (u, 0) hmem0).tendsto.comp htend_box
  have hL : Tendsto (fun t : ℝ => w.g (C.Φ (u, t))) (𝓝[>] 0) (𝓝 (w.g (0, C.x (u, 0)))) :=
    hcont.tendsto.comp htend_Φ
  have hR : Tendsto (fun t : ℝ => C.Pᵀ * C.M (u, t) * C.P) (𝓝[>] 0) (𝓝 (C.Pᵀ * C.M (u, 0) * C.P)) := by
    have hM := (C.M_contOn_box (u, 0) hmem0).tendsto.comp htend_box
    exact (tendsto_const_nhds.mul hM).mul tendsto_const_nhds
  have hev : (fun t : ℝ => w.g (C.Φ (u, t))) =ᶠ[𝓝[>] 0] (fun t : ℝ => C.Pᵀ * C.M (u, t) * C.P) := by
    filter_upwards [Ioo_mem_nhdsGT C.δ_pos] with t ht
    exact C.gram_eq_Φ ⟨hu, ht⟩
  exact tendsto_nhds_unique (hL.congr' hev) hR

/-- Axis continuity of `z ↦ w.g (0, z)` at `x0` directly from `CornerSliceModel`:
if `w.g (0, x0) = C.Pᵀ * C.M (0, 0) * C.P` and `w.g` is continuous at `(0, z)` for `z ≠ x0` near
`x0`, then `ContinuousAt (fun z => w.g (0, z)) x0`. -/
theorem axis_continuousAt_of_open_cont
    (hg0 : w.g (0, x0) = C.Pᵀ * C.M (0, 0) * C.P)
    (hopen_cont : ∃ ρ > 0, ∀ z : ℝ, z ≠ x0 → |z - x0| < ρ → ContinuousAt w.g (0, z)) :
    ContinuousAt (fun z : ℝ => w.g (0, z)) x0 := by
  obtain ⟨δ', r_loc, c_rad, _, hδ'_pos, hδ'_le, hr_loc, hc_rad, _, hrad_lb, _, hcover⟩ :=
    C.halfDisk_subset_image
  obtain ⟨ρ, hρ, hopen⟩ := hopen_cont
  let K : Set Plane := Icc 0 δ' ×ˢ Icc 0 δ'
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub_box : K ⊆ C.box := fun z hz =>
    ⟨⟨hz.1.1, le_trans hz.1.2 hδ'_le⟩, ⟨hz.2.1, le_trans hz.2.2 hδ'_le⟩⟩
  -- For any `x` with `0 < |x - x0| < min r_loc ρ`, there is `z ∈ K` with `C.Φ z = (0, x)` and `w.g (0, x) = C.Pᵀ * C.M z * C.P`
  have hrep : ∀ x : ℝ, 0 < |x - x0| → |x - x0| < min r_loc ρ →
      ∃ z ∈ K, C.Φ z = (0, x) ∧ w.g (0, x) = C.Pᵀ * C.M z * C.P := by
    intro x hx_pos hx_lt
    have hx_lt_r : |x - x0| < r_loc := lt_of_lt_of_le hx_lt (min_le_left _ _)
    have hx_lt_ρ : |x - x0| < ρ := lt_of_lt_of_le hx_lt (min_le_right _ _)
    have hx_ne : x ≠ x0 := sub_ne_zero.mp (abs_pos.mp hx_pos)
    have hcont_x : ContinuousAt w.g (0, x) := hopen x hx_ne hx_lt_ρ
    -- Choose sequence `y_n = c / (n + 1) → 0⁺` with `rad x0 (y_n, x) < r_loc`
    let c : ℝ := (r_loc - |x - x0|) / 2
    have hc_pos : 0 < c := half_pos (sub_pos.mpr hx_lt_r)
    have hpre : ∀ n : ℕ, ∃ z ∈ Ioo 0 δ' ×ˢ Ioo 0 δ', C.Φ z = (c / (n + 1 : ℝ), x) := by
      intro n
      have hn : 0 < (n + 1 : ℝ) := by positivity
      have hy_pos : 0 < c / (n + 1 : ℝ) := div_pos hc_pos hn
      have hy_le : c / (n + 1 : ℝ) ≤ c := div_le_self hc_pos.le (by linarith : (1 : ℝ) ≤ n + 1)
      have hrad_lt : rad x0 (c / (n + 1 : ℝ), x) < r_loc := by
        unfold rad
        have hsq : (c / (n + 1 : ℝ)) ^ 2 + (x - x0) ^ 2 < r_loc ^ 2 := by
          have h1 : (c / (n + 1 : ℝ)) ^ 2 ≤ c ^ 2 := by nlinarith
          have h2 : (x - x0) ^ 2 = |x - x0| ^ 2 := (sq_abs _).symm
          rw [h2]
          have hsum : c + |x - x0| < r_loc := by dsimp [c]; linarith
          nlinarith [abs_nonneg (x - x0)]
        exact Real.sqrt_lt' hr_loc |>.mpr hsq
      exact hcover (c / (n + 1 : ℝ), x) hy_pos hrad_lt
    choose zn hzn_O hzn_Φ using hpre
    have hzn_K : ∀ n, zn n ∈ K := fun n => ⟨Ioo_subset_Icc_self (hzn_O n).1, Ioo_subset_Icc_self (hzn_O n).2⟩
    obtain ⟨z, hzK, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hzn_K
    have hφ_lim_K : Tendsto (zn ∘ φ) atTop (𝓝[K] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Eventually.of_forall fun n => hzn_K (φ n))
    have hΦ_lim1 : Tendsto (fun n => C.Φ (zn (φ n))) atTop (𝓝 (C.Φ z)) :=
      ((C.Φ_contOn_box.mono hK_sub_box) z hzK).tendsto.comp hφ_lim_K
    have hΦ_lim2 : Tendsto (fun n => C.Φ (zn (φ n))) atTop (𝓝 (0, x)) := by
      have hrew : (fun n => C.Φ (zn (φ n))) = fun n => (c / ((φ n : ℝ) + 1), x) := by
        funext n; exact hzn_Φ (φ n)
      rw [hrew]
      have hinv : Tendsto (fun n => c / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.div_atTop h1
      exact hinv.prodMk_nhds tendsto_const_nhds
    have hΦz : C.Φ z = (0, x) := tendsto_nhds_unique hΦ_lim1 hΦ_lim2
    have hwg_lim1 : Tendsto (fun n => w.g (C.Φ (zn (φ n)))) atTop (𝓝 (w.g (0, x))) :=
      hcont_x.tendsto.comp hΦ_lim2
    have hwg_lim2 : Tendsto (fun n => w.g (C.Φ (zn (φ n)))) atTop (𝓝 (C.Pᵀ * C.M z * C.P)) := by
      have hrew : (fun n => w.g (C.Φ (zn (φ n)))) = fun n => C.Pᵀ * C.M (zn (φ n)) * C.P := by
        funext n
        have hO := hzn_O (φ n)
        have hOB : zn (φ n) ∈ C.openBox :=
          ⟨⟨hO.1.1, lt_of_lt_of_le hO.1.2 hδ'_le⟩, ⟨hO.2.1, lt_of_lt_of_le hO.2.2 hδ'_le⟩⟩
        exact C.gram_eq_Φ hOB
      rw [hrew]
      have hM_lim := ((C.M_contOn_box.mono hK_sub_box) z hzK).tendsto.comp hφ_lim_K
      exact (tendsto_const_nhds.mul hM_lim).mul tendsto_const_nhds
    exact ⟨z, hzK, hΦz, tendsto_nhds_unique hwg_lim1 hwg_lim2⟩
  -- Entrywise continuity at `x0` via `ε-δ`
  have hmat_cont : Continuous (fun A : Fin 3 → Fin 3 → ℝ => (Matrix.of A : Mat)) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  refine hmat_cont.continuousAt.comp (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_)
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h00_K : ((0, 0) : Plane) ∈ K := ⟨⟨le_rfl, hδ'_pos.le⟩, ⟨le_rfl, hδ'_pos.le⟩⟩
  have hcont_PMP_mat : ContinuousOn (fun z => C.Pᵀ * C.M z * C.P) K :=
    (continuousOn_const.mul (C.M_contOn_box.mono hK_sub_box)).mul continuousOn_const
  have hproj : Continuous (fun A : Mat => A i j) := continuous_id.matrix_elem i j
  have hcont_PMP : ContinuousWithinAt (fun z => (C.Pᵀ * C.M z * C.P) i j) K (0, 0) :=
    hproj.continuousAt.comp_continuousWithinAt (hcont_PMP_mat (0, 0) h00_K)
  rw [Metric.continuousWithinAt_iff] at hcont_PMP
  obtain ⟨η, hη, hη_ball⟩ := hcont_PMP ε hε
  let δx : ℝ := min (min r_loc ρ) (c_rad * η ^ 2)
  have hδx_pos : 0 < δx := lt_min (lt_min hr_loc hρ) (mul_pos hc_rad (sq_pos_of_pos hη))
  refine ⟨δx, hδx_pos, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx
  by_cases hx0 : x = x0
  · subst hx0; simpa using hε
  · have hx_pos : 0 < |x - x0| := abs_pos.mpr (sub_ne_zero.mpr hx0)
    have hx_lt1 : |x - x0| < min r_loc ρ := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_lt2 : |x - x0| < c_rad * η ^ 2 := lt_of_lt_of_le hx (min_le_right _ _)
    obtain ⟨z, hzK, hΦz, hwg_z⟩ := hrep x hx_pos hx_lt1
    have hrad_eq : rad x0 (C.Φ z) = |x - x0| := by
      rw [hΦz]; simp [rad, Real.sqrt_sq_eq_abs]
    have hlb : c_rad * (z.1 ^ 2 + z.2 ^ 2) < c_rad * η ^ 2 :=
      lt_of_le_of_lt (hrad_eq ▸ hrad_lb z hzK) hx_lt2
    have hsq_lt : z.1 ^ 2 + z.2 ^ 2 < η ^ 2 := lt_of_mul_lt_mul_left hlb hc_rad.le
    have hz_dist : dist z (0, 0) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have h1 : |z.1| < η := by nlinarith [sq_abs z.1, sq_nonneg z.2]
      have h2 : |z.2| < η := by nlinarith [sq_abs z.2, sq_nonneg z.1]
      exact max_lt h1 h2
    change dist (w.g (0, x) i j) (w.g (0, x0) i j) < ε
    rw [hwg_z, hg0]
    exact hη_ball hzK hz_dist

end CornerSliceModel

/-! ## 3. Closed Half-Disk Extension and Compact Box Current Bounds -/

/-- Extends an open half-disk current bound (`0 < p.1`, `rad x0 p < r`) around an isolated
endpoint `x0 ∈ S` to the closed half-disk (`0 ≤ p.1`, `rad x0 p < r'`) using `w.Chart S`. -/
theorem currentBound_closed_halfDisk_of_open
    {w : Weyl} {S : Finset ℝ} (hchart : w.Chart S)
    {x0 r M : ℝ} (hr : 0 < r)
    (hopen : ∀ p : Plane, 0 < p.1 → rad x0 p < r → ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M) :
    ∃ r' M' : ℝ, 0 < r' ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r' →
      ‖w.U p‖ ≤ M' ∧ ‖w.V p‖ ≤ M' := by
  -- Find `r' ∈ (0, r]` strictly smaller than `|s - x0|` for all `s ∈ S \ {x0}`
  have hex_r' : ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∀ s ∈ S, s ≠ x0 → r' ≤ |s - x0| := by
    by_cases hne : (S.erase x0).Nonempty
    · let m := (S.erase x0).inf' hne (fun s => |s - x0|)
      have hm : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro s hs
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
      refine ⟨min r m, lt_min hr hm, min_le_left _ _, fun s hs hsne => ?_⟩
      exact le_trans (min_le_right _ _) (Finset.inf'_le (fun t => |t - x0|) (Finset.mem_erase.mpr ⟨hsne, hs⟩))
    · refine ⟨r, hr, le_rfl, fun s hs hsne => ?_⟩
      exact (hne ⟨s, Finset.mem_erase.mpr ⟨hsne, hs⟩⟩).elim
  obtain ⟨r', hr'_pos, hr'_le, hr'_sep⟩ := hex_r'
  let M' : ℝ := max M (max ‖w.U (0, x0)‖ ‖w.V (0, x0)‖)
  refine ⟨r', M', hr'_pos, fun p hp0 hrad => ?_⟩
  rcases eq_or_lt_of_le hp0 with hp_eq | hp_pos
  · by_cases hx : p.2 = x0
    · have hp_eq0 : p = (0, x0) := Prod.ext hp_eq.symm hx
      rw [hp_eq0]
      exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _)⟩
    · have hsm : smoothPoint S p := by
        refine ⟨hp0, fun _ hmem => ?_⟩
        have hsep := hr'_sep p.2 hmem hx
        have hrad_eq : rad x0 p = |p.2 - x0| := by
          rw [rad, ← hp_eq]; simp [Real.sqrt_sq_eq_abs]
        linarith
      have hU_cont : ContinuousAt w.U p := (hchart.Ujet p hsm).continuousAt
      have hV_cont : ContinuousAt w.V p := (hchart.Vjet p hsm).continuousAt
      let c : ℝ := (r' - rad x0 p) / 2
      have hc : 0 < c := half_pos (sub_pos.mpr hrad)
      have hseq_tend : Tendsto (fun n : ℕ => (c / (n + 1 : ℝ), p.2)) atTop (𝓝 p) := by
        have h0 : Tendsto (fun n : ℕ => c / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hpair := h0.prodMk_nhds (tendsto_const_nhds (x := p.2))
        have hp_eq' : ((0, p.2) : Plane) = p := Prod.ext hp_eq rfl
        rwa [hp_eq'] at hpair
      have hseq_bd : ∀ n : ℕ, ‖w.U (c / (n + 1 : ℝ), p.2)‖ ≤ M ∧ ‖w.V (c / (n + 1 : ℝ), p.2)‖ ≤ M := by
        intro n
        have hn : 0 < (n + 1 : ℝ) := by positivity
        have hy_pos : 0 < c / (n + 1 : ℝ) := div_pos hc hn
        have hy_le : c / (n + 1 : ℝ) ≤ c := div_le_self hc.le (by linarith : (1 : ℝ) ≤ n + 1)
        have hrad_p : rad x0 p = |p.2 - x0| := by
          rw [rad, ← hp_eq]; simp [Real.sqrt_sq_eq_abs]
        have hrad_n : rad x0 (c / (n + 1 : ℝ), p.2) < r := by
          refine lt_of_lt_of_le ?_ hr'_le
          unfold rad
          have hsq : (c / (n + 1 : ℝ)) ^ 2 + (p.2 - x0) ^ 2 < r' ^ 2 := by
            have h1 : (c / (n + 1 : ℝ)) ^ 2 ≤ c ^ 2 := by nlinarith
            have h2 : (p.2 - x0) ^ 2 = |p.2 - x0| ^ 2 := (sq_abs _).symm
            rw [h2]
            have hsum : c + |p.2 - x0| < r' := by dsimp [c]; linarith [hrad_p]
            nlinarith [abs_nonneg (p.2 - x0)]
          exact (Real.sqrt_lt' hr'_pos).mpr hsq
        exact hopen (c / (n + 1 : ℝ), p.2) hy_pos hrad_n
      have hU_le : ‖w.U p‖ ≤ M :=
        le_of_tendsto (hU_cont.norm.tendsto.comp hseq_tend) (Eventually.of_forall fun n => (hseq_bd n).1)
      have hV_le : ‖w.V p‖ ≤ M :=
        le_of_tendsto (hV_cont.norm.tendsto.comp hseq_tend) (Eventually.of_forall fun n => (hseq_bd n).2)
      exact ⟨le_trans hU_le (le_max_left _ _), le_trans hV_le (le_max_left _ _)⟩
  · have h := hopen p hp_pos (lt_of_lt_of_le hrad hr'_le)
    exact ⟨le_trans h.1 (le_max_left _ _), le_trans h.2 (le_max_left _ _)⟩

/-- Global compact-set current bound from `w.Chart S` plus closed half-disk bounds at each
endpoint `x0 ∈ S` lying inside `K`: discharges both `away_currentBound` and `nondeg_currentBound`. -/
theorem currentBound_on_compact_of_endpoint_bounds
    {w : Weyl} {S : Finset ℝ} (hchart : w.Chart S)
    {K : Set Plane} (hK_compact : IsCompact K) (hK_nonneg : ∀ p ∈ K, 0 ≤ p.1)
    (hloc : ∀ x0 ∈ S, (0, x0) ∈ K →
      ∃ r M : ℝ, 0 < r ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r →
        ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M) :
    ∃ M : ℝ, ∀ p ∈ K, ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M := by
  classical
  let S_in : Finset ℝ := S.filter (fun x0 => (0, x0) ∈ K)
  have hloc' : ∀ x0 : ℝ, x0 ∈ S_in →
      ∃ r M : ℝ, 0 < r ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r →
        ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M := by
    intro x0 hx0
    rw [Finset.mem_filter] at hx0
    exact hloc x0 hx0.1 hx0.2
  -- Choose `(r_x, M_x)` for each `x0 ∈ S_in`
  let rOf : ℝ → ℝ := fun x0 => if h : x0 ∈ S_in then (hloc' x0 h).choose else 1
  let MOf : ℝ → ℝ := fun x0 => if h : x0 ∈ S_in then (hloc' x0 h).choose_spec.choose else 0
  have hr_pos : ∀ x0 ∈ S_in, 0 < rOf x0 := fun x0 h => by
    simp only [rOf, h, ↓reduceDIte]; exact (hloc' x0 h).choose_spec.choose_spec.1
  have hbd_in : ∀ x0 ∈ S_in, ∀ p : Plane, 0 ≤ p.1 → rad x0 p < rOf x0 →
      ‖w.U p‖ ≤ MOf x0 ∧ ‖w.V p‖ ≤ MOf x0 := fun x0 h => by
    simp only [rOf, MOf, h, ↓reduceDIte]
    exact (hloc' x0 h).choose_spec.choose_spec.2
  -- Open union of half-disks around `S_in`
  let U_disks : Set Plane := ⋃ x0 ∈ S_in, {p : Plane | rad x0 p < rOf x0}
  have hU_open : IsOpen U_disks := by
    refine isOpen_biUnion fun x0 _ => ?_
    have hrad_cont : Continuous (rad x0) :=
      Real.continuous_sqrt.comp ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2))
    exact isOpen_Iio.preimage hrad_cont
  -- Remaining compact set `K \ U_disks` lies inside `smoothPoint S`
  let K_rem : Set Plane := K \ U_disks
  have hK_rem_compact : IsCompact K_rem := hK_compact.diff hU_open
  have hK_rem_sm : ∀ p ∈ K_rem, smoothPoint S p := by
    intro p ⟨hpK, hp_not⟩
    refine ⟨hK_nonneg p hpK, fun hp0 hmemS => ?_⟩
    have hmem_in : p.2 ∈ S_in := Finset.mem_filter.mpr ⟨hmemS, by rwa [← hp0]⟩
    apply hp_not
    refine mem_iUnion₂.mpr ⟨p.2, hmem_in, ?_⟩
    have hrad0 : rad p.2 p = 0 := by rw [rad, hp0]; simp
    rw [Set.mem_ofPred_eq, hrad0]
    exact hr_pos p.2 hmem_in
  have hU_cont : ContinuousOn w.U K_rem :=
    fun p hp => (hchart.Ujet p (hK_rem_sm p hp)).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn w.V K_rem :=
    fun p hp => (hchart.Vjet p (hK_rem_sm p hp)).continuousAt.continuousWithinAt
  obtain ⟨M_U, hM_U⟩ := hK_rem_compact.exists_bound_of_continuousOn hU_cont
  obtain ⟨M_V, hM_V⟩ := hK_rem_compact.exists_bound_of_continuousOn hV_cont
  let M_disks : ℝ := ∑ x0 ∈ S_in, max (MOf x0) 0
  let M : ℝ := max (max M_U M_V) M_disks
  refine ⟨M, fun p hpK => ?_⟩
  by_cases hpU : p ∈ U_disks
  · obtain ⟨x0, hx0_in, hrad_lt⟩ := mem_iUnion₂.mp hpU
    have hbd := hbd_in x0 hx0_in p (hK_nonneg p hpK) hrad_lt
    have hle_sum : max (MOf x0) 0 ≤ M_disks :=
      Finset.single_le_sum (fun y _ => le_max_right (MOf y) 0) hx0_in
    have hle_M : MOf x0 ≤ M :=
      le_trans (le_max_left _ _) (le_trans hle_sum (le_max_right _ _))
    exact ⟨le_trans hbd.1 hle_M, le_trans hbd.2 hle_M⟩
  · have hp_rem : p ∈ K_rem := ⟨hpK, hpU⟩
    exact ⟨le_trans (hM_U p hp_rem) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (hM_V p hp_rem) (le_trans (le_max_right _ _) (le_max_left _ _))⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
