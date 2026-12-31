module

public import TruthMines.Core.Analysis.MatrixSmoothness.Basic
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
public import TruthMines.Results.WeylBlackLens.Statement.Fields
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Splitting, Vacuum Area Harmonicity, and 25-Component Ricci Transfer

This module formalizes §§5.1, 5.2, and the coordinate Ricci transfer of §11.5
for the five-dimensional stationary bi-axisymmetric vacuum Weyl reduction:

1. **Global orthogonal splitting (§5.1)**: gauge decoupling of a circular 5D metric
   with cross terms `g_{αi} = G_{ij} ω^j_α` into `blockMetric q G` when `dΦ = -ω`.
2. **Vacuum harmonicity (§5.2)**: for an arbitrary smooth Riemannian 2D quotient
   metric `q` and Lorentzian 3×3 Killing Gram matrix `G` with `det G = -ρ² < 0`,
   the Killing-block Ricci trace satisfies
   `∑ i j, (G z)⁻¹ i j * Ric_{i j} = -(Δ_q ρ) / ρ`,
   so vacuum implies `Δ_q ρ = 0` and `Δ_q y = 0` (`y = 2ρ`).
3. **Harmonic conjugate & conformality (§5.2)**: `Δ_q y = 0` makes `*_q dy` closed;
   any conjugate `x` with `dx = *_q dy` is orthogonal of equal norm to `dy`,
   pulls back `A (dy² + dx²)` to `q` with `A = |dy|_q⁻²`, and satisfies the
   Cauchy-Riemann equations in isothermal coordinates.
4. **25-component Ricci transfer (§11.5)**: lifts invariant 5D metrics from `Plane`
   to `Slot → ℝ` and applies `Coordinate.ricci_pullback` to transfer all 25 vacuum
   Ricci equations into `Weyl.Vacuum`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff Matrix
open TruthMines.Core.Analysis.MatrixSmoothness
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

/-- Two-by-two symmetric base metric matrix on the orbit plane. -/
abbrev BaseMat := Matrix (Fin 2) (Fin 2) ℝ

/-- Directional partial derivative along the two planar coordinate axes. -/
def partialP (a : Fin 2) (f : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ f z (dir a)

/-- Symmetric positive-definite 2×2 matrix. -/
structure IsPosDef2 (Q : BaseMat) : Prop where
  symm : Qᵀ = Q
  pos00 : 0 < Q 0 0
  det_pos : 0 < Q.det

namespace IsPosDef2

theorem entry_symm {Q : BaseMat} (hQ : IsPosDef2 Q) : Q 1 0 = Q 0 1 := by
  have h := congr_fun (congr_fun hQ.symm 0) 1
  simpa [Matrix.transpose_apply] using h

theorem det_ne_zero {Q : BaseMat} (hQ : IsPosDef2 Q) : Q.det ≠ 0 :=
  hQ.det_pos.ne'

theorem pos11 {Q : BaseMat} (hQ : IsPosDef2 Q) : 0 < Q 1 1 := by
  have hd : Q.det = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 := Matrix.det_fin_two Q
  rw [hQ.entry_symm] at hd
  have h1 : 0 < Q 0 0 * Q 1 1 := by nlinarith [hQ.det_pos, sq_nonneg (Q 0 1)]
  exact pos_of_mul_pos_right h1 hQ.pos00.le

theorem quad_nonneg {Q : BaseMat} (hQ : IsPosDef2 Q) (v : Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, Q a b * v a * v b := by
  have hd : Q.det = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 := Matrix.det_fin_two Q
  rw [hQ.entry_symm] at hd
  simp only [Fin.sum_univ_two, hQ.entry_symm]
  have h00 := hQ.pos00
  have hmul : Q 0 0 * (Q 0 0 * v 0 * v 0 + Q 0 1 * v 0 * v 1 +
      (Q 0 1 * v 1 * v 0 + Q 1 1 * v 1 * v 1)) =
      (Q 0 0 * v 0 + Q 0 1 * v 1) ^ 2 + Q.det * (v 1) ^ 2 := by
    rw [hd]; ring
  have hnonneg : 0 ≤ (Q 0 0 * v 0 + Q 0 1 * v 1) ^ 2 + Q.det * (v 1) ^ 2 := by
    nlinarith [sq_nonneg (Q 0 0 * v 0 + Q 0 1 * v 1), sq_nonneg (v 1), hQ.det_pos]
  nlinarith

theorem quad_pos {Q : BaseMat} (hQ : IsPosDef2 Q) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < ∑ a : Fin 2, ∑ b : Fin 2, Q a b * v a * v b := by
  have hd : Q.det = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 := Matrix.det_fin_two Q
  rw [hQ.entry_symm] at hd
  simp only [Fin.sum_univ_two, hQ.entry_symm]
  have h00 := hQ.pos00
  have hmul : Q 0 0 * (Q 0 0 * v 0 * v 0 + Q 0 1 * v 0 * v 1 +
      (Q 0 1 * v 1 * v 0 + Q 1 1 * v 1 * v 1)) =
      (Q 0 0 * v 0 + Q 0 1 * v 1) ^ 2 + Q.det * (v 1) ^ 2 := by
    rw [hd]; ring
  have hpos : 0 < (Q 0 0 * v 0 + Q 0 1 * v 1) ^ 2 + Q.det * (v 1) ^ 2 := by
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        funext i
        fin_cases i <;> assumption
      have hsq : 0 < (Q 0 0 * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h00.ne' hv0)
      rw [hv1]; nlinarith
    · have hsq : 0 < Q.det * (v 1) ^ 2 := mul_pos hQ.det_pos (sq_pos_of_ne_zero hv1)
      nlinarith [sq_nonneg (Q 0 0 * v 0 + Q 0 1 * v 1)]
  nlinarith

theorem inv_entry_00 {Q : BaseMat} (_hQ : IsPosDef2 Q) : Q⁻¹ 0 0 = Q 1 1 / Q.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_fin_two, Matrix.of_apply]
  simp [div_eq_inv_mul]

theorem inv_entry_01 {Q : BaseMat} (_hQ : IsPosDef2 Q) : Q⁻¹ 0 1 = -Q 0 1 / Q.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_fin_two, Matrix.of_apply]
  simp [div_eq_inv_mul]

theorem inv_entry_10 {Q : BaseMat} (hQ : IsPosDef2 Q) : Q⁻¹ 1 0 = -Q 0 1 / Q.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_fin_two, Matrix.of_apply, hQ.entry_symm]
  simp [div_eq_inv_mul]

theorem inv_entry_11 {Q : BaseMat} (_hQ : IsPosDef2 Q) : Q⁻¹ 1 1 = Q 0 0 / Q.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_fin_two, Matrix.of_apply]
  simp [div_eq_inv_mul]

theorem inv_symm {Q : BaseMat} (hQ : IsPosDef2 Q) : (Q⁻¹)ᵀ = Q⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hQ.symm]

theorem inv_posDef {Q : BaseMat} (hQ : IsPosDef2 Q) : IsPosDef2 Q⁻¹ where
  symm := hQ.inv_symm
  pos00 := by rw [hQ.inv_entry_00]; exact div_pos hQ.pos11 hQ.det_pos
  det_pos := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.mpr hQ.det_pos

end IsPosDef2

/-! ## §5.1 Global orthogonal splitting -/

/-- Block-diagonal 5D metric `q_{αβ}(z) dz^α dz^β + G_{ij}(z) dφ^i dφ^j`. -/
def blockMetric (q : Plane → BaseMat) (G : Plane → Mat) (z : Plane) : Matrix Slot Slot ℝ :=
  Matrix.fromBlocks (q z) 0 0 (G z)

/-- Circular 5D metric with connection 1-form `conn`:
`q_{αβ} dz^α dz^β + G_{ij} (dφ^i + conn^i_α dz^α)(dφ^j + conn^j_β dz^β)`. -/
def twistedMetric (q : Plane → BaseMat) (G : Plane → Mat)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (z : Plane) : Matrix Slot Slot ℝ :=
  Matrix.fromBlocks (q z + (conn z)ᵀ * G z * conn z) ((conn z)ᵀ * G z) (G z * conn z) (G z)

/-- Jacobian of the fiber gauge shift `(z, φ) ↦ (z, φ + Φ(z))` with `dΦ = D`. -/
def orthogonalGauge (D : Matrix (Fin 3) (Fin 2) ℝ) : Matrix Slot Slot ℝ :=
  Matrix.fromBlocks (1 : BaseMat) 0 D (1 : Mat)

/-- Global orthogonal splitting (§5.1): choosing the shift `dΦ = -conn` decouples
the cross terms of a circular 5D metric into the block-diagonal metric `blockMetric q G`. -/
theorem orthogonal_splitting_pullback (q : Plane → BaseMat) (G : Plane → Mat)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (z : Plane) :
    (orthogonalGauge (-conn z))ᵀ * twistedMetric q G conn z * orthogonalGauge (-conn z) =
      blockMetric q G z := by
  unfold orthogonalGauge twistedMetric blockMetric
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1 <;> simp [Matrix.mul_assoc]

/-! ## Basic calculus helpers for matrices and determinants -/

lemma partialP_const (a : Fin 2) (c : ℝ) (z : Plane) :
    partialP a (fun _ => c) z = 0 := by
  unfold partialP; simp

lemma partialP_add (a : Fin 2) {f g : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialP a (fun w => f w + g w) z = partialP a f z + partialP a g z := by
  unfold partialP
  rw [fderiv_fun_add hf hg]
  rfl

lemma partialP_sub (a : Fin 2) {f g : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialP a (fun w => f w - g w) z = partialP a f z - partialP a g z := by
  unfold partialP
  rw [fderiv_fun_sub hf hg]
  rfl

lemma partialP_neg (a : Fin 2) {f : Plane → ℝ} {z : Plane} :
    partialP a (fun w => -f w) z = -partialP a f z := by
  unfold partialP
  rw [fderiv_fun_neg]
  rfl

lemma partialP_mul (a : Fin 2) {f g : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialP a (fun w => f w * g w) z =
      partialP a f z * g z + f z * partialP a g z := by
  unfold partialP
  rw [fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma partialP_const_mul (a : Fin 2) {f : Plane → ℝ} {z : Plane} (c : ℝ)
    (hf : DifferentiableAt ℝ f z) :
    partialP a (fun w => c * f w) z = c * partialP a f z := by
  unfold partialP
  rw [fderiv_const_mul hf]
  simp

lemma partialP_sum {ι : Type*} (a : Fin 2) (s : Finset ι) {f : ι → Plane → ℝ} {z : Plane}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    partialP a (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, partialP a (f i) z := by
  unfold partialP
  rw [fderiv_fun_sum hf]
  simp

lemma partialP_congr {a : Fin 2} {f g : Plane → ℝ} {z : Plane} (h : f =ᶠ[𝓝 z] g) :
    partialP a f z = partialP a g z := by
  unfold partialP
  rw [h.fderiv_eq]

lemma partialP_sqrt (a : Fin 2) {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hpos : 0 < f z) :
    partialP a (fun w => Real.sqrt (f w)) z =
      (2 * Real.sqrt (f z))⁻¹ * partialP a f z := by
  have hcomp : HasFDerivAt (fun w => Real.sqrt (f w))
      ((2 * Real.sqrt (f z))⁻¹ • fderiv ℝ f z) z := by
    have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hf.hasFDerivAt
    rw [one_div] at h1
    exact h1
  unfold partialP
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

lemma differentiableAt_sqrt_comp {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hpos : 0 < f z) :
    DifferentiableAt ℝ (fun w => Real.sqrt (f w)) z :=
  ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hf.hasFDerivAt).differentiableAt

lemma contDiffAt_sqrt_comp {n : WithTop ℕ∞} {f : Plane → ℝ} {z : Plane}
    (hf : ContDiffAt ℝ n f z) (hpos : 0 < f z) :
    ContDiffAt ℝ n (fun w => Real.sqrt (f w)) z :=
  (Real.contDiffAt_sqrt hpos.ne').comp z hf

lemma partialP_comm {f : Plane → ℝ} {z : Plane} (hf : ContDiffAt ℝ 2 f z) (a b : Fin 2) :
    partialP a (partialP b f) z = partialP b (partialP a f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (i j : Fin 2) : partialP i (partialP j f) z =
      fderiv ℝ (fderiv ℝ f) z (dir i) (dir j) := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (dir j)).hasFDerivAt.comp z hd.hasFDerivAt
    exact congr_arg (fun L => L (dir i)) hcomp.fderiv
  rw [hp, hp]
  exact hf.isSymmSndFDerivAt (by norm_num) (dir a) (dir b)

lemma differentiableAt_partialP {f : Plane → ℝ} {z : Plane}
    (hf : ContDiffAt ℝ 2 f z) (a : Fin 2) :
    DifferentiableAt ℝ (partialP a f) z :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

/-- Jacobi's determinant derivative formula for 2×2 matrices:
`∂_a (det Q) = (det Q) * tr(Q⁻¹ ∂_a Q)`. -/
theorem partialP_det_fin2 {Q : Plane → BaseMat} {z : Plane}
    (hQ : ∀ i j, DifferentiableAt ℝ (fun w => Q w i j) z)
    (hdet : (Q z).det ≠ 0) (a : Fin 2) :
    partialP a (fun w => (Q w).det) z =
      (Q z).det * ∑ i : Fin 2, ∑ j : Fin 2, (Q z)⁻¹ i j * partialP a (fun w => Q w j i) z := by
  have hfun : (fun w => (Q w).det) = fun w => Q w 0 0 * Q w 1 1 - Q w 0 1 * Q w 1 0 := by
    funext w; exact Matrix.det_fin_two (Q w)
  rw [hfun, partialP_sub a ((hQ 0 0).fun_mul (hQ 1 1)) ((hQ 0 1).fun_mul (hQ 1 0)),
    partialP_mul a (hQ 0 0) (hQ 1 1), partialP_mul a (hQ 0 1) (hQ 1 0)]
  have hinv : ∀ i j : Fin 2, (Q z)⁻¹ i j = (Q z).det⁻¹ * Matrix.adjugate (Q z) i j := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [Fin.sum_univ_two, hinv, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hdet]
  ring

/-- Jacobi's determinant derivative formula for 3×3 matrices:
`∂_a (det G) = (det G) * tr(G⁻¹ ∂_a G)`. -/
theorem partialP_det_fin3 {G : Plane → Mat} {z : Plane}
    (hG : ∀ i j, DifferentiableAt ℝ (fun w => G w i j) z)
    (hdet : (G z).det ≠ 0) (a : Fin 2) :
    partialP a (fun w => (G w).det) z =
      (G z).det * ∑ i : Fin 3, ∑ j : Fin 3, (G z)⁻¹ i j * partialP a (fun w => G w j i) z := by
  have hfun : (fun w => (G w).det) = fun w =>
      G w 0 0 * G w 1 1 * G w 2 2 - G w 0 0 * G w 1 2 * G w 2 1 -
      G w 0 1 * G w 1 0 * G w 2 2 + G w 0 1 * G w 1 2 * G w 2 0 +
      G w 0 2 * G w 1 0 * G w 2 1 - G w 0 2 * G w 1 1 * G w 2 0 := by
    funext w; exact Matrix.det_fin_three (G w)
  rw [hfun]
  have d3 : ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3),
      DifferentiableAt ℝ (fun w => G w i₁ j₁ * G w i₂ j₂ * G w i₃ j₃) z :=
    fun _ _ _ _ _ _ => ((hG _ _).fun_mul (hG _ _)).fun_mul (hG _ _)
  have p3 : ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3),
      partialP a (fun w => G w i₁ j₁ * G w i₂ j₂ * G w i₃ j₃) z =
        partialP a (fun w => G w i₁ j₁) z * G z i₂ j₂ * G z i₃ j₃ +
        G z i₁ j₁ * partialP a (fun w => G w i₂ j₂) z * G z i₃ j₃ +
        G z i₁ j₁ * G z i₂ j₂ * partialP a (fun w => G w i₃ j₃) z := by
    intro i₁ j₁ i₂ j₂ i₃ j₃
    rw [partialP_mul a ((hG i₁ j₁).fun_mul (hG i₂ j₂)) (hG i₃ j₃),
      partialP_mul a (hG i₁ j₁) (hG i₂ j₂)]
    ring
  rw [partialP_sub a (((((d3 0 0 1 1 2 2).fun_sub (d3 0 0 1 2 2 1)).fun_sub (d3 0 1 1 0 2 2)).fun_add
      (d3 0 1 1 2 2 0)).fun_add (d3 0 2 1 0 2 1)) (d3 0 2 1 1 2 0),
    partialP_add a ((((d3 0 0 1 1 2 2).fun_sub (d3 0 0 1 2 2 1)).fun_sub (d3 0 1 1 0 2 2)).fun_add
      (d3 0 1 1 2 2 0)) (d3 0 2 1 0 2 1),
    partialP_add a (((d3 0 0 1 1 2 2).fun_sub (d3 0 0 1 2 2 1)).fun_sub (d3 0 1 1 0 2 2))
      (d3 0 1 1 2 2 0),
    partialP_sub a ((d3 0 0 1 1 2 2).fun_sub (d3 0 0 1 2 2 1)) (d3 0 1 1 0 2 2),
    partialP_sub a (d3 0 0 1 1 2 2) (d3 0 0 1 2 2 1)]
  simp only [p3]
  have hinv : ∀ i j : Fin 3, (G z)⁻¹ i j = (G z).det⁻¹ * Matrix.adjugate (G z) i j := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [Fin.sum_univ_three, hinv, Matrix.adjugate_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hdet]
  ring

/-- Derivative of an inverse matrix entry: `∂_a (G⁻¹)_{i j} = -(G⁻¹ (∂_a G) G⁻¹)_{i j}`. -/
theorem partialP_inv_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Plane → Matrix ι ι ℝ} {z : Plane}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun w => G w i j) z)
    (hdet : (G z).det ≠ 0) (a : Fin 2) (i j : ι) :
    partialP a (fun w => (G w)⁻¹ i j) z =
      -∑ k : ι, ∑ l : ι, (G z)⁻¹ i k * partialP a (fun w => G w k l) z * (G z)⁻¹ l j := by
  have hGdiff : ∀ p q, DifferentiableAt ℝ (fun w => G w p q) z :=
    fun p q => (hG p q).differentiableAt one_ne_zero
  have hInvDiff : ∀ p q, DifferentiableAt ℝ (fun w => (G w)⁻¹ p q) z :=
    fun p q => (contDiffAt_inv_entry hG hdet p q).differentiableAt one_ne_zero
  have hdet_ev : ∀ᶠ w in 𝓝 z, (G w).det ≠ 0 :=
    (contDiffAt_det hG).continuousAt.eventually (isOpen_ne.mem_nhds hdet)
  have hprod : ∀ p q : ι,
      (fun w => ∑ k : ι, G w p k * (G w)⁻¹ k q) =ᶠ[𝓝 z] fun _ => (1 : Matrix ι ι ℝ) p q := by
    intro p q
    filter_upwards [hdet_ev] with w hw
    have hmul : G w * (G w)⁻¹ = 1 := Matrix.mul_nonsing_inv (G w) (isUnit_iff_ne_zero.mpr hw)
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul p) q
  have hderiv : ∀ k : ι,
      ∑ l : ι, (partialP a (fun w => G w k l) z * (G z)⁻¹ l j +
        G z k l * partialP a (fun w => (G w)⁻¹ l j) z) = 0 := by
    intro k
    have h0 := partialP_congr (a := a) (hprod k j)
    rw [partialP_const, partialP_sum a Finset.univ (fun l _ => (hGdiff k l).fun_mul (hInvDiff l j))] at h0
    simpa only [partialP_mul a (hGdiff k _) (hInvDiff _ j)] using h0
  have hmul_inv : ∑ k : ι, (G z)⁻¹ i k *
      (∑ l : ι, (partialP a (fun w => G w k l) z * (G z)⁻¹ l j +
        G z k l * partialP a (fun w => (G w)⁻¹ l j) z)) = 0 := by
    simp [hderiv]
  have hsplit : (∑ k : ι, (G z)⁻¹ i k *
      ∑ l : ι, (partialP a (fun w => G w k l) z * (G z)⁻¹ l j +
        G z k l * partialP a (fun w => (G w)⁻¹ l j) z)) =
      (∑ k : ι, ∑ l : ι, (G z)⁻¹ i k * partialP a (fun w => G w k l) z * (G z)⁻¹ l j) +
      ∑ l : ι, ((G z)⁻¹ * G z) i l * partialP a (fun w => (G w)⁻¹ l j) z := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, Matrix.nonsing_inv_mul (G z) (isUnit_iff_ne_zero.mpr hdet)] at hmul_inv
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hmul_inv
  linarith

/-! ## §5.2 Vacuum harmonicity of the area function -/

/-- Area coordinate `ρ = √(-det G)` on the interior orbit space. -/
def areaRho (G : Plane → Mat) (z : Plane) : ℝ :=
  Real.sqrt (-(G z).det)

/-- Doubled Weyl area coordinate `y = 2ρ = 2√(-det G)`. -/
def doubledArea (G : Plane → Mat) (z : Plane) : ℝ :=
  2 * areaRho G z

/-- Two-dimensional Laplace-Beltrami operator
`Δ_q f = (det q)^{-1/2} ∑_{α,β} ∂_α (√(det q) q^{αβ} ∂_β f)`. -/
def laplaceBeltrami (q : Plane → BaseMat) (f : Plane → ℝ) (z : Plane) : ℝ :=
  (Real.sqrt (q z).det)⁻¹ *
    ∑ α : Fin 2, partialP α
      (fun w => Real.sqrt (q w).det * ∑ β : Fin 2, (q w)⁻¹ α β * partialP β f w) z

/-- Exact logarithmic derivative identity `tr(G⁻¹ ∂_a G) = 2 ∂_a ρ / ρ`. -/
theorem trace_inv_mul_dG_eq {G : Plane → Mat} {z : Plane}
    (hG : ∀ i j, DifferentiableAt ℝ (fun w => G w i j) z)
    (hdet : (G z).det < 0) (a : Fin 2) :
    (∑ i : Fin 3, ∑ j : Fin 3, (G z)⁻¹ i j * partialP a (fun w => G w j i) z) =
      2 * partialP a (areaRho G) z / areaRho G z := by
  have hpos : 0 < -(G z).det := neg_pos.mpr hdet
  have hρ : 0 < areaRho G z := Real.sqrt_pos.mpr hpos
  have hdet_diff : DifferentiableAt ℝ (fun w => (G w).det) z := by
    have hfun : (fun w => (G w).det) = fun w =>
        G w 0 0 * G w 1 1 * G w 2 2 - G w 0 0 * G w 1 2 * G w 2 1 -
        G w 0 1 * G w 1 0 * G w 2 2 + G w 0 1 * G w 1 2 * G w 2 0 +
        G w 0 2 * G w 1 0 * G w 2 1 - G w 0 2 * G w 1 1 * G w 2 0 := by
      funext w; exact Matrix.det_fin_three (G w)
    rw [hfun]
    have d3 : ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3),
        DifferentiableAt ℝ (fun w => G w i₁ j₁ * G w i₂ j₂ * G w i₃ j₃) z :=
      fun _ _ _ _ _ _ => ((hG _ _).fun_mul (hG _ _)).fun_mul (hG _ _)
    exact (((((d3 0 0 1 1 2 2).fun_sub (d3 0 0 1 2 2 1)).fun_sub (d3 0 1 1 0 2 2)).fun_add
      (d3 0 1 1 2 2 0)).fun_add (d3 0 2 1 0 2 1)).fun_sub (d3 0 2 1 1 2 0)
  have hρ_deriv : partialP a (areaRho G) z =
      -(2 * areaRho G z)⁻¹ * partialP a (fun w => (G w).det) z := by
    unfold areaRho
    rw [partialP_sqrt a hdet_diff.fun_neg hpos, partialP_neg]
    ring
  rw [hρ_deriv, partialP_det_fin3 hG hdet.ne a]
  have hsq : areaRho G z ^ 2 = -(G z).det := Real.sq_sqrt hpos.le
  field_simp [hρ.ne', hdet.ne]
  rw [hsq]
  ring

/-- Exact logarithmic derivative identity `tr(q⁻¹ ∂_a q) = 2 ∂_a (√det q) / √det q`. -/
theorem trace_inv_mul_dq_eq {q : Plane → BaseMat} {z : Plane}
    (hq : ∀ i j, DifferentiableAt ℝ (fun w => q w i j) z)
    (hdet : 0 < (q z).det) (a : Fin 2) :
    (∑ i : Fin 2, ∑ j : Fin 2, (q z)⁻¹ i j * partialP a (fun w => q w j i) z) =
      2 * partialP a (fun w => Real.sqrt (q w).det) z / Real.sqrt (q z).det := by
  have hs : 0 < Real.sqrt (q z).det := Real.sqrt_pos.mpr hdet
  have hdet_diff : DifferentiableAt ℝ (fun w => (q w).det) z := by
    have hfun : (fun w => (q w).det) = fun w => q w 0 0 * q w 1 1 - q w 0 1 * q w 1 0 := by
      funext w; exact Matrix.det_fin_two (q w)
    rw [hfun]
    exact ((hq 0 0).fun_mul (hq 1 1)).fun_sub ((hq 0 1).fun_mul (hq 1 0))
  rw [partialP_sqrt a hdet_diff hdet, partialP_det_fin2 hq hdet.ne' a]
  have hsq : Real.sqrt (q z).det ^ 2 = (q z).det := Real.sq_sqrt hdet.le
  field_simp [hs.ne', hdet.ne']
  rw [hsq]

/-- Block-diagonal inverse of `blockMetric q G`. -/
theorem blockMetric_inv {q : Plane → BaseMat} {G : Plane → Mat} {z : Plane}
    (hq : (q z).det ≠ 0) (hG : (G z).det ≠ 0) :
    (blockMetric q G z)⁻¹ = Matrix.fromBlocks (q z)⁻¹ 0 0 (G z)⁻¹ := by
  have huq : IsUnit (q z).det := isUnit_iff_ne_zero.mpr hq
  have huG : IsUnit (G z).det := isUnit_iff_ne_zero.mpr hG
  have hmul : blockMetric q G z * Matrix.fromBlocks (q z)⁻¹ 0 0 (G z)⁻¹ = 1 := by
    unfold blockMetric
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ huq, Matrix.mul_nonsing_inv _ huG, Matrix.fromBlocks_one]
  exact Matrix.inv_eq_right_inv hmul

/-- Rate of `blockMetric q G` along a coordinate slot. -/
lemma rate_blockMetric (q : Plane → BaseMat) (G : Plane → Mat) (z : Plane) :
    (∀ a : Fin 2, ∀ b c : Fin 2,
      rate (.inl a) (fun w => blockMetric q G w (.inl b) (.inl c)) z =
        partialP a (fun w => q w b c) z) ∧
    (∀ a : Fin 2, ∀ i j : Fin 3,
      rate (.inl a) (fun w => blockMetric q G w (.inr i) (.inr j)) z =
        partialP a (fun w => G w i j) z) ∧
    (∀ a : Fin 2, ∀ b : Fin 2, ∀ i : Fin 3,
      rate (.inl a) (fun w => blockMetric q G w (.inl b) (.inr i)) z = 0) ∧
    (∀ a : Fin 2, ∀ i : Fin 3, ∀ b : Fin 2,
      rate (.inl a) (fun w => blockMetric q G w (.inr i) (.inl b)) z = 0) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a b i; exact partialP_const a 0 z
  · intro a i b; exact partialP_const a 0 z

/-- Explicit Christoffel symbols of `blockMetric q G`. -/
def blockGamma (q : Plane → BaseMat) (G : Plane → Mat) (z : Plane) :
    Slot → Slot → Slot → ℝ
  | .inl a, .inl b, .inl c =>
      (1 / 2 : ℝ) * ∑ k : Fin 2, (q z)⁻¹ a k *
        (partialP b (fun w => q w c k) z + partialP c (fun w => q w b k) z -
          partialP k (fun w => q w b c) z)
  | .inl a, .inr i, .inr j =>
      -(1 / 2 : ℝ) * ∑ k : Fin 2, (q z)⁻¹ a k * partialP k (fun w => G w i j) z
  | .inr k, .inl a, .inr i =>
      (1 / 2 : ℝ) * ∑ m : Fin 3, (G z)⁻¹ k m * partialP a (fun w => G w i m) z
  | .inr k, .inr i, .inl a =>
      (1 / 2 : ℝ) * ∑ m : Fin 3, (G z)⁻¹ k m * partialP a (fun w => G w i m) z
  | _, _, _ => 0

/-- Exact identification of `Coordinate.christoffel rate (blockMetric q G)` with `blockGamma`. -/
theorem block_christoffel {q : Plane → BaseMat} {G : Plane → Mat} {z : Plane}
    (hq : (q z).det ≠ 0) (hG : (G z).det ≠ 0) (a b c : Slot) :
    Coordinate.christoffel rate (blockMetric q G) z a b c = blockGamma q G z a b c := by
  rw [Coordinate.christoffel, blockMetric_inv hq hG, Fintype.sum_sum_type]
  have hr := rate_blockMetric q G z
  rcases a with a | i <;> rcases b with b | j <;> rcases c with c | k
  · simp only [blockGamma, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hr.1]
  · simp only [blockGamma, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      hr.2.2.1, hr.2.2.2]
    simp only [rate, add_zero, sub_self, mul_zero, Finset.sum_const_zero]
  · simp only [blockGamma, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      hr.2.2.2]
    simp only [rate, sub_self, mul_zero, Finset.sum_const_zero]
  · simp only [blockGamma, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hr.2.1]
    simp only [rate, zero_add, zero_sub, mul_neg, Finset.sum_neg_distrib]
    ring
  · simp only [blockGamma, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hr.2.2.1]
    simp [rate]
  · simp only [blockGamma, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hr.2.1]
    simp [rate]
  · simp only [blockGamma, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hr.2.1]
    simp [rate]
  · simp only [blockGamma, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    simp [rate]

/-- Trace `∑ a, Γ^a_{a, inl b}` of the block connection equals `∂_b log(√det q · ρ)`. -/
theorem block_connectionTrace_base {q : Plane → BaseMat} {G : Plane → Mat} {z : Plane}
    (hq_sym : ∀ᶠ w in 𝓝 z, (q w)ᵀ = q w)
    (hq_diff : ∀ i j, DifferentiableAt ℝ (fun w => q w i j) z)
    (hq_det : 0 < (q z).det)
    (hG_sym : ∀ᶠ w in 𝓝 z, (G w)ᵀ = G w)
    (hG_diff : ∀ i j, DifferentiableAt ℝ (fun w => G w i j) z)
    (hG_det : (G z).det < 0) (b : Fin 2) :
    (∑ a : Slot, blockGamma q G z a a (.inl b)) =
      partialP b (fun w => Real.sqrt (q w).det) z / Real.sqrt (q z).det +
      partialP b (areaRho G) z / areaRho G z := by
  rw [Fintype.sum_sum_type]
  have hq_inv_sym : ((q z)⁻¹)ᵀ = (q z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hq_sym.self_of_nhds]
  have hq_d_sym : ∀ (c i j : Fin 2),
      partialP c (fun w => q w i j) z = partialP c (fun w => q w j i) z := by
    intro c i j
    apply partialP_congr
    filter_upwards [hq_sym] with w hw
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hw j) i
  have hG_d_sym : ∀ (c : Fin 2) (i j : Fin 3),
      partialP c (fun w => G w i j) z = partialP c (fun w => G w j i) z := by
    intro c i j
    apply partialP_congr
    filter_upwards [hG_sym] with w hw
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hw j) i
  have hbase : (∑ a : Fin 2, blockGamma q G z (.inl a) (.inl a) (.inl b)) =
      (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ k : Fin 2, (q z)⁻¹ a k * partialP b (fun w => q w k a) z := by
    simp only [blockGamma, ← Finset.mul_sum]
    congr 1
    have hsplit : (∑ a : Fin 2, ∑ k : Fin 2, (q z)⁻¹ a k *
        (partialP a (fun w => q w b k) z + partialP b (fun w => q w a k) z -
          partialP k (fun w => q w a b) z)) =
        (∑ a : Fin 2, ∑ k : Fin 2, (q z)⁻¹ a k * partialP b (fun w => q w a k) z) +
        ((∑ a : Fin 2, ∑ k : Fin 2, (q z)⁻¹ a k * partialP a (fun w => q w b k) z) -
          ∑ a : Fin 2, ∑ k : Fin 2, (q z)⁻¹ a k * partialP k (fun w => q w a b) z) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hcancel : (∑ a : Fin 2, ∑ k : Fin 2, (q z)⁻¹ a k * partialP a (fun w => q w b k) z) =
        ∑ a : Fin 2, ∑ k : Fin 2, (q z)⁻¹ a k * partialP k (fun w => q w a b) z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      have hqs : (q z)⁻¹ k a = (q z)⁻¹ a k := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hq_inv_sym a) k
      rw [hqs, hq_d_sym k b a]
    rw [hsplit, hcancel, sub_self, add_zero]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hq_d_sym b a k]
  have hcyc : (∑ m : Fin 3, blockGamma q G z (.inr m) (.inr m) (.inl b)) =
      (1 / 2 : ℝ) * ∑ m : Fin 3, ∑ r : Fin 3, (G z)⁻¹ m r * partialP b (fun w => G w r m) z := by
    simp only [blockGamma, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hG_d_sym b m r]
  rw [hbase, hcyc, trace_inv_mul_dq_eq hq_diff hq_det b, trace_inv_mul_dG_eq hG_diff hG_det b]
  ring

theorem block_connectionTrace_cyclic (q : Plane → BaseMat) (G : Plane → Mat) (z : Plane)
    (i : Fin 3) :
    (∑ a : Slot, blockGamma q G z a a (.inr i)) = 0 := by
  rw [Fintype.sum_sum_type]
  simp [blockGamma]

/-- Exact Killing-block Ricci trace identity (§5.2):
`∑ i j, (G z)⁻¹ i j * Ric_{inr i, inr j}(z) = -(Δ_q ρ)(z) / ρ(z)`
for an arbitrary smooth Riemannian 2D quotient metric `q` and Lorentzian 3×3
Killing Gram matrix `G` with `det G < 0`. -/
theorem block_ricci_killing_trace
    {q : Plane → BaseMat} {G : Plane → Mat} {U : Set Plane} {z : Plane}
    (hU : IsOpen U) (hz : z ∈ U)
    (hq_smooth : ∀ a b, ContDiffOn ℝ 2 (fun w => q w a b) U)
    (hq_pos : ∀ w ∈ U, IsPosDef2 (q w))
    (hG_smooth : ∀ i j, ContDiffOn ℝ 2 (fun w => G w i j) U)
    (hG_symm : ∀ w ∈ U, (G w)ᵀ = G w)
    (hG_det : ∀ w ∈ U, (G w).det < 0) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      (G z)⁻¹ i j *
        Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
          z (.inr i) (.inr j)) =
      -laplaceBeltrami q (areaRho G) z / areaRho G z := by
  have hz_nhds : U ∈ 𝓝 z := hU.mem_nhds hz
  have hq_at : ∀ a b, ContDiffAt ℝ 2 (fun w => q w a b) z :=
    fun a b => (hq_smooth a b).contDiffAt hz_nhds
  have hG_at : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z :=
    fun i j => (hG_smooth i j).contDiffAt hz_nhds
  have hq_at1 : ∀ a b, ContDiffAt ℝ 1 (fun w => q w a b) z :=
    fun a b => (hq_at a b).of_le (by norm_num)
  have hG_at1 : ∀ i j, ContDiffAt ℝ 1 (fun w => G w i j) z :=
    fun i j => (hG_at i j).of_le (by norm_num)
  have hq_diff : ∀ a b, DifferentiableAt ℝ (fun w => q w a b) z :=
    fun a b => (hq_at a b).differentiableAt (by norm_num)
  have hG_diff : ∀ i j, DifferentiableAt ℝ (fun w => G w i j) z :=
    fun i j => (hG_at i j).differentiableAt (by norm_num)
  have hq_z : IsPosDef2 (q z) := hq_pos z hz
  have hG_z_det : (G z).det < 0 := hG_det z hz
  have hG_z_sym : (G z)ᵀ = G z := hG_symm z hz
  have hs_pos : 0 < Real.sqrt (q z).det := Real.sqrt_pos.mpr hq_z.det_pos
  have hρ_pos : 0 < areaRho G z := Real.sqrt_pos.mpr (neg_pos.mpr hG_z_det)
  have hq_inv_at1 : ∀ α β, ContDiffAt ℝ 1 (fun w => (q w)⁻¹ α β) z :=
    fun α β => contDiffAt_inv_entry hq_at1 hq_z.det_ne_zero α β
  have hG_inv_at1 : ∀ i j, ContDiffAt ℝ 1 (fun w => (G w)⁻¹ i j) z :=
    fun i j => contDiffAt_inv_entry hG_at1 hG_z_det.ne i j
  have hq_inv_diff : ∀ α β, DifferentiableAt ℝ (fun w => (q w)⁻¹ α β) z :=
    fun α β => (hq_inv_at1 α β).differentiableAt one_ne_zero
  have hG_inv_diff : ∀ i j, DifferentiableAt ℝ (fun w => (G w)⁻¹ i j) z :=
    fun i j => (hG_inv_at1 i j).differentiableAt one_ne_zero
  have hsqrt_q_diff : DifferentiableAt ℝ (fun w => Real.sqrt (q w).det) z :=
    differentiableAt_sqrt_comp ((contDiffAt_det hq_at1).differentiableAt one_ne_zero) hq_z.det_pos
  have hρ_diff : DifferentiableAt ℝ (areaRho G) z :=
    differentiableAt_sqrt_comp ((contDiffAt_det hG_at1).differentiableAt one_ne_zero).fun_neg
      (neg_pos.mpr hG_z_det)
  have hW_diff : DifferentiableAt ℝ (fun w => Real.sqrt (q w).det * areaRho G w) z :=
    hsqrt_q_diff.fun_mul hρ_diff
  have hdG_diff : ∀ β i j, DifferentiableAt ℝ (fun w => partialP β (fun u => G u i j) w) z :=
    fun β i j => differentiableAt_partialP (hG_at i j) β
  have hq_dG_diff : ∀ α i j,
      DifferentiableAt ℝ (fun w => ∑ β : Fin 2, (q w)⁻¹ α β * partialP β (fun u => G u i j) w) z :=
    fun α i j => DifferentiableAt.fun_sum fun β _ => (hq_inv_diff α β).fun_mul (hdG_diff β i j)
  have hq_sym_ev : ∀ᶠ w in 𝓝 z, (q w)ᵀ = q w :=
    Filter.eventually_of_mem hz_nhds fun w hw => (hq_pos w hw).symm
  have hG_sym_ev : ∀ᶠ w in 𝓝 z, (G w)ᵀ = G w :=
    Filter.eventually_of_mem hz_nhds hG_symm
  have hG_d_sym : ∀ (β : Fin 2) (i j : Fin 3),
      partialP β (fun w => G w i j) z = partialP β (fun w => G w j i) z := by
    intro β i j
    apply partialP_congr
    filter_upwards [hG_sym_ev] with w hw
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hw j) i
  have hG_inv_sym : ((G z)⁻¹)ᵀ = (G z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_z_sym]
  have hq_inv_sym : ((q z)⁻¹)ᵀ = (q z)⁻¹ := hq_z.inv_symm
  -- Step 1: Rewrite Coordinate.ricci at (inr i, inr j) using blockGamma.
  have hgamma_ev : ∀ a b c : Slot,
      (fun w => Coordinate.christoffel rate (blockMetric q G) w a b c) =ᶠ[𝓝 z]
        fun w => blockGamma q G w a b c := by
    intro a b c
    filter_upwards [hz_nhds] with w hw
    exact block_christoffel (hq_pos w hw).det_ne_zero (hG_det w hw).ne a b c
  have hric_ij : ∀ i j : Fin 3,
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
        z (.inr i) (.inr j) =
      (∑ α : Fin 2, partialP α (fun w => blockGamma q G w (.inl α) (.inr j) (.inr i)) z) +
      (∑ α : Fin 2, (∑ a : Slot, blockGamma q G z a a (.inl α)) *
        blockGamma q G z (.inl α) (.inr j) (.inr i)) -
      (∑ α : Fin 2, ∑ m : Fin 3,
        blockGamma q G z (.inl α) (.inr j) (.inr m) *
          blockGamma q G z (.inr m) (.inl α) (.inr i)) -
      (∑ m : Fin 3, ∑ α : Fin 2,
        blockGamma q G z (.inr m) (.inr j) (.inl α) *
          blockGamma q G z (.inl α) (.inr m) (.inr i)) := by
    intro i j
    unfold Coordinate.ricci Coordinate.riemann
    have hrate_eq : ∀ a : Slot,
        rate a (fun w => Coordinate.christoffel rate (blockMetric q G) w a (.inr j) (.inr i)) z =
          rate a (fun w => blockGamma q G w a (.inr j) (.inr i)) z := by
      intro a
      cases a with
      | inl α => exact partialP_congr (hgamma_ev (.inl α) (.inr j) (.inr i))
      | inr m => rfl
    simp_rw [hrate_eq, block_christoffel hq_z.det_ne_zero hG_z_det.ne]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_sum_type]
    have hzero_r : ∀ m : Fin 3,
        rate (.inr m) (fun w => blockGamma q G w (.inr m) (.inr j) (.inr i)) z = 0 :=
      fun _ => rfl
    have hzero_j : ∀ f : Plane → ℝ, rate (.inr j) f z = 0 := fun _ => rfl
    have hrate_l : ∀ α : Fin 2,
        rate (.inl α) (fun w => blockGamma q G w (.inl α) (.inr j) (.inr i)) z =
          partialP α (fun w => blockGamma q G w (.inl α) (.inr j) (.inr i)) z :=
      fun _ => rfl
    simp_rw [hzero_r, hzero_j, hrate_l]
    have hzero1 : ∀ (a : Fin 2) (k : Fin 3),
        blockGamma q G z (.inl a) (.inl a) (.inr k) *
          blockGamma q G z (.inr k) (.inr j) (.inr i) = 0 := fun _ _ => by simp [blockGamma]
    have hzero2 : ∀ (a : Fin 3) (k : Fin 3),
        blockGamma q G z (.inr a) (.inr a) (.inr k) *
          blockGamma q G z (.inr k) (.inr j) (.inr i) = 0 := fun _ _ => by simp [blockGamma]
    have hzero3 : ∀ (a : Fin 2) (k : Fin 2),
        blockGamma q G z (.inl a) (.inr j) (.inl k) *
          blockGamma q G z (.inl k) (.inl a) (.inr i) = 0 := fun _ _ => by simp [blockGamma]
    have hzero4 : ∀ (a : Fin 3) (k : Fin 3),
        blockGamma q G z (.inr a) (.inr j) (.inr k) *
          blockGamma q G z (.inr k) (.inr a) (.inr i) = 0 := fun _ _ => by simp [blockGamma]
    simp_rw [hzero1, hzero2, hzero3, hzero4, Finset.sum_const_zero, add_zero, zero_add, sub_zero]
    have hswap1 :
        (∑ a : Fin 2, ∑ k : Fin 2,
          blockGamma q G z (.inl a) (.inl a) (.inl k) *
            blockGamma q G z (.inl k) (.inr j) (.inr i)) +
        (∑ a : Fin 3, ∑ k : Fin 2,
          blockGamma q G z (.inr a) (.inr a) (.inl k) *
            blockGamma q G z (.inl k) (.inr j) (.inr i)) =
        ∑ α : Fin 2, (∑ a : Slot, blockGamma q G z a a (.inl α)) *
          blockGamma q G z (.inl α) (.inr j) (.inr i) := by
      rw [Finset.sum_comm (f := fun a k =>
        blockGamma q G z (.inl a) (.inl a) (.inl k) * blockGamma q G z (.inl k) (.inr j) (.inr i)),
        Finset.sum_comm (f := fun a k =>
        blockGamma q G z (.inr a) (.inr a) (.inl k) * blockGamma q G z (.inl k) (.inr j) (.inr i)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul, Finset.sum_mul]
    simp only [Fintype.sum_sum_type] at hswap1
    linarith [hswap1]
  -- Step 2: Combine the derivative and connection-trace terms into a weighted divergence.
  let F : Fin 2 → Fin 3 → Fin 3 → Plane → ℝ :=
    fun α j i w => ∑ β : Fin 2, (q w)⁻¹ α β * partialP β (fun u => G u j i) w
  let W : Plane → ℝ := fun w => Real.sqrt (q w).det * areaRho G w
  have hW_pos : 0 < W z := mul_pos hs_pos hρ_pos
  have hdiv_term : ∀ i j : Fin 3,
      (∑ α : Fin 2, partialP α (fun w => blockGamma q G w (.inl α) (.inr j) (.inr i)) z) +
      (∑ α : Fin 2, (∑ a : Slot, blockGamma q G z a a (.inl α)) *
        blockGamma q G z (.inl α) (.inr j) (.inr i)) =
      -(2 * W z)⁻¹ * ∑ α : Fin 2, partialP α (fun w => W w * F α j i w) z := by
    intro i j
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hbg : (fun w => blockGamma q G w (.inl α) (.inr j) (.inr i)) =
        fun w => -(1 / 2 : ℝ) * F α j i w := by
      funext w; rfl
    have hbg_z : blockGamma q G z (.inl α) (.inr j) (.inr i) = -(1 / 2 : ℝ) * F α j i z := rfl
    rw [hbg, hbg_z, partialP_const_mul α (-(1 / 2 : ℝ)) (hq_dG_diff α j i),
      block_connectionTrace_base hq_sym_ev hq_diff hq_z.det_pos hG_sym_ev hG_diff hG_z_det α,
      partialP_mul α hW_diff (hq_dG_diff α j i)]
    have hW_deriv : partialP α W z =
        partialP α (fun w => Real.sqrt (q w).det) z * areaRho G z +
          Real.sqrt (q z).det * partialP α (areaRho G) z :=
      partialP_mul α hsqrt_q_diff hρ_diff
    rw [hW_deriv]
    dsimp only [W]
    field_simp [hs_pos.ne', hρ_pos.ne']
    ring
  -- Step 3: Simplify the two quadratic Christoffel sums into a single 4-fold sum.
  have hquad_term : ∀ i j : Fin 3,
      -(∑ α : Fin 2, ∑ m : Fin 3,
          blockGamma q G z (.inl α) (.inr j) (.inr m) *
            blockGamma q G z (.inr m) (.inl α) (.inr i)) -
      (∑ m : Fin 3, ∑ α : Fin 2,
          blockGamma q G z (.inr m) (.inr j) (.inl α) *
            blockGamma q G z (.inl α) (.inr m) (.inr i)) =
      (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
        (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
          (G z)⁻¹ m r * partialP α (fun w => G w r i) z := by
    intro i j
    have hq1 :
        (∑ α : Fin 2, ∑ m : Fin 3,
          blockGamma q G z (.inl α) (.inr j) (.inr m) *
            blockGamma q G z (.inr m) (.inl α) (.inr i)) =
        -(1 / 4 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
          (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
            (G z)⁻¹ m r * partialP α (fun w => G w r i) z := by
      simp only [blockGamma]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hG_d_sym α i r]
      ring
    have hq2 :
        (∑ m : Fin 3, ∑ α : Fin 2,
          blockGamma q G z (.inr m) (.inr j) (.inl α) *
            blockGamma q G z (.inl α) (.inr m) (.inr i)) =
        -(1 / 4 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
          (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
            (G z)⁻¹ m r * partialP α (fun w => G w r i) z := by
      have h1 :
          (∑ m : Fin 3, ∑ α : Fin 2,
            blockGamma q G z (.inr m) (.inr j) (.inl α) *
              blockGamma q G z (.inl α) (.inr m) (.inr i)) =
          -(1 / 4 : ℝ) * ∑ m : Fin 3, ∑ α : Fin 2, ∑ r : Fin 3, ∑ β : Fin 2,
            (G z)⁻¹ m r * partialP α (fun w => G w j r) z *
              (q z)⁻¹ α β * partialP β (fun w => G w m i) z := by
        simp only [blockGamma]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun β _ => by ring
      rw [h1]
      congr 1
      let e : (Fin 3 × Fin 2) × (Fin 3 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 3 × Fin 3) :=
        { toFun := fun x => ((x.2.2, x.1.2), (x.2.1, x.1.1))
          invFun := fun y => ((y.2.2, y.1.2), (y.2.1, y.1.1))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      have hL :
          (∑ m : Fin 3, ∑ α : Fin 2, ∑ r : Fin 3, ∑ β : Fin 2,
            (G z)⁻¹ m r * partialP α (fun w => G w j r) z *
              (q z)⁻¹ α β * partialP β (fun w => G w m i) z) =
          ∑ x : (Fin 3 × Fin 2) × (Fin 3 × Fin 2),
            (G z)⁻¹ x.1.1 x.2.1 * partialP x.1.2 (fun w => G w j x.2.1) z *
              (q z)⁻¹ x.1.2 x.2.2 * partialP x.2.2 (fun w => G w x.1.1 i) z := by
        simp only [Fintype.sum_prod_type]
      have hR :
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
            (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
              (G z)⁻¹ m r * partialP α (fun w => G w r i) z) =
          ∑ y : (Fin 2 × Fin 2) × (Fin 3 × Fin 3),
            (q z)⁻¹ y.1.1 y.1.2 * partialP y.1.2 (fun w => G w j y.2.1) z *
              (G z)⁻¹ y.2.1 y.2.2 * partialP y.1.1 (fun w => G w y.2.2 i) z := by
        simp only [Fintype.sum_prod_type]
      rw [hL, hR, ← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (G z)⁻¹ x.1.1 x.2.1 * partialP x.1.2 (fun w => G w j x.2.1) z *
          (q z)⁻¹ x.1.2 x.2.2 * partialP x.2.2 (fun w => G w x.1.1 i) z =
        (q z)⁻¹ x.2.2 x.1.2 * partialP x.1.2 (fun w => G w j x.2.1) z *
          (G z)⁻¹ x.2.1 x.1.1 * partialP x.2.2 (fun w => G w x.1.1 i) z
      have hGs : (G z)⁻¹ x.2.1 x.1.1 = (G z)⁻¹ x.1.1 x.2.1 := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hG_inv_sym x.1.1) x.2.1
      have hqs : (q z)⁻¹ x.2.2 x.1.2 = (q z)⁻¹ x.1.2 x.2.2 := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hq_inv_sym x.1.2) x.2.2
      rw [hGs, hqs]
      ring
    linarith [hq1, hq2]
  -- Step 4: Contract with (G z)⁻¹ i j; quadratic terms cancel with ∂_α (G⁻¹) in the divergence.
  have htrace_eq :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (G z)⁻¹ i j *
          Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
            z (.inr i) (.inr j)) =
      -(2 * W z)⁻¹ * ∑ α : Fin 2,
        partialP α (fun w => ∑ i : Fin 3, ∑ j : Fin 3, (G w)⁻¹ i j * (W w * F α j i w)) z := by
    have hprod_deriv : ∀ α : Fin 2,
        partialP α (fun w => ∑ i : Fin 3, ∑ j : Fin 3, (G w)⁻¹ i j * (W w * F α j i w)) z =
        (∑ i : Fin 3, ∑ j : Fin 3, (G z)⁻¹ i j * partialP α (fun w => W w * F α j i w) z) -
        W z * ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ r : Fin 3,
          (G z)⁻¹ i m * partialP α (fun w => G w m r) z * (G z)⁻¹ r j * F α j i z := by
      intro α
      have hWF_diff : ∀ j i, DifferentiableAt ℝ (fun w => W w * F α j i w) z :=
        fun j i => hW_diff.fun_mul (hq_dG_diff α j i)
      rw [partialP_sum α Finset.univ (fun i _ =>
        DifferentiableAt.fun_sum fun j _ => (hG_inv_diff i j).fun_mul (hWF_diff j i))]
      have hterm : ∀ i : Fin 3,
          partialP α (fun w => ∑ j : Fin 3, (G w)⁻¹ i j * (W w * F α j i w)) z =
          (∑ j : Fin 3, (G z)⁻¹ i j * partialP α (fun w => W w * F α j i w) z) -
          W z * ∑ j : Fin 3, ∑ m : Fin 3, ∑ r : Fin 3,
            (G z)⁻¹ i m * partialP α (fun w => G w m r) z * (G z)⁻¹ r j * F α j i z := by
        intro i
        rw [partialP_sum α Finset.univ (fun j _ => (hG_inv_diff i j).fun_mul (hWF_diff j i))]
        have hm : ∀ j : Fin 3,
            partialP α (fun w => (G w)⁻¹ i j * (W w * F α j i w)) z =
              partialP α (fun w => (G w)⁻¹ i j) z * (W z * F α j i z) +
              (G z)⁻¹ i j * partialP α (fun w => W w * F α j i w) z :=
          fun j => partialP_mul α (hG_inv_diff i j) (hWF_diff j i)
        simp_rw [hm, partialP_inv_matrix hG_at1 hG_z_det.ne α i]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [neg_mul]
        simp_rw [Finset.sum_mul]
        have hneg :
            -(∑ k : Fin 3, ∑ l : Fin 3,
              (G z)⁻¹ i k * partialP α (fun w => G w k l) z * (G z)⁻¹ l j * (W z * F α j i z)) =
            -(W z * ∑ m : Fin 3, ∑ r : Fin 3,
              (G z)⁻¹ i m * partialP α (fun w => G w m r) z * (G z)⁻¹ r j * F α j i z) := by
          congr 1
          symm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        linarith [hneg]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hric_comb : ∀ i j : Fin 3,
        Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
          z (.inr i) (.inr j) =
        (-(2 * W z)⁻¹ * ∑ α : Fin 2, partialP α (fun w => W w * F α j i w) z) +
        (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
          (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
            (G z)⁻¹ m r * partialP α (fun w => G w r i) z := by
      intro i j
      linarith [hric_ij i j, hdiv_term i j, hquad_term i j]
    simp_rw [hric_comb, hprod_deriv]
    have hquad_cancel :
        (∑ i : Fin 3, ∑ j : Fin 3, (G z)⁻¹ i j *
          ((1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
            (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
              (G z)⁻¹ m r * partialP α (fun w => G w r i) z)) =
        (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ r : Fin 3,
          (G z)⁻¹ i m * partialP α (fun w => G w m r) z * (G z)⁻¹ r j * F α j i z := by
      have hLHS :
          (∑ i : Fin 3, ∑ j : Fin 3, (G z)⁻¹ i j *
            ((1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
              (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
                (G z)⁻¹ m r * partialP α (fun w => G w r i) z)) =
          (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2,
            (q z)⁻¹ α β * ∑ x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (G z)⁻¹ x.1.1 x.1.2 * partialP β (fun w => G w x.1.2 x.2.1) z *
                (G z)⁻¹ x.2.1 x.2.2 * partialP α (fun w => G w x.2.2 x.1.1) z := by
        simp_rw [← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
      have hRHS :
          (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ r : Fin 3,
            (G z)⁻¹ i m * partialP α (fun w => G w m r) z * (G z)⁻¹ r j * F α j i z =
          (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2,
            (q z)⁻¹ α β * ∑ y : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (G z)⁻¹ y.1.1 y.2.1 * partialP α (fun w => G w y.2.1 y.2.2) z *
                (G z)⁻¹ y.2.2 y.1.2 * partialP β (fun w => G w y.1.2 y.1.1) z := by
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        calc
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ r : Fin 3,
              (G z)⁻¹ i m * partialP α (fun w => G w m r) z * (G z)⁻¹ r j * F α j i z)
            = ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ r : Fin 3, ∑ β : Fin 2,
                (G z)⁻¹ i m * partialP α (fun w => G w m r) z * (G z)⁻¹ r j *
                  ((q z)⁻¹ α β * partialP β (fun w => G w j i) z) := by
                simp only [F]
                simp_rw [Finset.mul_sum]
          _
            = ∑ β : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ r : Fin 3,
                (q z)⁻¹ α β * ((G z)⁻¹ i m * partialP α (fun w => G w m r) z *
                  (G z)⁻¹ r j * partialP β (fun w => G w j i) z) := by
              conv_lhs =>
                arg 2; ext i; arg 2; ext j; arg 2; ext m
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i; arg 2; ext j
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ β : Fin 2, (q z)⁻¹ α β * ∑ y : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (G z)⁻¹ y.1.1 y.2.1 * partialP α (fun w => G w y.2.1 y.2.2) z *
                  (G z)⁻¹ y.2.2 y.1.2 * partialP β (fun w => G w y.1.2 y.1.1) z := by
              refine Finset.sum_congr rfl fun β _ => ?_
              simp only [Fintype.sum_prod_type, Finset.mul_sum]
      rw [hLHS, hRHS]
      congr 1
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      congr 1
      let σ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) × (Fin 3 × Fin 3) :=
        { toFun := fun y => ((y.2.2, y.1.2), (y.1.1, y.2.1))
          invFun := fun x => ((x.2.1, x.1.2), (x.2.2, x.1.1))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [← σ.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      change (G z)⁻¹ y.2.2 y.1.2 * partialP β (fun w => G w y.1.2 y.1.1) z *
          (G z)⁻¹ y.1.1 y.2.1 * partialP α (fun w => G w y.2.1 y.2.2) z =
        (G z)⁻¹ y.1.1 y.2.1 * partialP α (fun w => G w y.2.1 y.2.2) z *
          (G z)⁻¹ y.2.2 y.1.2 * partialP β (fun w => G w y.1.2 y.1.1) z
      ring
    have hsplit_lhs :
        (∑ i : Fin 3, ∑ j : Fin 3, (G z)⁻¹ i j *
          ((-(2 * W z)⁻¹ * ∑ α : Fin 2, partialP α (fun w => W w * F α j i w) z) +
            (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
              (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
                (G z)⁻¹ m r * partialP α (fun w => G w r i) z)) =
        -(2 * W z)⁻¹ * (∑ α : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
          (G z)⁻¹ i j * partialP α (fun w => W w * F α j i w) z) +
        (∑ i : Fin 3, ∑ j : Fin 3, (G z)⁻¹ i j *
          ((1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ m : Fin 3, ∑ r : Fin 3,
            (q z)⁻¹ α β * partialP β (fun w => G w j m) z *
              (G z)⁻¹ m r * partialP α (fun w => G w r i) z)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [← mul_assoc, mul_comm _ (-(2 * W z)⁻¹), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hsplit_lhs, hquad_cancel, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hWne : W z ≠ 0 := hW_pos.ne'
    field_simp [hWne]
    ring
  -- Step 5: Evaluate the inner trace using `trace_inv_mul_dG_eq`.
  rw [htrace_eq]
  have hinner_ev : ∀ α : Fin 2,
      (fun w => ∑ i : Fin 3, ∑ j : Fin 3, (G w)⁻¹ i j * (W w * F α j i w)) =ᶠ[𝓝 z]
        fun w => 2 * (Real.sqrt (q w).det * ∑ β : Fin 2, (q w)⁻¹ α β * partialP β (areaRho G) w) := by
    intro α
    filter_upwards [hz_nhds] with w hw
    have hGw_diff : ∀ i j, DifferentiableAt ℝ (fun u => G u i j) w :=
      fun i j => ((hG_smooth i j).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
    have hρw_pos : 0 < areaRho G w := Real.sqrt_pos.mpr (neg_pos.mpr (hG_det w hw))
    have hreord :
        (∑ i : Fin 3, ∑ j : Fin 3, (G w)⁻¹ i j * (W w * F α j i w)) =
        W w * ∑ β : Fin 2, (q w)⁻¹ α β *
          (∑ i : Fin 3, ∑ j : Fin 3, (G w)⁻¹ i j * partialP β (fun u => G u j i) w) := by
      simp only [F]
      have hpull : ∀ i j : Fin 3,
          (G w)⁻¹ i j * (W w * ∑ β : Fin 2, (q w)⁻¹ α β * partialP β (fun u => G u j i) w) =
          ∑ β : Fin 2, W w * ((q w)⁻¹ α β * ((G w)⁻¹ i j * partialP β (fun u => G u j i) w)) := by
        intro i j
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      simp_rw [hpull]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hreord]
    have htr : ∀ β : Fin 2,
        (∑ i : Fin 3, ∑ j : Fin 3, (G w)⁻¹ i j * partialP β (fun u => G u j i) w) =
          2 * partialP β (areaRho G) w / areaRho G w :=
      fun β => trace_inv_mul_dG_eq hGw_diff (hG_det w hw) β
    simp_rw [htr]
    dsimp only [W]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    field_simp [hρw_pos.ne']
  have hρ_at2 : ContDiffAt ℝ 2 (areaRho G) z :=
    contDiffAt_sqrt_comp (contDiffAt_det hG_at).neg (neg_pos.mpr hG_z_det)
  have hterm_diff : ∀ α : Fin 2,
      DifferentiableAt ℝ
        (fun w => Real.sqrt (q w).det * ∑ β : Fin 2, (q w)⁻¹ α β * partialP β (areaRho G) w) z := by
    intro α
    exact hsqrt_q_diff.fun_mul (DifferentiableAt.fun_sum fun β _ =>
      (hq_inv_diff α β).fun_mul (differentiableAt_partialP hρ_at2 β))
  have hsum_deriv :
      (∑ α : Fin 2, partialP α (fun w => ∑ i : Fin 3, ∑ j : Fin 3,
          (G w)⁻¹ i j * (W w * F α j i w)) z) =
      2 * ∑ α : Fin 2, partialP α
        (fun w => Real.sqrt (q w).det * ∑ β : Fin 2, (q w)⁻¹ α β * partialP β (areaRho G) w) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialP_congr (hinner_ev α), partialP_const_mul α 2 (hterm_diff α)]
  rw [hsum_deriv]
  unfold laplaceBeltrami
  dsimp only [W]
  field_simp [hs_pos.ne', hρ_pos.ne']

/-- Vacuum harmonicity of `ρ = √(-det G)` (§5.2): if the Killing-block Ricci tensor
vanishes at `z`, then `Δ_q ρ(z) = 0`. -/
theorem vacuum_harmonic_rho
    {q : Plane → BaseMat} {G : Plane → Mat} {U : Set Plane} {z : Plane}
    (hU : IsOpen U) (hz : z ∈ U)
    (hq_smooth : ∀ a b, ContDiffOn ℝ 2 (fun w => q w a b) U)
    (hq_pos : ∀ w ∈ U, IsPosDef2 (q w))
    (hG_smooth : ∀ i j, ContDiffOn ℝ 2 (fun w => G w i j) U)
    (hG_symm : ∀ w ∈ U, (G w)ᵀ = G w)
    (hG_det : ∀ w ∈ U, (G w).det < 0)
    (hvac : ∀ i j : Fin 3,
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
        z (.inr i) (.inr j) = 0) :
    laplaceBeltrami q (areaRho G) z = 0 := by
  have htr := block_ricci_killing_trace hU hz hq_smooth hq_pos hG_smooth hG_symm hG_det
  simp_rw [hvac, mul_zero, Finset.sum_const_zero] at htr
  have hρ_pos : 0 < areaRho G z := Real.sqrt_pos.mpr (neg_pos.mpr (hG_det z hz))
  have h0 : -laplaceBeltrami q (areaRho G) z = 0 := by
    have := congrArg (· * areaRho G z) htr.symm
    simpa [div_mul_cancel₀ _ hρ_pos.ne'] using this
  linarith

/-- Vacuum harmonicity of doubled area `y = 2ρ = 2√(-det G)` (§5.2): `Δ_q y = 0`. -/
theorem vacuum_harmonic_doubledArea
    {q : Plane → BaseMat} {G : Plane → Mat} {U : Set Plane} {z : Plane}
    (hU : IsOpen U) (hz : z ∈ U)
    (hq_smooth : ∀ a b, ContDiffOn ℝ 2 (fun w => q w a b) U)
    (hq_pos : ∀ w ∈ U, IsPosDef2 (q w))
    (hG_smooth : ∀ i j, ContDiffOn ℝ 2 (fun w => G w i j) U)
    (hG_symm : ∀ w ∈ U, (G w)ᵀ = G w)
    (hG_det : ∀ w ∈ U, (G w).det < 0)
    (hvac : ∀ i j : Fin 3,
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
        z (.inr i) (.inr j) = 0) :
    laplaceBeltrami q (doubledArea G) z = 0 := by
  have hρ_harm := vacuum_harmonic_rho hU hz hq_smooth hq_pos hG_smooth hG_symm hG_det hvac
  have hz_nhds : U ∈ 𝓝 z := hU.mem_nhds hz
  have hq_at : ∀ a b, ContDiffAt ℝ 2 (fun w => q w a b) z :=
    fun a b => (hq_smooth a b).contDiffAt hz_nhds
  have hG_at : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z :=
    fun i j => (hG_smooth i j).contDiffAt hz_nhds
  have hq_at1 : ∀ a b, ContDiffAt ℝ 1 (fun w => q w a b) z :=
    fun a b => (hq_at a b).of_le (by norm_num)
  have hq_z := hq_pos z hz
  have hρ_at2 : ContDiffAt ℝ 2 (areaRho G) z :=
    contDiffAt_sqrt_comp (contDiffAt_det hG_at).neg (neg_pos.mpr (hG_det z hz))
  have hsqrt_q_diff : DifferentiableAt ℝ (fun w => Real.sqrt (q w).det) z :=
    differentiableAt_sqrt_comp ((contDiffAt_det hq_at1).differentiableAt one_ne_zero) hq_z.det_pos
  have hq_inv_diff : ∀ α β, DifferentiableAt ℝ (fun w => (q w)⁻¹ α β) z :=
    fun α β => (contDiffAt_inv_entry hq_at1 hq_z.det_ne_zero α β).differentiableAt one_ne_zero
  have hterm_diff : ∀ α : Fin 2,
      DifferentiableAt ℝ
        (fun w => Real.sqrt (q w).det * ∑ β : Fin 2, (q w)⁻¹ α β * partialP β (areaRho G) w) z :=
    fun α => hsqrt_q_diff.fun_mul (DifferentiableAt.fun_sum fun β _ =>
      (hq_inv_diff α β).fun_mul (differentiableAt_partialP hρ_at2 β))
  have hscaled : laplaceBeltrami q (doubledArea G) z = 2 * laplaceBeltrami q (areaRho G) z := by
    unfold laplaceBeltrami
    have hsum :
        (∑ α : Fin 2, partialP α
          (fun w => Real.sqrt (q w).det * ∑ β : Fin 2,
            (q w)⁻¹ α β * partialP β (doubledArea G) w) z) =
        2 * ∑ α : Fin 2, partialP α
          (fun w => Real.sqrt (q w).det * ∑ β : Fin 2,
            (q w)⁻¹ α β * partialP β (areaRho G) w) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hev :
          (fun w => Real.sqrt (q w).det * ∑ β : Fin 2,
            (q w)⁻¹ α β * partialP β (doubledArea G) w) =ᶠ[𝓝 z]
          fun w => 2 * (Real.sqrt (q w).det * ∑ β : Fin 2,
            (q w)⁻¹ α β * partialP β (areaRho G) w) := by
        filter_upwards [hz_nhds] with w hw
        have hρw : DifferentiableAt ℝ (areaRho G) w := by
          have hGw : ∀ i j, ContDiffAt ℝ 1 (fun u => G u i j) w :=
            fun i j => ((hG_smooth i j).contDiffAt (hU.mem_nhds hw)).of_le (by norm_num)
          exact differentiableAt_sqrt_comp
            ((contDiffAt_det hGw).differentiableAt one_ne_zero).fun_neg (neg_pos.mpr (hG_det w hw))
        have hpd : ∀ β : Fin 2, partialP β (doubledArea G) w = 2 * partialP β (areaRho G) w :=
          fun β => partialP_const_mul β 2 hρw
        simp_rw [hpd]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [partialP_congr hev, partialP_const_mul α 2 (hterm_diff α)]
    rw [hsum]
    ring
  rw [hscaled, hρ_harm, mul_zero]

/-! ## §5.2 Hodge star, closure of `*_q dy`, and conformality of `(y, x)` -/

/-- The 2D Hodge star 1-form `(*_q df)` with respect to the Riemannian metric `q`:
`(*_q df)_0 = -√(det q) (q^{10} ∂_0 f + q^{11} ∂_1 f)`,
`(*_q df)_1 =  √(det q) (q^{00} ∂_0 f + q^{01} ∂_1 f)`. -/
def hodgeStar (q : Plane → BaseMat) (f : Plane → ℝ) (z : Plane) : Fin 2 → ℝ
  | 0 => -Real.sqrt (q z).det * ((q z)⁻¹ 1 0 * partialP 0 f z + (q z)⁻¹ 1 1 * partialP 1 f z)
  | 1 =>  Real.sqrt (q z).det * ((q z)⁻¹ 0 0 * partialP 0 f z + (q z)⁻¹ 0 1 * partialP 1 f z)

/-- Squared `q`-gradient norm `|df|_q² = ∑_{α,β} q^{αβ} ∂_α f ∂_β f`. -/
def gradNormSq (q : Plane → BaseMat) (f : Plane → ℝ) (z : Plane) : ℝ :=
  ∑ α : Fin 2, ∑ β : Fin 2, (q z)⁻¹ α β * partialP α f z * partialP β f z

/-- Harmonicity `Δ_q f = 0` is equivalent to closure of `*_q df`:
`∂_0 (*_q df)_1 - ∂_1 (*_q df)_0 = √(det q) · Δ_q f`. -/
theorem exterior_deriv_hodgeStar (q : Plane → BaseMat) (f : Plane → ℝ) (z : Plane)
    (hq : 0 < (q z).det) :
    partialP 0 (fun w => hodgeStar q f w 1) z - partialP 1 (fun w => hodgeStar q f w 0) z =
      Real.sqrt (q z).det * laplaceBeltrami q f z := by
  have hs_ne : Real.sqrt (q z).det ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  unfold laplaceBeltrami
  rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, Fin.sum_univ_two]
  have h0 : (fun w => hodgeStar q f w 1) =
      fun w => Real.sqrt (q w).det * ∑ β : Fin 2, (q w)⁻¹ 0 β * partialP β f w := by
    funext w; simp [hodgeStar, Fin.sum_univ_two]
  have h1 : (fun w => hodgeStar q f w 0) =
      fun w => -(Real.sqrt (q w).det * ∑ β : Fin 2, (q w)⁻¹ 1 β * partialP β f w) := by
    funext w; simp [hodgeStar, Fin.sum_univ_two, neg_mul]
  rw [h0, h1, partialP_neg, sub_neg_eq_add]

theorem closed_hodgeStar_of_harmonic (q : Plane → BaseMat) (f : Plane → ℝ) (z : Plane)
    (hq : 0 < (q z).det) (hharm : laplaceBeltrami q f z = 0) :
    partialP 0 (fun w => hodgeStar q f w 1) z = partialP 1 (fun w => hodgeStar q f w 0) z := by
  have h := exterior_deriv_hodgeStar q f z hq
  rw [hharm, mul_zero] at h
  linarith

/-- Jacobian matrix of `F(z) = (y(z), x(z))` with row 0 = `dy` and row 1 = `dx`. -/
def weylJacobian (y x : Plane → ℝ) (z : Plane) : BaseMat :=
  Matrix.of ![![partialP 0 y z, partialP 1 y z], ![partialP 0 x z, partialP 1 x z]]

/-- Conformality of a harmonic conjugate pair `(y, x)` satisfying `dx = *_q dy` (§5.2):
1. `|dx|_q² = |dy|_q²`,
2. `⟨dy, dx⟩_q = 0`,
3. `det J(y, x) = √(det q) · |dy|_q²`,
4. Wherever `|dy|_q² ≠ 0`, `Jᵀ (|dy|_q⁻² · I₂) J = q`. -/
theorem conjugate_conformality {q : Plane → BaseMat} {y x : Plane → ℝ} {z : Plane}
    (hQ : IsPosDef2 (q z))
    (hconj : ∀ a : Fin 2, partialP a x z = hodgeStar q y z a) :
    gradNormSq q x z = gradNormSq q y z ∧
    (∑ α : Fin 2, ∑ β : Fin 2, (q z)⁻¹ α β * partialP α y z * partialP β x z) = 0 ∧
    (weylJacobian y x z).det = Real.sqrt (q z).det * gradNormSq q y z ∧
    (gradNormSq q y z ≠ 0 →
      (weylJacobian y x z)ᵀ * ((gradNormSq q y z)⁻¹ • (1 : BaseMat)) * weylJacobian y x z = q z) := by
  have hd_pos : 0 < (q z).det := hQ.det_pos
  have hd_ne : (q z).det ≠ 0 := hQ.det_ne_zero
  have hs_pos : 0 < Real.sqrt (q z).det := Real.sqrt_pos.mpr hd_pos
  have hs_sq : Real.sqrt (q z).det ^ 2 = (q z).det := Real.sq_sqrt hd_pos.le
  have hsym : q z 1 0 = q z 0 1 := hQ.entry_symm
  have hdet_exp : (q z).det = q z 0 0 * q z 1 1 - q z 0 1 * q z 0 1 := by
    rw [Matrix.det_fin_two, hsym]
  have hx0 : partialP 0 x z =
      (Real.sqrt (q z).det)⁻¹ * (q z 0 1 * partialP 0 y z - q z 0 0 * partialP 1 y z) := by
    rw [hconj 0, hodgeStar, hQ.inv_entry_10, hQ.inv_entry_11]
    field_simp [hs_pos.ne', hd_ne]
    rw [hs_sq]
    ring
  have hx1 : partialP 1 x z =
      (Real.sqrt (q z).det)⁻¹ * (q z 1 1 * partialP 0 y z - q z 0 1 * partialP 1 y z) := by
    rw [hconj 1, hodgeStar, hQ.inv_entry_00, hQ.inv_entry_01]
    field_simp [hs_pos.ne', hd_ne]
    rw [hs_sq]
    ring
  have hgrad_y : gradNormSq q y z =
      (q z).det⁻¹ * (q z 1 1 * (partialP 0 y z) ^ 2 -
        2 * q z 0 1 * partialP 0 y z * partialP 1 y z + q z 0 0 * (partialP 1 y z) ^ 2) := by
    unfold gradNormSq
    simp only [Fin.sum_univ_two, hQ.inv_entry_00, hQ.inv_entry_01, hQ.inv_entry_10, hQ.inv_entry_11]
    field_simp [hd_ne]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gradNormSq
    simp only [Fin.sum_univ_two, hQ.inv_entry_00, hQ.inv_entry_01, hQ.inv_entry_10, hQ.inv_entry_11]
    rw [hx0, hx1]
    field_simp [hs_pos.ne', hd_ne]
    rw [hs_sq, hdet_exp]
    ring
  · simp only [Fin.sum_univ_two, hQ.inv_entry_00, hQ.inv_entry_01, hQ.inv_entry_10, hQ.inv_entry_11]
    rw [hx0, hx1]
    field_simp [hs_pos.ne', hd_ne]
    ring
  · rw [Matrix.det_fin_two]
    simp only [weylJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx0, hx1, hgrad_y]
    field_simp [hs_pos.ne', hd_ne]
    rw [hs_sq]
    ring
  · intro hg_ne
    have hpoly_ne : q z 1 1 * (partialP 0 y z) ^ 2 -
        2 * q z 0 1 * partialP 0 y z * partialP 1 y z + q z 0 0 * (partialP 1 y z) ^ 2 ≠ 0 := by
      intro h0
      apply hg_ne
      rw [hgrad_y, h0, mul_zero]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, weylJacobian, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one,
        mul_one, mul_zero, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      simp only [hx0, hx1, hgrad_y] <;>
      field_simp [hs_pos.ne', hd_ne] <;>
      simp only [hs_sq] <;>
      simp only [hdet_exp, hsym] <;>
      rw [div_eq_iff (by convert hpoly_ne using 1; ring)] <;>
      ring

/-- In isothermal coordinates `q z = lam • 1` (`lam > 0`), the Hodge conjugacy `dx = *_q dy`
reduces verbatim to the planar Cauchy-Riemann equations `∂_0 x = -∂_1 y`, `∂_1 x = ∂_0 y`. -/
theorem isothermal_cauchy_riemann {q : Plane → BaseMat} {y x : Plane → ℝ} {z : Plane} {lam : ℝ}
    (hlam : 0 < lam) (hq : q z = lam • (1 : BaseMat))
    (hconj : ∀ a : Fin 2, partialP a x z = hodgeStar q y z a) :
    partialP 0 x z = -partialP 1 y z ∧ partialP 1 x z = partialP 0 y z := by
  have hdet : (q z).det = lam ^ 2 := by
    rw [hq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : (q z)⁻¹ = lam⁻¹ • (1 : BaseMat) := by
    have hmul : q z * (lam⁻¹ • (1 : BaseMat)) = 1 := by
      rw [hq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hlam.ne', one_smul]
    exact Matrix.inv_eq_right_inv hmul
  have hsqrt : Real.sqrt (q z).det = lam := by
    rw [hdet, Real.sqrt_sq hlam.le]
  constructor
  · rw [hconj 0, hodgeStar, hsqrt, hinv]
    simp [hlam.ne']
  · rw [hconj 1, hodgeStar, hsqrt, hinv]
    simp [hlam.ne']

/-! ## §11.5 25-Component Coordinate Ricci Transfer to `Weyl.Vacuum` -/

/-- Standard basis vector on `Slot → ℝ`. -/
def slotBasis (s : Slot) : Slot → ℝ := Pi.single s 1

/-- Standard coordinate projection on `Slot → ℝ`. -/
def slotProj (s : Slot) : (Slot → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s

lemma slotFrame (u : Slot → ℝ) : u = ∑ s : Slot, slotProj s u • slotBasis s := by
  funext t
  simp [slotProj, slotBasis, Pi.single_apply]

/-- Projection from 5D coordinates `Slot → ℝ` onto the 2D orbit plane `Plane`. -/
def liftPlane : (Slot → ℝ) →L[ℝ] Plane :=
  (slotProj (.inl 0)).prod (slotProj (.inl 1))

lemma liftPlane_apply (v : Slot → ℝ) : liftPlane v = (v (.inl 0), v (.inl 1)) := rfl

lemma liftPlane_slotBasis (s : Slot) :
    liftPlane (slotBasis s) = match s with
      | .inl a => dir a
      | .inr _ => 0 := by
  cases s with
  | inl a => fin_cases a <;> rfl
  | inr i =>
    ext <;> simp [liftPlane, slotProj, slotBasis]

/-- Lifting an invariant planar scalar `f : Plane → ℝ` to `Slot → ℝ` turns
`Coordinate.partialAlong slotBasis` into `WeylBlackLens.rate`. -/
theorem partialAlong_lift (f : Plane → ℝ) (v : Slot → ℝ) (s : Slot)
    (hf : DifferentiableAt ℝ f (liftPlane v)) :
    Coordinate.partialAlong slotBasis s (fun u => f (liftPlane u)) v =
      rate s f (liftPlane v) := by
  unfold Coordinate.partialAlong
  change fderiv ℝ (f ∘ liftPlane) v (slotBasis s) = _
  rw [fderiv_comp v hf liftPlane.differentiableAt, ContinuousLinearMap.comp_apply,
    liftPlane.fderiv, liftPlane_slotBasis]
  cases s with
  | inl a => rfl
  | inr i => simp [rate]

/-- Lifting a 2D map `F : Plane → Plane` to a 5D fiber-preserving map on `Slot → ℝ`. -/
def liftMap (F : Plane → Plane) (v : Slot → ℝ) : Slot → ℝ
  | .inl 0 => (F (liftPlane v)).1
  | .inl 1 => (F (liftPlane v)).2
  | .inr i => v (.inr i)

lemma liftPlane_liftMap (F : Plane → Plane) (v : Slot → ℝ) :
    liftPlane (liftMap F v) = F (liftPlane v) := by
  ext <;> rfl

/-- Jacobian of `liftMap F` is block-diagonal `fromBlocks (J_F) 0 0 1`. -/
theorem jacobian_liftMap {F : Plane → Plane} {v : Slot → ℝ}
    (hF : DifferentiableAt ℝ F (liftPlane v)) :
    Coordinate.jacobian slotBasis slotProj (liftMap F) v =
      Matrix.fromBlocks
        (weylJacobian (fun z => (F z).1) (fun z => (F z).2) (liftPlane v)) 0 0 (1 : Mat) := by
  have hF1 : DifferentiableAt ℝ (fun z => (F z).1) (liftPlane v) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp _ hF
  have hF2 : DifferentiableAt ℝ (fun z => (F z).2) (liftPlane v) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp _ hF
  ext i j
  unfold Coordinate.jacobian
  cases i with
  | inl a =>
    fin_cases a
    · change Coordinate.partialAlong slotBasis j (fun u => (F (liftPlane u)).1) v = _
      rw [partialAlong_lift (fun z => (F z).1) v j hF1]
      cases j with
      | inl b =>
        fin_cases b <;>
          simp [rate, partialP, weylJacobian, Matrix.fromBlocks_apply₁₁]
      | inr k => simp [rate, Matrix.fromBlocks_apply₁₂]
    · change Coordinate.partialAlong slotBasis j (fun u => (F (liftPlane u)).2) v = _
      rw [partialAlong_lift (fun z => (F z).2) v j hF2]
      cases j with
      | inl b =>
        fin_cases b <;>
          simp [rate, partialP, weylJacobian, Matrix.fromBlocks_apply₁₁]
      | inr k => simp [rate, Matrix.fromBlocks_apply₁₂]
  | inr m =>
    change Coordinate.partialAlong slotBasis j (fun u => slotProj (.inr m) u) v = _
    unfold Coordinate.partialAlong
    rw [(slotProj (.inr m)).fderiv]
    cases j with
    | inl b => simp [slotProj, slotBasis, Matrix.fromBlocks_apply₂₁]
    | inr k => simp [slotProj, slotBasis, Pi.single_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- For an invariant smooth 5D metric `M : Plane → Matrix Slot Slot ℝ`, the lifted
coordinate Christoffel symbols equal `Coordinate.christoffel rate M (liftPlane v)`. -/
theorem christoffel_lift {M : Plane → Matrix Slot Slot ℝ} {v : Slot → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) (liftPlane v)) (a b c : Slot) :
    Coordinate.christoffel (Coordinate.partialAlong slotBasis) (fun u => M (liftPlane u)) v a b c =
      Coordinate.christoffel rate M (liftPlane v) a b c := by
  unfold Coordinate.christoffel
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialAlong_lift (fun z => M z c k) v b (hM c k),
    partialAlong_lift (fun z => M z b k) v c (hM b k),
    partialAlong_lift (fun z => M z b c) v k (hM b c)]

/-- For a smooth nonsingular invariant 5D metric `M : Plane → Matrix Slot Slot ℝ` on an
open planar domain `V`, the lifted coordinate Ricci tensor equals
`Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate M)) (liftPlane v)`. -/
theorem ricci_lift {M : Plane → Matrix Slot Slot ℝ} {V : Set Plane} {v : Slot → ℝ}
    (hV : IsOpen V) (hv : liftPlane v ∈ V)
    (hM : ∀ i j, ContDiffOn ℝ 2 (fun z => M z i j) V)
    (hdet : ∀ z ∈ V, (M z).det ≠ 0) (b a : Slot) :
    Coordinate.ricci
        (Coordinate.riemann (Coordinate.partialAlong slotBasis)
          (Coordinate.christoffel (Coordinate.partialAlong slotBasis) (fun u => M (liftPlane u))))
        v b a =
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate M))
        (liftPlane v) b a := by
  have hM_diff : ∀ z ∈ V, ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z :=
    fun z hz i j => ((hM i j).contDiffAt (hV.mem_nhds hz)).differentiableAt (by norm_num)
  have hpre_open : IsOpen (liftPlane ⁻¹' V) := hV.preimage liftPlane.continuous
  have hΓ_ev : ∀ c d e : Slot,
      (fun u => Coordinate.christoffel (Coordinate.partialAlong slotBasis)
          (fun w => M (liftPlane w)) u c d e) =ᶠ[𝓝 v]
        fun u => Coordinate.christoffel rate M (liftPlane u) c d e := by
    intro c d e
    filter_upwards [hpre_open.mem_nhds hv] with u hu
    exact christoffel_lift (hM_diff (liftPlane u) hu) c d e
  have hΓ_diff : ∀ c d e : Slot,
      DifferentiableAt ℝ (fun z => Coordinate.christoffel rate M z c d e) (liftPlane v) := by
    intro c d e
    have hz_nhds : V ∈ 𝓝 (liftPlane v) := hV.mem_nhds hv
    have hM_at : ∀ i j, ContDiffAt ℝ 2 (fun z => M z i j) (liftPlane v) :=
      fun i j => (hM i j).contDiffAt hz_nhds
    have hInv_diff : ∀ k, DifferentiableAt ℝ (fun z => (M z)⁻¹ c k) (liftPlane v) :=
      fun k => (contDiffAt_inv_entry (fun i j => (hM_at i j).of_le (by norm_num))
        (hdet (liftPlane v) hv) c k).differentiableAt one_ne_zero
    have hrate_diff : ∀ (s : Slot) (i j : Slot),
        DifferentiableAt ℝ (fun z => rate s (fun w => M w i j) z) (liftPlane v) := by
      intro s i j
      cases s with
      | inl α => exact differentiableAt_partialP (hM_at i j) α
      | inr _ => exact differentiableAt_const 0
    unfold Coordinate.christoffel
    exact (DifferentiableAt.fun_sum fun k _ =>
      (hInv_diff k).fun_mul (((hrate_diff d e k).fun_add (hrate_diff e d k)).fun_sub
        (hrate_diff k d e))).const_mul _
  unfold Coordinate.ricci Coordinate.riemann
  refine Finset.sum_congr rfl fun c _ => ?_
  have hd1 : Coordinate.partialAlong slotBasis c
      (fun u => Coordinate.christoffel (Coordinate.partialAlong slotBasis)
        (fun w => M (liftPlane w)) u c a b) v =
      rate c (fun z => Coordinate.christoffel rate M z c a b) (liftPlane v) := by
    rw [Coordinate.partialAlong_congr_nhds slotBasis (hΓ_ev c a b) c,
      partialAlong_lift _ v c (hΓ_diff c a b)]
  have hd2 : Coordinate.partialAlong slotBasis a
      (fun u => Coordinate.christoffel (Coordinate.partialAlong slotBasis)
        (fun w => M (liftPlane w)) u c c b) v =
      rate a (fun z => Coordinate.christoffel rate M z c c b) (liftPlane v) := by
    rw [Coordinate.partialAlong_congr_nhds slotBasis (hΓ_ev c c b) a,
      partialAlong_lift _ v a (hΓ_diff c c b)]
  rw [hd1, hd2]
  simp_rw [christoffel_lift (hM_diff (liftPlane v) hv)]

/-- 25-component coordinate Ricci transfer (§11.5):
if a smooth diffeomorphism `F : U → {p : Plane | 0 < p.1}` pulls back `w.metric A`
to a smooth Ricci-flat block metric `blockMetric q G` on `U`, then ALL 25 coordinate
components `w.ricci A p i j` vanish on the open half-plane `{p : Plane | 0 < p.1}`. -/
theorem weyl_ricci_eq_zero_of_pullback
    {w : Weyl} {U : Set Plane} {F : Plane → Plane}
    {q : Plane → BaseMat} {G : Plane → Mat} {A : Plane → ℝ}
    (hU : IsOpen U)
    (hF_smooth : ContDiffOn ℝ ∞ F U)
    (hF_maps : MapsTo F U {p : Plane | 0 < p.1})
    (hF_surj : {p : Plane | 0 < p.1} ⊆ F '' U)
    (hq_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hG_det : ∀ z ∈ U, (G z).det < 0)
    (hA_smooth : ContDiffOn ℝ ∞ A {p : Plane | 0 < p.1})
    (hA_pos : ∀ p, 0 < p.1 → 0 < A p)
    (hwg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun p => w.g p i j) {p : Plane | 0 < p.1})
    (hwg_symm : ∀ p, 0 < p.1 → (w.g p)ᵀ = w.g p)
    (hwg_det : ∀ p, 0 < p.1 → (w.g p).det ≠ 0)
    (hpb_base : ∀ z ∈ U,
      (weylJacobian (fun u => (F u).1) (fun u => (F u).2) z)ᵀ *
        (A (F z) • (1 : BaseMat)) *
        weylJacobian (fun u => (F u).1) (fun u => (F u).2) z = q z)
    (hpb_gram : ∀ z ∈ U, w.g (F z) = G z)
    (hric_start : ∀ z ∈ U, ∀ i j : Slot,
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
        z i j = 0) :
    ∀ p, 0 < p.1 → ∀ i j : Slot, w.ricci A p i j = 0 := by
  let V : Set Plane := {p : Plane | 0 < p.1}
  have hV_open : IsOpen V := isOpen_lt continuous_const continuous_fst
  let U5 : Set (Slot → ℝ) := liftPlane ⁻¹' U
  let V5 : Set (Slot → ℝ) := liftPlane ⁻¹' V
  have hU5_open : IsOpen U5 := hU.preimage liftPlane.continuous
  have hV5_open : IsOpen V5 := hV_open.preimage liftPlane.continuous
  have hF5_smooth : ContDiffOn ℝ ∞ (liftMap F) U5 := by
    rw [contDiffOn_pi]
    intro s
    cases s with
    | inl a =>
      fin_cases a
      · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hF_smooth).comp
          liftPlane.contDiff.contDiffOn (fun _ hu => hu)
      · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hF_smooth).comp
          liftPlane.contDiff.contDiffOn (fun _ hu => hu)
    | inr i => exact (slotProj (.inr i)).contDiff.contDiffOn
  have hF5_maps : MapsTo (liftMap F) U5 V5 := fun v hv => by
    change liftPlane (liftMap F v) ∈ V
    rw [liftPlane_liftMap]
    exact hF_maps hv
  have hM_G_smooth : ∀ i j : Slot, ContDiffOn ℝ ∞ (fun u => w.metric A (liftPlane u) i j) V5 := by
    intro i j
    have hcomp : ContDiffOn ℝ ∞ (fun p => w.metric A p i j) V := by
      cases i with
      | inl a =>
        cases j with
        | inl b =>
          by_cases hab : a = b
          · subst hab
            simpa [Weyl.metric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply] using hA_smooth
          · simpa [Weyl.metric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hab] using
              (contDiffOn_const (c := (0 : ℝ)))
        | inr k => simpa [Weyl.metric, Matrix.fromBlocks_apply₁₂] using contDiffOn_const
      | inr m =>
        cases j with
        | inl b => simpa [Weyl.metric, Matrix.fromBlocks_apply₂₁] using contDiffOn_const
        | inr k => simpa [Weyl.metric, Matrix.fromBlocks_apply₂₂] using hwg_smooth m k
    exact hcomp.comp liftPlane.contDiff.contDiffOn (fun _ hv => hv)
  have hM_g_smooth : ∀ i j : Slot, ContDiffOn ℝ ∞ (fun u => blockMetric q G (liftPlane u) i j) U5 := by
    intro i j
    have hcomp : ContDiffOn ℝ ∞ (fun z => blockMetric q G z i j) U := by
      cases i with
      | inl a =>
        cases j with
        | inl b => exact hq_smooth a b
        | inr k => simpa [blockMetric, Matrix.fromBlocks_apply₁₂] using contDiffOn_const
      | inr m =>
        cases j with
        | inl b => simpa [blockMetric, Matrix.fromBlocks_apply₂₁] using contDiffOn_const
        | inr k => exact hG_smooth m k
    exact hcomp.comp liftPlane.contDiff.contDiffOn (fun _ hu => hu)
  have hM_G_symm : ∀ u ∈ V5, (w.metric A (liftPlane u)).IsSymm := by
    intro u hu
    unfold Matrix.IsSymm Weyl.metric
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.transpose_zero, hwg_symm _ hu]
  have hM_G_det : ∀ u ∈ V5, (w.metric A (liftPlane u)).det ≠ 0 := by
    intro u hu
    unfold Weyl.metric
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact mul_ne_zero (pow_ne_zero 2 (hA_pos _ hu).ne') (hwg_det _ hu)
  have hM_g_det : ∀ u ∈ U5, (blockMetric q G (liftPlane u)).det ≠ 0 := by
    intro u hu
    unfold blockMetric
    rw [Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero (hq_pos _ hu).det_ne_zero (hG_det _ hu).ne
  have hpb5 : ∀ u ∈ U5,
      blockMetric q G (liftPlane u) =
        (Coordinate.jacobian slotBasis slotProj (liftMap F) u).transpose *
          w.metric A (liftPlane (liftMap F u)) *
          Coordinate.jacobian slotBasis slotProj (liftMap F) u := by
    intro u hu
    have hFu_diff : DifferentiableAt ℝ F (liftPlane u) :=
      (hF_smooth.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
    rw [jacobian_liftMap hFu_diff, liftPlane_liftMap]
    unfold Weyl.metric blockMetric
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
      hpb_base _ hu, hpb_gram _ hu]
  intro p hp
  obtain ⟨z, hzU, rfl⟩ := hF_surj hp
  let v : Slot → ℝ := fun s => match s with
    | .inl 0 => z.1
    | .inl 1 => z.2
    | .inr _ => 0
  have hv_plane : liftPlane v = z := by ext <;> rfl
  have hvU5 : v ∈ U5 := by change liftPlane v ∈ U; rwa [hv_plane]
  let J := Coordinate.jacobian slotBasis slotProj (liftMap F) v
  have hdetJ : J.det ≠ 0 := by
    have hd := congrArg Matrix.det (hpb5 v hvU5)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    intro h0
    apply hM_g_det v hvU5
    rw [hd]; change J.det * _ * J.det = 0; rw [h0]; ring
  let Rmat : Matrix Slot Slot ℝ := fun r c => w.ricci A (F z) r c
  have hmat0 : J.transpose * Rmat * J = 0 := by
    ext b a
    simp only [Matrix.zero_apply]
    rw [Coordinate.pullback_entry Rmat J b a]
    have hpb_ric := Coordinate.ricci_pullback slotBasis slotProj slotFrame
      hU5_open hV5_open hF5_smooth hF5_maps hM_G_smooth hM_G_symm hM_g_smooth hpb5
      hM_g_det hM_G_det hvU5 b a
    have hL_eq :
        Coordinate.ricci
          (Coordinate.riemann (Coordinate.partialAlong slotBasis)
            (Coordinate.christoffel (Coordinate.partialAlong slotBasis)
              (fun u => blockMetric q G (liftPlane u)))) v b a = 0 := by
      have hM2 : ∀ i j, ContDiffOn ℝ 2 (fun w => blockMetric q G w i j) U := by
        intro i j
        cases i with
        | inl c =>
          cases j with
          | inl d => exact (hq_smooth c d).of_le (by simp)
          | inr k => simpa [blockMetric, Matrix.fromBlocks_apply₁₂] using contDiffOn_const
        | inr m =>
          cases j with
          | inl d => simpa [blockMetric, Matrix.fromBlocks_apply₂₁] using contDiffOn_const
          | inr k => exact (hG_smooth m k).of_le (by simp)
      rw [ricci_lift hU (by rwa [hv_plane]) hM2 (fun w hw => by
        unfold blockMetric; rw [Matrix.det_fromBlocks_zero₁₂]
        exact mul_ne_zero (hq_pos w hw).det_ne_zero (hG_det w hw).ne) b a, hv_plane]
      exact hric_start z hzU b a
    have hR_eq : ∀ r c : Slot,
        Coordinate.ricci
          (Coordinate.riemann (Coordinate.partialAlong slotBasis)
            (Coordinate.christoffel (Coordinate.partialAlong slotBasis)
              (fun u => w.metric A (liftPlane u)))) (liftMap F v) r c =
          Rmat r c := by
      intro r c
      have hM2 : ∀ i j, ContDiffOn ℝ 2 (fun y => w.metric A y i j) V := by
        intro i j
        cases i with
        | inl d =>
          cases j with
          | inl e =>
            by_cases hde : d = e
            · subst hde
              simpa [Weyl.metric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply] using
                hA_smooth.of_le (by simp)
            · simpa [Weyl.metric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hde] using
                (contDiffOn_const (c := (0 : ℝ)))
          | inr k => simpa [Weyl.metric, Matrix.fromBlocks_apply₁₂] using contDiffOn_const
        | inr m =>
          cases j with
          | inl e => simpa [Weyl.metric, Matrix.fromBlocks_apply₂₁] using contDiffOn_const
          | inr k => simpa [Weyl.metric, Matrix.fromBlocks_apply₂₂] using
              (hwg_smooth m k).of_le (by simp)
      have hv_img : liftPlane (liftMap F v) ∈ V := by
        rw [liftPlane_liftMap, hv_plane]; exact hp
      rw [ricci_lift hV_open hv_img hM2 (fun y hy => by
        unfold Weyl.metric
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact mul_ne_zero (pow_ne_zero 2 (hA_pos y hy).ne') (hwg_det y hy)) r c,
        liftPlane_liftMap, hv_plane]
      rfl
    simp_rw [hR_eq] at hpb_ric
    rw [hL_eq] at hpb_ric
    exact hpb_ric.symm
  have hR0 : Rmat = 0 := by
    have hJt : IsUnit J.transpose.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
    have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hdetJ
    calc
      Rmat = 1 * Rmat * 1 := by simp
      _ = ((J.transpose)⁻¹ * J.transpose) * Rmat * (J * J⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hJt, Matrix.mul_nonsing_inv _ hJ]
      _ = (J.transpose)⁻¹ * (J.transpose * Rmat * J) * J⁻¹ := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hmat0, Matrix.mul_zero, Matrix.zero_mul]
  intro i j
  exact congr_fun (congr_fun hR0 i) j

/-- Assembles `Weyl.Vacuum w S` from `w.Chart S` and a smooth Ricci-flat pullback
on an open domain `U` mapping onto `{p : Plane | 0 < p.1}`. -/
theorem weyl_vacuum_of_pullback
    {w : Weyl} {S : Finset ℝ} {U : Set Plane} {F : Plane → Plane}
    {q : Plane → BaseMat} {G : Plane → Mat} {A : Plane → ℝ}
    (hchart : w.Chart S)
    (hU : IsOpen U)
    (hF_smooth : ContDiffOn ℝ ∞ F U)
    (hF_maps : MapsTo F U {p : Plane | 0 < p.1})
    (hF_surj : {p : Plane | 0 < p.1} ⊆ F '' U)
    (hq_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hG_det : ∀ z ∈ U, (G z).det < 0)
    (hA_smooth : ContDiffOn ℝ ∞ A {p : Plane | 0 < p.1})
    (hA_pos : ∀ p, 0 < p.1 → 0 < A p)
    (hwg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun p => w.g p i j) {p : Plane | 0 < p.1})
    (hpb_base : ∀ z ∈ U,
      (weylJacobian (fun u => (F u).1) (fun u => (F u).2) z)ᵀ *
        (A (F z) • (1 : BaseMat)) *
        weylJacobian (fun u => (F u).1) (fun u => (F u).2) z = q z)
    (hpb_gram : ∀ z ∈ U, w.g (F z) = G z)
    (hric_start : ∀ z ∈ U, ∀ i j : Slot,
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
        z i j = 0) :
    w.Vacuum S where
  toChart := hchart
  einstein := by
    have hV_open : IsOpen {p : Plane | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have hwg_det : ∀ p, 0 < p.1 → (w.g p).det ≠ 0 := fun p hp => by
      rw [hchart.area p hp]
      have : 0 < p.1 ^ 2 / 4 := by positivity
      linarith
    have hric := weyl_ricci_eq_zero_of_pullback hU hF_smooth hF_maps hF_surj
      hq_smooth hq_pos hG_smooth hG_det hA_smooth hA_pos hwg_smooth
      (fun p hp => hchart.symmetry p hp.le) hwg_det hpb_base hpb_gram hric_start
    refine ⟨A, fun p hp => ⟨hA_pos p hp, (hA_smooth.contDiffAt (hV_open.mem_nhds hp)).of_le (by simp),
      hric p hp⟩⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
