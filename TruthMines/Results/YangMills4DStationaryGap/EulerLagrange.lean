/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TruthMines.Results.YangMills4DStationaryGap.CenterFlipWitness

/-!
# Exact 6-Plaquette `SU(2)` Lattice Euler–Lagrange Stationarity Equations on `ℤ⁴`

Constructs smooth single-link `SU(2)` Pauli rotation curves `singleLinkCurve U e₀ c` and derives
from `IsStationaryWilsonZ4 U` the exact finite 6-plaquette quaternion star stationarity identity
`sum_star_su2Im_eq_zero` at every link `(x₀, μ₀) ∈ E(ℤ⁴)` and color `c ∈ Fin 3`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-- Orthonormal basis `{i σ₃, i σ₂, i σ₁}` of the Lie algebra `𝔰𝔲(2)` satisfying `Xᴴ = -X`,
`tr X = 0`, and `X² = -I₂`. -/
def su2Gen : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![Complex.I, 0; 0, -Complex.I]
  | 1 => !![0, 1; -1, 0]
  | 2 => !![0, Complex.I; Complex.I, 0]

theorem su2Gen_conjTranspose (c : Fin 3) : (su2Gen c)ᴴ = -su2Gen c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [su2Gen]

theorem su2Gen_sq (c : Fin 3) : su2Gen c * su2Gen c = -1 := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two]

/-- Closed-form one-parameter `SU(2)` rotation `cos t · I₂ + sin t · X_c`. -/
noncomputable def su2RotMat (c : Fin 3) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • su2Gen c

private theorem cos_sq_add_sin_sq_complex (t : ℝ) :
    (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq t

theorem su2RotMat_mem_SUN (c : Fin 3) (t : ℝ) : su2RotMat c t ∈ SUN 2 := by
  rw [SUN, Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    change su2RotMat c t * (su2RotMat c t)ᴴ = 1
    unfold su2RotMat
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, su2Gen_conjTranspose]
    have hcos : star (Real.cos t : ℂ) = (Real.cos t : ℂ) := Complex.conj_ofReal (Real.cos t)
    have hsin : star (Real.sin t : ℂ) = (Real.sin t : ℂ) := Complex.conj_ofReal (Real.sin t)
    rw [hcos, hsin]
    calc ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • su2Gen c) *
            ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • (-su2Gen c))
        = ((Real.cos t : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            ((Real.sin t : ℂ) ^ 2) • (su2Gen c * su2Gen c) := by
          ext i j
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, smul_neg, Matrix.add_apply,
            Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, sq]
          ring
      _ = ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [su2Gen_sq, smul_neg, sub_neg_eq_add, add_smul]
      _ = 1 := by rw [cos_sq_add_sin_sq_complex, one_smul]
  · fin_cases c <;> {
      unfold su2RotMat su2Gen
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl
      have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
      rw [h1, h2]
      calc _ = (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 := by
            ring_nf; try simp [Complex.I_sq]
        _ = 1 := cos_sq_add_sin_sq_complex t
    }

/-- One-parameter `SUN 2` subgroup `t ↦ exp(t X_c)`. -/
noncomputable def su2RotSUN (c : Fin 3) (t : ℝ) : SUN 2 :=
  ⟨su2RotMat c t, su2RotMat_mem_SUN c t⟩

@[simp] theorem su2RotSUN_zero (c : Fin 3) : su2RotSUN c 0 = 1 := by
  ext i j
  change su2RotMat c 0 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  simp [su2RotMat]

private theorem hasDerivAt_su2RotMat_entry (c : Fin 3) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => su2RotMat c s i j)
      ((-(Real.sin t : ℂ)) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        (Real.cos t : ℂ) * su2Gen c i j) t := by
  have hc : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
    rw [← Complex.ofReal_neg]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hs : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos t : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  have heq : (fun s : ℝ => su2RotMat c s i j) =
      fun s : ℝ => (Real.cos s : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        (Real.sin s : ℂ) * su2Gen c i j := by
    funext s; simp [su2RotMat]
  rw [heq]
  convert (hc.mul_const _).add (hs.mul_const _) using 1

private theorem hasDerivAt_su2RotMat_zero_entry (c : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => su2RotMat c s i j) (su2Gen c i j) 0 := by
  simpa using hasDerivAt_su2RotMat_entry c 0 i j

/-- Single-link perturbation curve `γ(t)(e₀) = su2RotSUN c t * U e₀`, `γ(t)(e) = U e` (`e ≠ e₀`). -/
noncomputable def singleLinkCurve (U : LinkField (SUN 2)) (e₀ : LinkZ4) (c : Fin 3) (t : ℝ) :
    LinkField (SUN 2) :=
  fun e => if e = e₀ then su2RotSUN c t * U e₀ else U e

@[simp] theorem singleLinkCurve_zero (U : LinkField (SUN 2)) (e₀ : LinkZ4) (c : Fin 3) :
    singleLinkCurve U e₀ c 0 = U := by
  funext e
  by_cases h : e = e₀
  · subst h; simp [singleLinkCurve]
  · simp [singleLinkCurve, h]

theorem differentiableAt_singleLinkCurve (U : LinkField (SUN 2)) (e₀ : LinkZ4) (c : Fin 3)
    (e : LinkZ4) (i j : Fin 2) :
    DifferentiableAt ℝ (fun t : ℝ => (singleLinkCurve U e₀ c t e).1 i j) 0 := by
  by_cases h : e = e₀
  · subst h
    have heq : (fun t : ℝ => (singleLinkCurve U e c t e).1 i j) =
        fun t : ℝ => ∑ k : Fin 2, su2RotMat c t i k * (U e).1 k j := by
      funext t
      simp [singleLinkCurve, su2RotSUN, Matrix.mul_apply]
    rw [heq]
    exact DifferentiableAt.fun_sum fun k _ =>
      (hasDerivAt_su2RotMat_zero_entry c i k).differentiableAt.mul (differentiableAt_const _)
  · have heq : (fun t : ℝ => (singleLinkCurve U e₀ c t e).1 i j) = fun _ => (U e).1 i j := by
      funext t; simp [singleLinkCurve, h]
    rw [heq]
    exact differentiableAt_const _

/-- The `c`-th quaternion imaginary coordinate `-(1/2) Re tr(X_c M)` of `M ∈ SU(2)`. -/
noncomputable def su2Im (c : Fin 3) (M : SUN 2) : ℝ :=
  -((su2Gen c * M.1).trace.re) / 2

/-- Forward oriented plaquette holonomy based at `x` along `(μ, ν)`. -/
def orientedPlaquetteZ4 {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (μ ν : Fin 4) : G :=
  U (x, μ) * U (shiftSiteZ4 x μ, ν) *
    (U (shiftSiteZ4 x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Backward-`ν` oriented plaquette holonomy starting along link `(x, μ)`. -/
def backwardPlaquetteZ4 {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (μ ν : Fin 4) : G :=
  let y := unShiftSiteZ4 x ν
  U (x, μ) * (U (shiftSiteZ4 y μ, ν))⁻¹ * (U (y, μ))⁻¹ * U (y, ν)

private theorem hasDerivAt_re_trace_su2Rot_mul (c : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun t : ℝ => (su2RotMat c t * M).trace.re) ((su2Gen c * M).trace.re) 0 := by
  have heq : (fun t : ℝ => (su2RotMat c t * M).trace.re) =
      fun t : ℝ => (Real.cos t) * M.trace.re + (Real.sin t) * (su2Gen c * M).trace.re := by
    funext t
    unfold su2RotMat
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [heq]
  have h1 := (Real.hasDerivAt_cos 0).mul_const M.trace.re
  have h2 := (Real.hasDerivAt_sin 0).mul_const (su2Gen c * M).trace.re
  convert h1.add h2 using 1
  simp

private theorem re_trace_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Aᴴ).trace.re = A.trace.re := by
  rw [Matrix.trace_conjTranspose]
  simp

private theorem hasDerivAt_plaquetteDefect_fwd_lt (U : LinkField (SUN 2))
    (x₀ : SiteZ4) {μ₀ ν : Fin 4} (h : μ₀ < ν) (c : Fin 3) :
    HasDerivAt (fun t : ℝ =>
        plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq x₀ μ₀ ν h))
      (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν)) 0 := by
  have hne : μ₀ ≠ ν := ne_of_lt h
  have hl2 : (shiftSiteZ4 x₀ μ₀, ν) ≠ (x₀, μ₀) := fun he => hne.symm (Prod.mk.inj he).2
  have hl4 : (x₀, ν) ≠ (x₀, μ₀) := fun he => hne.symm (Prod.mk.inj he).2
  have hl3 : (shiftSiteZ4 x₀ ν, μ₀) ≠ (x₀, μ₀) := by
    intro he
    have hv := congrFun (Prod.mk.inj he).1 ν
    simp [shiftSiteZ4] at hv
  have hhol : ∀ t : ℝ,
      (plaquetteHolonomyZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq x₀ μ₀ ν h)).1 =
        su2RotMat c t * (orientedPlaquetteZ4 U x₀ μ₀ ν).1 := by
    intro t
    unfold plaquetteHolonomyZ4 orientedPlaquetteZ4 mkPlaq
    dsimp only
    simp [singleLinkCurve, hl2, hl3, hl4, su2RotSUN, mul_assoc]
  have hfun : (fun t : ℝ =>
      plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq x₀ μ₀ ν h)) =
      fun t : ℝ => 1 - (su2RotMat c t * (orientedPlaquetteZ4 U x₀ μ₀ ν).1).trace.re / 2 := by
    funext t; unfold plaquetteDefectZ4; rw [hhol t]; norm_num
  rw [hfun]
  have hd := (hasDerivAt_re_trace_su2Rot_mul c (orientedPlaquetteZ4 U x₀ μ₀ ν).1).div_const (2 : ℝ)
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd using 1
  simp [su2Im, neg_div]

private theorem hasDerivAt_plaquetteDefect_fwd_gt (U : LinkField (SUN 2))
    (x₀ : SiteZ4) {μ₀ ν : Fin 4} (h : ν < μ₀) (c : Fin 3) :
    HasDerivAt (fun t : ℝ =>
        plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq x₀ ν μ₀ h))
      (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν)) 0 := by
  have hne : ν ≠ μ₀ := ne_of_lt h
  have hl1 : (x₀, ν) ≠ (x₀, μ₀) := fun he => hne (Prod.mk.inj he).2
  have hl3 : (shiftSiteZ4 x₀ μ₀, ν) ≠ (x₀, μ₀) := fun he => hne (Prod.mk.inj he).2
  have hl2 : (shiftSiteZ4 x₀ ν, μ₀) ≠ (x₀, μ₀) := by
    intro he
    have hv := congrFun (Prod.mk.inj he).1 ν
    simp [shiftSiteZ4] at hv
  have htr_eq : ∀ t : ℝ,
      (plaquetteHolonomyZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq x₀ ν μ₀ h)).1.trace.re =
        (su2RotMat c t * (orientedPlaquetteZ4 U x₀ μ₀ ν).1).trace.re := by
    intro t
    have hinv_p : (orientedPlaquetteZ4 U x₀ ν μ₀)⁻¹ = orientedPlaquetteZ4 U x₀ μ₀ ν := by
      unfold orientedPlaquetteZ4; group
    have hval : plaquetteHolonomyZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq x₀ ν μ₀ h) =
        orientedPlaquetteZ4 U x₀ ν μ₀ * (su2RotSUN c t)⁻¹ := by
      unfold plaquetteHolonomyZ4 orientedPlaquetteZ4 mkPlaq
      dsimp only
      simp [singleLinkCurve, hl1, hl2, hl3]
      group
    rw [hval, ← re_trace_conjTranspose]
    change (((orientedPlaquetteZ4 U x₀ ν μ₀ * (su2RotSUN c t)⁻¹)⁻¹).1).trace.re = _
    rw [mul_inv_rev, inv_inv, hinv_p]
    rfl
  have hfun : (fun t : ℝ =>
      plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq x₀ ν μ₀ h)) =
      fun t : ℝ => 1 - (su2RotMat c t * (orientedPlaquetteZ4 U x₀ μ₀ ν).1).trace.re / 2 := by
    funext t; unfold plaquetteDefectZ4; rw [htr_eq t]; norm_num
  rw [hfun]
  have hd := (hasDerivAt_re_trace_su2Rot_mul c (orientedPlaquetteZ4 U x₀ μ₀ ν).1).div_const (2 : ℝ)
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd using 1
  simp [su2Im, neg_div]

private theorem hasDerivAt_plaquetteDefect_bwd_lt (U : LinkField (SUN 2))
    (x₀ : SiteZ4) {μ₀ ν : Fin 4} (h : μ₀ < ν) (c : Fin 3) :
    HasDerivAt (fun t : ℝ =>
        plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t)
          (mkPlaq (unShiftSiteZ4 x₀ ν) μ₀ ν h))
      (su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν)) 0 := by
  let y := unShiftSiteZ4 x₀ ν
  have hne : μ₀ ≠ ν := ne_of_lt h
  have hl2 : (shiftSiteZ4 y μ₀, ν) ≠ (x₀, μ₀) := fun he => hne.symm (Prod.mk.inj he).2
  have hl4 : (y, ν) ≠ (x₀, μ₀) := fun he => hne.symm (Prod.mk.inj he).2
  have hl1 : (y, μ₀) ≠ (x₀, μ₀) := by
    intro he
    have hv := congrFun (Prod.mk.inj he).1 ν
    simp [y, unShiftSiteZ4] at hv
  have hl3 : (shiftSiteZ4 y ν, μ₀) = (x₀, μ₀) := by simp [y]
  have htr_eq : ∀ t : ℝ,
      (plaquetteHolonomyZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq y μ₀ ν h)).1.trace.re =
        (su2RotMat c t * (backwardPlaquetteZ4 U x₀ μ₀ ν).1).trace.re := by
    intro t
    have hval : plaquetteHolonomyZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq y μ₀ ν h) =
        U (y, μ₀) * U (shiftSiteZ4 y μ₀, ν) * (U (x₀, μ₀))⁻¹ *
          (su2RotSUN c t)⁻¹ * (U (y, ν))⁻¹ := by
      unfold plaquetteHolonomyZ4 mkPlaq
      dsimp only
      rw [hl3]
      simp [singleLinkCurve, hl1, hl2, hl4]
      group
    rw [hval, ← re_trace_conjTranspose]
    change (((U (y, μ₀) * U (shiftSiteZ4 y μ₀, ν) * (U (x₀, μ₀))⁻¹ *
        (su2RotSUN c t)⁻¹ * (U (y, ν))⁻¹)⁻¹).1).trace.re = _
    have hgrp : (U (y, μ₀) * U (shiftSiteZ4 y μ₀, ν) * (U (x₀, μ₀))⁻¹ *
        (su2RotSUN c t)⁻¹ * (U (y, ν))⁻¹)⁻¹ =
        U (y, ν) * su2RotSUN c t *
          (U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹) := by
      group
    rw [hgrp]
    change (((U (y, ν)).1 * su2RotMat c t) *
        ((U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹).1)).trace.re = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    unfold backwardPlaquetteZ4
    dsimp only
    have hassoc : (su2RotMat c t *
        ((U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹).1)) * (U (y, ν)).1 =
        su2RotMat c t *
          ((U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ * U (y, ν)).1) := by
      simp [mul_assoc]
    rw [hassoc]
  have hfun : (fun t : ℝ =>
      plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq y μ₀ ν h)) =
      fun t : ℝ => 1 - (su2RotMat c t * (backwardPlaquetteZ4 U x₀ μ₀ ν).1).trace.re / 2 := by
    funext t; unfold plaquetteDefectZ4; rw [htr_eq t]; norm_num
  rw [hfun]
  have hd := (hasDerivAt_re_trace_su2Rot_mul c (backwardPlaquetteZ4 U x₀ μ₀ ν).1).div_const (2 : ℝ)
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd using 1
  simp [su2Im, neg_div]

private theorem hasDerivAt_plaquetteDefect_bwd_gt (U : LinkField (SUN 2))
    (x₀ : SiteZ4) {μ₀ ν : Fin 4} (h : ν < μ₀) (c : Fin 3) :
    HasDerivAt (fun t : ℝ =>
        plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t)
          (mkPlaq (unShiftSiteZ4 x₀ ν) ν μ₀ h))
      (su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν)) 0 := by
  let y := unShiftSiteZ4 x₀ ν
  have hne : ν ≠ μ₀ := ne_of_lt h
  have hl1 : (y, ν) ≠ (x₀, μ₀) := fun he => hne (Prod.mk.inj he).2
  have hl3 : (shiftSiteZ4 y μ₀, ν) ≠ (x₀, μ₀) := fun he => hne (Prod.mk.inj he).2
  have hl4 : (y, μ₀) ≠ (x₀, μ₀) := by
    intro he
    have hv := congrFun (Prod.mk.inj he).1 ν
    simp [y, unShiftSiteZ4] at hv
  have hl2 : (shiftSiteZ4 y ν, μ₀) = (x₀, μ₀) := by simp [y]
  have htr_eq : ∀ t : ℝ,
      (plaquetteHolonomyZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq y ν μ₀ h)).1.trace.re =
        (su2RotMat c t * (backwardPlaquetteZ4 U x₀ μ₀ ν).1).trace.re := by
    intro t
    have hval : plaquetteHolonomyZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq y ν μ₀ h) =
        U (y, ν) * su2RotSUN c t *
          (U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹) := by
      unfold plaquetteHolonomyZ4 mkPlaq
      dsimp only
      rw [hl2]
      simp [singleLinkCurve, hl1, hl3, hl4]
      group
    rw [hval]
    change (((U (y, ν)).1 * su2RotMat c t) *
        ((U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹).1)).trace.re = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    unfold backwardPlaquetteZ4
    dsimp only
    have hassoc : (su2RotMat c t *
        ((U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹).1)) * (U (y, ν)).1 =
        su2RotMat c t *
          ((U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ * U (y, ν)).1) := by
      simp [mul_assoc]
    rw [hassoc]
  have hfun : (fun t : ℝ =>
      plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t) (mkPlaq y ν μ₀ h)) =
      fun t : ℝ => 1 - (su2RotMat c t * (backwardPlaquetteZ4 U x₀ μ₀ ν).1).trace.re / 2 := by
    funext t; unfold plaquetteDefectZ4; rw [htr_eq t]; norm_num
  rw [hfun]
  have hd := (hasDerivAt_re_trace_su2Rot_mul c (backwardPlaquetteZ4 U x₀ μ₀ ν).1).div_const (2 : ℝ)
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd using 1
  simp [su2Im, neg_div]

private def fwdStarPlaq (x₀ : SiteZ4) (μ₀ ν : Fin 4) (h : ν ≠ μ₀) : PlaquetteZ4 :=
  if hlt : μ₀ < ν then mkPlaq x₀ μ₀ ν hlt
  else mkPlaq x₀ ν μ₀ (lt_of_le_of_ne (not_lt.mp hlt) h)

private def bwdStarPlaq (x₀ : SiteZ4) (μ₀ ν : Fin 4) (h : ν ≠ μ₀) : PlaquetteZ4 :=
  if hlt : μ₀ < ν then mkPlaq (unShiftSiteZ4 x₀ ν) μ₀ ν hlt
  else mkPlaq (unShiftSiteZ4 x₀ ν) ν μ₀ (lt_of_le_of_ne (not_lt.mp hlt) h)

private def exactStarPlaquettes (x₀ : SiteZ4) (μ₀ : Fin 4) : Finset PlaquetteZ4 :=
  ((Finset.univ.erase μ₀).attach.image fun ν =>
      fwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) ∪
  ((Finset.univ.erase μ₀).attach.image fun ν =>
      bwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1)

private theorem plaquetteDefect_singleLink_const_of_notMem
    (U : LinkField (SUN 2)) (x₀ : SiteZ4) (μ₀ : Fin 4) (c : Fin 3)
    {p : PlaquetteZ4} (hp : p ∉ exactStarPlaquettes x₀ μ₀) (t : ℝ) :
    plaquetteDefectZ4 (singleLinkCurve U (x₀, μ₀) c t) p = plaquetteDefectZ4 U p := by
  rcases p with ⟨⟨x, α, β⟩, hαβ⟩
  have hlt : α < β := hαβ
  have hne_αβ : α ≠ β := ne_of_lt hlt
  have hl1 : (x, α) ≠ (x₀, μ₀) := by
    rintro he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    apply hp
    unfold exactStarPlaquettes
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    left
    refine ⟨β, Finset.mem_erase.mpr ⟨hne_αβ.symm, Finset.mem_univ _⟩, ?_⟩
    simp [fwdStarPlaq, hlt, mkPlaq]
  have hl4 : (x, β) ≠ (x₀, μ₀) := by
    rintro he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    apply hp
    unfold exactStarPlaquettes
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    left
    refine ⟨α, Finset.mem_erase.mpr ⟨hne_αβ, Finset.mem_univ _⟩, ?_⟩
    have hnot : ¬ β < α := not_lt.mpr (le_of_lt hlt)
    simp [fwdStarPlaq, hnot, mkPlaq]
  have hl3 : (shiftSiteZ4 x β, α) ≠ (x₀, μ₀) := by
    rintro he
    rcases Prod.mk.inj he with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 x₀ β := by rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'
    apply hp
    unfold exactStarPlaquettes
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    right
    refine ⟨β, Finset.mem_erase.mpr ⟨hne_αβ.symm, Finset.mem_univ _⟩, ?_⟩
    simp [bwdStarPlaq, hlt, mkPlaq]
  have hl2 : (shiftSiteZ4 x α, β) ≠ (x₀, μ₀) := by
    rintro he
    rcases Prod.mk.inj he with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 x₀ α := by rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'
    apply hp
    unfold exactStarPlaquettes
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    right
    refine ⟨α, Finset.mem_erase.mpr ⟨hne_αβ, Finset.mem_univ _⟩, ?_⟩
    have hnot : ¬ β < α := not_lt.mpr (le_of_lt hlt)
    simp [bwdStarPlaq, hnot, mkPlaq]
  unfold plaquetteDefectZ4 plaquetteHolonomyZ4
  dsimp only
  simp [singleLinkCurve, hl1, hl2, hl3, hl4]

/-- **Exact 6-Plaquette `SU(2)` Lattice Yang–Mills Euler–Lagrange Equation on `ℤ⁴`**:
For every configuration `U` satisfying `IsStationaryWilsonZ4 U`, every site `x₀ ∈ ℤ⁴`, every
direction `μ₀ ∈ Fin 4`, and every color index `c ∈ Fin 3`, the sum of the `c`-th quaternion
imaginary parts over the 6 oriented plaquettes starting along `(x₀, μ₀)` vanishes identically. -/
theorem sum_star_su2Im_eq_zero {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    (x₀ : SiteZ4) (μ₀ : Fin 4) (c : Fin 3) :
    ∑ ν ∈ Finset.univ.erase μ₀,
      (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
        su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν)) = 0 := by
  let γ := singleLinkCurve U (x₀, μ₀) c
  have h0 : HasDerivAt (fun t : ℝ => wilsonDefectActionZ4 (γ t)) 0 0 :=
    hstat.2 γ (singleLinkCurve_zero U (x₀, μ₀) c)
      ⟨{(x₀, μ₀)}, fun t e he => by
        simp only [Finset.mem_singleton] at he
        simp [γ, singleLinkCurve, he]⟩
      (differentiableAt_singleLinkCurve U (x₀, μ₀) c)
  let S_star := exactStarPlaquettes x₀ μ₀
  have haction : ∀ t : ℝ,
      wilsonDefectActionZ4 (γ t) =
        wilsonDefectActionZ4 U +
          ∑ p ∈ S_star, (plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 U p) := by
    intro t
    let δ : PlaquetteZ4 → ℝ := fun p => plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 U p
    have hδ0 : ∀ p ∉ S_star, δ p = 0 := fun p hp => by
      dsimp only [δ]
      rw [plaquetteDefect_singleLink_const_of_notMem U x₀ μ₀ c hp t, sub_self]
    have hδ_sum : Summable δ := summable_of_ne_finset_zero hδ0
    have heq : plaquetteDefectZ4 (γ t) = fun p => plaquetteDefectZ4 U p + δ p := by
      funext p; simp [δ]
    calc wilsonDefectActionZ4 (γ t)
        = ∑' p : PlaquetteZ4, (plaquetteDefectZ4 U p + δ p) := by
            unfold wilsonDefectActionZ4; rw [heq]
      _ = wilsonDefectActionZ4 U + ∑' p : PlaquetteZ4, δ p :=
            Summable.tsum_add hstat.1 hδ_sum
      _ = wilsonDefectActionZ4 U + ∑ p ∈ S_star, δ p := by
            rw [tsum_eq_sum hδ0]
  have hdisj : Disjoint
      ((Finset.univ.erase μ₀).attach.image fun ν =>
        fwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1)
      ((Finset.univ.erase μ₀).attach.image fun ν =>
        bwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) := by
    rw [Finset.disjoint_left]
    intro p hpf hpb
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hpf hpb
    rcases hpf with ⟨ν₁, hν₁, h1⟩
    rcases hpb with ⟨ν₂, hν₂, h2⟩
    have hsite1 : p.1.1 = x₀ := by
      rw [← h1]; unfold fwdStarPlaq; split_ifs <;> rfl
    have hsite2 : p.1.1 = unShiftSiteZ4 x₀ ν₂ := by
      rw [← h2]; unfold bwdStarPlaq; split_ifs <;> rfl
    have hcon := congrFun (hsite1.symm.trans hsite2) ν₂
    simp [unShiftSiteZ4] at hcon
    omega
  have hinj_fwd : ∀ (a b : { ν : Fin 4 // ν ∈ Finset.univ.erase μ₀ }),
      fwdStarPlaq x₀ μ₀ a.1 (Finset.mem_erase.mp a.2).1 =
        fwdStarPlaq x₀ μ₀ b.1 (Finset.mem_erase.mp b.2).1 → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Subtype.ext
    dsimp only at heq ⊢
    have ha_ne : a ≠ μ₀ := (Finset.mem_erase.mp ha).1
    have hb_ne : b ≠ μ₀ := (Finset.mem_erase.mp hb).1
    unfold fwdStarPlaq at heq
    split_ifs at heq with h1 h2 h2
    · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2
    · exfalso; exact ha_ne (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2
    · exfalso; exact hb_ne (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2.symm
    · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).1
  have hinj_bwd : ∀ (a b : { ν : Fin 4 // ν ∈ Finset.univ.erase μ₀ }),
      bwdStarPlaq x₀ μ₀ a.1 (Finset.mem_erase.mp a.2).1 =
        bwdStarPlaq x₀ μ₀ b.1 (Finset.mem_erase.mp b.2).1 → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Subtype.ext
    dsimp only at heq ⊢
    have hsite : unShiftSiteZ4 x₀ a = unShiftSiteZ4 x₀ b := by
      have hs1 : (bwdStarPlaq x₀ μ₀ a (Finset.mem_erase.mp ha).1).1.1 = unShiftSiteZ4 x₀ a := by
        unfold bwdStarPlaq; split_ifs <;> rfl
      have hs2 : (bwdStarPlaq x₀ μ₀ b (Finset.mem_erase.mp hb).1).1.1 = unShiftSiteZ4 x₀ b := by
        unfold bwdStarPlaq; split_ifs <;> rfl
      rw [← hs1, heq, hs2]
    by_contra hab
    have hcon := congrFun hsite a
    simp [unShiftSiteZ4, Function.update_of_ne hab] at hcon
  have hsum_eq : ∀ t : ℝ,
      wilsonDefectActionZ4 (γ t) =
        wilsonDefectActionZ4 U +
          ∑ ν ∈ (Finset.univ.erase μ₀).attach,
            ((plaquetteDefectZ4 (γ t) (fwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) -
                plaquetteDefectZ4 U (fwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1)) +
              (plaquetteDefectZ4 (γ t) (bwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) -
                plaquetteDefectZ4 U (bwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1))) := by
    intro t
    rw [haction t]
    congr 1
    unfold S_star exactStarPlaquettes
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hinj_fwd a b h),
      Finset.sum_image (fun a _ b _ h => hinj_bwd a b h),
      ← Finset.sum_add_distrib]
  have hd_each : ∀ ν ∈ (Finset.univ.erase μ₀).attach,
      HasDerivAt (fun t : ℝ =>
          (plaquetteDefectZ4 (γ t) (fwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) -
              plaquetteDefectZ4 U (fwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1)) +
            (plaquetteDefectZ4 (γ t) (bwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1) -
              plaquetteDefectZ4 U (bwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1)))
        (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν.1) +
          su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν.1)) 0 := by
    intro ν _
    have hdf : HasDerivAt (fun t : ℝ =>
        plaquetteDefectZ4 (γ t) (fwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1))
        (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν.1)) 0 := by
      unfold fwdStarPlaq
      split_ifs with hlt
      · exact hasDerivAt_plaquetteDefect_fwd_lt U x₀ hlt c
      · exact hasDerivAt_plaquetteDefect_fwd_gt U x₀
          (lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_erase.mp ν.2).1) c
    have hdb : HasDerivAt (fun t : ℝ =>
        plaquetteDefectZ4 (γ t) (bwdStarPlaq x₀ μ₀ ν.1 (Finset.mem_erase.mp ν.2).1))
        (su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν.1)) 0 := by
      unfold bwdStarPlaq
      split_ifs with hlt
      · exact hasDerivAt_plaquetteDefect_bwd_lt U x₀ hlt c
      · exact hasDerivAt_plaquetteDefect_bwd_gt U x₀
          (lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_erase.mp ν.2).1) c
    convert (hdf.sub_const _).add (hdb.sub_const _) using 1
  have hd_tot : HasDerivAt (fun t : ℝ => wilsonDefectActionZ4 (γ t))
      (∑ ν ∈ (Finset.univ.erase μ₀).attach,
        (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν.1) +
          su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν.1))) 0 := by
    have hfun_eq : (fun t : ℝ => wilsonDefectActionZ4 (γ t)) = _ := funext hsum_eq
    rw [hfun_eq]
    convert (HasDerivAt.fun_sum hd_each).const_add (wilsonDefectActionZ4 U) using 1
  have huniq := hd_tot.unique h0
  simpa [Finset.sum_attach (Finset.univ.erase μ₀)
    (fun ν => su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
      su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν))] using huniq

end TruthMines.Results.YangMills4DStationaryGap
