/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.Statement

/-!
# Stationary Axisymmetric Ergoregion Calculus, Quotient Causality, and Sparse Brinkmann Vacuum Reduction

Establishes:
1. Smooth 2D-to-4D planar lift calculus (`planarProjCLM4`), relating `pderiv4` on `ℝ⁴` to
   `pderiv2_1` and `pderiv2_2` on `ℝ × ℝ`, together with general real quotient Fréchet derivative
   helpers and mixed partial symmetry.
2. General properties of `stationaryAxisymMetric4 X h Y C` whenever `C > 0` and
   `h² - X Y = R² > 0`: exact `4 × 4` inverse matrix, `det g = -R² C² < 0`, Lorentzian signature
   `(-, +, +, +)` (`IsLorentzianMatrix4`), Killing equations for `T = ∂₀` and `Z = ∂₁`, temporal
   gradient `gradNormSq4 g temporalCoord4 = -Y / R² < 0`, and Rolle-theorem exclusion of quotient
   closed causal curves (`NoQuotientClosedCausalCurve4`).
3. Pointwise unimodular congruence `g(x) = Mᵀ g̃(x) M` (`M = [[1, 1, 0, 0], [0, 1, 0, 0], I₂]`)
   between `stationaryAxisymMetric4 A (A + R) (A + 2 R) C` and the sparse Brinkmann block metric
   `brinkmannBlockMetric4 A R C`, proving both `satisfiesEinsteinVacuum4_brinkmann_unit` (`R ≡ 1`)
   and `satisfiesEinsteinVacuum4_vanStockum` (`R = ρ`, `C = ρ^{-1/2}`, `A = ρ Ω`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.VacuumPhotonTorusCarlemanObstruction

/-! ### 1. Planar Projection, Quotient Fréchet Derivatives, and 2D-to-4D Derivative Bridge -/

/-- Continuous linear planar projection `x ↦ (x 2, x 3)` from `Vec4` to `ℝ × ℝ`. -/
def planarProjCLM4 : Vec4 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))

@[simp]
lemma planarProjCLM4_apply (x : Vec4) :
    planarProjCLM4 x = (x 2, x 3) := rfl

lemma basisVec4_apply_ite (μ ν : Fin 4) :
    basisVec4 μ ν = if ν = μ then (1 : ℝ) else 0 := by
  change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = μ then 1 else 0
  simp [Pi.single_apply]

@[simp]
lemma mkVec4_apply_0 (a b c d : ℝ) : mkVec4 a b c d 0 = a := rfl
@[simp]
lemma mkVec4_apply_1 (a b c d : ℝ) : mkVec4 a b c d 1 = b := rfl
@[simp]
lemma mkVec4_apply_2 (a b c d : ℝ) : mkVec4 a b c d 2 = c := rfl
@[simp]
lemma mkVec4_apply_3 (a b c d : ℝ) : mkVec4 a b c d 3 = d := rfl

lemma isOpen_planarCylinder4 {W : Set (ℝ × ℝ)} (hW : IsOpen W) :
    IsOpen (planarCylinder4 W) :=
  hW.preimage planarProjCLM4.continuous

lemma contDiffOn_planarLift4 {n : ℕ∞} {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ n F W) :
    ContDiffOn ℝ n (fun x : Vec4 => F (x 2, x 3)) (planarCylinder4 W) :=
  hF.comp planarProjCLM4.contDiff.contDiffOn (fun _ hx => hx)

lemma pderiv4_const (μ : Fin 4) (c : ℝ) (x : Vec4) :
    pderiv4 μ (fun _ : Vec4 => c) x = 0 := by
  unfold pderiv4
  simp

lemma hasFDerivAt_inv_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {F' : E →L[ℝ] ℝ} {p : E}
    (hF : HasFDerivAt F F' p) (hne : F p ≠ 0) :
    HasFDerivAt (fun q => (F q)⁻¹) (-(F p ^ 2)⁻¹ • F') p := by
  have hcomp := (hasFDerivAt_inv hne).comp p hF
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G F : E → ℝ} {G' F' : E →L[ℝ] ℝ} {p : E}
    (hG : HasFDerivAt G G' p) (hF : HasFDerivAt F F' p) (hne : F p ≠ 0) :
    HasFDerivAt (fun q => G q / F q)
      ((F p / F p ^ 2) • G' - (G p / F p ^ 2) • F') p := by
  have hmul := hG.fun_mul (hasFDerivAt_inv_comp_real hF hne)
  have hfn : (fun q => G q * (F q)⁻¹) = fun q => G q / F q := by
    funext q; exact (div_eq_mul_inv (G q) (F q)).symm
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, inv_eq_one_div]
  field_simp [hne]
  ring

lemma differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G F : E → ℝ} {p : E}
    (hG : DifferentiableAt ℝ G p) (hF : DifferentiableAt ℝ F p) (hne : F p ≠ 0) :
    DifferentiableAt ℝ (fun q => G q / F q) p :=
  (hasFDerivAt_div_real hG.hasFDerivAt hF.hasFDerivAt hne).differentiableAt

lemma fderiv_div_real_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G F : E → ℝ} {p : E}
    (hG : DifferentiableAt ℝ G p) (hF : DifferentiableAt ℝ F p) (hne : F p ≠ 0) (v : E) :
    fderiv ℝ (fun q => G q / F q) p v =
      (fderiv ℝ G p v * F p - G p * fderiv ℝ F p v) / (F p) ^ 2 := by
  rw [(hasFDerivAt_div_real hG.hasFDerivAt hF.hasFDerivAt hne).fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma pderiv4_planarLift4_zero (F : ℝ × ℝ → ℝ) (x : Vec4)
    (hF : DifferentiableAt ℝ F (x 2, x 3)) :
    pderiv4 0 (fun z : Vec4 => F (z 2, z 3)) x = 0 := by
  unfold pderiv4
  have hcomp : HasFDerivAt (fun z : Vec4 => F (planarProjCLM4 z))
      ((fderiv ℝ F (x 2, x 3)).comp planarProjCLM4) x :=
    hF.hasFDerivAt.comp x planarProjCLM4.hasFDerivAt
  change fderiv ℝ (fun z : Vec4 => F (planarProjCLM4 z)) x (basisVec4 0) = 0
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hb : planarProjCLM4 (basisVec4 0) = 0 := by
    ext <;> simp [planarProjCLM4, basisVec4_apply_ite]
  rw [hb, map_zero]

lemma pderiv4_planarLift4_one (F : ℝ × ℝ → ℝ) (x : Vec4)
    (hF : DifferentiableAt ℝ F (x 2, x 3)) :
    pderiv4 1 (fun z : Vec4 => F (z 2, z 3)) x = 0 := by
  unfold pderiv4
  have hcomp : HasFDerivAt (fun z : Vec4 => F (planarProjCLM4 z))
      ((fderiv ℝ F (x 2, x 3)).comp planarProjCLM4) x :=
    hF.hasFDerivAt.comp x planarProjCLM4.hasFDerivAt
  change fderiv ℝ (fun z : Vec4 => F (planarProjCLM4 z)) x (basisVec4 1) = 0
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hb : planarProjCLM4 (basisVec4 1) = 0 := by
    ext <;> simp [planarProjCLM4, basisVec4_apply_ite]
  rw [hb, map_zero]

lemma pderiv4_planarLift4_two (F : ℝ × ℝ → ℝ) (x : Vec4)
    (hF : DifferentiableAt ℝ F (x 2, x 3)) :
    pderiv4 2 (fun z : Vec4 => F (z 2, z 3)) x = pderiv2_1 F (x 2, x 3) := by
  unfold pderiv4 pderiv2_1
  have hcomp : HasFDerivAt (fun z : Vec4 => F (planarProjCLM4 z))
      ((fderiv ℝ F (x 2, x 3)).comp planarProjCLM4) x :=
    hF.hasFDerivAt.comp x planarProjCLM4.hasFDerivAt
  change fderiv ℝ (fun z : Vec4 => F (planarProjCLM4 z)) x (basisVec4 2) =
    fderiv ℝ F (x 2, x 3) (1, 0)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hb : planarProjCLM4 (basisVec4 2) = (1, 0) := by
    ext <;> simp [planarProjCLM4, basisVec4_apply_ite]
  rw [hb]

lemma pderiv4_planarLift4_three (F : ℝ × ℝ → ℝ) (x : Vec4)
    (hF : DifferentiableAt ℝ F (x 2, x 3)) :
    pderiv4 3 (fun z : Vec4 => F (z 2, z 3)) x = pderiv2_2 F (x 2, x 3) := by
  unfold pderiv4 pderiv2_2
  have hcomp : HasFDerivAt (fun z : Vec4 => F (planarProjCLM4 z))
      ((fderiv ℝ F (x 2, x 3)).comp planarProjCLM4) x :=
    hF.hasFDerivAt.comp x planarProjCLM4.hasFDerivAt
  change fderiv ℝ (fun z : Vec4 => F (planarProjCLM4 z)) x (basisVec4 3) =
    fderiv ℝ F (x 2, x 3) (0, 1)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hb : planarProjCLM4 (basisVec4 3) = (0, 1) := by
    ext <;> simp [planarProjCLM4, basisVec4_apply_ite]
  rw [hb]

lemma contDiffOn_pderiv2_1 {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2_1 F) W :=
  (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hW (by simp))

lemma contDiffOn_pderiv2_2 {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2_2 F) W :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hW (by simp))

lemma pderiv2_comm {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hc2 : ContDiffAt ℝ 2 F p) :
    pderiv2_1 (pderiv2_2 F) p = pderiv2_2 (pderiv2_1 F) p := by
  have hsym := hc2.isSymmSndFDerivAt (by simp)
  unfold pderiv2_1 pderiv2_2
  have h12 : fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) =
      fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact DFunLike.congr_fun h (1, 0)
  have h21 : fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (0, 1) =
      fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
      ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact DFunLike.congr_fun h (0, 1)
  rw [h12, h21]
  exact hsym.eq (1, 0) (0, 1)

/-! ### 2. Typed Axisymmetric Block Matrix, Inverse, Killing Fields, and Quotient Causality -/

/-- Typed `4 × 4` stationary axisymmetric block matrix
`[[X, h, 0, 0], [h, Y, 0, 0], [0, 0, C, 0], [0, 0, 0, C]]`. -/
def axisymMat4 (X h Y C : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![X, h, 0, 0],
    ![h, Y, 0, 0],
    ![0, 0, C, 0],
    ![0, 0, 0, C]]

lemma stationaryAxisymMetric4_eq_axisymMat4 (X h Y C : ℝ × ℝ → ℝ) (x : Vec4) :
    stationaryAxisymMetric4 X h Y C x =
      axisymMat4 (X (x 2, x 3)) (h (x 2, x 3)) (Y (x 2, x 3)) (C (x 2, x 3)) := rfl

/-- Explicit `4 × 4` inverse matrix of `axisymMat4 X h Y C` when `D := h² - X Y ≠ 0` and `C ≠ 0`. -/
def axisymBlockInvMat4 (X h Y C : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let D := h ^ 2 - X * Y
  ![![-Y / D, h / D, 0, 0],
    ![h / D, -X / D, 0, 0],
    ![0, 0, C⁻¹, 0],
    ![0, 0, 0, C⁻¹]]

lemma det_axisymMat4 (X h Y C : ℝ) :
    (axisymMat4 X h Y C).det = -(h ^ 2 - X * Y) * C ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp only [axisymMat4, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.isValue,
    Fin.lt_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  ring

lemma inv_axisymMat4 {X h Y C : ℝ} (hD : 0 < h ^ 2 - X * Y) (hC : 0 < C) :
    (axisymMat4 X h Y C)⁻¹ = axisymBlockInvMat4 X h Y C := by
  have hdet : (axisymMat4 X h Y C).det < 0 := by
    rw [det_axisymMat4]
    nlinarith [sq_pos_of_pos hC]
  have hu : IsUnit (axisymMat4 X h Y C).det := isUnit_iff_ne_zero.mpr hdet.ne
  have hmul : axisymMat4 X h Y C * axisymBlockInvMat4 X h Y C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        axisymMat4, axisymBlockInvMat4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals
      field_simp [hD.ne', hC.ne']
      ring
  calc (axisymMat4 X h Y C)⁻¹
      = (axisymMat4 X h Y C)⁻¹ * (axisymMat4 X h Y C * axisymBlockInvMat4 X h Y C) := by
          rw [hmul, Matrix.mul_one]
    _ = ((axisymMat4 X h Y C)⁻¹ * axisymMat4 X h Y C) * axisymBlockInvMat4 X h Y C := by
          rw [Matrix.mul_assoc]
    _ = axisymBlockInvMat4 X h Y C := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

lemma isKillingField4_stationary_and_axial {X h Y C : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W)
    (hX : ContDiffOn ℝ 1 X W) (hh : ContDiffOn ℝ 1 h W)
    (hY : ContDiffOn ℝ 1 Y W) (hC : ContDiffOn ℝ 1 C W) :
    IsKillingField4 stationaryVec4 (stationaryAxisymMetric4 X h Y C) (planarCylinder4 W) ∧
    IsKillingField4 axialVec4 (stationaryAxisymMetric4 X h Y C) (planarCylinder4 W) := by
  have hdiff_entry : ∀ (x : Vec4), x ∈ planarCylinder4 W → ∀ μ ν : Fin 4,
      pderiv4 0 (fun z => stationaryAxisymMetric4 X h Y C z μ ν) x = 0 ∧
      pderiv4 1 (fun z => stationaryAxisymMetric4 X h Y C z μ ν) x = 0 := by
    intro x hx μ ν
    have hp : (x 2, x 3) ∈ W := hx
    have hdX := (hX.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have hdh := (hh.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have hdY := (hY.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have hdC := (hC.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        stationaryAxisymMetric4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals
      first
      | exact ⟨pderiv4_planarLift4_zero _ x hdX, pderiv4_planarLift4_one _ x hdX⟩
      | exact ⟨pderiv4_planarLift4_zero _ x hdh, pderiv4_planarLift4_one _ x hdh⟩
      | exact ⟨pderiv4_planarLift4_zero _ x hdY, pderiv4_planarLift4_one _ x hdY⟩
      | exact ⟨pderiv4_planarLift4_zero _ x hdC, pderiv4_planarLift4_one _ x hdC⟩
      | exact ⟨pderiv4_const 0 0 x, pderiv4_const 1 0 x⟩
  constructor
  · intro x hx μ ν
    unfold lieDerivMetric4 stationaryVec4
    simp_rw [pderiv4_const]
    simp only [Fin.sum_univ_four, Fin.isValue, basisVec4_apply_ite, Fin.reduceEq, ↓reduceIte,
      mul_zero, add_zero, one_mul, zero_mul]
    exact (hdiff_entry x hx μ ν).1
  · intro x hx μ ν
    unfold lieDerivMetric4 axialVec4
    simp_rw [pderiv4_const]
    simp only [Fin.sum_univ_four, Fin.isValue, basisVec4_apply_ite, Fin.reduceEq, ↓reduceIte,
      mul_zero, add_zero, one_mul, zero_mul, zero_add]
    exact (hdiff_entry x hx μ ν).2

lemma gradNormSq4_temporalCoord4_axisym {X h Y C : ℝ × ℝ → ℝ} {x : Vec4}
    (hD : 0 < (h (x 2, x 3)) ^ 2 - X (x 2, x 3) * Y (x 2, x 3))
    (hC : 0 < C (x 2, x 3)) :
    gradNormSq4 (stationaryAxisymMetric4 X h Y C) temporalCoord4 x =
      -Y (x 2, x 3) / ((h (x 2, x 3)) ^ 2 - X (x 2, x 3) * Y (x 2, x 3)) := by
  have hdt : ∀ μ : Fin 4, pderiv4 μ temporalCoord4 x = if μ = 0 then 1 else 0 := by
    intro μ
    unfold pderiv4 temporalCoord4
    have hfn : (fun z : Vec4 => z 0) = (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ) := rfl
    rw [hfn, (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).fderiv]
    change basisVec4 μ 0 = _
    rw [basisVec4_apply_ite μ 0]
    by_cases hμ : μ = 0
    · simp [hμ]
    · simp [hμ, Ne.symm hμ]
  unfold gradNormSq4
  rw [stationaryAxisymMetric4_eq_axisymMat4, inv_axisymMat4 hD hC]
  simp only [hdt, axisymBlockInvMat4, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero]
  ring

lemma noQuotientClosedCausalCurve4_axisym {X h Y C : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (P : ℝ)
    (hY : ∀ p ∈ W, 0 < Y p)
    (hC : ∀ p ∈ W, 0 < C p) :
    NoQuotientClosedCausalCurve4 (stationaryAxisymMetric4 X h Y C) P (planarCylinder4 W) := by
  intro a b c c' hab hmaps _hcont hderiv hcausal k hclose
  have h0_eq : c a 0 = c b 0 := by
    rw [hclose]
    unfold azimuthalShift4
    simp [basisVec4_apply_ite]
  have hcont_c : ContinuousOn c (Icc a b) := fun s hs => (hderiv s hs).continuousWithinAt
  have hcont0 : ContinuousOn (fun s => c s 0) (Icc a b) :=
    (EuclideanSpace.proj (0 : Fin 4)).continuous.comp_continuousOn hcont_c
  have hderiv0 : ∀ s ∈ Ioo a b, HasDerivAt (fun u => c u 0) (c' s 0) s := by
    intro s hs
    have hd : HasDerivAt c (c' s) s :=
      (hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact (EuclideanSpace.proj (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt s hd
  obtain ⟨ξ, hξ, hv0⟩ := exists_hasDerivAt_eq_zero hab hcont0 h0_eq hderiv0
  have hξ_cc : ξ ∈ Icc a b := Ioo_subset_Icc_self hξ
  have hp : (c ξ 2, c ξ 3) ∈ W := hmaps hξ_cc
  obtain ⟨hne, hq_le⟩ := hcausal ξ hξ_cc
  let v := c' ξ
  have hYq : Y (c ξ 2, c ξ 3) * quadForm4 (stationaryAxisymMetric4 X h Y C (c ξ)) v =
      (h (c ξ 2, c ξ 3) * v 0 + Y (c ξ 2, c ξ 3) * v 1) ^ 2 -
        ((h (c ξ 2, c ξ 3)) ^ 2 - X (c ξ 2, c ξ 3) * Y (c ξ 2, c ξ 3)) * (v 0) ^ 2 +
        Y (c ξ 2, c ξ 3) * C (c ξ 2, c ξ 3) * ((v 2) ^ 2 + (v 3) ^ 2) := by
    unfold quadForm4 bilinForm4 stationaryAxisymMetric4
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hnonpos : Y (c ξ 2, c ξ 3) * quadForm4 (stationaryAxisymMetric4 X h Y C (c ξ)) v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hY _ hp).le hq_le
  have hv0' : v 0 = 0 := hv0
  rw [hYq, hv0'] at hnonpos
  have hY_pos := hY _ hp
  have hC_pos := hC _ hp
  have hYC_pos : 0 < Y (c ξ 2, c ξ 3) * C (c ξ 2, c ξ 3) := mul_pos hY_pos hC_pos
  have hv1 : v 1 = 0 := by
    have h2 : 0 ≤ Y (c ξ 2, c ξ 3) * C (c ξ 2, c ξ 3) * ((v 2) ^ 2 + (v 3) ^ 2) :=
      mul_nonneg hYC_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hsq0 : (Y (c ξ 2, c ξ 3) * v 1) ^ 2 ≤ 0 := by nlinarith
    have hmul0 : Y (c ξ 2, c ξ 3) * v 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact (mul_eq_zero.mp hmul0).resolve_left hY_pos.ne'
  have hv23 : (v 2) ^ 2 + (v 3) ^ 2 ≤ 0 := by
    rw [hv1] at hnonpos
    nlinarith
  have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  have hv3 : v 3 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  apply hne
  ext μ
  fin_cases μ
  · exact hv0'
  · exact hv1
  · exact hv2
  · exact hv3

/-! ### 3. Sparse Brinkmann Metric `brinkmannBlockMetric4` and Unimodular Congruence -/

/-- Sparse 4D Brinkmann block metric `g̃ = A du² + 2 R du dv + C (dx₂² + dx₃²)` depending only on
`(x₂, x₃)`. -/
def brinkmannBlockMetric4 (A R C : ℝ × ℝ → ℝ) : Sym2Field4 :=
  stationaryAxisymMetric4 A R (fun _ => 0) C

/-- Unimodular upper-triangular constant matrix
`M = ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]`
mapping `brinkmannBlockMetric4 A R C` by congruence `Mᵀ g̃ M` onto
`stationaryAxisymMetric4 A (A + R) (A + 2 R) C`. -/
def brinkmannShearMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 1, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- Inverse matrix `M⁻¹ = ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]`. -/
def brinkmannShearInvMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, -1, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

lemma det_brinkmannShearMat4 : brinkmannShearMat4.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp only [brinkmannShearMat4, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.isValue,
    Fin.lt_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

lemma brinkmannShear_contract (α τ : Fin 4) :
    (∑ σ : Fin 4, brinkmannShearMat4 α σ * brinkmannShearInvMat4 σ τ) =
      if α = τ then 1 else 0 := by
  fin_cases α <;> fin_cases τ <;>
    simp [Fin.sum_univ_four, brinkmannShearMat4, brinkmannShearInvMat4]

lemma brinkmannShearInv_sum_mul (τ : Fin 4) (f : Fin 4 → ℝ) :
    (∑ σ : Fin 4, brinkmannShearInvMat4 σ τ * (∑ α : Fin 4, brinkmannShearMat4 α σ * f α)) =
      f τ := by
  have h1 :
      (∑ σ : Fin 4, brinkmannShearInvMat4 σ τ * (∑ α : Fin 4, brinkmannShearMat4 α σ * f α)) =
        ∑ α : Fin 4, (∑ σ : Fin 4, brinkmannShearMat4 α σ * brinkmannShearInvMat4 σ τ) * f α := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [h1]
  simp_rw [brinkmannShear_contract]
  simp

lemma brinkmannShear_trace2 (f : Fin 4 → Fin 4 → ℝ) :
    (∑ σ : Fin 4, ∑ m : Fin 4, ∑ τ : Fin 4,
      brinkmannShearMat4 m σ * brinkmannShearInvMat4 σ τ * f m τ) =
      ∑ τ : Fin 4, f τ τ := by
  have h : ∀ σ : Fin 4,
      (∑ m : Fin 4, ∑ τ : Fin 4,
        brinkmannShearMat4 m σ * brinkmannShearInvMat4 σ τ * f m τ) =
        ∑ τ : Fin 4, brinkmannShearInvMat4 σ τ * (∑ m : Fin 4, brinkmannShearMat4 m σ * f m τ) := by
    intro σ; simp only [Fin.sum_univ_four]; ring
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [brinkmannShearInv_sum_mul]

lemma stationaryAxisym_eq_congruence_brinkmann (A R C : ℝ × ℝ → ℝ) (x : Vec4) :
    stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C x =
      brinkmannShearMat4ᵀ * brinkmannBlockMetric4 A R C x * brinkmannShearMat4 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      stationaryAxisymMetric4, brinkmannBlockMetric4, brinkmannShearMat4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

lemma stationaryAxisym_inv_eq_congruence_brinkmann {A R C : ℝ × ℝ → ℝ} {x : Vec4}
    (hR : 0 < R (x 2, x 3)) (hC : 0 < C (x 2, x 3)) :
    (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C x)⁻¹ =
      brinkmannShearInvMat4 * (brinkmannBlockMetric4 A R C x)⁻¹ * brinkmannShearInvMat4ᵀ := by
  have hsq : (A (x 2, x 3) + R (x 2, x 3)) ^ 2 -
      A (x 2, x 3) * (A (x 2, x 3) + 2 * R (x 2, x 3)) = (R (x 2, x 3)) ^ 2 := by ring
  have hD_ax : 0 < (A (x 2, x 3) + R (x 2, x 3)) ^ 2 -
      A (x 2, x 3) * (A (x 2, x 3) + 2 * R (x 2, x 3)) := by
    rw [hsq]; exact sq_pos_of_pos hR
  have hD_br : 0 < (R (x 2, x 3)) ^ 2 - A (x 2, x 3) * 0 := by
    linarith [sq_pos_of_pos hR]
  rw [stationaryAxisymMetric4_eq_axisymMat4, inv_axisymMat4 hD_ax hC]
  change _ = brinkmannShearInvMat4 *
    (axisymMat4 (A (x 2, x 3)) (R (x 2, x 3)) 0 (C (x 2, x 3)))⁻¹ * brinkmannShearInvMat4ᵀ
  rw [inv_axisymMat4 hD_br hC]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      axisymBlockInvMat4, brinkmannShearInvMat4, hsq, mul_zero, sub_zero, inv_eq_one_div,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (field_simp [hR.ne', hC.ne']; ring)

/-- Universal Lorentzian signature `(-, +, +, +)` for any sheared Brinkmann metric matrix
`axisymMat4 A (A + R) (A + 2 R) C` with `R > 0` and `C > 0` (regardless of the sign of `A`). -/
lemma isLorentzianMatrix4_shearedBrinkmann {A R C : ℝ} (hR : 0 < R) (hC : 0 < C) :
    IsLorentzianMatrix4 (axisymMat4 A (A + R) (A + 2 * R) C) := by
  let mapV : Vec4 → Vec4 := fun w => mkVec4 (w 0 - w 1) (w 1) (w 2) (w 3)
  have hquad_inv : ∀ w : Vec4,
      quadForm4 (axisymMat4 A (A + R) (A + 2 * R) C) (mapV w) =
        quadForm4 (axisymMat4 A R 0 C) w := by
    intro w
    unfold quadForm4 bilinForm4 mapV axisymMat4
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3]
    ring
  have hmapV_lin : ∀ (c₁ c₂ c₃ : ℝ) (u₁ u₂ u₃ : Vec4),
      c₁ • mapV u₁ + c₂ • mapV u₂ + c₃ • mapV u₃ = mapV (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) := by
    intro c₁ c₂ c₃ u₁ u₂ u₃
    ext i
    fin_cases i
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mapV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3]
      try ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [det_axisymMat4]
    have hsq : (A + R) ^ 2 - A * (A + 2 * R) = R ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_pos_of_pos hR, sq_pos_of_pos hC]
  · refine ⟨mapV (mkVec4 1 (-((A + R) / (2 * R))) 0 0), ?_⟩
    rw [hquad_inv]
    unfold quadForm4 bilinForm4 axisymMat4
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3]
    have hval : A * 1 * 1 + R * 1 * (-((A + R) / (2 * R))) +
        (R * (-((A + R) / (2 * R))) * 1 + 0 * (-((A + R) / (2 * R))) * (-((A + R) / (2 * R)))) +
        0 + 0 = -R := by
      field_simp [hR.ne']; ring
    nlinarith
  · refine ⟨mapV (mkVec4 1 ((R - A) / (2 * R)) 0 0), mapV (basisVec4 2), mapV (basisVec4 3), ?_⟩
    intro c₁ c₂ c₃ hne
    rw [hmapV_lin, hquad_inv]
    have hq : quadForm4 (axisymMat4 A R 0 C)
        (c₁ • mkVec4 1 ((R - A) / (2 * R)) 0 0 + c₂ • basisVec4 2 + c₃ • basisVec4 3) =
        R * c₁ ^ 2 + C * c₂ ^ 2 + C * c₃ ^ 2 := by
      unfold quadForm4 bilinForm4 axisymMat4
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkVec4_apply_0, mkVec4_apply_1, mkVec4_apply_2, mkVec4_apply_3,
        basisVec4_apply_ite, Fin.reduceEq, ↓reduceIte]
      field_simp [hR.ne']; ring
    rw [hq]
    rcases hne with h1 | h2 | h3
    · have : 0 < R * c₁ ^ 2 := mul_pos hR (sq_pos_of_ne_zero h1)
      nlinarith [sq_nonneg c₂, sq_nonneg c₃]
    · have : 0 < C * c₂ ^ 2 := mul_pos hC (sq_pos_of_ne_zero h2)
      nlinarith [sq_nonneg c₁, sq_nonneg c₃]
    · have : 0 < C * c₃ ^ 2 := mul_pos hC (sq_pos_of_ne_zero h3)
      nlinarith [sq_nonneg c₁, sq_nonneg c₂]

lemma pderiv4_sum_brinkmannShear {f : Vec4 → ℝ} {x : Vec4}
    (h0 : pderiv4 0 f x = 0) (h1 : pderiv4 1 f x = 0) (μ : Fin 4) :
    pderiv4 μ f x = ∑ α : Fin 4, brinkmannShearMat4 α μ * pderiv4 α f x := by
  fin_cases μ <;>
    simp [brinkmannShearMat4, Fin.sum_univ_four, h0, h1]

lemma christoffel4_congruence_brinkmann {A R C : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A W)
    (hR : ContDiffOn ℝ (⊤ : ℕ∞) R W)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) C W)
    (hR_pos : ∀ p ∈ W, 0 < R p) (hC_pos : ∀ p ∈ W, 0 < C p)
    {x : Vec4} (hx : x ∈ planarCylinder4 W) (σ μ ν : Fin 4) :
    christoffel4 (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C)
        x σ μ ν =
      ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
          christoffel4 (brinkmannBlockMetric4 A R C) x τ α β := by
  have hp : (x 2, x 3) ∈ W := hx
  have hdA := ((hA.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
  have hdR := ((hR.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
  have hdC := ((hC.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
  have hgb_01 : ∀ a b : Fin 4,
      pderiv4 0 (fun z => brinkmannBlockMetric4 A R C z a b) x = 0 ∧
      pderiv4 1 (fun z => brinkmannBlockMetric4 A R C z a b) x = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        brinkmannBlockMetric4, stationaryAxisymMetric4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals
      first
      | exact ⟨pderiv4_planarLift4_zero _ x hdA, pderiv4_planarLift4_one _ x hdA⟩
      | exact ⟨pderiv4_planarLift4_zero _ x hdR, pderiv4_planarLift4_one _ x hdR⟩
      | exact ⟨pderiv4_planarLift4_zero _ x hdC, pderiv4_planarLift4_one _ x hdC⟩
      | exact ⟨pderiv4_const 0 0 x, pderiv4_const 1 0 x⟩
  have hpd_g : ∀ c a b : Fin 4,
      pderiv4 c (fun z =>
        stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z a b) x =
        ∑ α : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          brinkmannShearMat4 α c * brinkmannShearMat4 p a * brinkmannShearMat4 q b *
            pderiv4 α (fun z => brinkmannBlockMetric4 A R C z p q) x := by
    intro c a b
    have hfn : (fun z =>
        stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z a b) =
        fun z => ∑ p : Fin 4, ∑ q : Fin 4,
          (brinkmannShearMat4 p a * brinkmannShearMat4 q b) *
            brinkmannBlockMetric4 A R C z p q := by
      funext z
      have hcong := congr_fun (congr_fun (stationaryAxisym_eq_congruence_brinkmann A R C z) a) b
      rw [hcong]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    have hgb_diff : ∀ p q : Fin 4,
        DifferentiableAt ℝ (fun z => brinkmannBlockMetric4 A R C z p q) x := by
      intro p q
      fin_cases p <;> fin_cases q <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          brinkmannBlockMetric4, stationaryAxisymMetric4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      all_goals
        first
        | exact hdA.comp x planarProjCLM4.differentiableAt
        | exact hdR.comp x planarProjCLM4.differentiableAt
        | exact hdC.comp x planarProjCLM4.differentiableAt
        | exact differentiableAt_const 0
    have hsum_pd : pderiv4 c (fun z =>
        stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z a b) x =
        ∑ p : Fin 4, ∑ q : Fin 4,
          (brinkmannShearMat4 p a * brinkmannShearMat4 q b) *
            pderiv4 c (fun z => brinkmannBlockMetric4 A R C z p q) x := by
      rw [hfn]
      unfold pderiv4
      have hfd : HasFDerivAt
          (fun z => ∑ p : Fin 4, ∑ q : Fin 4,
            (brinkmannShearMat4 p a * brinkmannShearMat4 q b) *
              brinkmannBlockMetric4 A R C z p q)
          (∑ p : Fin 4, ∑ q : Fin 4,
            (brinkmannShearMat4 p a * brinkmannShearMat4 q b) •
              fderiv ℝ (fun z => brinkmannBlockMetric4 A R C z p q) x) x :=
        HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun q _ =>
          (hgb_diff p q).hasFDerivAt.const_mul _
      rw [hfd.fderiv]
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    rw [hsum_pd]
    have h_inner : ∀ p q : Fin 4,
        pderiv4 c (fun z => brinkmannBlockMetric4 A R C z p q) x =
          ∑ α : Fin 4, brinkmannShearMat4 α c *
            pderiv4 α (fun z => brinkmannBlockMetric4 A R C z p q) x :=
      fun p q => pderiv4_sum_brinkmannShear (hgb_01 p q).1 (hgb_01 p q).2 c
    simp_rw [h_inner]
    simp only [Fin.sum_univ_four]
    ring
  have hinv_contract : ∀ F : Fin 4 → ℝ,
      (∑ ρ : Fin 4,
        (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C x)⁻¹ σ ρ *
          (∑ q : Fin 4, brinkmannShearMat4 q ρ * F q)) =
        ∑ τ : Fin 4, ∑ r : Fin 4,
          brinkmannShearInvMat4 σ τ * (brinkmannBlockMetric4 A R C x)⁻¹ τ r * F r := by
    intro F
    have hstep :
        (∑ ρ : Fin 4,
          (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C x)⁻¹ σ ρ *
            (∑ q : Fin 4, brinkmannShearMat4 q ρ * F q)) =
          ∑ r : Fin 4, ∑ τ : Fin 4,
            brinkmannShearInvMat4 σ τ * (brinkmannBlockMetric4 A R C x)⁻¹ τ r *
              (∑ ρ : Fin 4, brinkmannShearInvMat4 ρ r *
                (∑ q : Fin 4, brinkmannShearMat4 q ρ * F q)) := by
      have hinv := stationaryAxisym_inv_eq_congruence_brinkmann (A := A) (hR_pos _ hp) (hC_pos _ hp)
      simp_rw [hinv, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [hstep]
    simp_rw [brinkmannShearInv_sum_mul]
    rw [Finset.sum_comm]
  have hT1 :
      (∑ ρ : Fin 4,
        (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C x)⁻¹ σ ρ *
          pderiv4 μ (fun z =>
            stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z ν ρ) x) =
        ∑ τ : Fin 4, ∑ r : Fin 4,
          brinkmannShearInvMat4 σ τ * (brinkmannBlockMetric4 A R C x)⁻¹ τ r *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
                pderiv4 α (fun z => brinkmannBlockMetric4 A R C z β r) x) := by
    have hrew : ∀ ρ : Fin 4,
        pderiv4 μ (fun z =>
          stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z ν ρ) x =
          ∑ q : Fin 4, brinkmannShearMat4 q ρ *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
                pderiv4 α (fun z => brinkmannBlockMetric4 A R C z β q) x) := by
      intro ρ; rw [hpd_g μ ν ρ]; simp only [Fin.sum_univ_four]; ring
    simp_rw [hrew]; exact hinv_contract _
  have hT2 :
      (∑ ρ : Fin 4,
        (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C x)⁻¹ σ ρ *
          pderiv4 ν (fun z =>
            stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z μ ρ) x) =
        ∑ τ : Fin 4, ∑ r : Fin 4,
          brinkmannShearInvMat4 σ τ * (brinkmannBlockMetric4 A R C x)⁻¹ τ r *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
                pderiv4 β (fun z => brinkmannBlockMetric4 A R C z α r) x) := by
    have hrew : ∀ ρ : Fin 4,
        pderiv4 ν (fun z =>
          stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z μ ρ) x =
          ∑ q : Fin 4, brinkmannShearMat4 q ρ *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
                pderiv4 β (fun z => brinkmannBlockMetric4 A R C z α q) x) := by
      intro ρ; rw [hpd_g ν μ ρ]; simp only [Fin.sum_univ_four]; ring
    simp_rw [hrew]; exact hinv_contract _
  have hT3 :
      (∑ ρ : Fin 4,
        (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C x)⁻¹ σ ρ *
          pderiv4 ρ (fun z =>
            stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z μ ν) x) =
        ∑ τ : Fin 4, ∑ r : Fin 4,
          brinkmannShearInvMat4 σ τ * (brinkmannBlockMetric4 A R C x)⁻¹ τ r *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
                pderiv4 r (fun z => brinkmannBlockMetric4 A R C z α β) x) := by
    have hrew : ∀ ρ : Fin 4,
        pderiv4 ρ (fun z =>
          stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C z μ ν) x =
          ∑ q : Fin 4, brinkmannShearMat4 q ρ *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
                pderiv4 q (fun z => brinkmannBlockMetric4 A R C z α β) x) := by
      intro ρ; rw [hpd_g ρ μ ν]; simp only [Fin.sum_univ_four]; ring
    simp_rw [hrew]; exact hinv_contract _
  unfold christoffel4
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hT1, hT2, hT3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have halg : ∀ (I : ℝ) (G : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (1 / 2 : ℝ) *
        (((∑ r : Fin 4, I * G r *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * D α β r)) +
          (∑ r : Fin 4, I * G r *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * D β α r))) -
         (∑ r : Fin 4, I * G r *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * D r α β))) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        I * brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
          ((1 / 2 : ℝ) *
            ((∑ r : Fin 4, G r * D α β r) +
             (∑ r : Fin 4, G r * D β α r) -
             (∑ r : Fin 4, G r * D r α β))) := by
    intro I G D; simp only [Fin.sum_univ_four]; ring
  exact halg (brinkmannShearInvMat4 σ τ)
    (fun r => (brinkmannBlockMetric4 A R C x)⁻¹ τ r)
    (fun a b c => pderiv4 a (fun z => brinkmannBlockMetric4 A R C z b c) x)

/-- Purely algebraic tensor contraction of Ricci components under `brinkmannShearMat4`, proved by
symbolic `Finset.sum` manipulations (`brinkmannShear_trace2`, `Finset.sum_comm`, `Finset.mul_sum`)
without expanding `4^4` sums via `Fin.sum_univ_four`. -/
private lemma ricci4_congruence_algebraic
    (DΓ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    (∑ σ : Fin 4,
      ((∑ m : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 m σ * brinkmannShearInvMat4 σ τ *
            brinkmannShearMat4 α ν * brinkmannShearMat4 β μ * DΓ m τ α β) -
       (∑ m : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 m ν * brinkmannShearInvMat4 σ τ *
            brinkmannShearMat4 α σ * brinkmannShearMat4 β μ * DΓ m τ α β) +
       ∑ lam : Fin 4,
        ((∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α σ *
              brinkmannShearMat4 β lam * Γ τ α β) *
         (∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearInvMat4 lam τ * brinkmannShearMat4 α ν *
              brinkmannShearMat4 β μ * Γ τ α β) -
         (∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α ν *
              brinkmannShearMat4 β lam * Γ τ α β) *
         (∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearInvMat4 lam τ * brinkmannShearMat4 α σ *
              brinkmannShearMat4 β μ * Γ τ α β)))) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
          (∑ τ : Fin 4,
            (DΓ τ τ β α - DΓ β τ τ α +
              ∑ ρ : Fin 4, (Γ τ τ ρ * Γ ρ β α - Γ τ β ρ * Γ ρ τ α))) := by
  have hpull2 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * F τ α β) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * (∑ τ : Fin 4, F τ α β) := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.mul_sum]
  have hL1 :
      (∑ σ : Fin 4, ∑ m : Fin 4, ∑ τ : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4,
        brinkmannShearMat4 m σ * brinkmannShearInvMat4 σ τ *
          brinkmannShearMat4 b ν * brinkmannShearMat4 a μ * DΓ m τ b a) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * (∑ τ : Fin 4, DΓ τ τ β α) := by
    have hstep : ∀ σ : Fin 4,
        (∑ m : Fin 4, ∑ τ : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4,
          brinkmannShearMat4 m σ * brinkmannShearInvMat4 σ τ *
            brinkmannShearMat4 b ν * brinkmannShearMat4 a μ * DΓ m τ b a) =
          ∑ m : Fin 4, ∑ τ : Fin 4,
            brinkmannShearMat4 m σ * brinkmannShearInvMat4 σ τ *
              (∑ α : Fin 4, ∑ β : Fin 4,
                brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * DΓ m τ β α) := by
      intro σ
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hstep, brinkmannShear_trace2]
    exact hpull2 (fun τ α β => DΓ τ τ β α)
  have hL2 :
      (∑ σ : Fin 4, ∑ b : Fin 4, ∑ τ : Fin 4, ∑ m : Fin 4, ∑ a : Fin 4,
        brinkmannShearMat4 b ν * brinkmannShearInvMat4 σ τ *
          brinkmannShearMat4 m σ * brinkmannShearMat4 a μ * DΓ b τ m a) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * (∑ τ : Fin 4, DΓ β τ τ α) := by
    have hstep : ∀ σ : Fin 4,
        (∑ b : Fin 4, ∑ τ : Fin 4, ∑ m : Fin 4, ∑ a : Fin 4,
          brinkmannShearMat4 b ν * brinkmannShearInvMat4 σ τ *
            brinkmannShearMat4 m σ * brinkmannShearMat4 a μ * DΓ b τ m a) =
          ∑ m : Fin 4, ∑ τ : Fin 4,
            brinkmannShearMat4 m σ * brinkmannShearInvMat4 σ τ *
              (∑ α : Fin 4, ∑ β : Fin 4,
                brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * DΓ β τ m α) := by
      intro σ
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (b m : Fin 4) => ∑ a : Fin 4,
          brinkmannShearMat4 b ν * brinkmannShearInvMat4 σ _ *
            brinkmannShearMat4 m σ * brinkmannShearMat4 a μ * DΓ b _ m a)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hstep, brinkmannShear_trace2]
    exact hpull2 (fun τ α β => DΓ β τ τ α)
  have hQ1 :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (∑ τ : Fin 4, ∑ a : Fin 4, ∑ m : Fin 4,
          brinkmannShearInvMat4 σ τ * brinkmannShearMat4 a σ *
            brinkmannShearMat4 m lam * Γ τ a m) *
        (∑ ρ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4,
          brinkmannShearInvMat4 lam ρ * brinkmannShearMat4 b ν *
            brinkmannShearMat4 α μ * Γ ρ b α)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
            (∑ τ : Fin 4, ∑ ρ : Fin 4, Γ τ τ ρ * Γ ρ β α) := by
    have htr : ∀ lam : Fin 4,
        (∑ σ : Fin 4, ∑ τ : Fin 4, ∑ a : Fin 4, ∑ m : Fin 4,
          brinkmannShearInvMat4 σ τ * brinkmannShearMat4 a σ *
            brinkmannShearMat4 m lam * Γ τ a m) =
          ∑ m : Fin 4, brinkmannShearMat4 m lam * (∑ τ : Fin 4, Γ τ τ m) := by
      intro lam
      have hs : ∀ σ : Fin 4,
          (∑ τ : Fin 4, ∑ a : Fin 4, ∑ m : Fin 4,
            brinkmannShearInvMat4 σ τ * brinkmannShearMat4 a σ *
              brinkmannShearMat4 m lam * Γ τ a m) =
            ∑ a : Fin 4, ∑ τ : Fin 4,
              brinkmannShearMat4 a σ * brinkmannShearInvMat4 σ τ *
                (∑ m : Fin 4, brinkmannShearMat4 m lam * Γ τ a m) := by
        intro σ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hs, brinkmannShear_trace2]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    have hr : ∀ lam : Fin 4,
        (∑ ρ : Fin 4, ∑ b : Fin 4, ∑ α : Fin 4,
          brinkmannShearInvMat4 lam ρ * brinkmannShearMat4 b ν *
            brinkmannShearMat4 α μ * Γ ρ b α) =
          ∑ ρ : Fin 4, brinkmannShearInvMat4 lam ρ *
            (∑ α : Fin 4, ∑ β : Fin 4,
              brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * Γ ρ β α) := by
      intro lam
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, htr, hr]
    have hprod : ∀ lam : Fin 4,
        (∑ m : Fin 4, brinkmannShearMat4 m lam * (∑ τ : Fin 4, Γ τ τ m)) *
        (∑ ρ : Fin 4, brinkmannShearInvMat4 lam ρ *
          (∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * Γ ρ β α)) =
          ∑ m : Fin 4, ∑ ρ : Fin 4,
            brinkmannShearMat4 m lam * brinkmannShearInvMat4 lam ρ *
              ((∑ τ : Fin 4, Γ τ τ m) *
                (∑ α : Fin 4, ∑ β : Fin 4,
                  brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * Γ ρ β α)) := by
      intro lam
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    simp_rw [hprod, brinkmannShear_trace2]
    have hdist : ∀ ρ : Fin 4,
        (∑ τ : Fin 4, Γ τ τ ρ) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * Γ ρ β α) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
              (∑ τ : Fin 4, Γ τ τ ρ * Γ ρ β α) := by
      intro ρ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring
    simp_rw [hdist]
    rw [hpull2 (fun ρ α β => ∑ τ : Fin 4, Γ τ τ ρ * Γ ρ β α)]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      congr_arg _ Finset.sum_comm
  have hQ2 :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (∑ τ : Fin 4, ∑ β : Fin 4, ∑ q : Fin 4,
          brinkmannShearInvMat4 σ τ * brinkmannShearMat4 β ν *
            brinkmannShearMat4 q lam * Γ τ β q) *
        (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ α : Fin 4,
          brinkmannShearInvMat4 lam ρ * brinkmannShearMat4 p σ *
            brinkmannShearMat4 α μ * Γ ρ p α)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
            (∑ τ : Fin 4, ∑ ρ : Fin 4, Γ τ β ρ * Γ ρ τ α) := by
    have hf1 : ∀ σ lam : Fin 4,
        (∑ τ : Fin 4, ∑ β : Fin 4, ∑ q : Fin 4,
          brinkmannShearInvMat4 σ τ * brinkmannShearMat4 β ν *
            brinkmannShearMat4 q lam * Γ τ β q) =
          ∑ q : Fin 4, brinkmannShearMat4 q lam *
            (∑ τ : Fin 4, brinkmannShearInvMat4 σ τ *
              (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β q)) := by
      intro σ lam
      refine (Finset.sum_congr rfl fun τ _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    have hf2 : ∀ σ lam : Fin 4,
        (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ α : Fin 4,
          brinkmannShearInvMat4 lam ρ * brinkmannShearMat4 p σ *
            brinkmannShearMat4 α μ * Γ ρ p α) =
          ∑ ρ : Fin 4, brinkmannShearInvMat4 lam ρ *
            (∑ p : Fin 4, brinkmannShearMat4 p σ *
              (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ p α)) := by
      intro σ lam
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    have hlam_sum : ∀ σ : Fin 4,
        (∑ lam : Fin 4,
          (∑ τ : Fin 4, ∑ β : Fin 4, ∑ q : Fin 4,
            brinkmannShearInvMat4 σ τ * brinkmannShearMat4 β ν *
              brinkmannShearMat4 q lam * Γ τ β q) *
          (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ α : Fin 4,
            brinkmannShearInvMat4 lam ρ * brinkmannShearMat4 p σ *
              brinkmannShearMat4 α μ * Γ ρ p α)) =
          ∑ ρ : Fin 4,
            (∑ τ : Fin 4, brinkmannShearInvMat4 σ τ *
              (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β ρ)) *
            (∑ p : Fin 4, brinkmannShearMat4 p σ *
              (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ p α)) := by
      intro σ
      have hprod : ∀ lam : Fin 4,
          (∑ q : Fin 4, brinkmannShearMat4 q lam *
            (∑ τ : Fin 4, brinkmannShearInvMat4 σ τ *
              (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β q))) *
          (∑ ρ : Fin 4, brinkmannShearInvMat4 lam ρ *
            (∑ p : Fin 4, brinkmannShearMat4 p σ *
              (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ p α))) =
            ∑ q : Fin 4, ∑ ρ : Fin 4,
              brinkmannShearMat4 q lam * brinkmannShearInvMat4 lam ρ *
                ((∑ τ : Fin 4, brinkmannShearInvMat4 σ τ *
                  (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β q)) *
                 (∑ p : Fin 4, brinkmannShearMat4 p σ *
                  (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ p α))) := by
        intro lam
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [hf1 σ, hf2 σ, hprod, brinkmannShear_trace2]
    simp_rw [hlam_sum]
    rw [Finset.sum_comm]
    have hσ_sum : ∀ ρ : Fin 4,
        (∑ σ : Fin 4,
          (∑ τ : Fin 4, brinkmannShearInvMat4 σ τ *
            (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β ρ)) *
          (∑ p : Fin 4, brinkmannShearMat4 p σ *
            (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ p α))) =
          ∑ τ : Fin 4,
            (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β ρ) *
            (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ τ α) := by
      intro ρ
      have hprod : ∀ σ : Fin 4,
          (∑ τ : Fin 4, brinkmannShearInvMat4 σ τ *
            (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β ρ)) *
          (∑ p : Fin 4, brinkmannShearMat4 p σ *
            (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ p α)) =
            ∑ p : Fin 4, ∑ τ : Fin 4,
              brinkmannShearMat4 p σ * brinkmannShearInvMat4 σ τ *
                ((∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β ρ) *
                 (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ p α)) := by
        intro σ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun τ _ => by ring
      simp_rw [hprod, brinkmannShear_trace2]
    simp_rw [hσ_sum]
    rw [Finset.sum_comm]
    have hdist2 : ∀ τ ρ : Fin 4,
        (∑ β : Fin 4, brinkmannShearMat4 β ν * Γ τ β ρ) *
        (∑ α : Fin 4, brinkmannShearMat4 α μ * Γ ρ τ α) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * (Γ τ β ρ * Γ ρ τ α) := by
      intro τ ρ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hdist2]
    have hinner_pull : ∀ τ : Fin 4,
        (∑ ρ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 α μ * brinkmannShearMat4 β ν * (Γ τ β ρ * Γ ρ τ α)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
            (∑ ρ : Fin 4, Γ τ β ρ * Γ ρ τ α) :=
      fun τ => hpull2 (fun ρ α β => Γ τ β ρ * Γ ρ τ α)
    simp_rw [hinner_pull]
    exact hpull2 (fun τ α β => ∑ ρ : Fin 4, Γ τ β ρ * Γ ρ τ α)
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hL1, hL2, hQ1, hQ2]
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma ricci4_congruence_brinkmann {A R C : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A W)
    (hR : ContDiffOn ℝ (⊤ : ℕ∞) R W)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) C W)
    (hR_pos : ∀ p ∈ W, 0 < R p) (hC_pos : ∀ p ∈ W, 0 < C p)
    {x : Vec4} (hx : x ∈ planarCylinder4 W) (μ ν : Fin 4) :
    ricci4 (stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C) x μ ν =
      ∑ α : Fin 4, ∑ β : Fin 4,
        brinkmannShearMat4 α μ * brinkmannShearMat4 β ν *
          ricci4 (brinkmannBlockMetric4 A R C) x α β := by
  have hchr_planar : ∀ z ∈ planarCylinder4 W, ∀ τ α β : Fin 4,
      christoffel4 (brinkmannBlockMetric4 A R C) z τ α β =
        christoffel4 (brinkmannBlockMetric4 A R C) (mkVec4 0 0 (z 2) (z 3)) τ α β := by
    intro z hz τ α β
    have hpz : (z 2, z 3) ∈ W := hz
    have hdA := ((hA.contDiffAt (hW.mem_nhds hpz)).of_le (by simp)).differentiableAt one_ne_zero
    have hdR := ((hR.contDiffAt (hW.mem_nhds hpz)).of_le (by simp)).differentiableAt one_ne_zero
    have hdC := ((hC.contDiffAt (hW.mem_nhds hpz)).of_le (by simp)).differentiableAt one_ne_zero
    have hpd_eq : ∀ c a b : Fin 4,
        pderiv4 c (fun w => brinkmannBlockMetric4 A R C w a b) z =
          pderiv4 c (fun w => brinkmannBlockMetric4 A R C w a b) (mkVec4 0 0 (z 2) (z 3)) := by
      intro c a b
      have hproj0 : ((mkVec4 0 0 (z 2) (z 3)) 2, (mkVec4 0 0 (z 2) (z 3)) 3) = (z 2, z 3) := rfl
      fin_cases c <;> fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          brinkmannBlockMetric4, stationaryAxisymMetric4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      all_goals
        first
        | rw [pderiv4_planarLift4_zero _ z hdA,
            pderiv4_planarLift4_zero _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdA)]
        | rw [pderiv4_planarLift4_zero _ z hdR,
            pderiv4_planarLift4_zero _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdR)]
        | rw [pderiv4_planarLift4_zero _ z hdC,
            pderiv4_planarLift4_zero _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdC)]
        | rw [pderiv4_planarLift4_one _ z hdA,
            pderiv4_planarLift4_one _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdA)]
        | rw [pderiv4_planarLift4_one _ z hdR,
            pderiv4_planarLift4_one _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdR)]
        | rw [pderiv4_planarLift4_one _ z hdC,
            pderiv4_planarLift4_one _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdC)]
        | rw [pderiv4_planarLift4_two _ z hdA,
            pderiv4_planarLift4_two _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdA)]; rfl
        | rw [pderiv4_planarLift4_two _ z hdR,
            pderiv4_planarLift4_two _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdR)]; rfl
        | rw [pderiv4_planarLift4_two _ z hdC,
            pderiv4_planarLift4_two _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdC)]; rfl
        | rw [pderiv4_planarLift4_three _ z hdA,
            pderiv4_planarLift4_three _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdA)]; rfl
        | rw [pderiv4_planarLift4_three _ z hdR,
            pderiv4_planarLift4_three _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdR)]; rfl
        | rw [pderiv4_planarLift4_three _ z hdC,
            pderiv4_planarLift4_three _ (mkVec4 0 0 (z 2) (z 3)) (hproj0 ▸ hdC)]; rfl
        | rw [pderiv4_const, pderiv4_const]
    unfold christoffel4
    have hgb_z : brinkmannBlockMetric4 A R C z =
        brinkmannBlockMetric4 A R C (mkVec4 0 0 (z 2) (z 3)) := rfl
    rw [hgb_z]
    simp_rw [hpd_eq]
  have hchr_cd : ∀ τ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) (planarCylinder4 W) := by
    intro τ α β
    have hgb_cd : ∀ a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => brinkmannBlockMetric4 A R C z a b) (planarCylinder4 W) := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          brinkmannBlockMetric4, stationaryAxisymMetric4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      all_goals
        first
        | exact contDiffOn_planarLift4 hA
        | exact contDiffOn_planarLift4 hR
        | exact contDiffOn_planarLift4 hC
        | exact contDiffOn_const
    have hpd_cd : ∀ c a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => pderiv4 c (fun w => brinkmannBlockMetric4 A R C w a b) z)
          (planarCylinder4 W) :=
      fun c a b => (ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn
        ((hgb_cd a b).fderiv_of_isOpen (isOpen_planarCylinder4 hW) (by simp))
    have hinv_cd : ∀ s r : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => (brinkmannBlockMetric4 A R C z)⁻¹ s r) (planarCylinder4 W) := by
      intro s r
      have heq : EqOn (fun z => (brinkmannBlockMetric4 A R C z)⁻¹ s r)
          (fun z => axisymBlockInvMat4 (A (z 2, z 3)) (R (z 2, z 3)) 0 (C (z 2, z 3)) s r)
          (planarCylinder4 W) := by
        intro z hz
        have hD : 0 < (R (z 2, z 3)) ^ 2 - A (z 2, z 3) * 0 := by
          linarith [sq_pos_of_pos (hR_pos _ hz)]
        change (axisymMat4 (A (z 2, z 3)) (R (z 2, z 3)) 0 (C (z 2, z 3)))⁻¹ s r = _
        rw [inv_axisymMat4 hD (hC_pos _ hz)]
      refine ContDiffOn.congr ?_ heq
      fin_cases s <;> fin_cases r <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          axisymBlockInvMat4, mul_zero, sub_zero, neg_zero, zero_div,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      all_goals
        first
        | exact contDiffOn_const
        | exact (contDiffOn_planarLift4 hR).div ((contDiffOn_planarLift4 hR).pow 2)
            (fun z hz => pow_ne_zero 2 (hR_pos _ hz).ne')
        | exact (contDiffOn_planarLift4 hA).neg.div ((contDiffOn_planarLift4 hR).pow 2)
            (fun z hz => pow_ne_zero 2 (hR_pos _ hz).ne')
        | exact (contDiffOn_planarLift4 hC).inv (fun z hz => (hC_pos _ hz).ne')
    unfold christoffel4
    exact contDiffOn_const.mul (ContDiffOn.sum fun r _ =>
      (hinv_cd τ r).mul (((hpd_cd α β r).add (hpd_cd β α r)).sub (hpd_cd r α β)))
  have hchr_01 : ∀ τ α β : Fin 4,
      pderiv4 0 (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x = 0 ∧
      pderiv4 1 (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x = 0 := by
    intro τ α β
    let F2 : ℝ × ℝ → ℝ :=
      fun p => christoffel4 (brinkmannBlockMetric4 A R C) (mkVec4 0 0 p.1 p.2) τ α β
    have hev : (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) =ᶠ[nhds x]
        fun z => F2 (z 2, z 3) :=
      Filter.eventually_of_mem ((isOpen_planarCylinder4 hW).mem_nhds hx) fun z hz =>
        hchr_planar z hz τ α β
    have hF2_cd : ContDiffOn ℝ (⊤ : ℕ∞) F2 W := by
      have hinj : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => mkVec4 0 0 p.1 p.2) := by
        have hfn : (fun p : ℝ × ℝ => mkVec4 0 0 p.1 p.2) =
            fun p : ℝ × ℝ => p.1 • basisVec4 2 + p.2 • basisVec4 3 := by
          funext p; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply_ite]
        rw [hfn]
        exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
      exact (hchr_cd τ α β).comp hinj.contDiffOn (fun p hp => hp)
    have hdF2 :=
      ((hF2_cd.contDiffAt (hW.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    constructor
    · unfold pderiv4; rw [hev.fderiv_eq]; exact pderiv4_planarLift4_zero F2 x hdF2
    · unfold pderiv4; rw [hev.fderiv_eq]; exact pderiv4_planarLift4_one F2 x hdF2
  have hpd_chr_g : ∀ c σ a b : Fin 4,
      pderiv4 c (fun z =>
        christoffel4 (stationaryAxisymMetric4 A (fun p => A p + R p)
          (fun p => A p + 2 * R p) C) z σ a b) x =
        ∑ m : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          brinkmannShearMat4 m c * brinkmannShearInvMat4 σ τ *
            brinkmannShearMat4 α a * brinkmannShearMat4 β b *
            pderiv4 m (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x := by
    intro c σ a b
    have hev : (fun z =>
        christoffel4 (stationaryAxisymMetric4 A (fun p => A p + R p)
          (fun p => A p + 2 * R p) C) z σ a b) =ᶠ[nhds x]
        fun z => ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          (brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α a * brinkmannShearMat4 β b) *
            christoffel4 (brinkmannBlockMetric4 A R C) z τ α β :=
      Filter.eventually_of_mem ((isOpen_planarCylinder4 hW).mem_nhds hx) fun z hz =>
        christoffel4_congruence_brinkmann hW hA hR hC hR_pos hC_pos hz σ a b
    have hsum_pd : pderiv4 c (fun z =>
        christoffel4 (stationaryAxisymMetric4 A (fun p => A p + R p)
          (fun p => A p + 2 * R p) C) z σ a b) x =
        ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          (brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α a * brinkmannShearMat4 β b) *
            pderiv4 c (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x := by
      unfold pderiv4
      rw [hev.fderiv_eq]
      have hfd : HasFDerivAt
          (fun z => ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            (brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α a * brinkmannShearMat4 β b) *
              christoffel4 (brinkmannBlockMetric4 A R C) z τ α β)
          (∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            (brinkmannShearInvMat4 σ τ * brinkmannShearMat4 α a * brinkmannShearMat4 β b) •
              fderiv ℝ (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x) x :=
        HasFDerivAt.fun_sum fun τ _ => HasFDerivAt.fun_sum fun α _ =>
          HasFDerivAt.fun_sum fun β _ =>
            ((((hchr_cd τ α β).contDiffAt ((isOpen_planarCylinder4 hW).mem_nhds hx)).of_le
              (by simp)).differentiableAt one_ne_zero).hasFDerivAt.const_mul _
      rw [hfd.fderiv]
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    rw [hsum_pd]
    have h_in : ∀ τ α β : Fin 4,
        pderiv4 c (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x =
          ∑ m : Fin 4, brinkmannShearMat4 m c *
            pderiv4 m (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x :=
      fun τ α β => pderiv4_sum_brinkmannShear (hchr_01 τ α β).1 (hchr_01 τ α β).2 c
    simp_rw [h_in]
    simp only [Fin.sum_univ_four]
    ring
  have hchr_eq := fun σ a b =>
    christoffel4_congruence_brinkmann hW hA hR hC hR_pos hC_pos hx σ a b
  unfold ricci4 riemann4
  simp_rw [hpd_chr_g, hchr_eq]
  exact ricci4_congruence_algebraic
    (fun m τ α β => pderiv4 m (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z τ α β) x)
    (fun τ α β => christoffel4 (brinkmannBlockMetric4 A R C) x τ α β) μ ν

/-! ### 4. Exact Evaluation of `christoffel4` on `brinkmannBlockMetric4 A R C` -/

/-- Exact closed-form evaluation of `christoffel4 (brinkmannBlockMetric4 A R C) x σ μ ν` in terms of
2D partial derivatives `pderiv2_1` and `pderiv2_2` at `p = (x 2, x 3)`. -/
def brinkmannChristoffelFormula2 (A R C : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (σ μ ν : Fin 4) : ℝ :=
  let Ax := pderiv2_1 A p
  let Ay := pderiv2_2 A p
  let Rx := pderiv2_1 R p
  let Ry := pderiv2_2 R p
  let Cx := pderiv2_1 C p
  let Cy := pderiv2_2 C p
  (1 / 2 : ℝ) * (
    (if σ = 0 then
      (if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then Rx / R p
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then Ry / R p
       else 0)
     else if σ = 1 then
      (if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then (R p * Ax - A p * Rx) / (R p) ^ 2
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then (R p * Ay - A p * Ry) / (R p) ^ 2
       else if (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) then Rx / R p
       else if (μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1) then Ry / R p
       else 0)
     else if σ = 2 then
      (if μ = 0 ∧ ν = 0 then -Ax / C p
       else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then -Rx / C p
       else if μ = 2 ∧ ν = 2 then Cx / C p
       else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then Cy / C p
       else if μ = 3 ∧ ν = 3 then -Cx / C p
       else 0)
     else
      (if μ = 0 ∧ ν = 0 then -Ay / C p
       else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then -Ry / C p
       else if μ = 2 ∧ ν = 2 then -Cy / C p
       else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then Cx / C p
       else if μ = 3 ∧ ν = 3 then Cy / C p
       else 0)))

lemma christoffel4_brinkmannBlock_eq {A R C : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W)
    (hA : ContDiffOn ℝ 1 A W) (hR : ContDiffOn ℝ 1 R W) (hC : ContDiffOn ℝ 1 C W)
    {x : Vec4} (hx : x ∈ planarCylinder4 W)
    (hR_pos : 0 < R (x 2, x 3)) (hC_pos : 0 < C (x 2, x 3))
    (σ μ ν : Fin 4) :
    christoffel4 (brinkmannBlockMetric4 A R C) x σ μ ν =
      brinkmannChristoffelFormula2 A R C (x 2, x 3) σ μ ν := by
  have hp : (x 2, x 3) ∈ W := hx
  have hdA := (hA.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hdR := (hR.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hdC := (hC.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hD : 0 < (R (x 2, x 3)) ^ 2 - A (x 2, x 3) * 0 := by
    linarith [sq_pos_of_pos hR_pos]
  have hp0 : ∀ F : ℝ × ℝ → ℝ, DifferentiableAt ℝ F (x 2, x 3) →
      pderiv4 0 (fun z => F (z 2, z 3)) x = 0 ∧
      pderiv4 1 (fun z => F (z 2, z 3)) x = 0 ∧
      pderiv4 2 (fun z => F (z 2, z 3)) x = pderiv2_1 F (x 2, x 3) ∧
      pderiv4 3 (fun z => F (z 2, z 3)) x = pderiv2_2 F (x 2, x 3) :=
    fun F hd => ⟨pderiv4_planarLift4_zero F x hd, pderiv4_planarLift4_one F x hd,
      pderiv4_planarLift4_two F x hd, pderiv4_planarLift4_three F x hd⟩
  obtain ⟨hA0, hA1, hA2, hA3⟩ := hp0 A hdA
  obtain ⟨hR0, hR1, hR2, hR3⟩ := hp0 R hdR
  obtain ⟨hC0, hC1, hC2, hC3⟩ := hp0 C hdC
  unfold christoffel4 brinkmannBlockMetric4 brinkmannChristoffelFormula2
  rw [stationaryAxisymMetric4_eq_axisymMat4, inv_axisymMat4 hD hC_pos]
  simp only [stationaryAxisymMetric4]
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      axisymBlockInvMat4, Fin.sum_univ_four, inv_eq_one_div,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hA0, hA1, hA2, hA3, hR0, hR1, hR2, hR3, hC0, hC1, hC2, hC3, pderiv4_const,
      and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte] <;>
    (field_simp [hR_pos.ne', hC_pos.ne']; ring)

/-! ### 5. Pure-Vacuum Specializations: Unit Area (`R ≡ 1`) and van Stockum (`R = ρ, C = ρ^{-1/2}`) -/

lemma pderiv2_const_mul (a : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pderiv2_1 (fun q => a * G q) p = a * pderiv2_1 G p ∧
    pderiv2_2 (fun q => a * G q) p = a * pderiv2_2 G p := by
  by_cases ha : a = 0
  · subst ha; unfold pderiv2_1 pderiv2_2; simp
  · constructor
    · by_cases hdG : DifferentiableAt ℝ G p
      · unfold pderiv2_1; rw [(hdG.hasFDerivAt.const_mul a).fderiv]; rfl
      · unfold pderiv2_1
        have hnd : ¬ DifferentiableAt ℝ (fun q => a * G q) p := fun h => by
          apply hdG
          have h2 := h.const_mul a⁻¹
          refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
          dsimp; field_simp [ha]
        rw [fderiv_zero_of_not_differentiableAt hdG, fderiv_zero_of_not_differentiableAt hnd]; simp
    · by_cases hdG : DifferentiableAt ℝ G p
      · unfold pderiv2_2; rw [(hdG.hasFDerivAt.const_mul a).fderiv]; rfl
      · unfold pderiv2_2
        have hnd : ¬ DifferentiableAt ℝ (fun q => a * G q) p := fun h => by
          apply hdG
          have h2 := h.const_mul a⁻¹
          refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
          dsimp; field_simp [ha]
        rw [fderiv_zero_of_not_differentiableAt hdG, fderiv_zero_of_not_differentiableAt hnd]; simp

/-- **Pure-Vacuum Criterion 1 (`R ≡ 1`)**:
If `A, C ∈ C^∞(W)` on open `W ⊆ ℝ²` with `C > 0`, `ΔA = 0`, and `C ΔC = |∇C|²`, then
`stationaryAxisymMetric4 A (A + 1) (A + 2) C` satisfies `SatisfiesEinsteinVacuum4` on
`planarCylinder4 W`. -/
theorem satisfiesEinsteinVacuum4_brinkmann_unit {A C : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A W)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) C W)
    (hC_pos : ∀ p ∈ W, 0 < C p)
    (hA_harm : ∀ p ∈ W, laplacian2 A p = 0)
    (hC_logharm : ∀ p ∈ W, C p * laplacian2 C p = gradSq2 C p) :
    SatisfiesEinsteinVacuum4
      (stationaryAxisymMetric4 A (fun p => A p + 1) (fun p => A p + 2) C)
      (planarCylinder4 W) := by
  have hg_eq : stationaryAxisymMetric4 A (fun p => A p + 1) (fun p => A p + 2) C =
      stationaryAxisymMetric4 A (fun p => A p + (fun _ => (1 : ℝ)) p)
        (fun p => A p + 2 * (fun _ => (1 : ℝ)) p) C := by
    funext x; ext i j
    fin_cases i <;> fin_cases j <;> simp [stationaryAxisymMetric4]
  refine ⟨isOpen_planarCylinder4 hW, ?_, ?_, ?_⟩
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        stationaryAxisymMetric4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals
      first
      | exact contDiffOn_planarLift4 hA
      | exact (contDiffOn_planarLift4 hA).add contDiffOn_const
      | exact contDiffOn_planarLift4 hC
      | exact contDiffOn_const
  · intro x hx
    rw [hg_eq, stationaryAxisymMetric4_eq_axisymMat4]
    exact isLorentzianMatrix4_shearedBrinkmann zero_lt_one (hC_pos _ hx)
  · intro x hx μ ν
    rw [hg_eq, ricci4_congruence_brinkmann hW hA contDiffOn_const hC
      (fun _ _ => zero_lt_one) hC_pos hx μ ν]
    suffices hzb : ∀ α β : Fin 4,
        ricci4 (brinkmannBlockMetric4 A (fun _ => (1 : ℝ)) C) x α β = 0 by
      simp [hzb]
    intro α β
    let p : ℝ × ℝ := (x 2, x 3)
    have hp : p ∈ W := hx
    have hchr_ev : ∀ σ a b : Fin 4,
        (fun z => christoffel4 (brinkmannBlockMetric4 A (fun _ => (1 : ℝ)) C) z σ a b) =ᶠ[nhds x]
          fun z => brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C (z 2, z 3) σ a b :=
      fun σ a b => Filter.eventually_of_mem ((isOpen_planarCylinder4 hW).mem_nhds hx) fun z hz =>
        christoffel4_brinkmannBlock_eq hW (hA.of_le (by simp)) contDiffOn_const
          (hC.of_le (by simp)) hz zero_lt_one (hC_pos _ hz) σ a b
    have hR1_x : pderiv2_1 (fun _ : ℝ × ℝ => (1 : ℝ)) = fun _ => 0 := by
      funext q; unfold pderiv2_1; simp
    have hR1_y : pderiv2_2 (fun _ : ℝ × ℝ => (1 : ℝ)) = fun _ => 0 := by
      funext q; unfold pderiv2_2; simp
    have hdC := ((hC.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hdAx := (((contDiffOn_pderiv2_1 hW hA).contDiffAt (hW.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
    have hdAy := (((contDiffOn_pderiv2_2 hW hA).contDiffAt (hW.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
    have hdCx := (((contDiffOn_pderiv2_1 hW hC).contDiffAt (hW.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
    have hdCy := (((contDiffOn_pderiv2_2 hW hC).contDiffAt (hW.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
    have hCp_ne : C p ≠ 0 := (hC_pos p hp).ne'
    have hpd_chr : ∀ c σ a b : Fin 4,
        pderiv4 c (fun z =>
          christoffel4 (brinkmannBlockMetric4 A (fun _ => (1 : ℝ)) C) z σ a b) x =
          pderiv4 c (fun z =>
            brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C (z 2, z 3) σ a b) x := by
      intro c σ a b; unfold pderiv4; rw [(hchr_ev σ a b).fderiv_eq]
    have hd_f : ∀ σ a b : Fin 4,
        DifferentiableAt ℝ
          (fun q => brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C q σ a b) p := by
      intro σ a b
      fin_cases σ <;> fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          brinkmannChristoffelFormula2, hR1_x, hR1_y,
          and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
          neg_zero, zero_div, mul_zero, sub_zero, one_pow, div_one, one_mul]
      all_goals
        first
        | exact differentiableAt_const _
        | exact (differentiableAt_const _).mul hdAx
        | exact (differentiableAt_const _).mul hdAy
        | exact (differentiableAt_const _).mul (differentiableAt_div_real hdAx.fun_neg hdC hCp_ne)
        | exact (differentiableAt_const _).mul (differentiableAt_div_real hdAy.fun_neg hdC hCp_ne)
        | exact (differentiableAt_const _).mul (differentiableAt_div_real hdCx hdC hCp_ne)
        | exact (differentiableAt_const _).mul (differentiableAt_div_real hdCy hdC hCp_ne)
        | exact (differentiableAt_const _).mul (differentiableAt_div_real hdCx.fun_neg hdC hCp_ne)
        | exact (differentiableAt_const _).mul (differentiableAt_div_real hdCy.fun_neg hdC hCp_ne)
    have hchr_x : ∀ σ a b : Fin 4,
        christoffel4 (brinkmannBlockMetric4 A (fun _ => (1 : ℝ)) C) x σ a b =
          brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C p σ a b :=
      fun σ a b => (hchr_ev σ a b).self_of_nhds
    have h0_chr : ∀ σ a b : Fin 4,
        pderiv4 0 (fun z =>
          brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C (z 2, z 3) σ a b) x = 0 :=
      fun σ a b => pderiv4_planarLift4_zero _ x (hd_f σ a b)
    have h1_chr : ∀ σ a b : Fin 4,
        pderiv4 1 (fun z =>
          brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C (z 2, z 3) σ a b) x = 0 :=
      fun σ a b => pderiv4_planarLift4_one _ x (hd_f σ a b)
    have h2_chr : ∀ σ a b : Fin 4,
        pderiv4 2 (fun z =>
          brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C (z 2, z 3) σ a b) x =
          pderiv2_1 (fun q => brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C q σ a b) p :=
      fun σ a b => pderiv4_planarLift4_two _ x (hd_f σ a b)
    have h3_chr : ∀ σ a b : Fin 4,
        pderiv4 3 (fun z =>
          brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C (z 2, z 3) σ a b) x =
          pderiv2_2 (fun q => brinkmannChristoffelFormula2 A (fun _ => (1 : ℝ)) C q σ a b) p :=
      fun σ a b => pderiv4_planarLift4_three _ x (hd_f σ a b)
    have hp21_half : ∀ G : ℝ × ℝ → ℝ,
        pderiv2_1 (fun q => (1 / 2 : ℝ) * G q) p = (1 / 2 : ℝ) * pderiv2_1 G p :=
      fun G => (pderiv2_const_mul (1 / 2 : ℝ) G p).1
    have hp22_half : ∀ G : ℝ × ℝ → ℝ,
        pderiv2_2 (fun q => (1 / 2 : ℝ) * G q) p = (1 / 2 : ℝ) * pderiv2_2 G p :=
      fun G => (pderiv2_const_mul (1 / 2 : ℝ) G p).2
    have hneg_d : ∀ (G : ℝ × ℝ → ℝ) (v : ℝ × ℝ), DifferentiableAt ℝ G p →
        fderiv ℝ (fun q => -G q) p v = -fderiv ℝ G p v := by
      intro G v hdG; rw [hdG.hasFDerivAt.fun_neg.fderiv]; rfl
    have hq_Ax_x := fderiv_div_real_apply hdAx.fun_neg hdC hCp_ne (1, 0)
    have hq_Ay_y := fderiv_div_real_apply hdAy.fun_neg hdC hCp_ne (0, 1)
    have hq_Cx_x := fderiv_div_real_apply hdCx hdC hCp_ne (1, 0)
    have hq_Cx_y := fderiv_div_real_apply hdCx hdC hCp_ne (0, 1)
    have hq_Cy_x := fderiv_div_real_apply hdCy hdC hCp_ne (1, 0)
    have hq_Cy_y := fderiv_div_real_apply hdCy hdC hCp_ne (0, 1)
    have hq_nCx_x := fderiv_div_real_apply hdCx.fun_neg hdC hCp_ne (1, 0)
    have hq_nCy_y := fderiv_div_real_apply hdCy.fun_neg hdC hCp_ne (0, 1)
    rw [hneg_d _ _ hdAx] at hq_Ax_x
    rw [hneg_d _ _ hdAy] at hq_Ay_y
    rw [hneg_d _ _ hdCx] at hq_nCx_x
    rw [hneg_d _ _ hdCy] at hq_nCy_y
    have hp21_zero : pderiv2_1 (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by
      unfold pderiv2_1; simp
    have hp22_zero : pderiv2_2 (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by
      unfold pderiv2_2; simp
    have hcomm_C : pderiv2_1 (pderiv2_2 C) p = pderiv2_2 (pderiv2_1 C) p :=
      pderiv2_comm ((hC.contDiffAt (hW.mem_nhds hp)).of_le (by simp))
    have hAh := hA_harm p hp
    have hCl := hC_logharm p hp
    have hA_sub : pderiv2_1 (pderiv2_1 A) p = -pderiv2_2 (pderiv2_2 A) p := by
      unfold laplacian2 at hAh; linarith
    have hC_sub : pderiv2_1 (pderiv2_1 C) p =
        ((pderiv2_1 C p) ^ 2 + (pderiv2_2 C p) ^ 2 - C p * pderiv2_2 (pderiv2_2 C) p) / C p := by
      rw [eq_div_iff hCp_ne]
      unfold laplacian2 gradSq2 at hCl
      linarith [mul_add (C p) (pderiv2_1 (pderiv2_1 C) p) (pderiv2_2 (pderiv2_2 C) p), hCl]
    unfold pderiv2_1 at hq_Ax_x hq_Cx_x hq_Cx_y hq_nCx_x hcomm_C hA_sub hC_sub
    unfold pderiv2_2 at hq_Ay_y hq_Cy_x hq_Cy_y hq_nCy_y hcomm_C hA_sub hC_sub
    unfold ricci4 riemann4
    simp_rw [hpd_chr]
    fin_cases α <;> fin_cases β
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
        h0_chr, h1_chr, h2_chr, h3_chr, hchr_x]
      simp only [brinkmannChristoffelFormula2, hR1_x, hR1_y, Fin.isValue, Fin.reduceEq,
        and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
        neg_zero, mul_zero, zero_mul, zero_div, sub_zero, add_zero, zero_add,
        one_pow, div_one, one_mul, hp21_half, hp22_half, hp21_zero, hp22_zero]
    all_goals
      try unfold pderiv2_1
      try unfold pderiv2_2
      try rw [hq_Ax_x]
      try rw [hq_Ay_y]
      try rw [hq_Cx_x]
      try rw [hq_Cx_y]
      try rw [hq_Cy_x]
      try rw [hq_Cy_y]
      try rw [hq_nCx_x]
      try rw [hq_nCy_y]
      try rw [hA_sub]
      try rw [hcomm_C]
      try rw [hC_sub]
      field_simp [hCp_ne]
      try ring

/-- Simplified division-free Christoffel symbols of the van Stockum Brinkmann metric
`brinkmannBlockMetric4 (fun p => p.1 * Ω p) Prod.fst (fun p => p.1 ^ (-1/2))` on `{0 < ρ}`. -/
def vanStockumBrinkmannChristoffel2 (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (σ μ ν : Fin 4) : ℝ :=
  let Ωρ := pderiv2_1 Ω p
  let Ωz := pderiv2_2 Ω p
  let sρ := p.1 ^ (1 / 2 : ℝ)
  (1 / 2 : ℝ) * (
    (if σ = 0 then
      (if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then (p.1)⁻¹
       else 0)
     else if σ = 1 then
      (if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then Ωρ
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then Ωz
       else if (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) then (p.1)⁻¹
       else 0)
     else if σ = 2 then
      (if μ = 0 ∧ ν = 0 then -(sρ * (p.1 * Ωρ + Ω p))
       else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then -sρ
       else if μ = 2 ∧ ν = 2 then -(1 / 2 : ℝ) * (p.1)⁻¹
       else if μ = 3 ∧ ν = 3 then (1 / 2 : ℝ) * (p.1)⁻¹
       else 0)
     else
      (if μ = 0 ∧ ν = 0 then -(p.1 * sρ * Ωz)
       else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then -(1 / 2 : ℝ) * (p.1)⁻¹
       else 0)))

lemma pderiv2_fst_rpow {r : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ r)
      ((r * p.1 ^ (r - 1)) • (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hd := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hp.ne')).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext <;> simp [mul_comm]

/-- **Pure-Vacuum Criterion 2 (van Stockum `R = ρ, C = ρ^{-1/2}`)**:
For any smooth positive cylindrical-harmonic function `Ω(ρ, z)` on `W ⊆ {ρ > 0}`
(`IsCylindricalHarmonicPosOn2 Ω W`), `vanStockumMetric4 Ω` satisfies `SatisfiesEinsteinVacuum4` on
`planarCylinder4 W`. -/
theorem satisfiesEinsteinVacuum4_vanStockum {Ω : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hΩ : IsCylindricalHarmonicPosOn2 Ω W) :
    SatisfiesEinsteinVacuum4 (vanStockumMetric4 Ω) (planarCylinder4 W) := by
  let A : ℝ × ℝ → ℝ := fun p => p.1 * Ω p
  let R : ℝ × ℝ → ℝ := Prod.fst
  let C : ℝ × ℝ → ℝ := fun p => p.1 ^ (-(1 / 2 : ℝ))
  have hW := hΩ.isOpen_W
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A W := contDiff_fst.contDiffOn.mul hΩ.smooth
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) R W := contDiff_fst.contDiffOn
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) C W :=
    contDiff_fst.contDiffOn.rpow_const_of_ne (fun p hp => (hΩ.rho_pos p hp).ne')
  have hC_pos : ∀ p ∈ W, 0 < C p := fun p hp => Real.rpow_pos_of_pos (hΩ.rho_pos p hp) _
  have hg_eq : vanStockumMetric4 Ω =
      stationaryAxisymMetric4 A (fun p => A p + R p) (fun p => A p + 2 * R p) C := by
    funext x; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        vanStockumMetric4, stationaryAxisymMetric4, A, R, C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  refine ⟨isOpen_planarCylinder4 hW, ?_, ?_, ?_⟩
  · intro μ ν
    rw [hg_eq]
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        stationaryAxisymMetric4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals
      first
      | exact contDiffOn_planarLift4 hA
      | exact (contDiffOn_planarLift4 hA).add (contDiffOn_planarLift4 hR)
      | exact (contDiffOn_planarLift4 hA).add (contDiffOn_const.mul (contDiffOn_planarLift4 hR))
      | exact contDiffOn_planarLift4 hC
      | exact contDiffOn_const
  · intro x hx
    rw [hg_eq, stationaryAxisymMetric4_eq_axisymMat4]
    exact isLorentzianMatrix4_shearedBrinkmann (hΩ.rho_pos _ hx) (hC_pos _ hx)
  · intro x hx μ ν
    rw [hg_eq, ricci4_congruence_brinkmann hW hA hR hC hΩ.rho_pos hC_pos hx μ ν]
    suffices hzb : ∀ α β : Fin 4, ricci4 (brinkmannBlockMetric4 A R C) x α β = 0 by
      simp [hzb]
    intro α β
    let p : ℝ × ℝ := (x 2, x 3)
    have hp : p ∈ W := hx
    have hρ : 0 < p.1 := hΩ.rho_pos p hp
    -- Step 1: Identify `brinkmannChristoffelFormula2 A R C q` with `vanStockumBrinkmannChristoffel2 Ω q` for all `q ∈ W`.
    have hvs_formula : ∀ q ∈ W, ∀ σ a b : Fin 4,
        brinkmannChristoffelFormula2 A R C q σ a b =
          vanStockumBrinkmannChristoffel2 Ω q σ a b := by
      intro q hq σ a b
      have hqρ : 0 < q.1 := hΩ.rho_pos q hq
      have hdΩq := ((hΩ.smooth.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt
        one_ne_zero
      have hRx : pderiv2_1 R q = 1 := by
        unfold pderiv2_1 R
        change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) q (1, 0) = 1
        rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]; rfl
      have hRy : pderiv2_2 R q = 0 := by
        unfold pderiv2_2 R
        change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) q (0, 1) = 0
        rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]; rfl
      have hAx : pderiv2_1 A q = Ω q + q.1 * pderiv2_1 Ω q := by
        unfold pderiv2_1 A
        have hfd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_mul hdΩq.hasFDerivAt
        change fderiv ℝ (fun p : ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ) p * Ω p) q (1, 0) = _
        rw [hfd.fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
        ring
      have hAy : pderiv2_2 A q = q.1 * pderiv2_2 Ω q := by
        unfold pderiv2_2 A
        have hfd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_mul hdΩq.hasFDerivAt
        change fderiv ℝ (fun p : ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ) p * Ω p) q (0, 1) = _
        rw [hfd.fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
        ring
      have hCx : pderiv2_1 C q = -(1 / 2 : ℝ) * q.1 ^ (-(1 / 2 : ℝ) - 1) := by
        unfold pderiv2_1 C
        rw [(pderiv2_fst_rpow hqρ).fderiv]
        simp
      have hCy : pderiv2_2 C q = 0 := by
        unfold pderiv2_2 C
        rw [(pderiv2_fst_rpow hqρ).fderiv]
        simp
      have hC_inv : C q * q.1 ^ (1 / 2 : ℝ) = 1 := by
        dsimp [C]
        rw [← Real.rpow_add hqρ]
        norm_num
      have hCq_ne : C q ≠ 0 := (hC_pos q hq).ne'
      have hCx_div : pderiv2_1 C q / C q = -(1 / 2 : ℝ) * (q.1)⁻¹ := by
        rw [hCx]
        have hrp : q.1 ^ (-(1 / 2 : ℝ) - 1) = C q * (q.1)⁻¹ := by
          dsimp [C]
          rw [Real.rpow_sub_one hqρ.ne', div_eq_mul_inv]
        rw [hrp]
        field_simp [hCq_ne, hqρ.ne']
      have hdiv_C : ∀ u : ℝ, u / C q = u * q.1 ^ (1 / 2 : ℝ) := by
        intro u
        rw [div_eq_iff hCq_ne]
        calc u = u * 1 := (mul_one u).symm
          _ = u * (C q * q.1 ^ (1 / 2 : ℝ)) := by rw [hC_inv]
          _ = u * q.1 ^ (1 / 2 : ℝ) * C q := by ring
      unfold brinkmannChristoffelFormula2 vanStockumBrinkmannChristoffel2
      fin_cases σ <;> fin_cases a <;> fin_cases b
      all_goals
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
          neg_div, hRx, hRy, hAx, hAy, hCy, hCx_div, inv_eq_one_div]
        try rw [hdiv_C]
        try dsimp [R, A]
        try field_simp [hqρ.ne']
        try ring
    have hchr_ev : ∀ σ a b : Fin 4,
        (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z σ a b) =ᶠ[nhds x]
          fun z => vanStockumBrinkmannChristoffel2 Ω (z 2, z 3) σ a b :=
      fun σ a b => Filter.eventually_of_mem ((isOpen_planarCylinder4 hW).mem_nhds hx) fun z hz => by
        dsimp only
        rw [christoffel4_brinkmannBlock_eq hW (hA.of_le (by simp)) (hR.of_le (by simp))
          (hC.of_le (by simp)) hz (hΩ.rho_pos _ hz) (hC_pos _ hz) σ a b,
          hvs_formula _ hz σ a b]
    have hpd_chr : ∀ c σ a b : Fin 4,
        pderiv4 c (fun z => christoffel4 (brinkmannBlockMetric4 A R C) z σ a b) x =
          pderiv4 c (fun z => vanStockumBrinkmannChristoffel2 Ω (z 2, z 3) σ a b) x := by
      intro c σ a b; unfold pderiv4; rw [(hchr_ev σ a b).fderiv_eq]
    have hdΩ := ((hΩ.smooth.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt
      one_ne_zero
    have hdΩρ := (((contDiffOn_pderiv2_1 hW hΩ.smooth).contDiffAt (hW.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
    have hdΩz := (((contDiffOn_pderiv2_2 hW hΩ.smooth).contDiffAt (hW.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero
    have hdfst : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1) p := differentiableAt_fst
    have hdinv : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.1)⁻¹) p :=
      (hasFDerivAt_inv_comp_real (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hρ.ne').differentiableAt
    have hdsρ : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 ^ (1 / 2 : ℝ)) p :=
      (pderiv2_fst_rpow hρ).differentiableAt
    have hd_f : ∀ σ a b : Fin 4,
        DifferentiableAt ℝ (fun q => vanStockumBrinkmannChristoffel2 Ω q σ a b) p := by
      intro σ a b
      fin_cases σ <;> fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          vanStockumBrinkmannChristoffel2,
          and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte]
      all_goals
        first
        | exact differentiableAt_const _
        | exact (differentiableAt_const _).mul hdinv
        | exact (differentiableAt_const _).mul ((differentiableAt_const _).mul hdinv)
        | exact (differentiableAt_const _).mul hdΩρ
        | exact (differentiableAt_const _).mul hdΩz
        | exact (differentiableAt_const _).mul hdsρ.fun_neg
        | exact (differentiableAt_const _).mul (hdsρ.mul ((hdfst.mul hdΩρ).add hdΩ)).fun_neg
        | exact (differentiableAt_const _).mul (((hdfst.mul hdsρ).mul hdΩz).fun_neg)
    have hchr_x : ∀ σ a b : Fin 4,
        christoffel4 (brinkmannBlockMetric4 A R C) x σ a b =
          vanStockumBrinkmannChristoffel2 Ω p σ a b :=
      fun σ a b => (hchr_ev σ a b).self_of_nhds
    have h0_chr : ∀ σ a b : Fin 4,
        pderiv4 0 (fun z => vanStockumBrinkmannChristoffel2 Ω (z 2, z 3) σ a b) x = 0 :=
      fun σ a b => pderiv4_planarLift4_zero _ x (hd_f σ a b)
    have h1_chr : ∀ σ a b : Fin 4,
        pderiv4 1 (fun z => vanStockumBrinkmannChristoffel2 Ω (z 2, z 3) σ a b) x = 0 :=
      fun σ a b => pderiv4_planarLift4_one _ x (hd_f σ a b)
    have h2_chr : ∀ σ a b : Fin 4,
        pderiv4 2 (fun z => vanStockumBrinkmannChristoffel2 Ω (z 2, z 3) σ a b) x =
          pderiv2_1 (fun q => vanStockumBrinkmannChristoffel2 Ω q σ a b) p :=
      fun σ a b => pderiv4_planarLift4_two _ x (hd_f σ a b)
    have h3_chr : ∀ σ a b : Fin 4,
        pderiv4 3 (fun z => vanStockumBrinkmannChristoffel2 Ω (z 2, z 3) σ a b) x =
          pderiv2_2 (fun q => vanStockumBrinkmannChristoffel2 Ω q σ a b) p :=
      fun σ a b => pderiv4_planarLift4_three _ x (hd_f σ a b)
    have hp21_half : ∀ G : ℝ × ℝ → ℝ,
        pderiv2_1 (fun q => (1 / 2 : ℝ) * G q) p = (1 / 2 : ℝ) * pderiv2_1 G p :=
      fun G => (pderiv2_const_mul (1 / 2 : ℝ) G p).1
    have hp22_half : ∀ G : ℝ × ℝ → ℝ,
        pderiv2_2 (fun q => (1 / 2 : ℝ) * G q) p = (1 / 2 : ℝ) * pderiv2_2 G p :=
      fun G => (pderiv2_const_mul (1 / 2 : ℝ) G p).2
    -- Exact 2D derivatives of all ingredients in `vanStockumBrinkmannChristoffel2`:
    have hd_inv_1 : pderiv2_1 (fun q : ℝ × ℝ => (q.1)⁻¹) p = -(p.1 ^ 2)⁻¹ := by
      unfold pderiv2_1
      have hfd := hasFDerivAt_inv_comp_real (p := p)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hρ.ne'
      change fderiv ℝ (fun q : ℝ × ℝ => ((ContinuousLinearMap.fst ℝ ℝ ℝ) q)⁻¹) p (1, 0) = _
      rw [hfd.fderiv]
      simp
    have hd_inv_2 : pderiv2_2 (fun q : ℝ × ℝ => (q.1)⁻¹) p = 0 := by
      unfold pderiv2_2
      have hfd := hasFDerivAt_inv_comp_real (p := p)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hρ.ne'
      change fderiv ℝ (fun q : ℝ × ℝ => ((ContinuousLinearMap.fst ℝ ℝ ℝ) q)⁻¹) p (0, 1) = _
      rw [hfd.fderiv]
      simp
    have hd_nhalf_inv_1 :
        pderiv2_1 (fun q : ℝ × ℝ => -(1 / 2 : ℝ) * (q.1)⁻¹) p =
          (1 / 2 : ℝ) * (p.1 ^ 2)⁻¹ := by
      rw [(pderiv2_const_mul (-(1 / 2 : ℝ)) _ p).1, hd_inv_1]; ring
    have hd_half_inv_1 :
        pderiv2_1 (fun q : ℝ × ℝ => (1 / 2 : ℝ) * (q.1)⁻¹) p =
          -(1 / 2 : ℝ) * (p.1 ^ 2)⁻¹ := by
      rw [(pderiv2_const_mul (1 / 2 : ℝ) _ p).1, hd_inv_1]; ring
    have hd_nhalf_inv_2 :
        pderiv2_2 (fun q : ℝ × ℝ => -(1 / 2 : ℝ) * (q.1)⁻¹) p = 0 := by
      rw [(pderiv2_const_mul (-(1 / 2 : ℝ)) _ p).2, hd_inv_2]; ring
    have hd_half_inv_2 :
        pderiv2_2 (fun q : ℝ × ℝ => (1 / 2 : ℝ) * (q.1)⁻¹) p = 0 := by
      rw [(pderiv2_const_mul (1 / 2 : ℝ) _ p).2, hd_inv_2]; ring
    have hd_nsρ_1 :
        pderiv2_1 (fun q : ℝ × ℝ => -(q.1 ^ (1 / 2 : ℝ))) p =
          -(1 / 2 : ℝ) * (p.1)⁻¹ * p.1 ^ (1 / 2 : ℝ) := by
      unfold pderiv2_1
      rw [(pderiv2_fst_rpow (r := (1 / 2 : ℝ)) hρ).fun_neg.fderiv]
      simp only [_root_.neg_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one]
      have hrp : p.1 ^ ((1 / 2 : ℝ) - 1) = (p.1)⁻¹ * p.1 ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_sub_one hρ.ne', div_eq_mul_inv, mul_comm]
      rw [hrp]; ring
    have hd_nsρ_2 :
        pderiv2_2 (fun q : ℝ × ℝ => -(q.1 ^ (1 / 2 : ℝ))) p = 0 := by
      unfold pderiv2_2
      rw [(pderiv2_fst_rpow (r := (1 / 2 : ℝ)) hρ).fun_neg.fderiv]
      simp
    have hd_G200_1 :
        pderiv2_1 (fun q : ℝ × ℝ => -(q.1 ^ (1 / 2 : ℝ) * (q.1 * pderiv2_1 Ω q + Ω q))) p =
          -(((1 / 2 : ℝ) * (p.1)⁻¹ * p.1 ^ (1 / 2 : ℝ)) * (p.1 * pderiv2_1 Ω p + Ω p) +
            p.1 ^ (1 / 2 : ℝ) *
              (2 * pderiv2_1 Ω p + p.1 * pderiv2_1 (pderiv2_1 Ω) p)) := by
      have hf1 := pderiv2_fst_rpow (r := (1 / 2 : ℝ)) hρ
      have hf2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_mul hdΩρ.hasFDerivAt).fun_add
        hdΩ.hasFDerivAt
      change fderiv ℝ (fun q : ℝ × ℝ =>
        -(q.1 ^ (1 / 2 : ℝ) * ((ContinuousLinearMap.fst ℝ ℝ ℝ) q * pderiv2_1 Ω q + Ω q))) p
        (1, 0) = _
      rw [(hf1.fun_mul hf2).fun_neg.fderiv]
      simp only [_root_.neg_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one]
      have hrp : p.1 ^ ((1 / 2 : ℝ) - 1) = (p.1)⁻¹ * p.1 ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_sub_one hρ.ne', div_eq_mul_inv, mul_comm]
      rw [hrp]
      have h1 : (fderiv ℝ (pderiv2_1 Ω) p) (1, 0) = pderiv2_1 (pderiv2_1 Ω) p := rfl
      have h2 : (fderiv ℝ Ω p) (1, 0) = pderiv2_1 Ω p := rfl
      rw [h1, h2]
      ring
    have hd_G300_2 :
        pderiv2_2 (fun q : ℝ × ℝ => -(q.1 * q.1 ^ (1 / 2 : ℝ) * pderiv2_2 Ω q)) p =
          -(p.1 * p.1 ^ (1 / 2 : ℝ) * pderiv2_2 (pderiv2_2 Ω) p) := by
      have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_mul
        (pderiv2_fst_rpow (r := (1 / 2 : ℝ)) hρ)
      change fderiv ℝ (fun q : ℝ × ℝ =>
        -((ContinuousLinearMap.fst ℝ ℝ ℝ) q * q.1 ^ (1 / 2 : ℝ) * pderiv2_2 Ω q)) p (0, 1) = _
      rw [(hf1.fun_mul hdΩz.hasFDerivAt).fun_neg.fderiv]
      simp only [_root_.neg_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero,
        add_zero]
      change -(p.1 * p.1 ^ (1 / 2 : ℝ) * pderiv2_2 (pderiv2_2 Ω) p) = _
      rfl
    have hp21_zero : pderiv2_1 (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by
      unfold pderiv2_1; simp
    have hp22_zero : pderiv2_2 (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by
      unfold pderiv2_2; simp
    have hharm1 : p.1 * pderiv2_1 (pderiv2_1 Ω) p + pderiv2_1 Ω p +
        p.1 * pderiv2_2 (pderiv2_2 Ω) p = 0 := by
      have h := hΩ.harmonic_cyl p hp
      field_simp [hρ.ne'] at h
      linarith
    have hΩ_sub : pderiv2_1 Ω p =
        -(p.1 * pderiv2_1 (pderiv2_1 Ω) p + p.1 * pderiv2_2 (pderiv2_2 Ω) p) := by
      linarith [hharm1]
    unfold ricci4 riemann4
    simp_rw [hpd_chr]
    fin_cases α <;> fin_cases β
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
        h0_chr, h1_chr, h2_chr, h3_chr, hchr_x]
      simp only [vanStockumBrinkmannChristoffel2, Fin.isValue, Fin.reduceEq,
        and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add, hp21_half, hp22_half,
        hp21_zero, hp22_zero,
        hd_inv_1, hd_inv_2, hd_nhalf_inv_1, hd_nhalf_inv_2,
        hd_nsρ_1, hd_G200_1, hd_G300_2]
    all_goals
      try simp only [inv_eq_one_div]
      try rw [hΩ_sub]
      field_simp [hρ.ne']
      try ring

end TruthMines.Results.VacuumPhotonTorusCarlemanObstruction
