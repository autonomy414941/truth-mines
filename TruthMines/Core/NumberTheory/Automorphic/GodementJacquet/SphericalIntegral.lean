/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.SphericalNorm
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.VolumeRecurrence

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Euler
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The spherical Godement–Jacquet formula

The integral of the hyperspecial spherical coefficient and the
characteristic function of integral matrices equals the standard inverse
Euler denominator. This is the unramified local standard factor, not a
ramified construction or a completed global integral.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Rows" => Fin n → Fin (n + 1) → Fv
local notation "Row" => Fin (n + 1) → Fv

private theorem integral_matrixFiber (α : Fin (n + 1) → ℂˣ) (s : ℂ) (r : Row) (e : ℕ)
    (hr : r ∈ rowShell v (n + 1) e) :
    (∫ U : Rows, matrixVectorKernel v α s (appendLastRow v r U)
      ∂Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))) =
      (∫ A, matrixVectorKernel v (fun i => α i.castSucc) s A ∂matrixUnitProbability v n) *
        (shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ) := by
  obtain ⟨k, a, hk, ha⟩ := exists_rowShell_pivot v r (rowShell_ne_zero v hr) e hr
  let T : Rows → Matrix (Fin n) (Fin n) Fv :=
    fun U => Matrix.of (fun i j => rowRightEquiv v k.val (U i) j.castSucc)
  let ν := Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))
  have hT : MeasurePreserving T ν (matrixUnitProbability v n) :=
    (measurePreserving_fiber_truncate v).comp (measurePreserving_fiber_rotate v k)
  let W := (shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ)
  let G := matrixVectorKernel v (fun i => α i.castSucc) s
  have hG : Measurable G := matrixVectorKernel_measurable v (fun i => α i.castSucc) s
  calc
    _ = ∫ U, G (T U) * W ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun U => by
        simpa only [G,T,W,ha] using matrixVectorKernel_fixed_row v α s r U k a hk
    _ = _ := by rw [integral_mul_const, ← integral_map hT.measurable.aemeasurable hG.aestronglyMeasurable,
        hT.map_eq]

/-- Exact complex recursion once the absolute integrability theorem
justifies Fubini and the sum over disjoint shells. -/
theorem integral_matrixVectorKernel_succ (α : Fin (n + 1) → ℂˣ) (s : ℂ)
    (h : ∀ i, ‖(α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) :
    (∫ A, matrixVectorKernel v α s A ∂matrixUnitProbability v (n + 1)) =
      ((∫ A, matrixVectorKernel v (fun i => α i.castSucc) s A ∂matrixUnitProbability v n) *
        (primitiveRowMass v (n + 1) : ℂ)) *
        (1 - (α (Fin.last n) : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
  let μ := rowUnitProbability v (n + 1)
  let ν := Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))
  let F := matrixVectorKernel v α s
  let H := fun r : Row => ∫ U : Rows, F (appendLastRow v r U) ∂ν
  let I := ∫ A, matrixVectorKernel v (fun i => α i.castSucc) s A ∂matrixUnitProbability v n
  let C : ℂ := primitiveRowMass v (n + 1)
  let R := (α (Fin.last n) : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)
  have hF : Measurable F := matrixVectorKernel_measurable v α s
  have hA := measurePreserving_appendLastRow (n := n) v
  have hP : Integrable (fun p : Row × Rows => F (appendLastRow v p.1 p.2)) (μ.prod ν) :=
    hA.integrable_comp_of_integrable (matrixVectorKernel_integrable v α s h)
  have h₀ : H 0 = 0 := by simp [H, F, matrixVectorKernel_appendLastRow_zero]
  have hH : Integrable H μ := hP.integral_prod_left
  change (∫ A, F A ∂matrixUnitProbability v (n + 1)) = I * C * (1 - R)⁻¹
  calc
    _ = ∫ p : Row × Rows, F (appendLastRow v p.1 p.2) ∂μ.prod ν := by
      rw [← hA.map_eq, integral_map hA.measurable.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ r, H r ∂μ := integral_prod _ hP
    _ = ∑' e : ℕ, ∫ r in rowShell v (n + 1) e, H r ∂μ :=
      integral_rowUnitProbability_eq_shell_tsum v H h₀ hH
    _ = ∑' e : ℕ, (I * C) * R ^ e := by
      apply tsum_congr
      intro e
      let W := (shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ)
      have he (r : Row) (hr : r ∈ rowShell v (n + 1) e) : H r = I * W :=
        integral_matrixFiber v α s r e hr
      rw [setIntegral_congr_fun (rowShell_measurable v (n + 1) e) he, integral_const,
        measureReal_def, Measure.restrict_apply_univ, Complex.real_smul]
      calc
        _ = I * (((μ (rowShell v (n + 1) e)).toReal : ℂ) * W) := by ring
        _ = _ := by
          change I * (((rowUnitProbability v (n + 1) (rowShell v (n + 1) e)).toReal : ℂ) * W) = _
          rw [show W = (shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ) from rfl,
            shellCoefficient_eq_geometric v]
          change I * (C * R ^ e) = _
          rw [mul_assoc]
    _ = _ := ((hasSum_geometric_of_norm_lt_one (h (Fin.last n))).mul_left (I * C)).tsum_eq

/-- The unnormalized cube integral is the product of the true additive mass
of the hyperspecial group and the standard local factor. -/
theorem integral_matrixVectorKernel_eq (α : Fin n → ℂˣ) (s : ℂ)
    (h : ∀ i, ‖(α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) :
    (∫ A, matrixVectorKernel v α s A ∂matrixUnitProbability v n) =
      ((integralGroupMatrixMass v n).toReal : ℂ) *
        ∏ i, (1 - (α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
  revert α
  induction n with
  | zero =>
    intro α _
    have : Subsingleton (Matrix (Fin 0) (Fin 0) Fv) :=
      inferInstanceAs (Subsingleton (Fin 0 → Fin 0 → Fv))
    have hf : matrixVectorKernel v α s = fun _ => (1 : ℂ) := by
      funext A
      rw [Subsingleton.elim A 1, matrixVectorKernel_at_one v]
    simp [hf, integralGroupMatrixMass_zero v]
  | succ n ih =>
    intro α h
    rw [integral_matrixVectorKernel_succ v α s h, ih (fun i => α i.castSucc) (fun i => h i.castSucc),
      integralGroupMatrixMass_succ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (primitiveRowMass_nonneg v (n + 1)), Complex.ofReal_mul,
      Fin.prod_univ_castSucc]
    ring

/-- **Spherical Godement–Jacquet** (unramified standard local factor).
For arbitrary rank and finite place of a number field, the actual spherical
integral with the integer-matrix test converges absolutely on the open
polydisc and equals the existing standard Satake Euler factor. Haar on the
local group is normalized by true hyperspecial volume one. -/
theorem sphericalZeta_eq_inv_eulerDen (α : Fin n → ℂˣ) (κ : Measure Kv)
    [IsHaarMeasure κ] [IsProbabilityMeasure κ] (μ : Measure Gv) [IsHaarMeasure μ]
    (hμ : μ (Kv : Set Gv) = 1) (s : ℂ)
    (h : ∀ i, ‖(α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) :
    Integrable (sphericalZetaIntegrand v α κ s) μ ∧
      sphericalZeta v α κ μ s = ((SatakeParameter.ofInducingValues α).eulerDen v s)⁻¹ := by
  obtain ⟨hV, hEq⟩ := vectorZeta_of_matrixKernel v α s μ hμ (matrixVectorKernel_integrable v α s h)
  obtain ⟨hS, hAvg⟩ := sphericalZeta_of_vectorZeta v α s κ μ hV
  have hc : integralGroupMatrixMass v n ≠ ∞ := by
    rw [integralGroupMatrixMass_eq_cubeProbability v]
    exact measure_ne_top _ _
  have hc' : ((integralGroupMatrixMass v n).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (integralGroupMatrixMass_ne_zero v n) hc).ne'
  have hEuler : (SatakeParameter.ofInducingValues α).eulerDen v s =
      ∏ i, (1 - (α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)) := by
    simp [SatakeParameter.eulerDen, eulerPolynomial_ofInducingValues, Polynomial.eval_prod]
  refine ⟨hS, ?_⟩
  rw [hAvg, hEq, integral_matrixVectorKernel_eq v α s h, Complex.real_smul, Complex.ofReal_inv,
    ← mul_assoc, inv_mul_cancel₀ hc', one_mul, hEuler]
  exact Finset.prod_inv_distrib _

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
