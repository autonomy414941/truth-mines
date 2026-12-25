/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.MatrixFiber
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.ShellCoefficient

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Absolute convergence of the spherical matrix integral via genuine Tonelli fibres. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Rows" => Fin n → Fin (n + 1) → Fv
local notation "Row" => Fin (n + 1) → Fv

private theorem matrixVectorKernel_norm_measurable (α : Fin n → ℂˣ) (s : ℂ) :
    Measurable (fun A => ENNReal.ofReal ‖matrixVectorKernel v α s A‖) :=
  (matrixVectorKernel_measurable v α s).norm.ennreal_ofReal

private theorem lintegral_matrixFiber_norm (α : Fin (n + 1) → ℂˣ) (s : ℂ)
    (r : Row) (e : ℕ) (hr : r ∈ rowShell v (n + 1) e) :
    (∫⁻ U : Rows, ENNReal.ofReal ‖matrixVectorKernel v α s (appendLastRow v r U)‖
      ∂Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))) =
      (∫⁻ A, ENNReal.ofReal ‖matrixVectorKernel v (fun i => α i.castSucc) s A‖
        ∂matrixUnitProbability v n) *
        ENNReal.ofReal ‖(shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ)‖ := by
  obtain ⟨k, a, hk, ha⟩ := exists_rowShell_pivot v r (rowShell_ne_zero v hr) e hr
  let T : Rows → Matrix (Fin n) (Fin n) Fv :=
    fun U => Matrix.of (fun i j => rowRightEquiv v k.val (U i) j.castSucc)
  have hT : MeasurePreserving T (Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1)))
      (matrixUnitProbability v n) :=
    (measurePreserving_fiber_truncate v).comp (measurePreserving_fiber_rotate v k)
  let W := ENNReal.ofReal ‖(shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ)‖
  let G := fun A => ENNReal.ofReal ‖matrixVectorKernel v (fun i => α i.castSucc) s A‖
  have hG : Measurable G := matrixVectorKernel_norm_measurable v (fun i => α i.castSucc) s
  calc
    _ = ∫⁻ U : Rows, G (T U) * W ∂Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1)) := by
      apply lintegral_congr
      intro U
      rw [matrixVectorKernel_fixed_row v α s r U k a hk, ha, norm_mul,
        ENNReal.ofReal_mul (norm_nonneg _)]
    _ = _ := by
      change (∫⁻ U : Rows, (G ∘ T) U * W ∂Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))) =
        (∫⁻ A, G A ∂matrixUnitProbability v n) * W
      rw [lintegral_mul_const W (hG.comp hT.measurable)]
      have hM := lintegral_map (μ := Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1)))
        hG hT.measurable
      rw [hT.map_eq] at hM
      exact congrArg (· * W) hM.symm

/-- Tonelli, genuine measure-preserving fixed-row pivots, and the exact
shell volumes reduce the absolute integral to the lower-rank integral
times a geometric series. No measurable family of pivots is needed. -/
theorem lintegral_matrixVectorKernel_norm_succ (α : Fin (n + 1) → ℂˣ) (s : ℂ) :
    (∫⁻ A, ENNReal.ofReal ‖matrixVectorKernel v α s A‖ ∂matrixUnitProbability v (n + 1)) =
      ((∫⁻ A, ENNReal.ofReal ‖matrixVectorKernel v (fun i => α i.castSucc) s A‖
        ∂matrixUnitProbability v n) * ENNReal.ofReal (primitiveRowMass v (n + 1))) *
        (∑' e : ℕ, (ENNReal.ofReal ‖(α (Fin.last n) : ℂ) *
          (v.asIdeal.absNorm : ℂ) ^ (-s)‖) ^ e) := by
  let μ := rowUnitProbability v (n + 1)
  let ν := Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))
  let F := fun A => ENNReal.ofReal ‖matrixVectorKernel v α s A‖
  let H := fun r : Row => ∫⁻ U : Rows, F (appendLastRow v r U) ∂ν
  let I := ∫⁻ A, ENNReal.ofReal ‖matrixVectorKernel v (fun i => α i.castSucc) s A‖
      ∂matrixUnitProbability v n
  let R := ENNReal.ofReal ‖(α (Fin.last n) : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖
  let C := ENNReal.ofReal (primitiveRowMass v (n + 1))
  have hF : Measurable F := matrixVectorKernel_norm_measurable v α s
  have hA := measurePreserving_appendLastRow (n := n) v
  have h₀ : H 0 = 0 := by simp [H, F, matrixVectorKernel_appendLastRow_zero]
  change (∫⁻ A, F A ∂matrixUnitProbability v (n + 1)) = I * C * ∑' e : ℕ, R ^ e
  calc
    _ = ∫⁻ p : Row × Rows, F (appendLastRow v p.1 p.2) ∂μ.prod ν := by
      rw [← hA.map_eq, lintegral_map hF hA.measurable]
    _ = ∫⁻ r, H r ∂μ :=
      lintegral_prod _ (hF.comp hA.measurable).aemeasurable
    _ = ∑' e : ℕ, ∫⁻ r in rowShell v (n + 1) e, H r ∂μ :=
      lintegral_rowUnitProbability_eq_shell_tsum v H h₀
    _ = ∑' e : ℕ, I * (μ (rowShell v (n + 1) e) *
        ENNReal.ofReal ‖(shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ)‖) := by
      apply tsum_congr
      intro e
      have he (r : Row) (hr : r ∈ rowShell v (n + 1) e) :
          H r = I * ENNReal.ofReal ‖(shellWeight v (n + 1) (α (Fin.last n)) s (e : ℤ) : ℂ)‖ :=
        lintegral_matrixFiber_norm v α s r e hr
      rw [setLIntegral_congr_fun (rowShell_measurable v (n + 1) e) he, lintegral_const,
        Measure.restrict_apply_univ]
      ac_rfl
    _ = _ := by
      simp_rw [show μ = rowUnitProbability v (n + 1) from rfl,
        shellCoefficient_norm_eq_geometric, ← mul_assoc]
      rw [ENNReal.tsum_mul_left]

theorem matrixVectorKernel_at_one (α : Fin n → ℂˣ) (s : ℂ) :
    matrixVectorKernel v α s (1 : Matrix (Fin n) (Fin n) Fv) = 1 := by
  change matrixVectorKernel v α s (1 : FinitePlaceGL n v).val = 1
  rw [matrixVectorKernel_val_rankWeight]
  have hv : (normalizedSphericalVector v α).valueAt v α 1 = 1 :=
    sphericalEvaluation_normalizedSphericalVector v α
  rw [hv, determinant_order_eq_zero_of_integral v 1 (finitePlaceIntegralSubgroup n v).one_mem]
  simp [rankWeight]

/-- The actual additive-matrix kernel is absolutely integrable throughout
the open unit discs for all the unramified parameters. -/
theorem matrixVectorKernel_integrable (α : Fin n → ℂˣ) (s : ℂ)
    (h : ∀ i, ‖(α i : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) :
    Integrable (matrixVectorKernel v α s) (matrixUnitProbability v n) := by
  revert α
  induction n with
  | zero =>
    intro α _
    have : Subsingleton (Matrix (Fin 0) (Fin 0) Fv) :=
      inferInstanceAs (Subsingleton (Fin 0 → Fin 0 → Fv))
    have he : matrixVectorKernel v α s = fun _ => (1 : ℂ) := by
      funext A
      rw [Subsingleton.elim A 1, matrixVectorKernel_at_one]
    rw [he]
    exact integrable_const _
  | succ n ih =>
    intro α h
    have hlow := ih (fun i => α i.castSucc) (fun i => h i.castSucc)
    refine ⟨(matrixVectorKernel_measurable v α s).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).2 ?_⟩
    rw [lintegral_matrixVectorKernel_norm_succ]
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_norm _).1 hlow.hasFiniteIntegral)
        ENNReal.ofReal_lt_top
    · apply tsum_geometric_lt_top.2
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (h (Fin.last n))

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
