/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FreeMaxwellNormalization
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionLinkRepresentation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Actual shifted partition continuity, gauge invariance and periodicity

The frozen integral has a genuinely integrable reference density.
The compact unit-link phase space supplies a uniform domination
constant for the actual determinant weight, so the external
partition is continuous on the full real link space. Periodicity is
an identity of the actual link exponentials.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem freeWeight_integrableOn (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ) :
    IntegrableOn (freeMaxwellBoltzmannWeight L ξ) (zeroModeDomain L e₀) := by
  obtain ⟨a,b,ha,hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  obtain ⟨C,_,hC,hformula⟩ := freeMaxwell_lintegral_modes e₀ ξ he a ha b hQ
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) := by
    rw [normalModeMeasure,dite_eq_left (ha i)]
    infer_instance
  have : IsProbabilityMeasure (Measure.pi (fun i ↦ normalModeMeasure (a i))) := inferInstance
  have hmass := hformula (fun _ ↦ 1) (fun _ ↦ 1) measurable_const (fun _ ↦ rfl)
  simp only [mul_one,lintegral_const,measure_univ] at hmass
  have hfm : Continuous (freeMaxwellBoltzmannWeight L ξ) :=
    Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).add
      (continuous_gaugeFixingAction (L := L) ξ)).neg
  refine ⟨hfm.aestronglyMeasurable,?_⟩
  have hnonneg (A) : 0 ≤ freeMaxwellBoltzmannWeight L ξ A := Real.exp_nonneg _
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg),hmass]
  exact hC

/-- The shifted integral, on the exact frozen harmonic domain. -/
def shiftedFermionIntegral (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L → ℝ)
    (h : NoncompactGaugeConfig L) : ℝ :=
  ∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A * W (A+h)

theorem shiftedFermionIntegral_continuous (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (W : NoncompactGaugeConfig L → ℝ) (hW : Continuous W)
    (B : ℝ) (hB : ∀ A, |W A| ≤ B) :
    Continuous (shiftedFermionIntegral e₀ ξ W) := by
  unfold shiftedFermionIntegral
  have hfw : Continuous (freeMaxwellBoltzmannWeight L ξ) :=
    Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).add
      (continuous_gaugeFixingAction (L := L) ξ)).neg
  apply continuous_of_dominated (bound := fun A ↦ freeMaxwellBoltzmannWeight L ξ A * B)
  · intro h
    exact (hfw.mul (hW.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · intro h
    apply Filter.Eventually.of_forall
    intro A
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (show 0 ≤ freeMaxwellBoltzmannWeight L ξ A from Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_nonneg _)
  · exact (freeWeight_integrableOn (L := L) e₀ ξ he hξ).mul_const B
  · apply Filter.Eventually.of_forall
    intro A
    exact continuous_const.mul (hW.comp (continuous_const.add continuous_id))

theorem shiftedFermionIntegral_gauge (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L → ℝ)
    (hW : ∀ A χ, W (A + gaugeGradient χ) = W A)
    (h : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    shiftedFermionIntegral e₀ ξ W (h + gaugeGradient χ) = shiftedFermionIntegral e₀ ξ W h := by
  unfold shiftedFermionIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A ↦ by
    change freeMaxwellBoltzmannWeight L ξ A * W (A+(h+gaugeGradient χ)) =
      freeMaxwellBoltzmannWeight L ξ A * W (A+h)
    rw [← add_assoc,hW]

omit [∀ μ, NeZero (L μ)] in
/-- Exact periodicity of every real link phase under an integer
multiple of the original compact period. -/
theorem linkU1_integerPeriod (e₀ : ℝ) (he : 0 < e₀)
    (A : NoncompactGaugeConfig L) (k : Link4D L → ℤ) (x : Site4D L) (μ : Fin 4) :
    linkU1 e₀ (fun p ↦ A p + (2 * Real.pi / e₀) * (k p : ℝ)) x μ =
      linkU1 e₀ A x μ := by
  unfold linkU1
  have h : e₀ * (A (x,μ) + (2 * Real.pi / e₀) * (k (x,μ) : ℝ)) =
      e₀ * A (x,μ) + (k (x,μ) : ℝ) * (2 * Real.pi) := by field_simp
  rw [h]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc (↑(k (x,μ)) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The actual Wilson shifted fermion density before multiplication
by the Gaussian weight. -/
def wilsonFermionWeight (nf : ℕ) (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) : ℝ :=
  ((wilsonDiracMatrix L κ e₀ A).det ^ nf).re

def staggeredFermionWeight (nf : ℕ) (m e₀ : ℝ) (A : NoncompactGaugeConfig L) : ℝ :=
  ((staggeredDiracMatrix L m e₀ A).det ^ nf).re

theorem wilsonFermionWeight_gauge (nf : ℕ) (κ e₀ : ℝ)
    (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    wilsonFermionWeight nf κ e₀ (A+gaugeGradient χ) = wilsonFermionWeight nf κ e₀ A := by
  unfold wilsonFermionWeight
  exact congrArg (fun z : ℂ ↦ (z^nf).re) (wilsonDiracMatrix_det_gauge κ e₀ A χ)

theorem staggeredFermionWeight_gauge (nf : ℕ) (m e₀ : ℝ)
    (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    staggeredFermionWeight nf m e₀ (A+gaugeGradient χ) = staggeredFermionWeight nf m e₀ A := by
  unfold staggeredFermionWeight
  exact congrArg (fun z : ℂ ↦ (z^nf).re) (staggeredDiracMatrix_det_gauge m e₀ A χ)

/-- Integer link shifts preserve the genuine Wilson determinant
weight, including its antiperiodic temporal sign. -/
theorem wilsonFermionWeight_integerPeriod (nf : ℕ) (κ e₀ : ℝ) (he : 0 < e₀)
    (A : NoncompactGaugeConfig L) (k : Link4D L → ℤ) :
    wilsonFermionWeight nf κ e₀ (fun p ↦ A p + (2 * Real.pi / e₀) * (k p : ℝ)) =
      wilsonFermionWeight nf κ e₀ A := by
  unfold wilsonFermionWeight
  have hU : antiperiodicLinks e₀ (fun p ↦ A p + (2*Real.pi/e₀)*(k p : ℝ)) =
      antiperiodicLinks e₀ A := by
    funext p
    rcases p with ⟨x,μ⟩
    unfold antiperiodicLinks
    rw [linkU1_integerPeriod e₀ he A k]
  rw [wilsonDiracMatrix_eq_linkMatrix, wilsonDiracMatrix_eq_linkMatrix,hU]

theorem staggeredFermionWeight_integerPeriod (nf : ℕ) (m e₀ : ℝ) (he : 0 < e₀)
    (A : NoncompactGaugeConfig L) (k : Link4D L → ℤ) :
    staggeredFermionWeight nf m e₀ (fun p ↦ A p + (2 * Real.pi / e₀) * (k p : ℝ)) =
      staggeredFermionWeight nf m e₀ A := by
  unfold staggeredFermionWeight
  have hU : antiperiodicLinks e₀ (fun p ↦ A p + (2*Real.pi/e₀)*(k p : ℝ)) =
      antiperiodicLinks e₀ A := by
    funext p
    rcases p with ⟨x,μ⟩
    unfold antiperiodicLinks
    rw [linkU1_integerPeriod e₀ he A k]
  rw [staggeredDiracMatrix_eq_linkMatrix, staggeredDiracMatrix_eq_linkMatrix,hU]

theorem wilsonShiftedPartitionFunction_gauge (nf : ℕ) (κ e₀ ξ : ℝ)
    (h : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    wilsonShiftedPartitionFunction L nf κ e₀ ξ (h+gaugeGradient χ) =
      wilsonShiftedPartitionFunction L nf κ e₀ ξ h :=
  shiftedFermionIntegral_gauge e₀ ξ (wilsonFermionWeight nf κ e₀)
    (wilsonFermionWeight_gauge nf κ e₀) h χ

theorem staggeredShiftedPartitionFunction_gauge (nf : ℕ) (m e₀ ξ : ℝ)
    (h : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    staggeredShiftedPartitionFunction L nf m e₀ ξ (h+gaugeGradient χ) =
      staggeredShiftedPartitionFunction L nf m e₀ ξ h :=
  shiftedFermionIntegral_gauge e₀ ξ (staggeredFermionWeight nf m e₀)
    (staggeredFermionWeight_gauge nf m e₀) h χ

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
