/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalReflectionTransport

/-!
# Reflected-fold inequality on the actual real partition functions

The same positive disintegration constant occurs for the external
field and both of its folded fields, so it cancels without changing
the finite-volume Maxwell measure.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem originalMaxwellMeasure_finite (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    IsFiniteMeasure (originalMaxwellMeasure (L := L) e₀ ξ) := by
  constructor
  unfold originalMaxwellMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simpa using (freeMaxwell_lintegral_pos_finite (L := L) e₀ ξ he hξ).2

theorem originalMaxwell_integral_re (e₀ ξ : ℝ) (F : NoncompactGaugeConfig L→ℂ)
    (hI : Integrable F (originalMaxwellMeasure e₀ ξ)) :
    (∫ A, F A ∂originalMaxwellMeasure e₀ ξ).re =
      ∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A*(F A).re := by
  change RCLike.re (∫ A, F A ∂originalMaxwellMeasure e₀ ξ) = _
  rw [← integral_re hI]
  unfold originalMaxwellMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_freeMaxwellBoltzmannWeight ξ).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (by unfold freeMaxwellBoltzmannWeight; positivity)]
    rfl

def originalShiftedFermionIntegral (e₀ ξ : ℝ) (W : (Link4D L→ℂ)→ℂ)
    (h : NoncompactGaugeConfig L) : ℂ :=
  ∫ A, W (antiperiodicLinks e₀ (A+h)) ∂originalMaxwellMeasure e₀ ξ

theorem originalShiftedFermionIntegral_re (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : (Link4D L→ℂ)→ℂ) (hW : Continuous W) (D : ℝ)
    (hD : ∀ U∈unitLinkSpace L, ‖W U‖≤D) (h : NoncompactGaugeConfig L) :
    (originalShiftedFermionIntegral e₀ ξ W h).re =
      ∫ A in zeroModeDomain L e₀,
        freeMaxwellBoltzmannWeight L ξ A*(W (antiperiodicLinks e₀ (A+h))).re := by
  have := originalMaxwellMeasure_finite (L := L) e₀ ξ he hξ
  exact originalMaxwell_integral_re e₀ ξ _
    (Integrable.of_bound
      (hW.comp ((continuous_antiperiodicLinks e₀).comp
        (continuous_id.add continuous_const))).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun A ↦ hD _ (antiperiodicLinks_mem_unitLinkSpace e₀ _)))

theorem originalFermionFoldCS (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hSize : ∀ i, 1<L i)
    (W : (Link4D L→ℂ)→ℂ) (hW : Continuous W)
    (hphase : ∀ u U, (∀ x, star (u x)*u x=1) → W (sitePhaseLinks u U)=W U)
    (D : ℝ) (hD : 0≤D) (hB : ∀ U∈unitLinkSpace L, ‖W U‖≤D)
    (hRP : CoulombPhysicalReflectionProperty α M hL hM b c e₀ W)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0) :
    (originalShiftedFermionIntegral e₀ ξ W h).re^2 ≤
      (originalShiftedFermionIntegral e₀ ξ W (reflectionFold α M true h)).re *
      (originalShiftedFermionIntegral e₀ ξ W (reflectionFold α M false h)).re := by
  obtain ⟨k,hk,hint⟩ := originalAntiperiodic_coulombIntegral α M hL hM b c e₀ ξ he hξ hSize
  have heq (g : NoncompactGaugeConfig L) :
      (originalShiftedFermionIntegral e₀ ξ W g).re =
        k*(coulombShiftedFermionIntegral α M hL hM b c e₀ W g).re := by
    have he := hint W hW hphase D hD hB g (fun _ ↦ 1) continuous_const 1 zero_le_one
      (fun _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    simp only [one_mul] at he
    change (∫ A, W (antiperiodicLinks e₀ (A+g)) ∂originalMaxwellMeasure e₀ ξ).re = _
    rw [he]
    simp [coulombShiftedFermionIntegral,Complex.mul_re]
  let P := coulombShiftedFermionIntegral α M hL hM b c e₀ W h
  let X := coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M true h)
  let Y := coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M false h)
  have hCS : ‖P‖^2≤X.re*Y.re := hRP.1 h hh
  have hRe : P.re^2≤‖P‖^2 := by
    rw [← sq_abs P.re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  rw [heq,heq,heq]
  change (k*P.re)^2≤(k*X.re)*(k*Y.re)
  calc
    _ = k^2*P.re^2 := by ring
    _ ≤ k^2*(X.re*Y.re) := mul_le_mul_of_nonneg_left (hRe.trans hCS) (sq_nonneg _)
    _ = _ := by ring

theorem wilsonShiftedPartitionFunction_foldCS (α : Fin 4) (M : ℕ)
    (hL : L α=2*M) (hM : 2≤M) (hSize : ∀ i, 1<L i)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (κ : ℝ) (Nf : ℕ)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0) :
    wilsonShiftedPartitionFunction L (2*Nf) κ e₀ ξ h ^ 2 ≤
      wilsonShiftedPartitionFunction L (2*Nf) κ e₀ ξ (reflectionFold α M true h) *
      wilsonShiftedPartitionFunction L (2*Nf) κ e₀ ξ (reflectionFold α M false h) := by
  obtain ⟨b,c,hRP⟩ := wilsonCoulombReflection α M hL hM hSize
  let W (U : Link4D L→ℂ) := (wilsonLinkMatrix κ U).det^(2*Nf)
  have hW : Continuous W := (continuous_wilsonLinkMatrix κ).matrix_det.pow _
  have hphase (u : Site4D L→ℂ) (U : Link4D L→ℂ) (hu : ∀ x, star (u x)*u x=1) :
      W (sitePhaseLinks u U)=W U := by
    unfold W
    rw [wilsonLinkMatrix_det_phase _ _ hu]
  obtain ⟨D,hD⟩ := unitLinkSpace_continuous_bound (fun U ↦ ‖W U‖) hW.norm
  have hB : ∀ U∈unitLinkSpace L, ‖W U‖≤D := fun U hU ↦ (le_abs_self _).trans (hD U hU)
  have hD0 : 0≤D := (norm_nonneg _).trans (hB _ (periodicLinks_mem_unitLinkSpace e₀ (0:NoncompactGaugeConfig L)))
  have heq (g : NoncompactGaugeConfig L) :
      (originalShiftedFermionIntegral e₀ ξ W g).re =
        wilsonShiftedPartitionFunction L (2*Nf) κ e₀ ξ g := by
    rw [originalShiftedFermionIntegral_re e₀ ξ he hξ W hW D hB]
    unfold wilsonShiftedPartitionFunction W
    simp_rw [wilsonDiracMatrix_eq_linkMatrix]
    rfl
  simpa only [heq] using originalFermionFoldCS α M hL hM b c e₀ ξ he hξ hSize
    W hW hphase D hD0 hB (hRP e₀ he κ (2*Nf)) h hh

theorem staggeredShiftedPartitionFunction_foldCS (α : Fin 4) (M : ℕ)
    (hL : L α=2*M) (hM : 2≤M) (hSize : ∀ i, 1<L i) (hEven : ∀ i, 2∣L i)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (m : ℝ) (Nf : ℕ)
    (h : NoncompactGaugeConfig L) (hh : ∀ p, AxisCrossingLink α M p → h p=0) :
    staggeredShiftedPartitionFunction L Nf m e₀ ξ h ^ 2 ≤
      staggeredShiftedPartitionFunction L Nf m e₀ ξ (reflectionFold α M true h) *
      staggeredShiftedPartitionFunction L Nf m e₀ ξ (reflectionFold α M false h) := by
  obtain ⟨b,c,hRP⟩ := staggeredCoulombReflection α M hL hM hSize hEven
  let W (U : Link4D L→ℂ) := (staggeredLinkMatrix m U).det^Nf
  have hW : Continuous W := (continuous_staggeredLinkMatrix m).matrix_det.pow _
  have hphase (u : Site4D L→ℂ) (U : Link4D L→ℂ) (hu : ∀ x, star (u x)*u x=1) :
      W (sitePhaseLinks u U)=W U := by
    unfold W
    rw [staggeredLinkMatrix_det_phase _ _ hu]
  obtain ⟨D,hD⟩ := unitLinkSpace_continuous_bound (fun U ↦ ‖W U‖) hW.norm
  have hB : ∀ U∈unitLinkSpace L, ‖W U‖≤D := fun U hU ↦ (le_abs_self _).trans (hD U hU)
  have hD0 : 0≤D := (norm_nonneg _).trans (hB _ (periodicLinks_mem_unitLinkSpace e₀ (0:NoncompactGaugeConfig L)))
  have heq (g : NoncompactGaugeConfig L) :
      (originalShiftedFermionIntegral e₀ ξ W g).re =
        staggeredShiftedPartitionFunction L Nf m e₀ ξ g := by
    rw [originalShiftedFermionIntegral_re e₀ ξ he hξ W hW D hB]
    unfold staggeredShiftedPartitionFunction W
    simp_rw [staggeredDiracMatrix_eq_linkMatrix]
    rfl
  simpa only [heq] using originalFermionFoldCS α M hL hM b c e₀ ξ he hξ hSize
    W hW hphase D hD0 hB (hRP e₀ he m Nf) h hh

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
