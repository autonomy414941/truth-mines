/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalMaxwellTranslation

/-!
# All-coupling external-field domination

The genuine reflected-fold inequality is combined with the
zero-maximizer argument on the original finite-dimensional
noncompact partition function. Gauge, harmonic, and translation
invariance are proved at the actual antiperiodic boundary condition.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem antiperiodicLinks_fullPeriod (i : Fin 4) (hL : 1<L i) (e₀ : ℝ) (he : e₀≠0)
    (A : NoncompactGaugeConfig L) :
    sitePhaseLinks (axisSitePhase i (2*Real.pi)) (antiperiodicLinks e₀ A) =
      antiperiodicLinks e₀ (A+harmonicAngleShift i e₀ (2*Real.pi)) := by
  funext p
  have hp := congrFun (periodicLinks_fullPeriod i hL e₀ he A) p
  unfold periodicLinks sitePhaseLinks at hp
  unfold antiperiodicLinks sitePhaseLinks
  rw [← hp]
  ring

theorem wilsonFermionWeight_harmonicPeriod (hSize : ∀ i, 1<L i) (nf : ℕ)
    (κ e₀ : ℝ) (he : 0<e₀) (i : Fin 4) (A : NoncompactGaugeConfig L) :
    wilsonFermionWeight nf κ e₀
      (A+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ))))) =
        wilsonFermionWeight nf κ e₀ A := by
  unfold wilsonFermionWeight
  simp_rw [wilsonDiracMatrix_eq_linkMatrix]
  rw [← harmonicAngleShift_eq_embedding,← antiperiodicLinks_fullPeriod i (hSize i) e₀ he.ne',
    wilsonLinkMatrix_det_phase _ _ (axisSitePhase_unit i _)]

theorem staggeredFermionWeight_harmonicPeriod (hSize : ∀ i, 1<L i) (nf : ℕ)
    (m e₀ : ℝ) (he : 0<e₀) (i : Fin 4) (A : NoncompactGaugeConfig L) :
    staggeredFermionWeight nf m e₀
      (A+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ))))) =
        staggeredFermionWeight nf m e₀ A := by
  unfold staggeredFermionWeight
  simp_rw [staggeredDiracMatrix_eq_linkMatrix]
  rw [← harmonicAngleShift_eq_embedding,← antiperiodicLinks_fullPeriod i (hSize i) e₀ he.ne',
    staggeredLinkMatrix_det_phase _ _ (axisSitePhase_unit i _)]

theorem originalMaxwell_integral_real (e₀ ξ : ℝ) (F : NoncompactGaugeConfig L→ℝ) :
    (∫ A, F A ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*F A := by
  unfold originalMaxwellMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_freeMaxwellBoltzmannWeight ξ).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A ↦ by
    rw [ENNReal.toReal_ofReal (by unfold freeMaxwellBoltzmannWeight; positivity)]
    rfl

theorem shiftedFermionIntegral_gauge (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L→ℝ)
    (hG : ∀ A χ, W (A+gaugeGradient χ)=W A)
    (h : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
    shiftedFermionIntegral e₀ ξ W (h+gaugeGradient χ)=shiftedFermionIntegral e₀ ξ W h := by
  unfold shiftedFermionIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A ↦ by rw [← add_assoc,hG]

theorem shiftedFermionIntegral_harmonic (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hper : ∀ i A, W (A+harmonicEmbedding L (harmonicCoordShift i
      (2*Real.pi/(e₀*(L i:ℝ)))))=W A)
    (h : NoncompactGaugeConfig L) (d : Fin 4→ℝ) :
    shiftedFermionIntegral e₀ ξ W (h+harmonicEmbedding L d)=shiftedFermionIntegral e₀ ξ W h := by
  let F (A : NoncompactGaugeConfig L) : ℂ := (W (A+h):ℂ)
  have hF : Continuous F := Complex.continuous_ofReal.comp (hW.comp (continuous_id.add continuous_const))
  have hFb A : ‖F A‖≤C := by simpa [F,Complex.norm_real] using hC (A+h)
  have hFp (i : Fin 4) (A : NoncompactGaugeConfig L) :
      F (A+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ)))))=F A := by
    unfold F
    rw [show A+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ))))+h =
      (A+h)+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ)))) by abel,hper]
  have hI := originalMaxwell_harmonicShift_integral e₀ ξ he hξ F hF C hFb hFp d
  have hI' : (∫ A, ((W (A+(h+harmonicEmbedding L d)):ℝ):ℂ) ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A, ((W (A+h):ℝ):ℂ) ∂originalMaxwellMeasure e₀ ξ := by
    simpa [F,add_assoc,add_left_comm,add_comm] using hI
  simp only [integral_complex_ofReal,Complex.ofReal_inj] at hI'
  simpa [originalMaxwell_integral_real,shiftedFermionIntegral] using hI'

theorem shiftedFermionIntegral_translate (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L→ℝ)
    (hT : ∀ a A, W (translateRealLinks a A)=W A)
    (a : Site4D L) (h : NoncompactGaugeConfig L) :
    shiftedFermionIntegral e₀ ξ W (translateRealLinks a h)=shiftedFermionIntegral e₀ ξ W h := by
  let F (A : NoncompactGaugeConfig L) := W (A+translateRealLinks a h)
  have h := originalMaxwell_integral_translate a e₀ ξ F
  have hF A : F (translateRealLinks a A)=W (A+h) := by
    unfold F
    rw [← translateRealLinks_add,hT]
  simp_rw [hF] at h
  simpa [F,originalMaxwell_integral_real,shiftedFermionIntegral] using h.symm

theorem wilsonShiftedPartitionFunction_domination (K : Fin 4→ℕ)
    (hK : ∀ i, 1≤K i) (hL : ∀ i, L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (h : NoncompactGaugeConfig L) :
    wilsonShiftedPartitionFunction L (2*Nf) κ e₀ ξ h≤wilsonPartitionFunction L (2*Nf) κ e₀ ξ := by
  have hSize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  let W := wilsonFermionWeight (L := L) (2*Nf) κ e₀
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  have hD := shiftedPartition_maximum_domination K hK hL
    (wilsonShiftedPartitionFunction L (2*Nf) κ e₀ ξ)
    (wilsonShiftedPartitionFunction_exists_max (2*Nf) κ e₀ ξ he hξ)
    (fun g ↦ integral_nonneg fun A ↦ mul_nonneg (Real.exp_nonneg _) (wilson_det_even_nonneg Nf κ e₀ (A+g)))
    (shiftedFermionIntegral_gauge e₀ ξ W (wilsonFermionWeight_gauge (2*Nf) κ e₀))
    (shiftedFermionIntegral_harmonic e₀ ξ he hξ W (continuous_wilsonFermionWeight (2*Nf) κ e₀)
      C hC (wilsonFermionWeight_harmonicPeriod hSize (2*Nf) κ e₀ he))
    (shiftedFermionIntegral_translate e₀ ξ W (wilsonFermionWeight_translate (hSize 0) (2*Nf) κ e₀ he.ne'))
    (fun α g hg ↦ wilsonShiftedPartitionFunction_foldCS α (2*K α) (by rw [hL]; omega)
      (by have := hK α; omega) hSize e₀ ξ he hξ κ Nf g hg)
    h
  simpa [wilsonShiftedPartitionFunction,wilsonPartitionFunction,wilsonBoltzmannWeight,
    freeMaxwellBoltzmannWeight] using hD

theorem staggeredShiftedPartitionFunction_domination (K : Fin 4→ℕ)
    (hK : ∀ i, 1≤K i) (hL : ∀ i, L i=4*K i)
    (Nf : ℕ) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) (h : NoncompactGaugeConfig L) :
    staggeredShiftedPartitionFunction L Nf m e₀ ξ h≤staggeredPartitionFunction L Nf m e₀ ξ := by
  have hSize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  let W := staggeredFermionWeight (L := L) Nf m e₀
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  have hD := shiftedPartition_maximum_domination K hK hL
    (staggeredShiftedPartitionFunction L Nf m e₀ ξ)
    (staggeredShiftedPartitionFunction_exists_max Nf m e₀ ξ he hξ)
    (fun g ↦ integral_nonneg fun A ↦ mul_nonneg (Real.exp_nonneg _) (staggered_det_pow_nonneg hEven Nf m e₀ hm (A+g)))
    (shiftedFermionIntegral_gauge e₀ ξ W (staggeredFermionWeight_gauge Nf m e₀))
    (shiftedFermionIntegral_harmonic e₀ ξ he hξ W (continuous_staggeredFermionWeight Nf m e₀)
      C hC (staggeredFermionWeight_harmonicPeriod hSize Nf m e₀ he))
    (shiftedFermionIntegral_translate e₀ ξ W (staggeredFermionWeight_translate (hSize 0) hEven Nf m e₀ he.ne'))
    (fun α g hg ↦ staggeredShiftedPartitionFunction_foldCS α (2*K α) (by rw [hL]; omega)
      (by have := hK α; omega) hSize hEven e₀ ξ he hξ m Nf g hg)
    h
  simpa [staggeredShiftedPartitionFunction,staggeredPartitionFunction,staggeredBoltzmannWeight,
    freeMaxwellBoltzmannWeight] using hD

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
