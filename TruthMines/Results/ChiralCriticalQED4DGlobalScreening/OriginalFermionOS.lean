/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalFermionFoldCS
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePlaquetteLaw

/-!
# Four-axis Osterwalder–Schrader inequalities in the original measure

The finite regulated link reflection result is transported to the
original antiperiodic fermion integrals, including the imaginary
part of the actual complex cylindrical observable.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_add_gradient (A : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
    torusPlaquetteConfigZ4 (A+gaugeGradient χ)=torusPlaquetteConfigZ4 A := by
  funext x μ ν
  unfold torusPlaquetteConfigZ4
  exact fieldStrength_add_gradient A χ _ _ _

def osPlaquetteObservable (α : Fin 4) (Φ : PlaquetteConfigZ4→ℂ)
    (A : NoncompactGaugeConfig L) : ℂ :=
  Φ (torusPlaquetteConfigZ4 A)*star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A)))

omit [∀ μ, NeZero (L μ)] in
theorem continuous_osPlaquetteObservable (α : Fin 4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : Continuous Φ) : Continuous (osPlaquetteObservable (L := L) α Φ) := by
  have hR : Continuous (reflectPlaquetteConfigZ4 α) := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro μ
    apply continuous_pi
    intro ν
    unfold reflectPlaquetteConfigZ4
    fun_prop
  exact (hΦ.comp continuous_torusPlaquetteConfigZ4).mul
    (continuous_star.comp (hΦ.comp (hR.comp continuous_torusPlaquetteConfigZ4)))

omit [∀ μ, NeZero (L μ)] in
theorem osPlaquetteObservable_bound (α : Fin 4) (Φ : PlaquetteConfigZ4→ℂ)
    (C : ℝ) (hC : ∀ F, ‖Φ F‖≤C) (A : NoncompactGaugeConfig L) :
    ‖osPlaquetteObservable α Φ A‖≤C*C := by
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0)
  unfold osPlaquetteObservable
  rw [norm_mul,norm_star]
  exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0

theorem originalFermionOS (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hSize : ∀ i, 1<L i)
    (W : (Link4D L→ℂ)→ℂ) (hW : Continuous W)
    (hphase : ∀ u U, (∀ x, star (u x)*u x=1) → W (sitePhaseLinks u U)=W U)
    (D : ℝ) (hD : 0≤D) (hB : ∀ U∈unitLinkSpace L, ‖W U‖≤D)
    (hRP : CoulombPhysicalReflectionProperty α M hL hM b c e₀ W)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : IsPositiveHalfCylinderZ4 α supp Φ) (hupper : ∀ x∈supp, x α<(M:ℤ)) :
    let J := ∫ A, osPlaquetteObservable α Φ A*W (antiperiodicLinks e₀ A) ∂originalMaxwellMeasure e₀ ξ
    0≤J.re ∧ J.im=0 := by
  obtain ⟨k,hk,hint⟩ := originalAntiperiodic_coulombIntegral α M hL hM b c e₀ ξ he hξ hSize
  obtain ⟨C,hC⟩ := hΦ.2.2.1
  have hO := continuous_osPlaquetteObservable (L := L) α Φ hΦ.2.1
  have heq := hint W hW hphase D hD hB 0 (osPlaquetteObservable α Φ) hO
    (C*C) (mul_self_nonneg C) (osPlaquetteObservable_bound α Φ C hC)
    (fun A χ ↦ by unfold osPlaquetteObservable; rw [torusPlaquetteConfigZ4_add_gradient])
    (fun A d ↦ by unfold osPlaquetteObservable; rw [torusPlaquetteConfigZ4_add_harmonic])
  simp only [add_zero] at heq
  dsimp only
  rw [heq]
  have h := hRP.2 supp Φ hΦ hupper
  change 0≤(∫ B, osPlaquetteObservable α Φ B.val * W (periodicLinks e₀ B.val)
    ∂coulombMaxwellMeasure α M hL hM b c e₀).re ∧
    (∫ B, osPlaquetteObservable α Φ B.val * W (periodicLinks e₀ B.val)
      ∂coulombMaxwellMeasure α M hL hM b c e₀).im=0 at h
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  exact ⟨mul_nonneg hk.le h.1,by rw [h.2,mul_zero]⟩

theorem originalMaxwell_integral_im (e₀ ξ : ℝ) (F : NoncompactGaugeConfig L→ℂ)
    (hI : Integrable F (originalMaxwellMeasure e₀ ξ)) :
    (∫ A, F A ∂originalMaxwellMeasure e₀ ξ).im =
      ∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A*(F A).im := by
  change RCLike.im (∫ A, F A ∂originalMaxwellMeasure e₀ ξ) = _
  rw [← integral_im hI]
  unfold originalMaxwellMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_freeMaxwellBoltzmannWeight ξ).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (by unfold freeMaxwellBoltzmannWeight; positivity)]
    rfl

/-- At the actual antiperiodic link values the determinant power is
real. Taking real/imaginary parts of the complex reflection integral
therefore gives the same real Boltzmann-weighted integrals. -/
theorem originalFermionOS_weighted (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hSize : ∀ i, 1<L i)
    (W : (Link4D L→ℂ)→ℂ) (hW : Continuous W)
    (hphase : ∀ u U, (∀ x, star (u x)*u x=1) → W (sitePhaseLinks u U)=W U)
    (D : ℝ) (hD : 0≤D) (hB : ∀ U∈unitLinkSpace L, ‖W U‖≤D)
    (hreal : ∀ A : NoncompactGaugeConfig L, (W (antiperiodicLinks e₀ A)).im=0)
    (hRP : CoulombPhysicalReflectionProperty α M hL hM b c e₀ W)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : IsPositiveHalfCylinderZ4 α supp Φ) (hupper : ∀ x∈supp, x α<(M:ℤ)) :
    (0≤∫ A in zeroModeDomain L e₀, (freeMaxwellBoltzmannWeight L ξ A*
      (W (antiperiodicLinks e₀ A)).re)*(osPlaquetteObservable α Φ A).re) ∧
    (∫ A in zeroModeDomain L e₀, (freeMaxwellBoltzmannWeight L ξ A*
      (W (antiperiodicLinks e₀ A)).re)*(osPlaquetteObservable α Φ A).im)=0 := by
  have h := originalFermionOS α M hL hM b c e₀ ξ he hξ hSize W hW hphase D hD hB hRP supp Φ hΦ hupper
  dsimp only at h
  let F (A : NoncompactGaugeConfig L) := osPlaquetteObservable α Φ A*W (antiperiodicLinks e₀ A)
  obtain ⟨C,hC⟩ := hΦ.2.2.1
  have hF : Continuous F :=
    (continuous_osPlaquetteObservable α Φ hΦ.2.1).mul (hW.comp (continuous_antiperiodicLinks e₀))
  have := originalMaxwellMeasure_finite (L := L) e₀ ξ he hξ
  have hI : Integrable F (originalMaxwellMeasure e₀ ξ) :=
    Integrable.of_bound hF.aestronglyMeasurable (C*C*D) (Filter.Eventually.of_forall fun A ↦ by
      unfold F
      rw [norm_mul]
      exact mul_le_mul (osPlaquetteObservable_bound α Φ C hC A)
        (hB _ (antiperiodicLinks_mem_unitLinkSpace e₀ A)) (norm_nonneg _) (mul_self_nonneg _))
  change 0≤(∫ A, F A ∂originalMaxwellMeasure e₀ ξ).re ∧
    (∫ A, F A ∂originalMaxwellMeasure e₀ ξ).im=0 at h
  rw [originalMaxwell_integral_re e₀ ξ F hI,originalMaxwell_integral_im e₀ ξ F hI] at h
  have heR (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L ξ A*(F A).re =
      (freeMaxwellBoltzmannWeight L ξ A*(W (antiperiodicLinks e₀ A)).re)*(osPlaquetteObservable α Φ A).re := by
    unfold F
    rw [Complex.mul_re,hreal,mul_zero,sub_zero]
    ring
  have heI (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L ξ A*(F A).im =
      (freeMaxwellBoltzmannWeight L ξ A*(W (antiperiodicLinks e₀ A)).re)*(osPlaquetteObservable α Φ A).im := by
    unfold F
    rw [Complex.mul_im,hreal,mul_zero,zero_add]
    ring
  simpa only [heR,heI] using h


theorem wilsonExpectation_os (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (hSize : ∀ i, 1<L i) (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (κ : ℝ) (Nf : ℕ) (hZ : 0<wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : IsPositiveHalfCylinderZ4 α supp Φ) (hupper : ∀ x∈supp, x α<(M:ℤ)) :
    0≤wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).re) ∧
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).im)=0 := by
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
  have hreal (A : NoncompactGaugeConfig L) : (W (antiperiodicLinks e₀ A)).im=0 := by
    unfold W
    rw [← wilsonDiracMatrix_eq_linkMatrix,← wilsonDiracMatrix_det_real κ e₀ A,← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  have h := originalFermionOS_weighted α M hL hM b c e₀ ξ he hξ hSize
    W hW hphase D hD0 hB hreal (hRP e₀ he κ (2*Nf)) supp Φ hΦ hupper
  have hwt A : freeMaxwellBoltzmannWeight L ξ A*(W (antiperiodicLinks e₀ A)).re =
      wilsonBoltzmannWeight L (2*Nf) κ e₀ ξ A := by
    unfold W wilsonBoltzmannWeight freeMaxwellBoltzmannWeight
    rw [wilsonDiracMatrix_eq_linkMatrix]
  simp_rw [hwt] at h
  unfold wilsonExpectation
  exact ⟨div_nonneg h.1 hZ.le,by rw [h.2,zero_div]⟩

theorem staggeredExpectation_os (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (hSize : ∀ i, 1<L i) (hEven : ∀ i, 2∣L i) (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (m : ℝ) (Nf : ℕ) (hZ : 0<staggeredPartitionFunction L Nf m e₀ ξ)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : IsPositiveHalfCylinderZ4 α supp Φ) (hupper : ∀ x∈supp, x α<(M:ℤ)) :
    0≤staggeredExpectation L Nf m e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).re) ∧
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).im)=0 := by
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
  have hreal (A : NoncompactGaugeConfig L) : (W (antiperiodicLinks e₀ A)).im=0 := by
    unfold W
    rw [← staggeredDiracMatrix_eq_linkMatrix,← staggeredDet_real hEven m e₀ A,← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  have h := originalFermionOS_weighted α M hL hM b c e₀ ξ he hξ hSize
    W hW hphase D hD0 hB hreal (hRP e₀ he m Nf) supp Φ hΦ hupper
  have hwt A : freeMaxwellBoltzmannWeight L ξ A*(W (antiperiodicLinks e₀ A)).re =
      staggeredBoltzmannWeight L Nf m e₀ ξ A := by
    unfold W staggeredBoltzmannWeight freeMaxwellBoltzmannWeight
    rw [staggeredDiracMatrix_eq_linkMatrix]
  simp_rw [hwt] at h
  unfold staggeredExpectation
  exact ⟨div_nonneg h.1 hZ.le,by rw [h.2,zero_div]⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
