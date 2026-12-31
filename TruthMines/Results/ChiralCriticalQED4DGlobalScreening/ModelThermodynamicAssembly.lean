/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.InfinitePlaquetteLawAssembly
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteSequenceArithmetic

/-! # Actual finite-law inputs for thermodynamic assembly -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

def MassiveFiniteLimitBounds (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4) (zvalid : ℝ→Prop) : Prop :=
  ∀ z : ℝ,zvalid z→0<z ∧ z≤1 ∧ ∀ supp c ε,0<ε →
    ∀ᶠ n in atTop,
      z*freeMaxwellZ4QuadraticForm supp c-ε≤∫ F,(plaquettePairingZ4 supp c F)^2 ∂(μn n : Measure PlaquetteConfigZ4) ∧
      |(∫ F,Real.cos (plaquettePairingZ4 supp c F) ∂(μn n : Measure PlaquetteConfigZ4))-
        Real.exp (-(1/2:ℝ)*freeMaxwellZ4QuadraticForm supp c)|≤
        Real.sqrt (((1-z)/z)*freeMaxwellZ4QuadraticForm supp c)+ε ∧
      Real.exp ((1/2:ℝ)*freeMaxwellZ4QuadraticForm supp c)-
        Real.exp (freeMaxwellZ4QuadraticForm supp c)*Real.sqrt (((1-z)/z)*freeMaxwellZ4QuadraticForm supp c)-ε≤
        ∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μn n : Measure PlaquetteConfigZ4)

def FejerUpperComparison : Prop :=
  ∀ S : Fin 4→Fin 4→Fin 4→Fin 4→SiteZ4→ℝ,
      (∀ supp c,0≤plaquetteKernelQuadratic S supp c ∧ plaquetteKernelQuadratic S supp c≤freeMaxwellZ4QuadraticForm supp c)→
      (∀ R q ω,0≤fejerMomentumPlaquetteZ4 S R q ω) ∧
      (∀ q ω ε,0<brillouinMomentumSq q→0<ε→∀ᶠ R in atTop,
        fejerMomentumPlaquetteZ4 S R q ω≤freeMaxwellSymbolZ4 q ω+ε)

def FejerLowerComparison : Prop :=
  ∀ S : Fin 4→Fin 4→Fin 4→Fin 4→SiteZ4→ℝ,∀ z : ℝ,0<z→
      (∀ supp c,z*freeMaxwellZ4QuadraticForm supp c≤plaquetteKernelQuadratic S supp c)→
      (∀ q ω ε,0<brillouinMomentumSq q→0<ε→∀ᶠ R in atTop,
        z*freeMaxwellSymbolZ4 q ω-ε≤fejerMomentumPlaquetteZ4 S R q ω)

def wilsonSequenceLaw (Nf : ℕ) (K L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (_hBox : ∀ n i,1≤K n i ∧ L n i=4*K n i)
    (κ e₀ ξ : ℕ→ℝ) (hpar : ∀ n,0<e₀ n ∧ 0<ξ n) (n : ℕ) : ProbabilityMeasure PlaquetteConfigZ4 :=
  wilsonPlaquetteProbability (L := L n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2

theorem wilsonThermodynamicAssembly (Nf : ℕ) (_hNf : 1≤Nf)
    (K L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hK : ∀ μ,Tendsto (fun n ↦ K n μ) atTop atTop)
    (hBox : ∀ n i,1≤K n i ∧ L n i=4*K n i)
    (κ e₀ ξ : ℕ→ℝ) (hpar : ∀ n,0<e₀ n ∧ 0<ξ n)
    (hR : ∀ n α,Measure.map (reflectPlaquetteConfigZ4 α)
      (wilsonSequenceLaw Nf K L hBox κ e₀ ξ hpar n : Measure PlaquetteConfigZ4)=wilsonSequenceLaw Nf K L hBox κ e₀ ξ hpar n)
    (hP : ∀ n,(∀ i j,L n i=L n j)→∀ σ : Equiv.Perm (Fin 4),
      Measure.map (permPlaquetteConfigZ4 σ) (wilsonSequenceLaw Nf K L hBox κ e₀ ξ hpar n : Measure PlaquetteConfigZ4)=wilsonSequenceLaw Nf K L hBox κ e₀ ξ hpar n)
    (hFU : FejerUpperComparison) (hFL : FejerLowerComparison)
    (hM : MassiveFiniteLimitBounds (wilsonSequenceLaw Nf K L hBox κ e₀ ξ hpar)
      (fun z3_ir =>
    ∃ (κ_max e_max : ℝ), 0 ≤ κ_max ∧ κ_max < 1 / 8 ∧ 0 < e_max ∧
      (∀ᶠ n in atTop, |κ n| ≤ κ_max ∧ e₀ n ≤ e_max) ∧
      z3_ir = 1 / (1 + wilsonInfraredVacuumPolarizationConst Nf κ_max * e_max ^ 2))) :
    IsInfiniteVolumePlaquetteMeasureLimit L e₀ (wilsonInfiniteVolumeMaxwellLowerBound Nf)
      (fun z3_ir =>
    ∃ (κ_max e_max : ℝ), 0 ≤ κ_max ∧ κ_max < 1 / 8 ∧ 0 < e_max ∧
      (∀ᶠ n in atTop, |κ n| ≤ κ_max ∧ e₀ n ≤ e_max) ∧
      z3_ir = 1 / (1 + wilsonInfraredVacuumPolarizationConst Nf κ_max * e_max ^ 2))
      (fun n G ↦ wilsonExpectation (L n) (2*Nf) (κ n) (e₀ n) (ξ n)
        (fun A ↦ G (torusPlaquetteConfigZ4 A))) := by
  let μn := wilsonSequenceLaw Nf K L hBox κ e₀ ξ hpar
  have hk (n : ℕ) (i : Fin 4) : 1≤K n i := (hBox n i).1
  have hl (n : ℕ) (i : Fin 4) : L n i=4*K n i := (hBox n i).2
  have hEven (n : ℕ) (i : Fin 4) : 2∣L n i := ⟨2*K n i,by rw [hl]; omega⟩
  have hLlim (i : Fin 4) : Tendsto (fun n ↦ L n i) atTop atTop := by
    apply tendsto_atTop_mono _ (hK i)
    intro n
    rw [hl]
    omega
  let V (n : ℕ) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :=
    freeMaxwellExpectation (L n) (e₀ n) 1 (fun A ↦ (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2)
  have hV := freeMaxwell_torusPlaquetteTest_tendsto L hLlim e₀ (fun n ↦ (hpar n).1)
  have hE (n : ℕ) (G : PlaquetteConfigZ4→ℝ) (hG : Continuous G) :
      wilsonExpectation (L n) (2*Nf) (κ n) (e₀ n) (ξ n) (fun A ↦ G (torusPlaquetteConfigZ4 A))=
      ∫ F,G F ∂(μn n : Measure PlaquetteConfigZ4) := by
    exact (integral_wilsonPlaquetteProbability Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2
      (wilsonPartition_positive_of_haar (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2) G hG).symm
  let LB (n : ℕ) := 3*(1-(Fintype.card (Site4D (L n)):ℝ)⁻¹)*wilsonUniformMaxwellRatioLowerBound (L n) Nf
  let UB (n : ℕ) := 3*(1-(Fintype.card (Site4D (L n)):ℝ)⁻¹)
  have hc := siteCard_inv_tendsto L hLlim
  have hLB : Tendsto LB atTop (𝓝 (3*wilsonInfiniteVolumeMaxwellLowerBound Nf)) := by
    simpa [LB] using (tendsto_const_nhds (x := (3:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hc) |>.mul
      (wilsonMaxwellLowerBound_tendsto L hLlim Nf)
  have hUB : Tendsto UB atTop (𝓝 3) := by
    simpa [UB] using (tendsto_const_nhds (x := (3:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hc)
  refine infiniteVolumePlaquetteMeasureLimit_fromLaws L e₀ _ _ _ μn V hE hV ?_ ?_ ?_ ?_ hR hP ?_ ?_
    LB UB hLB hUB ?_ ?_ ?_ hFU hFL hM
  · intro n supp c
    exact wilsonPlaquetteLaw_exp_integrable (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2 supp c
  · intro n supp c
    exact (wilsonPlaquetteLaw_laplace_covariance (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2 supp c).1
  · intro n supp c
    exact (wilsonPlaquetteLaw_laplace_covariance (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2 supp c).2
  · intro n a
    exact wilsonPlaquetteProbability_translate (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2 a
  · intro n x i j
    exact boltzmannPlaquetteLaw_antisymm (e₀ n) _ _ _ x i j
  · intro n x lam i j
    exact boltzmannPlaquetteLaw_bianchi (e₀ n) _ _ _ x lam i j
  · intro n
    have h := wilsonPlaquetteLaw_energy_density (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2
    have hE' := wilsonFiniteEnergyAndPlaquette (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2
    have hcard : 1<(Fintype.card (Site4D (L n)):ℝ) := by
      exact_mod_cast siteCard_gt_one (L := L n) (fun i ↦ by rw [hl]; have := hk n i; omega)
    have hp : 0≤3*(1-(Fintype.card (Site4D (L n)):ℝ)⁻¹) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hcard.le))
    change LB n≤_ ∧ _≤UB n
    change (1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,∫ F,(F 0 i j)^2 ∂(μn n : Measure PlaquetteConfigZ4)=_ at h
    rw [h]
    unfold LB UB
    exact ⟨mul_le_mul_of_nonneg_left hE'.1 hp,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE'.2.1 hp⟩
  · intro e_min he_min hmin i j hij
    filter_upwards [hmin] with n hn
    have hlower := ((wilsonFiniteEnergyAndPlaquette (K n) (hk n) (hl n) Nf
      (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2).2.2 0 i j hij).1
    have hz : torusSiteOfZ4 (L n) (0:SiteZ4)=0 := by funext i; simp [torusSiteOfZ4]
    rw [← hE n (fun F ↦ (F 0 i j)^2) (by fun_prop)]
    simp only [torusPlaquetteConfigZ4,hz]
    exact (plaquetteVarianceLowerBound_mono e_min (e₀ n) he_min hn).trans hlower
  · intro α supp Φ hΦ
    filter_upwards [eventual_positiveHalf_upper K hK supp α] with n hupper
    have hcont : Continuous (fun F ↦ star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F) :=
      ((hΦ.2.1.comp (continuous_reflectPlaquetteConfigZ4 α)).star.mul hΦ.2.1)
    rw [← hE n (fun F ↦ (star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).re) (Complex.continuous_re.comp hcont),
      ← hE n (fun F ↦ (star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).im) (Complex.continuous_im.comp hcont)]
    simpa only [osPlaquetteObservable,mul_comm] using wilsonFinite_OS_actual (K n) (hk n) (hl n) Nf (κ n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2 α supp Φ hΦ hupper

def staggeredSequenceLaw (Nf : ℕ) (K L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hBox : ∀ n i,1≤K n i ∧ L n i=4*K n i)
    (m e₀ ξ : ℕ→ℝ) (hpar : ∀ n,0≤m n ∧ 0<e₀ n ∧ 0<ξ n) (n : ℕ) : ProbabilityMeasure PlaquetteConfigZ4 :=
  staggeredPlaquetteProbability (L := L n) (fun i ↦ ⟨2*K n i,by rw [(hBox n i).2]; omega⟩) Nf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2

theorem staggeredThermodynamicAssembly (Nf : ℕ) (hNf : 1≤Nf)
    (K L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hK : ∀ μ,Tendsto (fun n ↦ K n μ) atTop atTop)
    (hBox : ∀ n i,1≤K n i ∧ L n i=4*K n i)
    (m e₀ ξ : ℕ→ℝ) (hpar : ∀ n,0≤m n ∧ 0<e₀ n ∧ 0<ξ n)
    (hR : ∀ n α,Measure.map (reflectPlaquetteConfigZ4 α)
      (staggeredSequenceLaw Nf K L hBox m e₀ ξ hpar n : Measure PlaquetteConfigZ4)=staggeredSequenceLaw Nf K L hBox m e₀ ξ hpar n)
    (hP : ∀ n,(∀ i j,L n i=L n j)→∀ σ : Equiv.Perm (Fin 4),
      Measure.map (permPlaquetteConfigZ4 σ) (staggeredSequenceLaw Nf K L hBox m e₀ ξ hpar n : Measure PlaquetteConfigZ4)=staggeredSequenceLaw Nf K L hBox m e₀ ξ hpar n)
    (hFU : FejerUpperComparison) (hFL : FejerLowerComparison)
    (hM : MassiveFiniteLimitBounds (staggeredSequenceLaw Nf K L hBox m e₀ ξ hpar)
      (fun z3_ir =>
    ∃ (m_min e_max : ℝ), 0 < m_min ∧ 0 < e_max ∧
      (∀ᶠ n in atTop, m_min ≤ m n ∧ e₀ n ≤ e_max) ∧
      z3_ir = 1 / (1 + staggeredInfraredVacuumPolarizationConst Nf m_min * e_max ^ 2))) :
    IsInfiniteVolumePlaquetteMeasureLimit L e₀ (staggeredInfiniteVolumeMaxwellLowerBound Nf)
      (fun z3_ir =>
    ∃ (m_min e_max : ℝ), 0 < m_min ∧ 0 < e_max ∧
      (∀ᶠ n in atTop, m_min ≤ m n ∧ e₀ n ≤ e_max) ∧
      z3_ir = 1 / (1 + staggeredInfraredVacuumPolarizationConst Nf m_min * e_max ^ 2))
      (fun n G ↦ staggeredExpectation (L n) Nf (m n) (e₀ n) (ξ n)
        (fun A ↦ G (torusPlaquetteConfigZ4 A))) := by
  let μn := staggeredSequenceLaw Nf K L hBox m e₀ ξ hpar
  have hk (n : ℕ) (i : Fin 4) : 1≤K n i := (hBox n i).1
  have hl (n : ℕ) (i : Fin 4) : L n i=4*K n i := (hBox n i).2
  have hEven (n : ℕ) (i : Fin 4) : 2∣L n i := ⟨2*K n i,by rw [hl]; omega⟩
  have hLlim (i : Fin 4) : Tendsto (fun n ↦ L n i) atTop atTop := by
    apply tendsto_atTop_mono _ (hK i)
    intro n
    rw [hl]
    omega
  let V (n : ℕ) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :=
    freeMaxwellExpectation (L n) (e₀ n) 1 (fun A ↦ (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2)
  have hV := freeMaxwell_torusPlaquetteTest_tendsto L hLlim e₀ (fun n ↦ (hpar n).2.1)
  have hE (n : ℕ) (G : PlaquetteConfigZ4→ℝ) (hG : Continuous G) :
      staggeredExpectation (L n) Nf (m n) (e₀ n) (ξ n) (fun A ↦ G (torusPlaquetteConfigZ4 A))=
      ∫ F,G F ∂(μn n : Measure PlaquetteConfigZ4) := by
    exact (integral_staggeredPlaquetteProbability (hEven n) Nf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2
      (staggeredPartition_positive_of_haar (K n) (hk n) (hl n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2) G hG).symm
  let LB (n : ℕ) := 3*(1-(Fintype.card (Site4D (L n)):ℝ)⁻¹)*staggeredUniformMaxwellRatioLowerBound (L n) Nf
  let UB (n : ℕ) := 3*(1-(Fintype.card (Site4D (L n)):ℝ)⁻¹)
  have hc := siteCard_inv_tendsto L hLlim
  have hLB : Tendsto LB atTop (𝓝 (3*staggeredInfiniteVolumeMaxwellLowerBound Nf)) := by
    simpa [LB] using (tendsto_const_nhds (x := (3:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hc) |>.mul
      (staggeredMaxwellLowerBound_tendsto L hLlim Nf)
  have hUB : Tendsto UB atTop (𝓝 3) := by
    simpa [UB] using (tendsto_const_nhds (x := (3:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hc)
  refine infiniteVolumePlaquetteMeasureLimit_fromLaws L e₀ _ _ _ μn V hE hV ?_ ?_ ?_ ?_ hR hP ?_ ?_
    LB UB hLB hUB ?_ ?_ ?_ hFU hFL hM
  · intro n supp c
    exact staggeredPlaquetteLaw_exp_integrable (K n) (hk n) (hl n) (hEven n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2 supp c
  · intro n supp c
    exact (staggeredPlaquetteLaw_laplace_covariance (K n) (hk n) (hl n) (hEven n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2 supp c).1
  · intro n supp c
    exact (staggeredPlaquetteLaw_laplace_covariance (K n) (hk n) (hl n) (hEven n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2 supp c).2
  · intro n a
    exact staggeredPlaquetteProbability_translate (K n) (hk n) (hl n) (hEven n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2 a
  · intro n x i j
    exact boltzmannPlaquetteLaw_antisymm (e₀ n) _ _ _ x i j
  · intro n x lam i j
    exact boltzmannPlaquetteLaw_bianchi (e₀ n) _ _ _ x lam i j
  · intro n
    have h := staggeredPlaquetteLaw_energy_density (K n) (hk n) (hl n) (hEven n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2
    have hE' := staggeredFiniteEnergyAndPlaquette (K n) (hk n) (hl n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2
    have hcard : 1<(Fintype.card (Site4D (L n)):ℝ) := by
      exact_mod_cast siteCard_gt_one (L := L n) (fun i ↦ by rw [hl]; have := hk n i; omega)
    have hp : 0≤3*(1-(Fintype.card (Site4D (L n)):ℝ)⁻¹) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hcard.le))
    change LB n≤_ ∧ _≤UB n
    change (1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,∫ F,(F 0 i j)^2 ∂(μn n : Measure PlaquetteConfigZ4)=_ at h
    rw [h]
    unfold LB UB
    exact ⟨mul_le_mul_of_nonneg_left hE'.1 hp,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE'.2.1 hp⟩
  · intro e_min he_min hmin i j hij
    filter_upwards [hmin] with n hn
    have hlower := ((staggeredFiniteEnergyAndPlaquette (K n) (hk n) (hl n) Nf hNf
      (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2).2.2 0 i j hij).1
    have hz : torusSiteOfZ4 (L n) (0:SiteZ4)=0 := by funext i; simp [torusSiteOfZ4]
    rw [← hE n (fun F ↦ (F 0 i j)^2) (by fun_prop)]
    simp only [torusPlaquetteConfigZ4,hz]
    exact (plaquetteVarianceLowerBound_mono e_min (e₀ n) he_min hn).trans hlower
  · intro α supp Φ hΦ
    filter_upwards [eventual_positiveHalf_upper K hK supp α] with n hupper
    have hcont : Continuous (fun F ↦ star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F) :=
      ((hΦ.2.1.comp (continuous_reflectPlaquetteConfigZ4 α)).star.mul hΦ.2.1)
    rw [← hE n (fun F ↦ (star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).re) (Complex.continuous_re.comp hcont),
      ← hE n (fun F ↦ (star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).im) (Complex.continuous_im.comp hcont)]
    simpa only [osPlaquetteObservable,mul_comm] using staggeredFinite_OS_actual (K n) (hk n) (hl n) Nf hNf (m n) (e₀ n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2 α supp Φ hΦ hupper

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
