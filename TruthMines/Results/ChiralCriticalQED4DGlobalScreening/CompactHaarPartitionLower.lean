/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NormalizedLinkHaarAverages
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteExternalDomination

/-!
# All-coupling lower partition bound by compact Haar averaging

A uniform independent external link-angle average of the actual
shifted noncompact partition is exactly the compact Haar average
times the free Maxwell partition. The all-field maximum therefore
bounds the compact Haar partition at every positive coupling.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem originalMaxwellMeasure_real_mass (e₀ ξ : ℝ) :
    (originalMaxwellMeasure (L := L) e₀ ξ).real Set.univ = freeMaxwellPartitionFunction L e₀ ξ := by
  have h := originalMaxwell_integral_real (L := L) e₀ ξ (fun _ ↦ 1)
  simpa [integral_const,freeMaxwellPartitionFunction] using h

def compactLinkHaarAverage (W : NoncompactGaugeConfig L→ℝ) :=
  ∫ θ, W θ ∂Measure.pi (fun _ : Link4D L ↦ normalizedInterval (2*Real.pi))

theorem compactLinkHaarAverage_le_ratio (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hper : ∀ i : Link4D L, ∀ A, W (A+(fun j ↦ if j=i then 2*Real.pi else 0))=W A)
    (hdom : ∀ h, shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) h≤
        shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) 0) :
    compactLinkHaarAverage W ≤ shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) 0/
      freeMaxwellPartitionFunction L e₀ ξ := by
  classical
  let μ := originalMaxwellMeasure (L := L) e₀ ξ
  let ν := Measure.pi (fun _ : Link4D L ↦ normalizedInterval (2*Real.pi))
  have : IsFiniteMeasure μ := originalMaxwellMeasure_finite e₀ ξ he hξ
  have (i : Link4D L) : IsProbabilityMeasure (normalizedInterval (2*Real.pi)) :=
    normalizedInterval_probability _ (mul_pos two_pos Real.pi_pos)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let P (z : NoncompactGaugeConfig L × NoncompactGaugeConfig L) := W (e₀•z.1+z.2)
  have hP : Continuous P := hW.comp ((continuous_const.smul continuous_fst).add continuous_snd)
  have hI : Integrable P (μ.prod ν) :=
    Integrable.of_bound hP.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ by
      simpa [P,Real.norm_eq_abs] using hC (e₀•z.1+z.2))
  have hH (A : NoncompactGaugeConfig L) : (∫ θ,W (e₀•A+θ) ∂ν)=compactLinkHaarAverage W := by
    simpa [ν,compactLinkHaarAverage,add_comm] using
      normalizedBox_integral_shift (fun _ : Link4D L ↦ 2*Real.pi) (fun _ ↦ mul_pos two_pos Real.pi_pos)
        W hW C hC hper (e₀•A)
  have hZ := fun h ↦ hdom (e₀⁻¹•h)
  have hZ' (θ : NoncompactGaugeConfig L) :
      (∫ A, W (e₀•A+θ) ∂μ)≤shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) 0 := by
    have h := hZ θ
    unfold shiftedFermionIntegral at h
    simp only [smul_add,smul_smul,mul_inv_cancel₀ he.ne',one_smul] at h
    simpa [μ,originalMaxwell_integral_real] using h
  have hSwap : (∫ θ, ∫ A,W (e₀•A+θ) ∂μ ∂ν) =
      ∫ A, ∫ θ,W (e₀•A+θ) ∂ν ∂μ := by
    simpa [P] using (integral_prod_symm P hI).symm.trans (integral_prod P hI)
  have hinner : Integrable (fun θ ↦ ∫ A, W (e₀•A+θ) ∂μ) ν :=
    hI.integral_prod_left
  have h := integral_mono hinner (integrable_const _) hZ'
  rw [hSwap] at h
  simp only [hH,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul] at h
  have hmass : μ.real Set.univ=freeMaxwellPartitionFunction L e₀ ξ := originalMaxwellMeasure_real_mass e₀ ξ
  change μ.real Set.univ*compactLinkHaarAverage W ≤ _ at h
  rw [hmass] at h
  apply (le_div_iff₀ (freeMaxwellPartitionFunction_pos e₀ ξ he hξ)).mpr
  simpa [mul_comm] using h

theorem wilsonFermionWeight_scale (nf : ℕ) (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    wilsonFermionWeight nf κ e₀ A=wilsonFermionWeight nf κ 1 (e₀•A) := by
  unfold wilsonFermionWeight
  simp_rw [wilsonDiracMatrix_eq_linkMatrix]
  have h : antiperiodicLinks e₀ A=antiperiodicLinks 1 (e₀•A) := by
    funext p
    simp [antiperiodicLinks,linkU1,Pi.smul_apply,smul_eq_mul]
  rw [h]

theorem staggeredFermionWeight_scale (nf : ℕ) (m e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    staggeredFermionWeight nf m e₀ A=staggeredFermionWeight nf m 1 (e₀•A) := by
  unfold staggeredFermionWeight
  simp_rw [staggeredDiracMatrix_eq_linkMatrix]
  have h : antiperiodicLinks e₀ A=antiperiodicLinks 1 (e₀•A) := by
    funext p
    simp [antiperiodicLinks,linkU1,Pi.smul_apply,smul_eq_mul]
  rw [h]

theorem wilsonCompactHaarPartition_le_ratio (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    wilsonCompactHaarPartition L (2*Nf) κ≤wilsonPartitionRatio L (2*Nf) κ e₀ ξ := by
  classical
  let W := wilsonFermionWeight (L := L) (2*Nf) κ 1
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ 1
  have hper (i : Link4D L) (A : NoncompactGaugeConfig L) :
      W (A+(fun j ↦ if j=i then 2*Real.pi else 0))=W A := by
    have h := wilsonFermionWeight_integerPeriod (2*Nf) κ 1 zero_lt_one A
      (fun j ↦ if j=i then (1:ℤ) else 0)
    change _ = W A at h
    convert h using 2
    funext j
    by_cases hj : j=i <;> simp [Pi.add_apply,hj]
  have hdom (h : NoncompactGaugeConfig L) :
      shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) h≤
        shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) 0 := by
    simp only [W,← wilsonFermionWeight_scale]
    simpa [shiftedFermionIntegral,wilsonFermionWeight,wilsonPartitionFunction,wilsonBoltzmannWeight,
      freeMaxwellBoltzmannWeight,wilsonShiftedPartitionFunction] using
        wilsonShiftedPartitionFunction_domination K hK hL Nf κ e₀ ξ he hξ h
  have h := compactLinkHaarAverage_le_ratio e₀ ξ he hξ W
    (continuous_wilsonFermionWeight (2*Nf) κ 1) C hC hper hdom
  simpa [compactLinkHaarAverage,normalizedFullAngle_uniformAverage,W,← wilsonFermionWeight_scale,
    wilsonCompactHaarPartition,wilsonPartitionRatio,wilsonPartitionFunction,wilsonBoltzmannWeight,
    shiftedFermionIntegral,wilsonFermionWeight,freeMaxwellBoltzmannWeight] using h

theorem staggeredCompactHaarPartition_le_ratio (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) :
    staggeredCompactHaarPartition L Nf m≤staggeredPartitionRatio L Nf m e₀ ξ := by
  classical
  let W := staggeredFermionWeight (L := L) Nf m 1
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m 1
  have hper (i : Link4D L) (A : NoncompactGaugeConfig L) :
      W (A+(fun j ↦ if j=i then 2*Real.pi else 0))=W A := by
    have h := staggeredFermionWeight_integerPeriod Nf m 1 zero_lt_one A
      (fun j ↦ if j=i then (1:ℤ) else 0)
    change _ = W A at h
    convert h using 2
    funext j
    by_cases hj : j=i <;> simp [Pi.add_apply,hj]
  have hdom (h : NoncompactGaugeConfig L) :
      shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) h≤
        shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) 0 := by
    simp only [W,← staggeredFermionWeight_scale]
    simpa [shiftedFermionIntegral,staggeredFermionWeight,staggeredPartitionFunction,staggeredBoltzmannWeight,
      freeMaxwellBoltzmannWeight,staggeredShiftedPartitionFunction] using
        staggeredShiftedPartitionFunction_domination K hK hL Nf m e₀ ξ hm he hξ h
  have h := compactLinkHaarAverage_le_ratio e₀ ξ he hξ W
    (continuous_staggeredFermionWeight Nf m 1) C hC hper hdom
  simpa [compactLinkHaarAverage,normalizedFullAngle_uniformAverage,W,← staggeredFermionWeight_scale,
    staggeredCompactHaarPartition,staggeredPartitionRatio,staggeredPartitionFunction,staggeredBoltzmannWeight,
    shiftedFermionIntegral,staggeredFermionWeight,freeMaxwellBoltzmannWeight] using h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
