/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteChargeMonotonicity
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ShiftedZeroModeLimit

/-! # Finite charge order and the actual zero-mode average -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem finiteChargeRatio_le_zeroMode (ξ : ℝ) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hdom : ∀ e>0, ∀ h, shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) h≤
      shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) 0)
    (e₀ : ℝ) (he : 0<e₀) :
    shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) 0/freeMaxwellPartitionFunction L e₀ ξ ≤
      shiftedZeroModeIntegral W 0 := by
  let e (n : ℕ) := e₀*((n:ℝ)+1)⁻¹
  have hpos (n : ℕ) : 0<e n := by unfold e; positivity
  have hle (n : ℕ) : e n≤e₀ := by
    unfold e
    calc
      _ ≤ e₀*1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (show 1≤(n:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg n))) he.le
      _ = _ := mul_one _
  have ht : Tendsto e atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (atTop.tendsto_atTop_add_const_right 1
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop))
    simpa [e] using h.const_mul e₀
  have hlim := shiftedPartitionRatio_tendsto_zero ξ hξ W hW C hC 0 e hpos ht
  simp only [smul_zero] at hlim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun n ↦ shiftedFermionIntegral_charge_monotone ξ hξ W hW C hC hdom (e n) e₀ (hpos n) (hle n))

theorem wilsonShiftedIntegral_scaled_eq (Nf : ℕ) (κ e ξ : ℝ) (h : NoncompactGaugeConfig L) :
    shiftedFermionIntegral e ξ (fun A ↦ wilsonFermionWeight (2*Nf) κ 1 (e•A)) h =
      wilsonShiftedPartitionFunction L (2*Nf) κ e ξ h := by
  simp only [← wilsonFermionWeight_scale]
  rfl

theorem staggeredShiftedIntegral_scaled_eq (Nf : ℕ) (m e ξ : ℝ) (h : NoncompactGaugeConfig L) :
    shiftedFermionIntegral e ξ (fun A ↦ staggeredFermionWeight Nf m 1 (e•A)) h =
      staggeredShiftedPartitionFunction L Nf m e ξ h := by
  simp only [← staggeredFermionWeight_scale]
  rfl

theorem wilsonShiftedIntegral_scaled_zero (Nf : ℕ) (κ e ξ : ℝ) :
    shiftedFermionIntegral e ξ (fun A : NoncompactGaugeConfig L ↦ wilsonFermionWeight (2*Nf) κ 1 (e•A)) 0 =
      wilsonPartitionFunction L (2*Nf) κ e ξ := by
  simp only [← wilsonFermionWeight_scale,shiftedFermionIntegral,add_zero]
  rfl

theorem staggeredShiftedIntegral_scaled_zero (Nf : ℕ) (m e ξ : ℝ) :
    shiftedFermionIntegral e ξ (fun A : NoncompactGaugeConfig L ↦ staggeredFermionWeight Nf m 1 (e•A)) 0 =
      staggeredPartitionFunction L Nf m e ξ := by
  simp only [← staggeredFermionWeight_scale,shiftedFermionIntegral,add_zero]
  rfl

theorem wilsonZeroModeIntegral_eq (Nf : ℕ) (κ : ℝ) (h : NoncompactGaugeConfig L) :
    shiftedZeroModeIntegral (wilsonFermionWeight (2*Nf) κ 1) h =
      wilsonShiftedZeroModeAverage L (2*Nf) κ h := by
  unfold shiftedZeroModeIntegral
  rw [normalizedFullAngle_uniformAverage]
  rfl

theorem staggeredZeroModeIntegral_eq (Nf : ℕ) (m : ℝ) (h : NoncompactGaugeConfig L) :
    shiftedZeroModeIntegral (staggeredFermionWeight Nf m 1) h =
      staggeredShiftedZeroModeAverage L Nf m h := by
  unfold shiftedZeroModeIntegral
  rw [normalizedFullAngle_uniformAverage]
  rfl

theorem wilsonZeroModeIntegral_zero (Nf : ℕ) (κ : ℝ) :
    shiftedZeroModeIntegral (wilsonFermionWeight (L := L) (2*Nf) κ 1) 0=
      wilsonZeroModeAverage L (2*Nf) κ := by
  unfold shiftedZeroModeIntegral
  rw [normalizedFullAngle_uniformAverage]
  simp only [zero_add]
  rfl

theorem staggeredZeroModeIntegral_zero (Nf : ℕ) (m : ℝ) :
    shiftedZeroModeIntegral (staggeredFermionWeight (L := L) Nf m 1) 0=
      staggeredZeroModeAverage L Nf m := by
  unfold shiftedZeroModeIntegral
  rw [normalizedFullAngle_uniformAverage]
  simp only [zero_add]
  rfl

theorem wilsonChargeOrder (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (κ ξ : ℝ) (hξ : 0<ξ) :
    (∀ e₁ e₂ : ℝ, 0<e₁ → e₁≤e₂ →
      wilsonPartitionRatio L (2*Nf) κ e₂ ξ≤wilsonPartitionRatio L (2*Nf) κ e₁ ξ) ∧
    (∀ e>0, wilsonPartitionRatio L (2*Nf) κ e ξ≤wilsonZeroModeAverage L (2*Nf) κ) ∧
    (∀ h, wilsonShiftedZeroModeAverage L (2*Nf) κ h≤wilsonZeroModeAverage L (2*Nf) κ) := by
  let W := wilsonFermionWeight (L := L) (2*Nf) κ 1
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ 1
  have hW := continuous_wilsonFermionWeight (L := L) (2*Nf) κ 1
  have hdom (e : ℝ) (he : 0<e) (h : NoncompactGaugeConfig L) :
      shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) h≤
        shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) 0 := by
    rw [show W=wilsonFermionWeight (2*Nf) κ 1 from rfl,
      wilsonShiftedIntegral_scaled_eq,wilsonShiftedIntegral_scaled_zero]
    exact wilsonShiftedPartitionFunction_domination K hK hL Nf κ e ξ he hξ h
  refine ⟨?_,?_,?_⟩
  · intro e₁ e₂ he₁ he
    have h := shiftedFermionIntegral_charge_monotone ξ hξ W hW C hC hdom e₁ e₂ he₁ he
    simpa only [W,wilsonShiftedIntegral_scaled_zero,wilsonPartitionRatio] using h
  · intro e he
    have h := finiteChargeRatio_le_zeroMode ξ hξ W hW C hC hdom e he
    simpa only [W,wilsonShiftedIntegral_scaled_zero,wilsonZeroModeIntegral_zero,wilsonPartitionRatio] using h
  · intro h
    have hh := shiftedZeroModeIntegral_domination ξ hξ W hW C hC hdom h
    rw [show W=wilsonFermionWeight (2*Nf) κ 1 from rfl,wilsonZeroModeIntegral_zero,wilsonZeroModeIntegral_eq] at hh
    exact hh

theorem staggeredChargeOrder (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (m ξ : ℝ) (hm : 0≤m) (hξ : 0<ξ) :
    (∀ e₁ e₂ : ℝ, 0<e₁ → e₁≤e₂ →
      staggeredPartitionRatio L Nf m e₂ ξ≤staggeredPartitionRatio L Nf m e₁ ξ) ∧
    (∀ e>0, staggeredPartitionRatio L Nf m e ξ≤staggeredZeroModeAverage L Nf m) ∧
    (∀ h, staggeredShiftedZeroModeAverage L Nf m h≤staggeredZeroModeAverage L Nf m) := by
  let W := staggeredFermionWeight (L := L) Nf m 1
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m 1
  have hW := continuous_staggeredFermionWeight (L := L) Nf m 1
  have hdom (e : ℝ) (he : 0<e) (h : NoncompactGaugeConfig L) :
      shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) h≤
        shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) 0 := by
    rw [show W=staggeredFermionWeight Nf m 1 from rfl,
      staggeredShiftedIntegral_scaled_eq,staggeredShiftedIntegral_scaled_zero]
    exact staggeredShiftedPartitionFunction_domination K hK hL Nf m e ξ hm he hξ h
  refine ⟨?_,?_,?_⟩
  · intro e₁ e₂ he₁ he
    have h := shiftedFermionIntegral_charge_monotone ξ hξ W hW C hC hdom e₁ e₂ he₁ he
    simpa only [W,staggeredShiftedIntegral_scaled_zero,staggeredPartitionRatio] using h
  · intro e he
    have h := finiteChargeRatio_le_zeroMode ξ hξ W hW C hC hdom e he
    simpa only [W,staggeredShiftedIntegral_scaled_zero,staggeredZeroModeIntegral_zero,staggeredPartitionRatio] using h
  · intro h
    have hh := shiftedZeroModeIntegral_domination ξ hξ W hW C hC hdom h
    rw [show W=staggeredFermionWeight Nf m 1 from rfl,staggeredZeroModeIntegral_zero,staggeredZeroModeIntegral_eq] at hh
    exact hh

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
