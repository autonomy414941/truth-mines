/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteWeakLimitTransfer
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RealLinkReflectionGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePlaquetteLaw

/-! # Exact discrete identities and their transfer to probability limits -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem continuous_translatePlaquetteConfigZ4 (a : SiteZ4) :
    Continuous (translatePlaquetteConfigZ4 a) := by
  unfold translatePlaquetteConfigZ4
  fun_prop

theorem continuous_reflectPlaquetteConfigZ4 (α : Fin 4) :
    Continuous (reflectPlaquetteConfigZ4 α) := by
  unfold reflectPlaquetteConfigZ4
  fun_prop

theorem continuous_permPlaquetteConfigZ4 (σ : Equiv.Perm (Fin 4)) :
    Continuous (permPlaquetteConfigZ4 σ) := by
  unfold permPlaquetteConfigZ4
  fun_prop

omit [∀ μ, NeZero (L μ)] in
theorem torusSiteOfZ4_add (x y : SiteZ4) :
    torusSiteOfZ4 L (x+y)=torusSiteOfZ4 L x+torusSiteOfZ4 L y := by
  funext i
  simp [torusSiteOfZ4]

omit [∀ μ, NeZero (L μ)] in
theorem torusSiteOfZ4_shift (x : SiteZ4) (μ : Fin 4) :
    torusSiteOfZ4 L (shiftSiteZ4 x μ)=shiftSite (torusSiteOfZ4 L x) μ := by
  funext i
  by_cases h : i=μ
  · subst i; simp [torusSiteOfZ4,shiftSiteZ4,shiftSite]
  · simp [torusSiteOfZ4,shiftSiteZ4,shiftSite,h]

omit [∀ μ, NeZero (L μ)] in
theorem fieldStrength_bianchi (A : NoncompactGaugeConfig L) (x : Site4D L) (lam μ ν : Fin 4) :
    fwdDiff lam (fun w ↦ fieldStrength A μ ν w) x+
      fwdDiff μ (fun w ↦ fieldStrength A ν lam w) x+
      fwdDiff ν (fun w ↦ fieldStrength A lam μ w) x=0 := by
  have h (i j k : Fin 4) :
      fwdDiff i (fun w ↦ fieldStrength A j k w) x=
      fwdDiff i (fwdDiff j (fun y ↦ A (y,k))) x-
        fwdDiff i (fwdDiff k (fun y ↦ A (y,j))) x := by
    unfold fieldStrength fwdDiff
    ring
  simp only [h]
  rw [fwdDiff_comm lam μ (fun y ↦ A (y,ν)) x,
    fwdDiff_comm μ ν (fun y ↦ A (y,lam)) x,
    fwdDiff_comm ν lam (fun y ↦ A (y,μ)) x]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_bianchi (A : NoncompactGaugeConfig L) (x : SiteZ4) (lam μ ν : Fin 4) :
    fwdDiffZ4 lam (fun w ↦ torusPlaquetteConfigZ4 A w μ ν) x+
      fwdDiffZ4 μ (fun w ↦ torusPlaquetteConfigZ4 A w ν lam) x+
      fwdDiffZ4 ν (fun w ↦ torusPlaquetteConfigZ4 A w lam μ) x=0 := by
  unfold fwdDiffZ4 torusPlaquetteConfigZ4
  simp_rw [torusSiteOfZ4_shift]
  exact fieldStrength_bianchi A (torusSiteOfZ4 L x) lam μ ν

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_antisymm (A : NoncompactGaugeConfig L) (x : SiteZ4) (μ ν : Fin 4) :
    torusPlaquetteConfigZ4 A x ν μ= -torusPlaquetteConfigZ4 A x μ ν :=
  fieldStrength_antisymm A μ ν (torusSiteOfZ4 L x)

def bianchiDefectZ4 (x : SiteZ4) (lam μ ν : Fin 4) (F : PlaquetteConfigZ4) : ℝ :=
  fwdDiffZ4 lam (fun w ↦ F w μ ν) x+
    fwdDiffZ4 μ (fun w ↦ F w ν lam) x+
    fwdDiffZ4 ν (fun w ↦ F w lam μ) x

theorem continuous_bianchiDefectZ4 (x : SiteZ4) (lam μ ν : Fin 4) :
    Continuous (bianchiDefectZ4 x lam μ ν) := by
  unfold bianchiDefectZ4 fwdDiffZ4
  fun_prop

theorem continuous_plaquettePairingZ4 (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Continuous (plaquettePairingZ4 supp c) := by
  unfold plaquettePairingZ4
  fun_prop

/-- A closed constraint of full probability mass is preserved under
weak convergence. -/
theorem weakLimit_closed_fullMass (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (S : Set PlaquetteConfigZ4) (hS : IsClosed S)
    (hfull : ∀ n,(μn n : Measure PlaquetteConfigZ4) S=1) :
    (μ : Measure PlaquetteConfigZ4) S=1 := by
  have h := FiniteMeasure.limsup_measure_closed_le_of_tendsto
    (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hμ) hS
  change (atTop.limsup (fun n ↦ (μn n : Measure PlaquetteConfigZ4) S))≤(μ : Measure PlaquetteConfigZ4) S at h
  simp_rw [hfull,limsup_const] at h
  exact le_antisymm (prob_le_one) h

/-- Continuous exact field identities descend to the weak limit. -/
theorem weakLimit_continuous_zero (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (D : PlaquetteConfigZ4→ℝ) (hD : Continuous D)
    (hz : ∀ n,∀ᵐ F ∂(μn n : Measure PlaquetteConfigZ4),D F=0) :
    ∀ᵐ F ∂(μ : Measure PlaquetteConfigZ4),D F=0 := by
  let S := {F | D F=0}
  have hS : IsClosed S := isClosed_eq hD continuous_const
  have hs (n : ℕ) : (μn n : Measure PlaquetteConfigZ4) S=1 := by
    calc
      _ = (μn n : Measure PlaquetteConfigZ4) Set.univ := measure_congr (by
        filter_upwards [hz n] with F hF
        simp [S,hF])
      _ = 1 := measure_univ
  have h := weakLimit_closed_fullMass μn μ hμ S hS hs
  have hcompl : (μ : Measure PlaquetteConfigZ4) Sᶜ=0 := by
    rw [measure_compl hS.measurableSet (measure_ne_top _ _),measure_univ,h,tsub_self]
  exact ae_iff.mpr hcompl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
