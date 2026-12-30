/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteMaxwellFourierCovariance
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinCovarianceBounds

/-! # Exact finite torus pushforward of a finitely supported plaquette test -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ComplexConjugate

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Sum all coefficients landing at the same site of the actual
finite torus. No injectivity or support-separation assumption is needed. -/
def torusPlaquetteTest (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) :
    Site4D L → Fin 4 → Fin 4 → ℝ :=
  fun x μ ν => ∑ y ∈ supp, if torusSiteOfZ4 L y = x then c y μ ν else 0

theorem fieldStrengthPairing_torusPlaquetteTest (supp : Finset SiteZ4)
    (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) (A : NoncompactGaugeConfig L) :
    fieldStrengthPairing (torusPlaquetteTest supp c) A =
      plaquettePairingZ4 supp c (torusPlaquetteConfigZ4 A) := by
  classical
  unfold fieldStrengthPairing torusPlaquetteTest plaquettePairingZ4 torusPlaquetteConfigZ4
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  calc
    _ = ∑ x : Site4D L, ∑ y ∈ supp, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if torusSiteOfZ4 L y = x then c y μ ν * fieldStrength A μ ν x else 0 := by
      apply sum_congr rfl
      intro x _
      calc
        _ = ∑ μ : Fin 4, ∑ y ∈ supp, ∑ ν : Fin 4,
            if torusSiteOfZ4 L y = x then c y μ ν * fieldStrength A μ ν x else 0 := by
          apply sum_congr rfl
          intro μ _
          exact sum_comm
        _ = _ := sum_comm
    _ = ∑ y ∈ supp, ∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if torusSiteOfZ4 L y = x then c y μ ν * fieldStrength A μ ν x else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      apply sum_congr rfl
      intro μ _
      rw [sum_comm]
      simp

theorem torusSiteOfZ4_character (q : Site4D L) (y : SiteZ4) :
    star (latticeCharacter q (torusSiteOfZ4 L y)) =
      Complex.exp (-((∑ γ : Fin 4, finiteWavevector q γ * (y γ : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [latticeCharacter_conj]
  unfold latticeCharacter torusSiteOfZ4
  have he (μ : Fin 4) : ZMod.stdAddChar ((-q) μ * (y μ : ZMod (L μ))) =
      Complex.exp (-((finiteWavevector q μ * (y μ : ℝ) : ℝ):ℂ) * Complex.I) := by
    have h : (-q) μ * (y μ : ZMod (L μ)) =
        ((-(Int.ofNat (q μ).val) * y μ : ℤ) : ZMod (L μ)) := by
      push_cast
      simp
    rw [h,ZMod.stdAddChar_coe]
    congr 2
    unfold finiteWavevector
    push_cast
    rw [show ((Int.ofNat (q μ).val : ℤ):ℂ) = ((q μ).val:ℂ) from Int.cast_natCast _]
    ring
  simp_rw [he,← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_mul,Finset.sum_neg_distrib]

theorem finiteAntisymPlaquetteFourier_torusPlaquetteTest (supp : Finset SiteZ4)
    (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) (q : Site4D L) (μ ν : Fin 4) :
    finiteAntisymPlaquetteFourier (torusPlaquetteTest supp c) q μ ν =
      antisymPlaquetteFourierZ4 supp c (finiteWavevector q) μ ν := by
  classical
  unfold finiteAntisymPlaquetteFourier finiteLatticeFourier antisymPlaquetteFourierZ4
  have ht (x : Site4D L) :
      ((torusPlaquetteTest supp c x μ ν - torusPlaquetteTest supp c x ν μ : ℝ) : ℂ) =
        ∑ y ∈ supp, if torusSiteOfZ4 L y = x then ((c y μ ν-c y ν μ : ℝ):ℂ) else 0 := by
    unfold torusPlaquetteTest
    rw [← Finset.sum_sub_distrib,Complex.ofReal_sum]
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp_all
  simp_rw [ht,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [torusSiteOfZ4_character]

/-- The exact finite-volume Maxwell covariance is the discrete
Brillouin average of the same kernel as the frozen infinite-volume
quadratic form, independently of the positive bare charge. -/
theorem freeMaxwell_torusPlaquetteTest_brillouinAverage (supp : Finset SiteZ4)
    (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) (e₀ : ℝ) (he : 0 < e₀) :
    freeMaxwellExpectation L e₀ 1 (fun A => (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2) =
      (Fintype.card (Site4D L):ℝ)⁻¹ *
        ∑ q : Site4D L, brillouinProjectedQuadratic (finiteWavevector q)
          (antisymPlaquetteFourierZ4 supp c (finiteWavevector q)) := by
  rw [freeMaxwellFieldStrength_fourierVariance e₀ he]
  simp_rw [finiteMomentumSq_brillouin,finiteWavehat_brillouin,
    finiteAntisymPlaquetteFourier_torusPlaquetteTest,brillouinProjectedQuadratic,one_div]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
