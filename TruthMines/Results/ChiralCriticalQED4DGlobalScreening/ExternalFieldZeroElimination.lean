/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ReflectionFoldZeroCount
import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaugeLinearDecomposition
import Mathlib.Tactic.Linarith

/-!
# One-step maximum zero-curvature elimination

From the actual reflected-fold Cauchy--Schwarz inequality, the
finite zero count forces every crossing curvature of a
zero-maximal global maximizer to vanish. Actual torus translations
preserve the zero count, so every curvature of such a maximizer
vanishes. This is the deterministic step of the external-field
domination proof.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem zeroCurvatureCount_le_card (h : NoncompactGaugeConfig L) :
    zeroCurvatureCount h ≤ Fintype.card (OrientedPlaquette L) := by
  unfold zeroCurvatureCount
  calc
    _ ≤ ∑ _p : OrientedPlaquette L, (1 : ℕ) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      unfold zeroCurvatureIndicator
      split_ifs <;> omega
    _ = _ := by simp

theorem zeroCurvatureCount_gauge (h : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    zeroCurvatureCount (h+gaugeGradient χ) = zeroCurvatureCount h := by
  simp only [zeroCurvatureCount,zeroCurvatureIndicator,fieldStrength_add_gradient]

/-- Actual translation on noncompact link fields. -/
def translateRealLinks (a : Site4D L) (h : NoncompactGaugeConfig L) : NoncompactGaugeConfig L :=
  fun p ↦ h (p.1+a,p.2)

omit [∀ μ, NeZero (L μ)] in
private theorem shiftSite_add_site (x a : Site4D L) (μ : Fin 4) :
    shiftSite x μ + a = shiftSite (x+a) μ := by
  funext ν
  by_cases h : ν = μ
  · subst ν; simp [shiftSite,add_assoc,add_comm (1 : ZMod (L μ))]
  · simp [shiftSite,h]

omit [∀ μ, NeZero (L μ)] in
theorem fieldStrength_translateRealLinks (a : Site4D L) (h : NoncompactGaugeConfig L)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (translateRealLinks a h) μ ν x = fieldStrength h μ ν (x+a) := by
  simp [fieldStrength,fwdDiff,translateRealLinks,shiftSite_add_site]

/-- Translations permute the actual curvature labels. -/
def translateOrientedPlaquette (a : Site4D L) : OrientedPlaquette L ≃ OrientedPlaquette L where
  toFun p := (p.1+a,p.2)
  invFun p := (p.1-a,p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem zeroCurvatureCount_translate (a : Site4D L) (h : NoncompactGaugeConfig L) :
    zeroCurvatureCount (translateRealLinks a h) = zeroCurvatureCount h := by
  unfold zeroCurvatureCount
  have h₁ (p : OrientedPlaquette L) :
      zeroCurvatureIndicator (translateRealLinks a h) p =
        zeroCurvatureIndicator h (translateOrientedPlaquette a p) := by
    unfold zeroCurvatureIndicator
    rw [fieldStrength_translateRealLinks]
    rfl
  simp_rw [h₁]
  exact Equiv.sum_comp (translateOrientedPlaquette a) (zeroCurvatureIndicator h)

private def IsGlobalMaximizer (Z : NoncompactGaugeConfig L → ℝ) (h : NoncompactGaugeConfig L) : Prop :=
  ∀ g : NoncompactGaugeConfig L, Z g ≤ Z h

private theorem exists_zeroMaximizer (Z : NoncompactGaugeConfig L → ℝ)
    (hZ : ∃ h, IsGlobalMaximizer Z h) :
    ∃ h, IsGlobalMaximizer Z h ∧
      ∀ g, IsGlobalMaximizer Z g → zeroCurvatureCount g ≤ zeroCurvatureCount h := by
  classical
  let S := (Finset.range (Fintype.card (OrientedPlaquette L)+1)).filter
    (fun n ↦ ∃ h, IsGlobalMaximizer Z h ∧ zeroCurvatureCount h = n)
  obtain ⟨h0,h0max⟩ := hZ
  have hS : S.Nonempty := by
    refine ⟨zeroCurvatureCount h0,Finset.mem_filter.mpr ⟨?_,h0,h0max,rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (zeroCurvatureCount_le_card h0))
  obtain ⟨_,h,hmax,hn⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  refine ⟨h,hmax,fun g hg ↦ ?_⟩
  rw [hn]
  exact Finset.le_max' S _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (zeroCurvatureCount_le_card g)),g,hg,rfl⟩)

private theorem nonzeroCrossingCount_eq_zero_forces (α : Fin 4) (M : ℕ)
    (h : NoncompactGaugeConfig L) (hzero : nonzeroCrossingCount α M h = 0)
    (p : OrientedPlaquette L) (hc : crossingLabel α M p) :
    fieldStrength h p.2.1 p.2.2 p.1 = 0 := by
  classical
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hzero
    p (Finset.mem_univ p)
  by_contra hn
  simp [hc,hn] at hp

/-- The exact fold zero-count step, for a zero-maximal maximizer and
any one actual reflection cut. -/
private theorem zeroMaximizer_crossing (Z : NoncompactGaugeConfig L → ℝ)
    (hZnonneg : ∀ h, 0 ≤ Z h)
    (hZgauge : ∀ h χ, Z (h+gaugeGradient χ) = Z h)
    (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (hCS : ∀ h : NoncompactGaugeConfig L,
      (∀ p, AxisCrossingLink α M p → h p = 0) →
        Z h ^ 2 ≤ Z (reflectionFold α M true h) * Z (reflectionFold α M false h))
    (h : NoncompactGaugeConfig L) (hmax : IsGlobalMaximizer Z h)
    (hzeros : ∀ g, IsGlobalMaximizer Z g → zeroCurvatureCount g ≤ zeroCurvatureCount h)
    (p : OrientedPlaquette L) (hc : crossingLabel α M p) :
    fieldStrength h p.2.1 p.2.2 p.1 = 0 ∨ (∀ g, Z g = 0) := by
  by_cases hz : Z h = 0
  · right
    exact fun g ↦ le_antisymm (by simpa [hz] using hmax g) (hZnonneg g)
  · left
    let h' := h + gaugeGradient (boundaryGauge α M h)
    have heZ : Z h' = Z h := hZgauge h _
    have heCount : zeroCurvatureCount h' = zeroCurvatureCount h := zeroCurvatureCount_gauge h _
    have hCross (q) (hq : AxisCrossingLink α M q) : h' q = 0 :=
      boundaryGauge_kills_crossing α M hL hM h q hq
    have hineq := hCS h' hCross
    rw [heZ] at hineq
    have hA := hmax (reflectionFold α M true h')
    have hB := hmax (reflectionFold α M false h')
    have hp : 0 < Z h := lt_of_le_of_ne (hZnonneg h) (Ne.symm hz)
    have hAeq : Z (reflectionFold α M true h') = Z h := by
      apply le_antisymm hA
      by_contra! hlt
      have hprod := mul_le_mul_of_nonneg_left hB (hZnonneg (reflectionFold α M true h'))
      have hstrict := mul_lt_mul_of_pos_right hlt hp
      nlinarith
    have hBeq : Z (reflectionFold α M false h') = Z h := by
      apply le_antisymm hB
      rw [hAeq] at hineq
      nlinarith
    have hAcount := hzeros (reflectionFold α M true h') (fun g ↦ by rw [hAeq]; exact hmax g)
    have hBcount := hzeros (reflectionFold α M false h') (fun g ↦ by rw [hBeq]; exact hmax g)
    have hcount := reflectionFold_zeroCount α M hL hM h'
    rw [heCount] at hcount
    have hzero : nonzeroCrossingCount α M h' = 0 := by omega
    have hF := nonzeroCrossingCount_eq_zero_forces α M h' hzero p hc
    change fieldStrength (h + gaugeGradient (boundaryGauge α M h)) p.2.1 p.2.2 p.1 = 0 at hF
    rwa [fieldStrength_add_gradient] at hF

/-- The entire deterministic external-field maximum principle, for
the actual four-axis torus geometry. The analytic input is exactly
the reflected-fold inequality after erasing crossing external
links. -/
theorem shiftedPartition_maximum_domination (K : Fin 4 → ℕ) (hK : ∀ α, 1 ≤ K α)
    (hL : ∀ α, L α = 4 * K α)
    (Z : NoncompactGaugeConfig L → ℝ)
    (hZmax : ∃ h, ∀ g, Z g ≤ Z h)
    (hZnonneg : ∀ h, 0 ≤ Z h)
    (hZgauge : ∀ h χ, Z (h+gaugeGradient χ) = Z h)
    (hZharmonic : ∀ h c, Z (h+harmonicEmbedding L c) = Z h)
    (hZtranslate : ∀ a h, Z (translateRealLinks a h) = Z h)
    (hCS : ∀ α (h : NoncompactGaugeConfig L),
      (∀ p, AxisCrossingLink α (2*K α) p → h p = 0) →
        Z h^2 ≤ Z (reflectionFold α (2*K α) true h) * Z (reflectionFold α (2*K α) false h)) :
    ∀ g, Z g ≤ Z 0 := by
  obtain ⟨h,hmax,hzeros⟩ := exists_zeroMaximizer Z hZmax
  by_cases hz : Z h = 0
  · intro g
    exact le_trans (by simpa [hz] using hmax g) (hZnonneg 0)
  · have hflat (μ ν : Fin 4) (x : Site4D L) : fieldStrength h μ ν x = 0 := by
      let h' := translateRealLinks x h
      have heZ : Z h' = Z h := hZtranslate x h
      have heCount : zeroCurvatureCount h' = zeroCurvatureCount h := zeroCurvatureCount_translate x h
      have hhmax : IsGlobalMaximizer Z h' := fun g ↦ by rw [heZ]; exact hmax g
      have hhzero (g) (hg : IsGlobalMaximizer Z g) : zeroCurvatureCount g ≤ zeroCurvatureCount h' := by
        rw [heCount]; exact hzeros g hg
      have hL' : L μ = 2 * (2*K μ) := by rw [hL]; omega
      have hM : 2 ≤ 2*K μ := by have := hK μ; omega
      have hc : crossingLabel μ (2*K μ) ((0 : Site4D L),μ,ν) := by
        simp [crossingLabel,AxisCrossingPlaquette]
      rcases zeroMaximizer_crossing Z hZnonneg hZgauge μ (2*K μ) hL' hM
        (hCS μ) h' hhmax hhzero _ hc with hF | hzero
      · simpa [h',fieldStrength_translateRealLinks] using hF
      · exact (hz (hzero h)).elim
    have hflatEq := flat_eq_harmonic_add_gradient h hflat
    have hzero : Z h = Z 0 := by
      calc
        Z h = Z (harmonicEmbedding L (harmonicMean L h) +
            gaugeGradient (gaugePotential L h : Site4D L → ℝ)) := congrArg Z hflatEq
        _ = Z (harmonicEmbedding L (harmonicMean L h)) := hZgauge _ _
        _ = Z 0 := by simpa using hZharmonic 0 (harmonicMean L h)
    intro g
    rw [← hzero]
    exact hmax g

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
