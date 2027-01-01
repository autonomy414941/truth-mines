/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalHarmonicShift
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonStaggeredCoulombReflection

/-!
# Transport of physical link reflection to the original boundary convention

The complex integral with the actual antiperiodic temporal fermion
weight is precisely a positive multiple of the periodic Coulomb
integral. A half-holonomy translation is made inside the genuine
harmonic fundamental domain; neither a periodic-boundary physical
model nor a distributional gauge-fixing measure is substituted.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem harmonicAngleShift_eq_embedding (i : Fin 4) (e₀ θ : ℝ) :
    harmonicAngleShift (L := L) i e₀ θ =
      harmonicEmbedding L (harmonicCoordShift i (θ/(e₀*(L i:ℝ)))) := by
  funext p
  rfl

/-- The multiplicative constant is independent of the observable
and external field. The hypotheses express only its actual gauge
and harmonic invariance, as satisfied by plaquette observables. -/
theorem originalAntiperiodic_coulombIntegral
    (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hSize : ∀ i, 1<L i) :
    ∃ k : ℝ, 0<k ∧ ∀ (W : (Link4D L→ℂ)→ℂ), Continuous W →
      (∀ u U, (∀ x, star (u x)*u x=1) → W (sitePhaseLinks u U)=W U) →
      ∀ (D : ℝ), 0≤D → (∀ U∈unitLinkSpace L, ‖W U‖≤D) →
      ∀ (h : NoncompactGaugeConfig L) (O : NoncompactGaugeConfig L→ℂ),
      Continuous O → ∀ C : ℝ, 0≤C → (∀ A, ‖O A‖≤C) →
      (∀ A χ, O (A+gaugeGradient χ)=O A) →
      (∀ A d, O (A+harmonicEmbedding L d)=O A) →
      (∫ A, O A*W (antiperiodicLinks e₀ (A+h)) ∂originalMaxwellMeasure e₀ ξ) =
        (k:ℂ)*∫ B, O B.val*W (periodicLinks e₀ (B.val+h))
          ∂coulombMaxwellMeasure α M hL hM b c e₀ := by
  obtain ⟨k,hk,hint⟩ := originalMaxwellMeasure_coulombIntegral α M hL hM b c e₀ ξ he hξ
  refine ⟨k,hk,?_⟩
  intro W hW hphase D hD hbound h O hO C hC hOb hgrad hharm
  let F (A : NoncompactGaugeConfig L) := O A*W (periodicLinks e₀ (A+h))
  have hF : Continuous F :=
    hO.mul (hW.comp ((continuous_periodicLinks e₀).comp (continuous_id.add continuous_const)))
  have hFb (A : NoncompactGaugeConfig L) : ‖F A‖≤C*D := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul (hOb A) (hbound _ (periodicLinks_mem_unitLinkSpace e₀ _)) (norm_nonneg _) hC
  have hFg (A : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
      F (A+gaugeGradient χ)=F A := by
    unfold F
    rw [hgrad,show A+gaugeGradient χ+h=(A+h)+gaugeGradient χ by abel,
      periodicLinks_gradient,hphase _ _ (siteGaugePhase_star_mul _ _)]
  have hFp (i : Fin 4) (A : NoncompactGaugeConfig L) :
      F (A+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ)))))=F A := by
    unfold F
    rw [hharm,show A+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ))))+h =
      (A+h)+harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ)))) by abel,
      ← harmonicAngleShift_eq_embedding,← periodicLinks_fullPeriod i (hSize i) e₀ he.ne',
      hphase _ _ (axisSitePhase_unit i _)]
  let d := harmonicCoordShift (0 : Fin 4) (Real.pi/(e₀*(L 0:ℝ)))
  have hAP (A : NoncompactGaugeConfig L) :
      O A*W (antiperiodicLinks e₀ (A+h))=F (A+harmonicEmbedding L d) := by
    unfold F
    rw [hharm,show A+harmonicEmbedding L d+h=(A+h)+harmonicEmbedding L d by abel]
    change _ = O A*W (periodicLinks e₀ ((A+h)+harmonicEmbedding L
      (harmonicCoordShift 0 (Real.pi/(e₀*(L 0:ℝ))))))
    rw [← harmonicAngleShift_eq_embedding,← antiperiodicLinks_halfPeriod (hSize 0) e₀ he.ne',
      hphase _ _ (axisSitePhase_unit 0 _)]
  simp_rw [hAP]
  rw [originalMaxwell_harmonicShift_integral e₀ ξ he hξ F hF (C*D) hFb hFp d]
  exact hint F hF (C*D) hFb hFg

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
