/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombReflectionConsequences

/-!
# Wilson and staggered physical Coulomb reflection inequalities

The common finite half-mode chart and the two independent
crossing-mode charts exist by positive definite finite-dimensional
spectral theory. The genuine periodic Wilson and staggered
determinants supply the exact block, Fourier and large-gauge
inputs to the already-proved reflection limit.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Both conclusions concern the original restricted Coulomb Haar
measure and actual model matrix, not the regulated measure. -/
def CoulombPhysicalReflectionProperty (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ : ℝ) (W : (Link4D L→ℂ)→ℂ) : Prop :=
  (∀ h : NoncompactGaugeConfig L, (∀ p, AxisCrossingLink α M p → h p=0) →
      ‖coulombShiftedFermionIntegral α M hL hM b c e₀ W h‖^2 ≤
        (coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M true h)).re *
        (coulombShiftedFermionIntegral α M hL hM b c e₀ W (reflectionFold α M false h)).re) ∧
    (∀ supp : Finset SiteZ4, ∀ Φ : PlaquetteConfigZ4→ℂ, IsPositiveHalfCylinderZ4 α supp Φ →
      (∀ x∈supp, x α<(M:ℤ)) →
        let J := ∫ B, Φ (torusPlaquetteConfigZ4 B.val)*
          star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 B.val))) *
          W (periodicLinks e₀ B.val) ∂coulombMaxwellMeasure α M hL hM b c e₀
        0≤J.re ∧ J.im=0)

theorem wilsonCoulombReflection (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (hSize : ∀ μ, 1<L μ) :
    ∃ (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
      (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)),
      ∀ e₀ : ℝ, 0<e₀ → ∀ (κ : ℝ) (N : ℕ),
        CoulombPhysicalReflectionProperty α M hL hM b c e₀ (fun U ↦ (wilsonLinkMatrix κ U).det^N) := by
  obtain ⟨a,b,ha,hQ⟩ := halfRawSquare_positive_modes (L := L) α M
  obtain ⟨ac,c,hac,hQc⟩ := crossingGradient_positive_modes (L := L) α
  refine ⟨b,c,?_⟩
  intro e₀ he κ N
  let W (U : Link4D L→ℂ) := (wilsonLinkMatrix κ U).det^N
  have hW : Continuous W := ((continuous_wilsonLinkMatrix κ).matrix_det).pow _
  obtain ⟨D,hD⟩ := unitLinkSpace_continuous_bound (fun U ↦ ‖W U‖) hW.norm
  have hD0 : 0≤D := (abs_nonneg _).trans (hD _ (periodicLinks_mem_unitLinkSpace e₀ (0:NoncompactGaugeConfig L)))
  refine coulombReflectionEstimates α M hL hM a ha b hQ ac hac c hQc e₀ he W hW D hD0
    (fun U hU ↦ (le_abs_self _).trans (hD _ hU)) ?_ ?_
    (wilsonPositiveBlock α M κ) (continuous_wilsonPositiveBlock α M κ)
    (wilsonPositiveBlock_congr_positive α M hL hM κ)
    N (2*κ) (wilsonFirstCut α M) (wilsonLeftEnabled α M) (wilsonRightEnabled α M)
    (fun i ↦ staggeredCrossLinear α M e₀ i.1) ?_
  · intro U
    have h := harmonicPolynomialSpace.pow_mem (wilsonHarmonicDet_mem α e₀ he κ U) N
    have heq : (fun θ ↦ W (transverseAngleLinks α e₀ U θ)) =
        (fun θ ↦ (wilsonLinkMatrix κ (transverseAngleLinks α e₀ U θ)).det)^N := by
      funext θ
      rw [Pi.pow_apply]
    rwa [heq]
  · intro U i θ
    unfold W
    rw [wilson_transverseAngleDet_period α e₀ he κ U i (hSize _)]
  · intro μ h hh F G
    exact wilsonPhysicalRegulated_eq α M hL hM c μ κ e₀ he h hh F G N

theorem staggeredCoulombReflection (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (hSize : ∀ μ, 1<L μ) (hEven : ∀ μ, 2∣L μ) :
    ∃ (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
      (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)),
      ∀ e₀ : ℝ, 0<e₀ → ∀ (m : ℝ) (N : ℕ),
        CoulombPhysicalReflectionProperty α M hL hM b c e₀ (fun U ↦ (staggeredLinkMatrix m U).det^N) := by
  obtain ⟨a,b,ha,hQ⟩ := halfRawSquare_positive_modes (L := L) α M
  obtain ⟨ac,c,hac,hQc⟩ := crossingGradient_positive_modes (L := L) α
  refine ⟨b,c,?_⟩
  intro e₀ he m N
  let W (U : Link4D L→ℂ) := (staggeredLinkMatrix m U).det^N
  have hW : Continuous W := ((continuous_staggeredLinkMatrix m).matrix_det).pow _
  obtain ⟨D,hD⟩ := unitLinkSpace_continuous_bound (fun U ↦ ‖W U‖) hW.norm
  have hD0 : 0≤D := (abs_nonneg _).trans (hD _ (periodicLinks_mem_unitLinkSpace e₀ (0:NoncompactGaugeConfig L)))
  refine coulombReflectionEstimates α M hL hM a ha b hQ ac hac c hQc e₀ he W hW D hD0
    (fun U hU ↦ (le_abs_self _).trans (hD _ hU)) ?_ ?_
    (staggeredPositiveBlock α M m) (continuous_staggeredPositiveBlock α M m)
    (staggeredPositiveBlock_congr_positive α M hL hM m)
    N (1/2) (staggeredFirstCut α M) (staggeredCrossEnabled α M) (staggeredCrossEnabled α M)
    (fun i ↦ staggeredCrossLinear α M e₀ i) ?_
  · intro U
    have h := harmonicPolynomialSpace.pow_mem (staggeredHarmonicDet_mem α e₀ he m U) N
    have heq : (fun θ ↦ W (transverseAngleLinks α e₀ U θ)) =
        (fun θ ↦ (staggeredLinkMatrix m (transverseAngleLinks α e₀ U θ)).det)^N := by
      funext θ
      rw [Pi.pow_apply]
    rwa [heq]
  · intro U i θ
    unfold W
    rw [staggered_transverseAngleDet_period α e₀ he m U i (hSize _)]
  · intro μ h hh F G
    exact staggeredPhysicalRegulated_eq hEven α M hL hM c μ m e₀ he h hh F G N

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
