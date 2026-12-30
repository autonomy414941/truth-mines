/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegularizedResidualBounds

/-! # Ordered thermodynamic and zero-regulator limits

The regulator is held fixed as all side lengths increase.  Only
after this limit is taken is the regulator sent to zero; no
requirement on the relative side lengths enters the argument.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def regularizedBrillouinKernel (δ : ℝ) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ)
    (q : Fin 4→ℝ) : ℝ :=
  (brillouinMomentumSq q/(δ+brillouinMomentumSq q))*
    brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q)

def regularizedMaxwellZ4Quadratic (δ : ℝ) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) : ℝ :=
  ((2*Real.pi)^4)⁻¹*∫ q in brillouinZone4D,regularizedBrillouinKernel δ supp c q

theorem regularizedBrillouinKernel_bound (δ : ℝ) (hδ : 0<δ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) (q : Fin 4→ℝ) :
    0≤regularizedBrillouinKernel δ supp c q ∧
      regularizedBrillouinKernel δ supp c q≤brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q) := by
  have h := brillouinMomentumSq_nonneg q
  have hp := add_pos_of_pos_of_nonneg hδ h
  have hn := brillouinProjectedQuadratic_nonneg q (antisymPlaquetteFourierZ4 supp c q)
  unfold regularizedBrillouinKernel
  refine ⟨mul_nonneg (div_nonneg h hp.le) hn,?_⟩
  exact mul_le_of_le_one_left hn ((div_le_one hp).mpr (by linarith))

theorem measurable_regularizedBrillouinKernel (δ : ℝ) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Measurable (regularizedBrillouinKernel δ supp c) := by
  unfold regularizedBrillouinKernel
  have h : Continuous brillouinMomentumSq := by unfold brillouinMomentumSq; fun_prop
  exact (h.measurable.div (measurable_const.add h.measurable)).mul (measurable_brillouinFreeKernel supp c)

theorem regularizedBrillouinKernel_grid (δ : ℝ) (hδ : 0<δ) (p : BrillouinGrid L)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    (δ+finiteMomentumSq (brillouinGridEquiv L p))⁻¹*
      ∑ ν : Fin 4,Complex.normSq (realLinkFourier (plaquetteLinkSource (torusPlaquetteTest supp c))
        (brillouinGridEquiv L p) ν)=
      regularizedBrillouinKernel δ supp c (brillouinGridPoint L p) := by
  let q := brillouinGridEquiv L p
  have hLam : brillouinMomentumSq (brillouinGridPoint L p)=finiteMomentumSq q := by
    unfold finiteMomentumSq
    rw [brillouinMomentumSq_eq_sum_normSq]
    dsimp only [q]
    simp_rw [brillouinGridWavehat]
  have hz (μ ν : Fin 4) :
      finiteAntisymPlaquetteFourier (torusPlaquetteTest supp c) q μ ν=
        antisymPlaquetteFourierZ4 supp c (brillouinGridPoint L p) μ ν := by
    unfold q
    rw [finiteAntisymPlaquetteFourier_torusPlaquetteTest,brillouinGridAntisym]
  unfold regularizedBrillouinKernel brillouinProjectedQuadratic
  rw [hLam]
  change (δ+finiteMomentumSq q)⁻¹*∑ ν : Fin 4,
    Complex.normSq (realLinkFourier (plaquetteLinkSource (torusPlaquetteTest supp c)) q ν)=_
  have hwave (μ : Fin 4) : finiteWavehat q μ=brillouinWavehat (brillouinGridPoint L p) μ :=
    brillouinGridWavehat L p μ
  simp_rw [plaquetteLinkSource_fourier,hz,hwave]
  by_cases hq : q=0
  · have hLam0 : finiteMomentumSq q=0 := by rw [hq,finiteMomentumSq_zero]
    -- The true plaquette source is zero at zero frequency.
    have hw (μ : Fin 4) : brillouinWavehat (brillouinGridPoint L p) μ=0 := by
      rw [← brillouinGridWavehat]
      change finiteWavehat q μ=0
      rw [hq,finiteWavehat_zero]
    simp [hLam0,hw]
  · have hp := finiteMomentumSq_pos q hq
    field_simp [hp.ne',(add_pos hδ hp).ne']

theorem regularizedSourceQuadratic_gridAverage (δ : ℝ) (hδ : 0<δ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    regularizedSourceQuadratic δ hδ (plaquetteLinkSource (torusPlaquetteTest (L := L) supp c))=
      (Fintype.card (BrillouinGrid L):ℝ)⁻¹*
        ∑ p : BrillouinGrid L,regularizedBrillouinKernel δ supp c (brillouinGridPoint L p) := by
  rw [regularizedSourceQuadratic_fourier,← Fintype.card_congr (brillouinGridEquiv L)]
  congr 1
  symm
  exact Fintype.sum_equiv (brillouinGridEquiv L) _ _ (fun p ↦ (regularizedBrillouinKernel_grid δ hδ p supp c).symm)

theorem regularizedSourceQuadratic_tendsto (L : ℕ→Fin 4→ℕ) [∀ n μ,NeZero (L n μ)]
    (hL : ∀ μ,Tendsto (fun n ↦ L n μ) atTop atTop) (δ : ℝ) (hδ : 0<δ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Tendsto (fun n ↦ regularizedSourceQuadratic δ hδ (plaquetteLinkSource (torusPlaquetteTest (L := L n) supp c))) atTop
      (𝓝 (regularizedMaxwellZ4Quadratic δ supp c)) := by
  let K := regularizedBrillouinKernel δ supp c
  let C : ℝ := ∑ ν : Fin 4,∑ μ : Fin 4,(∑ x∈supp,|c x μ ν-c x ν μ|)^2
  have hcont : ∀ᵐ q ∂volume.restrict brillouinHalfOpen,ContinuousAt K q := by
    have haz : ∀ᵐ q : Fin 4→ℝ ∂volume,q≠0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_brillouinHalfOpen,ae_restrict_of_ae haz] with q hq hn
    have hM : Continuous brillouinMomentumSq := by unfold brillouinMomentumSq; fun_prop
    exact (hM.continuousAt.div (continuousAt_const.add hM.continuousAt)
      (add_pos_of_pos_of_nonneg hδ (brillouinMomentumSq_nonneg q)).ne').mul
        (continuousAt_brillouinFreeKernel supp c hq hn)
  have hb (q : Fin 4→ℝ) : ‖K q‖≤C := by
    rw [Real.norm_eq_abs,abs_of_nonneg (regularizedBrillouinKernel_bound δ hδ supp c q).1]
    exact (regularizedBrillouinKernel_bound δ hδ supp c q).2.trans (brillouinFreeKernel_bounded supp c q)
  have ht := brillouinGridAverage_tendsto L hL K
    (measurable_regularizedBrillouinKernel δ supp c) C hb hcont
  exact ht.congr' (Eventually.of_forall fun n ↦ (regularizedSourceQuadratic_gridAverage (L := L n) δ hδ supp c).symm)

/-- Positive sequence of regulators, sufficient for the iterated limit. -/
def regulatorSequence (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem regulatorSequence_pos (n : ℕ) : 0<regulatorSequence n := by unfold regulatorSequence; positivity

theorem regularizedMaxwellZ4Quadratic_tendsto (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Tendsto (fun n ↦ regularizedMaxwellZ4Quadratic (regulatorSequence n) supp c) atTop
      (𝓝 (freeMaxwellZ4QuadraticForm supp c)) := by
  let C : ℝ := ∑ ν : Fin 4,∑ μ : Fin 4,(∑ x∈supp,|c x μ ν-c x ν μ|)^2
  have : IsFiniteMeasure (volume.restrict brillouinHalfOpen) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact brillouinHalfOpen_volume_lt_top⟩
  have ht : Tendsto (fun n ↦ ∫ q in brillouinHalfOpen,regularizedBrillouinKernel (regulatorSequence n) supp c q)
      atTop (𝓝 (∫ q in brillouinHalfOpen,brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    · intro n; exact (measurable_regularizedBrillouinKernel _ supp c).aestronglyMeasurable
    · exact integrable_const C
    · intro n
      exact Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (regularizedBrillouinKernel_bound _ (regulatorSequence_pos n) supp c q).1]
        exact (regularizedBrillouinKernel_bound _ (regulatorSequence_pos n) supp c q).2.trans
          (brillouinFreeKernel_bounded supp c q)
    · have haz : ∀ᵐ q : Fin 4→ℝ ∂volume,q≠0 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_brillouinHalfOpen,ae_restrict_of_ae haz] with q hq hn
      have hp := brillouinMomentumSq_pos_halfOpen hq hn
      have hd : Tendsto regulatorSequence atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hk : Tendsto (fun _ : ℕ ↦ brillouinMomentumSq q) atTop (𝓝 (brillouinMomentumSq q)) :=
        tendsto_const_nhds
      have h := (hk.div (hd.add hk)
        (show 0+brillouinMomentumSq q≠0 by simpa using hp.ne')).mul
        (tendsto_const_nhds (x := brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q)))
      simpa [regularizedBrillouinKernel,hp.ne'] using h
  have hh := tendsto_const_nhds (x := ((2*Real.pi)^4)⁻¹) |>.mul ht
  simp_rw [setIntegral_congr_set brillouinHalfOpen_ae_eq] at hh
  exact hh

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
