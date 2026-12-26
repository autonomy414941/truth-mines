/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WhittakerUnfolding

/-! # Genuine measurable folding on the rational mirabolic tiles -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical BigOperators NNReal ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 800000 in
/-- Folding a jointly measurable integrand over the rational mirabolic
tiles. This is the common measure identity for both fixed and
row-dependent Schwartz--Bruhat tests. -/
theorem integral_tsum_mirabolicDomain
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (F : normOneGL (n+1) K→Idele K→ℂ)
    (hFm : Measurable (Function.uncurry F))
    (hfin : (∫⁻ g in exactDomain (rationalNormOneGL (n+1) K).range,∫⁻ t,
      ∑' c : GeneralLinearGroup (Fin (n+1)) K ⧸ mirabolicSubgroup (n+1) K,
        ‖F (rationalNormOneGL (n+1) K c.out⁻¹*g) t‖ₑ
      ∂Idele.classSlice K ∂μ)<⊤) :
    (∫ g in exactDomain (rationalNormOneGL (n+1) K).range,∫ t,
      ∑' c : GeneralLinearGroup (Fin (n+1)) K ⧸ mirabolicSubgroup (n+1) K,
        F (rationalNormOneGL (n+1) K c.out⁻¹*g) t
      ∂Idele.classSlice K ∂μ) =
    ∫ t,∫ g in mirabolicDomain n K,F g t ∂μ ∂Idele.classSlice K := by
  let N := n+1
  let Γ := (rationalNormOneGL N K).range
  let D := exactDomain Γ
  let C := GeneralLinearGroup (Fin N) K ⧸ mirabolicSubgroup N K
  let : MeasurableSpace C := ⊤
  have : DiscreteMeasurableSpace C := ⟨fun _=>trivial⟩
  have : Countable (Fin N→K) :=
    (principalEquivVec (Fin N) K).countable_iff.mpr (principalVec_countable (Fin N) K)
  have : Countable C := (mirabolicCosetEquivNonzeroRow n K).countable_iff.mpr Subtype.countable
  have hF_meas (c : C) : Measurable (Function.uncurry fun g t=>
      F (rationalNormOneGL N K c.out⁻¹*g) t) :=
    hFm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  -- Step 2: Swap `∫ g`, `∫ t`, and `∑' c` using Tonelli/Fubini on the finite triple integral.
  let ν := μ.restrict D
  let σ := Idele.classSlice K
  have hcount_eq {f : C → ℂ} (hf : Integrable f Measure.count) :
      ∫ c : C, f c ∂Measure.count = ∑' c : C, f c := by
    rw [integral_countable hf]
    simp [Measure.real]
  let G (q : normOneGL N K × Idele K) : ℝ≥0∞ :=
    ∑' c : C, ‖F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2‖ₑ
  have hG_meas : Measurable G := Measurable.tsum fun c => (hF_meas c).enorm
  have hsum_int : Integrable (fun p : (normOneGL N K × Idele K) × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1.1) p.1.2) ((ν.prod σ).prod Measure.count) := by
    refine ⟨?_, ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      have hpair : ∀ c : C, Measurable (fun q : normOneGL N K × Idele K =>
          F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2) := hF_meas
      intro s hs'
      have : ((fun p : (normOneGL N K × Idele K) × C =>
          F (rationalNormOneGL N K p.2.out⁻¹ * p.1.1) p.1.2) ⁻¹' s) =
          ⋃ c : C, ((fun q => F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2) ⁻¹' s) ×ˢ {c} := by
        ext ⟨q, c⟩; simp
      rw [this]
      exact MeasurableSet.iUnion fun c => (hpair c hs').prod (measurableSet_singleton c)
    · rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ (by
        refine Measurable.aemeasurable ?_
        intro s hs'
        have : ((fun p : (normOneGL N K × Idele K) × C =>
            ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1.1) p.1.2‖ₑ) ⁻¹' s) =
            ⋃ c : C, ((fun q => ‖F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2‖ₑ) ⁻¹' s) ×ˢ {c} := by
          ext ⟨q, c⟩; simp
        rw [this]
        exact MeasurableSet.iUnion fun c => ((hF_meas c).enorm hs').prod (measurableSet_singleton c))]
      simp_rw [lintegral_count]
      change (∫⁻ q, G q ∂ν.prod σ) < ⊤
      rw [lintegral_prod G hG_meas.aemeasurable]
      exact hfin
  -- Swap `((ν.prod σ).prod count)` -> `σ.prod (count.prod ν)`
  have h1 : (∫ g, ∫ t, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂σ ∂ν) =
      ∫ t, ∫ g, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν ∂σ := by
    have hprod_int : Integrable (fun q : normOneGL N K × Idele K =>
        ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * q.1) q.2) (ν.prod σ) := by
      refine hsum_int.integral_prod_left.congr ?_
      filter_upwards [hsum_int.prod_right_ae] with q hq
      exact hcount_eq hq
    have h1a := (integral_prod _ hprod_int).symm
    have h1b := (integral_prod_symm _ hprod_int)
    exact h1a.trans h1b
  rw [h1]
  -- Swap `∫ g, ∑' c` -> `∑' c, ∫ g` for a.e. `t`, then fold over `mirabolicDomain n K`.
  have hae_t : ∀ᵐ t ∂σ, Integrable (fun p : normOneGL N K × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) (ν.prod Measure.count) := by
    have hlt_t : (∫⁻ t, ∫⁻ g, G (g, t) ∂ν ∂σ) < ⊤ := by
      rw [← lintegral_prod_symm G hG_meas.aemeasurable, lintegral_prod G hG_meas.aemeasurable]
      exact hfin
    filter_upwards [ae_lt_top (hG_meas.lintegral_prod_left') hlt_t.ne] with t ht
    refine ⟨?_, ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      intro s hs'
      have : ((fun p : normOneGL N K × C =>
          F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) ⁻¹' s) =
          ⋃ c : C, ((fun g => F (rationalNormOneGL N K c.out⁻¹ * g) t) ⁻¹' s) ×ˢ {c} := by
        ext ⟨g, c⟩; simp
      rw [this]
      exact MeasurableSet.iUnion fun c =>
        (((hF_meas c).comp (measurable_id.prodMk measurable_const)) hs').prod (measurableSet_singleton c)
    · rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ (Measurable.aemeasurable (by
        intro s hs'
        have : ((fun p : normOneGL N K × C =>
            ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t‖ₑ) ⁻¹' s) =
            ⋃ c : C, ((fun g => ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ) ⁻¹' s) ×ˢ {c} := by
          ext ⟨g, c⟩; simp
        rw [this]
        exact MeasurableSet.iUnion fun c =>
          (((hF_meas c).comp (measurable_id.prodMk measurable_const)).enorm hs').prod
            (measurableSet_singleton c)))]
      simpa only [lintegral_count] using ht
  apply integral_congr_ae
  filter_upwards [hae_t] with t ht
  have hswap_c : (∫ g, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν) =
      ∑' c : C, ∫ g, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν := by
    have hL := integral_prod (fun p : normOneGL N K × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) ht
    have hR := integral_prod_symm (fun p : normOneGL N K × C =>
      F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t) ht
    have hL' : (∫ g, ∫ c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂Measure.count ∂ν) =
        ∫ g, ∑' c : C, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ht.prod_right_ae] with g hg
      exact hcount_eq hg
    have hR' : (∫ c : C, ∫ g, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν ∂Measure.count) =
        ∑' c : C, ∫ g, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂ν :=
      hcount_eq ht.integral_prod_right
    exact hL'.symm.trans ((hL.symm.trans hR).trans hR')
  rw [hswap_c]
  have hInt_dom : IntegrableOn (fun g : normOneGL N K => F g t) (mirabolicDomain n K) μ := by
    have hmeas_g : Measurable (fun g : normOneGL N K => F g t) :=
      hFm.comp (measurable_id.prodMk measurable_const)
    refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_mirabolicDomain_eq_tsum μ hmeas_g.enorm]
    have hmeas_Ft : Measurable (fun p : normOneGL N K × C =>
        ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t‖ₑ) := by
      intro s hs'
      have heq_pre : ((fun p : normOneGL N K × C =>
          ‖F (rationalNormOneGL N K p.2.out⁻¹ * p.1) t‖ₑ) ⁻¹' s) =
          ⋃ c : C, ((fun g => ‖F (rationalNormOneGL N K c.out⁻¹ * g) t‖ₑ) ⁻¹' s) ×ˢ {c} := by
        ext ⟨g, c⟩; simp
      rw [heq_pre]
      exact MeasurableSet.iUnion fun c =>
        (((hF_meas c).comp (measurable_id.prodMk measurable_const)).enorm hs').prod
          (measurableSet_singleton c)
    have h := ht.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hmeas_Ft.aemeasurable] at h
    simpa only [lintegral_count] using h
  have hfold : (∑' c : C, ∫ g in D, F (rationalNormOneGL N K c.out⁻¹ * g) t ∂μ) =
      ∫ g in mirabolicDomain n K, F g t ∂μ := by
    have hmeas (c : C) :
        MeasurableSet ((fun g : normOneGL N K => rationalNormOneGL N K c.out⁻¹ * g) '' D) :=
      (MeasurableEquiv.mulLeft _).measurableSet_image.mpr (measurableSet_exactDomain _)
    rw [mirabolicDomain, integral_iUnion hmeas (pairwise_disjoint_mirabolicDomain_tiles n K) hInt_dom]
    apply tsum_congr
    intro c
    let γ : normOneGL N K := rationalNormOneGL N K c.out⁻¹
    have hmp : MeasurePreserving (fun g : normOneGL N K => γ * g) μ μ :=
      measurePreserving_mul_left μ γ
    have hemb := (MeasurableEquiv.mulLeft γ).measurableEmbedding
    rw [← integral_indicator (measurableSet_exactDomain _),
      ← integral_indicator (hmeas c),
      ← hmp.integral_comp hemb (((fun g => γ * g) '' D).indicator (fun g => F g t))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only
    by_cases hg : g ∈ D
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (Set.mem_image_of_mem (fun g => γ * g) hg)]
    · have hni : γ * g ∉ (fun g => γ * g) '' D := by
        rintro ⟨g', hg', heq⟩
        exact hg ((mul_left_cancel heq) ▸ hg')
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hni]
  rw [hfold]

/-- The same absolute rational-sum hypothesis gives the actual
product-measure integrability on the rational mirabolic domain. -/
theorem integrable_mirabolicDomain_prod_of_rational_sum
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (F : normOneGL (n+1) K→Idele K→ℂ)
    (hFm : Measurable (Function.uncurry F))
    (hfin : (∫⁻ g in exactDomain (rationalNormOneGL (n+1) K).range,∫⁻ t,
      ∑' c : GeneralLinearGroup (Fin (n+1)) K ⧸ mirabolicSubgroup (n+1) K,
        ‖F (rationalNormOneGL (n+1) K c.out⁻¹*g) t‖ₑ
      ∂Idele.classSlice K ∂μ)<⊤) :
    Integrable (Function.uncurry F) ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)) := by
  let N := n+1
  let C := GeneralLinearGroup (Fin N) K ⧸ mirabolicSubgroup N K
  have : Countable (Fin N→K) :=
    (principalEquivVec (Fin N) K).countable_iff.mpr (principalVec_countable (Fin N) K)
  have : Countable C := (mirabolicCosetEquivNonzeroRow n K).countable_iff.mpr Subtype.countable
  let Q (p : normOneGL N K×Idele K) : ℝ≥0∞ :=
    ∑' c : C,‖F (rationalNormOneGL N K c.out⁻¹*p.1) p.2‖ₑ
  have hm (c : C) : Measurable (fun p : normOneGL N K×Idele K=>
      ‖F (rationalNormOneGL N K c.out⁻¹*p.1) p.2‖ₑ) :=
    (hFm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).enorm
  have hQ : Measurable Q := Measurable.tsum hm
  let ν := μ.restrict (exactDomain (rationalNormOneGL N K).range)
  let σ := Idele.classSlice K
  have hEq (t : Idele K) :
      (∫⁻ g in mirabolicDomain n K,‖F g t‖ₑ ∂μ)=∫⁻ g,Q (g,t) ∂ν := by
    have hFt : Measurable (fun g : normOneGL N K=>‖F g t‖ₑ) :=
      (hFm.comp (measurable_id.prodMk measurable_const)).enorm
    rw [lintegral_mirabolicDomain_eq_tsum μ hFt]
    change _ = ∫⁻ g,∑' c : C,‖F (rationalNormOneGL N K c.out⁻¹*g) t‖ₑ ∂ν
    exact (lintegral_tsum (fun c=>((hm c).comp (measurable_id.prodMk (measurable_const (a:=t)))).aemeasurable)).symm
  refine ⟨hFm.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_prod_symm _ hFm.enorm.aemeasurable]
  change (∫⁻ t,∫⁻ g in mirabolicDomain n K,‖F g t‖ₑ ∂μ ∂σ)<⊤
  simp_rw [hEq]
  rw [←lintegral_prod_symm Q hQ.aemeasurable,lintegral_prod Q hQ.aemeasurable]
  exact hfin

end TruthMines.Core.NumberTheory.Automorphic.Global
end
