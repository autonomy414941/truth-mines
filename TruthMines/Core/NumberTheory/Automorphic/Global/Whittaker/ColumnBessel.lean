/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnParseval
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.PartialPeriodSymmetry

/-! # Compact-column nonzero-frequency Bessel inequality in the genuine Whittaker expansion. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set NumberField _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]

private theorem columnWhittakerPeriod_mirabolic_energy_group (hrn : r+1<n)
    {φ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    (g : AdelicGL n K) :
    let S := ∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
      ‖columnWhittakerPeriod (r+1) φ (columnRationalMover hrn c.out⁻¹*g)‖ₑ^2
    let I := ∫⁻ u in PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K,
      ‖columnWhittakerPeriod (r+2) φ (u.val*g)‖ₑ^2
        ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K
    S ≤ I ∧ (columnFourier hrn φ g 0 = 0 → S = I) := by
  let V:=Fin (r+1)→K
  let D:=normalizedVectorDomain (Fin (r+1)) K
  let μ:=dxVec (Fin (r+1)) K
  let : IsAddHaarMeasure μ := by dsimp [μ,dxVec]; infer_instance
  let f:=columnSlice hrn φ g
  let c:=columnFourier hrn φ g
  have hf : Continuous f:=continuous_columnSlice hrn hφc g
  obtain ⟨hs,hp⟩:=columnFourier_parseval hrn hφc hφc hφ hφ g
  change Summable (fun a : V=>‖c a‖*‖c a‖) at hs
  change HasSum (fun a : V=>c a*starRingEnd ℂ (c a))
    (∫ x in D,f x*starRingEnd ℂ (f x) ∂μ) at hp
  have hs' : Summable (fun a : V=>‖c a‖^2) := by simpa only [pow_two] using hs
  have hPairInt : IntegrableOn (fun x=>f x*starRingEnd ℂ (f x)) D μ := by
    obtain ⟨C,hC,hDC⟩:=normalizedVectorDomain_subset_compact (J:=Fin (r+1)) (K:=K)
    exact ((hf.mul (continuous_star.comp hf)).continuousOn.integrableOn_compact hC).mono_set hDC
  have hNormInt : IntegrableOn (fun x=>‖f x‖^2) D μ := by
    have hi:=Complex.reCLM.integrable_comp hPairInt
    simpa only [Function.comp_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,Complex.reCLM_apply,IntegrableOn] using hi
  have hReal : (∑' a : V,‖c a‖^2)=∫ x in D,‖f x‖^2 ∂μ := by
    have he:=congrArg Complex.re hp.tsum_eq
    rw [Complex.re_tsum hp.summable] at he
    have hh := integral_re hPairInt
    simp only [RCLike.re_eq_complex_re] at hh
    rw [←hh] at he
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re] using he
  have hFull : (∑' a : V,‖c a‖ₑ^2)=∫⁻ x in D,‖f x‖ₑ^2 ∂μ := by
    simp_rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs',hReal,
      ofReal_integral_eq_lintegral_ofReal hNormInt (.of_forall fun _=>sq_nonneg _)]
  let e:=mirabolicCosetEquivNonzeroRow r K
  let i:=fun q=> (e q).val
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hOrbit :
      (∑' q : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        ‖columnWhittakerPeriod (r+1) φ (columnRationalMover hrn q.out⁻¹*g)‖ₑ^2) =
      ∑' q : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,‖c (i q)‖ₑ^2 := by
    apply tsum_congr
    intro q
    rw [show c (i q)=_ from columnFourier_eq_mirabolicCoset hrn hφc hφ g q]
  have hGroup : (∑' a : V,‖c a‖ₑ^2) =
      ∫⁻ u in PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K,
        ‖columnWhittakerPeriod (r+2) φ (u.val*g)‖ₑ^2
          ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K := by
    rw [hFull]
    let w:=columnVectorHomeomorph (K:=K) hrn
    let B:=exists_compact_exact_adele_domain K |>.choose
    have hE := (measurePreserving_columnVectorHomeomorph (K:=K) hrn).restrict_image_emb
      w.toMeasurableEquiv.measurableEmbedding (Set.pi Set.univ (fun _ : Fin (r+1)=>B))
    rw [show PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K=
      w '' (Set.pi Set.univ (fun _ : Fin (r+1)=>B)) from (columnVectorHomeomorph_image_domain hrn B).symm]
    have hm : Measurable (fun u : (singleColumn n (r+1)).grp (Adele K)=>
        ‖columnWhittakerPeriod (r+2) φ (u.val*g)‖ₑ^2) :=
      (((continuous_columnWhittakerPeriod (r+2) hφc).comp
        (continuous_subtype_val.mul continuous_const)).measurable.enorm).pow_const 2
    exact hE.lintegral_comp hm
  constructor
  · calc
      _ = _ := hOrbit
      _ ≤ ∑' a : V,‖c a‖ₑ^2 :=
        ENNReal.tsum_comp_le_tsum_of_injective hi (fun a : V=>‖c a‖ₑ^2)
      _ = _ := hGroup
  · intro hzero
    have hsupp : Function.support (fun a : V=>‖c a‖ₑ^2) ⊆ range i := by
      intro a ha
      have ha0 : a≠0 := by
        intro he
        subst a
        exact ha (by change ‖columnFourier hrn φ g 0‖ₑ^2 = 0; simp [hzero])
      exact ⟨e.symm ⟨a,ha0⟩,by simp [i]⟩
    calc
      _ = _ := hOrbit
      _ = ∑' a : V,‖c a‖ₑ^2 := by
        symm
        rw [←tsum_subtype_eq_of_support_subset hsupp]
        exact ((Equiv.ofInjective i hi).tsum_eq (fun x=>‖c x.val‖ₑ^2)).symm
      _ = _ := hGroup

/-- Bessel inequality for the actual nonzero rational mirabolic orbit
of a compact column. No cuspidality hypothesis is used: the zero
frequency is dropped, not assumed to vanish. -/
theorem columnWhittakerPeriod_mirabolic_bessel_group (hrn : r+1<n)
    {φ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    (g : AdelicGL n K) :
    (∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
      ‖columnWhittakerPeriod (r+1) φ (columnRationalMover hrn c.out⁻¹*g)‖ₑ^2) ≤
    ∫⁻ u in PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K,
      ‖columnWhittakerPeriod (r+2) φ (u.val*g)‖ₑ^2
        ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K :=
  (columnWhittakerPeriod_mirabolic_energy_group hrn hφc hφ g).1

/-- Exact diagonal compact-column Parseval for a genuine cusp form,
using the same nonnegative energy and rational nonzero orbit as Bessel. -/
theorem columnWhittakerPeriod_mirabolic_diagonal_parseval_group (hrn : r+1<n)
    {φ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (g : AdelicGL n K) :
    (∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
      ‖columnWhittakerPeriod (r+1) φ (columnRationalMover hrn c.out⁻¹*g)‖ₑ^2) =
    ∫⁻ u in PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K,
      ‖columnWhittakerPeriod (r+2) φ (u.val*g)‖ₑ^2
        ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K :=
  (columnWhittakerPeriod_mirabolic_energy_group hrn hφ.continuous hφ.left_invariant g).2
    (columnFourier_zero hrn (by omega) hφ g)

end TruthMines.Core.NumberTheory.Automorphic.Global
end
