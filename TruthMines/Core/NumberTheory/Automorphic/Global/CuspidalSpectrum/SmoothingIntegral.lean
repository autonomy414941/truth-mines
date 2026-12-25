/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.SmoothingKernel
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.IwasawaHaar
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RapidInput

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
local notation "N" => Pattern.grp (Pattern.full (r+1)) (Adele K)
local notation "D" => normOneTorus (r+1) K
local notation "L" => compactNormOne (r+1) K
local notation "G" => normOneGL (r+1) K
local notation "Q" => (D×N)×L
local notation "μN" => adelicHaar (Pattern.full (r+1)) K
local instance : SecondCountableTopology N := (homeomorphCoords (Pattern.full (r+1)) K).secondCountableTopology
local instance : SecondCountableTopology L := Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance : SecondCountableTopology D := Topology.IsEmbedding.subtypeVal.secondCountableTopology

set_option maxHeartbeats 1000000 in
/-- Integrating a pointwise corrected-period bound over Iwasawa factors
gives the corresponding bound by the true ambient integral on a compact
slice. This uses actual rational cusp cancellation and the exact positive
Haar weight, not an absolute-value periodization in place of cancellation. -/
theorem cuspConvolution_enorm_le_slice
    (μ : Measure G) [μ.IsHaarMeasure] (μD : Measure D) [SigmaFinite μD]
    (μL : Measure L) [SigmaFinite μL] {c : ℝ≥0∞} (hc : c≠0) (hct : c≠⊤)
    (hμ : μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL))
    (T : RestrictedGLTest (r+1) K) {φ : AdelicGL (r+1) K→ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ) (g : G)
    (b : Fin (r+1)→ℕ) (hproper : IsProperParabolicBlockFn b)
    (A : Set D) {C : Set G} (hC : IsCompact C) (R : ℝ≥0∞)
    (hcover : ∀ t∈A,∀ u∈blockRationalDomain b hproper.1,∀ k : L,
      iwasawaCoordinates ((t,u),k)∈C)
    (hbound : ∀ (t : D) (k : L),∀ u∈blockRationalDomain b hproper.1,
      let F := cuspKernelSlice T g.val t k.val.val
      ‖unipotentPeriod (Pattern.full (r+1)) F u-radicalPeriodAverage b hproper.1 F u‖ₑ≤
        if t∈A then R else 0) :
    ‖cuspConvolution μ T φ g.val‖ₑ ≤ R * ∫⁻ h in C,‖φ h.val‖ₑ ∂μ := by
  let f (h : G) := T.eval (g.val⁻¹*h.val)*φ h.val
  have hf : Continuous f :=
    (T.continuous.comp (continuous_const.mul continuous_subtype_val)).mul
      (hφ.continuous.comp continuous_subtype_val)
  have hi : Integrable f μ := by
    have hi₀ := (measurePreserving_mul_left μ g⁻¹).integrable_comp_of_integrable
      (integrable_cuspConvolution μ T hφ.continuous g.val)
    simpa only [Function.comp_def,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,one_mul] using hi₀
  let P (z : Q) := (iwasawaWeight z).toReal • f (iwasawaCoordinates z)
  let J (t : D) (k : L) := ∫ u : N,f (iwasawaCoordinates ((t,u),k)) ∂μN
  have hP : Integrable P (iwasawaBase μD μL) :=
    iwasawa_integrable μ μD μL hc hct hμ hf hi
  have hI : (∫ z,P z ∂iwasawaBase μD μL)=
      ∫ k : L,∫ t : D,(borelWeight t.val).toReal • J t k ∂μD ∂μL := by
    change Integrable P ((μD.prod μN).prod μL) at hP
    change (∫ z,P z ∂((μD.prod μN).prod μL))=_
    rw [integral_prod_symm P hP]
    apply integral_congr_ae
    filter_upwards [hP.prod_left_ae] with k hk
    rw [integral_prod _ hk]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t=>by
      change (∫ u,(borelWeight t.val).toReal • f (iwasawaCoordinates ((t,u),k)) ∂μN)=_
      rw [integral_smul]
  let F₀ (h : G) := C.indicator (fun h : G=>‖φ h.val‖ₑ) h
  have hF₀ : Measurable F₀ := (hφ.continuous.comp continuous_subtype_val).enorm.measurable.indicator hC.measurableSet
  let V (z : Q) := R*(iwasawaWeight z*F₀ (iwasawaCoordinates z))
  have hV : Measurable V := measurable_const.mul
    (measurable_iwasawaWeight.mul (hF₀.comp continuous_iwasawaCoordinates.measurable))
  have hJ (t : D) (k : L) :
      borelWeight t.val*‖J t k‖ₑ ≤ ∫⁻ u,V ((t,u),k) ∂μN := by
    let F := cuspKernelSlice T g.val t k.val.val
    let p := Pattern.full (r+1)
    let B₀ := blockRationalDomain (K:=K) b hproper.1
    let A₀ (u : N) := unipotentPeriod p F u-radicalPeriodAverage b hproper.1 F u
    have hFc := cuspKernelSlice_continuous T g.val t k.val.val
    have hFs := cuspKernelSlice_compact T g.val t k.val.val
    let g' := ideleDiag t.val*(k.val.val)⁻¹
    have heq (u : N) : f (iwasawaCoordinates ((t,u),k))=F u*φ (u.val*g') := by
      simp only [f,iwasawaCoordinates,borelElement_val,Subgroup.coe_mul,Subgroup.coe_inv,F,cuspKernelSlice,g']
      simp only [mul_assoc]
    have hEq : J t k=∫ u in B₀,A₀ u*φ (u.val*g') ∂μN := by
      unfold J
      simp_rw [heq]
      exact cusp_unipotent_unfold_corrected b hproper.1 hφ hproper hFc hFs g'
    have hA₀ : Continuous A₀ := (continuous_unipotentPeriod p hFc hFs).sub
      (continuous_radicalPeriodAverage b hproper.1 hFc hFs)
    let Z (u : N) := ‖A₀ u*φ (u.val*g')‖ₑ
    have hZ : Measurable Z :=
      (hA₀.mul (hφ.continuous.comp (continuous_subtype_val.mul continuous_const))).enorm.measurable
    calc
      _ ≤ borelWeight t.val*∫⁻ u in B₀,Z u ∂μN := by
        gcongr
        rw [hEq]
        exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ u in B₀,borelWeight t.val*Z u ∂μN := (lintegral_const_mul _ hZ).symm
      _ ≤ ∫⁻ u in B₀,V ((t,u),k) ∂μN := by
        apply setLIntegral_mono' (measurableSet_blockRationalDomain b hproper.1)
        intro u hu
        have hz := hbound t k u hu
        change ‖A₀ u‖ₑ≤_ at hz
        by_cases ht : t∈A
        · rw [ite_eq_left ht] at hz
          have hCu := hcover t ht u hu k
          change borelWeight t.val*‖A₀ u*φ (u.val*g')‖ₑ≤
            R*(borelWeight t.val*C.indicator (fun h : G=>‖φ h.val‖ₑ) (iwasawaCoordinates ((t,u),k)))
          rw [indicator_of_mem hCu,enorm_mul]
          have hg' : (iwasawaCoordinates ((t,u),k)).val=u.val*g' := by
            simp [iwasawaCoordinates,borelElement_val,g',mul_assoc]
          rw [hg']
          calc
            _ ≤ borelWeight t.val*(R*‖φ (u.val*g')‖ₑ) := by gcongr
            _ = _ := by ac_rfl
        · rw [ite_eq_right ht] at hz
          have hz' : ‖A₀ u‖ₑ=0 := le_antisymm hz bot_le
          change borelWeight t.val*‖A₀ u*φ (u.val*g')‖ₑ≤_
          rw [enorm_mul,hz',zero_mul,mul_zero]
          exact bot_le
      _ ≤ _ := by simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ:=μN) (f:=fun u=>V ((t,u),k)) (subset_univ B₀))
  have houter : cuspConvolution μ T φ g.val =
      c.toReal • ∫ k : L,∫ t : D,(borelWeight t.val).toReal • J t k ∂μD ∂μL := by
    rw [cuspConvolution_kernel,iwasawa_integral μ μD μL hc hct hμ hf]
    exact congrArg (c.toReal • ·) hI
  have hQ : (∫⁻ z,V z ∂iwasawaBase μD μL)=
      ∫⁻ k : L,∫⁻ t : D,∫⁻ u : N,V ((t,u),k) ∂μN ∂μD ∂μL := by
    change (∫⁻ z,V z ∂((μD.prod μN).prod μL))=_
    rw [lintegral_prod_symm _ hV.aemeasurable]
    apply lintegral_congr
    intro k
    exact lintegral_prod _ (hV.comp measurable_prodMk_right).aemeasurable
  have hfin (t : D) : ‖(borelWeight t.val).toReal‖ₑ=borelWeight t.val := by
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (borelWeight_ne_top _)]
  rw [houter,enorm_smul,Real.enorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hct]
  calc
    _ ≤ c*∫⁻ k : L,‖∫ t : D,(borelWeight t.val).toReal • J t k ∂μD‖ₑ ∂μL :=
      by
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ c*∫⁻ k : L,∫⁻ t : D,borelWeight t.val*‖J t k‖ₑ ∂μD ∂μL := by
      have h : (∫⁻ k : L,‖∫ t : D,(borelWeight t.val).toReal • J t k ∂μD‖ₑ ∂μL)≤
          ∫⁻ k : L,∫⁻ t : D,borelWeight t.val*‖J t k‖ₑ ∂μD ∂μL := by
        apply lintegral_mono
        intro k
        apply (enorm_integral_le_lintegral_enorm _).trans
        apply lintegral_mono
        intro t
        change ‖(borelWeight t.val).toReal • J t k‖ₑ≤borelWeight t.val*‖J t k‖ₑ
        rw [enorm_smul,hfin]
      gcongr
    _ ≤ c*∫⁻ k : L,∫⁻ t : D,∫⁻ u : N,V ((t,u),k) ∂μN ∂μD ∂μL :=
      by
        have h : (∫⁻ k : L,∫⁻ t : D,borelWeight t.val*‖J t k‖ₑ ∂μD ∂μL) ≤
           ∫⁻ k : L,∫⁻ t : D,∫⁻ u : N,V ((t,u),k) ∂μN ∂μD ∂μL :=
          lintegral_mono fun k=>lintegral_mono fun t=>hJ t k
        gcongr
    _ = c*∫⁻ z,V z ∂iwasawaBase μD μL := by rw [hQ]
    _ = R*(c*∫⁻ z,iwasawaWeight z*F₀ (iwasawaCoordinates z) ∂iwasawaBase μD μL) := by
      have hH : Measurable (fun z : Q=>iwasawaWeight z*F₀ (iwasawaCoordinates z)) :=
        measurable_iwasawaWeight.mul (hF₀.comp continuous_iwasawaCoordinates.measurable)
      have he : (∫⁻ z,V z ∂iwasawaBase μD μL)=R*∫⁻ z,iwasawaWeight z*F₀ (iwasawaCoordinates z) ∂iwasawaBase μD μL :=
        lintegral_const_mul _ hH
      rw [he]
      ac_rfl
    _ = R*∫⁻ h,F₀ h ∂μ := by rw [←iwasawa_lintegral μ μD μL hμ hF₀]
    _ = _ := by
      change R*(∫⁻ h,C.indicator (fun h : G=>‖φ h.val‖ₑ) h ∂μ)=_
      rw [lintegral_indicator hC.measurableSet]

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

end
end
