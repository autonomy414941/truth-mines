/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StagePairFamilyTerminal

/-! # Absolute product-measure unfolding for genuine row-parameterized cusp pairs -/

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
open scoped Classical NNReal ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n : ℕ} {K : Type*} [Field K] [NumberField K]
local notation "G" => normOneGL (n+1) K
local notation "A" => AdelicGL (n+1) K
local notation "Q" => normOneGL (n+1) K⧸adelicUnipotentNormOne (n+1) K
variable {X : Type*} [TopologicalSpace X]
variable (j : normOneGL (n+1) K×Idele K→X)
variable (φ ψ : X→AdelicGL (n+1) K→ℂ)
variable (w : normOneGL (n+1) K×Idele K→ℂ)

/-- Actual weighted product of two row-parameterized cuspidal functions. -/
def mirabolicFamilyIntegrand (p : G×Idele K) : ℂ :=
  (φ (j p) p.1.val*starRingEnd ℂ (ψ (j p) p.1.val))*w p

/-- Actual weighted product of their genuine Whittaker periods on the
native rational-unipotent quotient. -/
def whittakerFamilyIntegrand (p : Q×Idele K) : ℂ :=
  let g:=p.1.out⁻¹
  (globalWhittakerCoeff (φ (j (g,p.2))) g.val*
    starRingEnd ℂ (globalWhittakerCoeff (ψ (j (g,p.2))) g.val))*w (g,p.2)

variable (hj : Continuous j)
variable (hjI : ∀ (t : Idele K) (u : normOneGL (n+1) K),u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,j (u*g,t)=j (g,t))
variable (hφc : Continuous (Function.uncurry φ)) (hψc : Continuous (Function.uncurry ψ))
variable (hφ : ∀ x,IsCuspidalAutomorphicFunction (φ x))
variable (hψ : ∀ x,IsCuspidalAutomorphicFunction (ψ x))
variable (hwc : Continuous w)
variable (hw : ∀ (t : Idele K) (u : normOneGL (n+1) K),u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,w (u*g,t)=w (g,t))

include hj hφc hψc hwc in
theorem continuous_mirabolicFamilyIntegrand : Continuous (mirabolicFamilyIntegrand j φ ψ w) :=
  (((hφc.comp (hj.prodMk (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_star.comp (hψc.comp (hj.prodMk (continuous_subtype_val.comp continuous_fst))))).mul hwc)

include hj hjI hφc hψc hφ hψ hwc hw in
theorem continuous_whittakerFamilyIntegrand : Continuous (whittakerFamilyIntegrand j φ ψ w) :=
  continuous_whittakerFamilyQuotient_pair φ ψ j hj hjI w hwc hw hφc hψc
    (fun x=>(hφ x).left_invariant) (fun x=>(hψ x).left_invariant)

private theorem pair_norm_le_diagonal (a b c : ℂ) :
    ‖(a*star b)*c‖ₑ≤‖(a*star a)*c‖ₑ+‖(b*star b)*c‖ₑ := by
  simp only [←ofReal_norm,norm_mul,norm_star]
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (‖a‖*‖a‖+‖b‖*‖b‖)*‖c‖ := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (‖a‖-‖b‖),mul_nonneg (norm_nonneg a) (norm_nonneg b)]) (norm_nonneg c)
    _ = _ := by ring

include hj hφc hψc hwc in
theorem integrable_mirabolicFamilyIntegrand_of_diagonal (μ : Measure G)
    (h₁ : Integrable (mirabolicFamilyIntegrand j φ φ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)))
    (h₂ : Integrable (mirabolicFamilyIntegrand j ψ ψ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K))) :
    Integrable (mirabolicFamilyIntegrand j φ ψ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)) := by
  refine ⟨(continuous_mirabolicFamilyIntegrand j φ ψ w hj hφc hψc hwc).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    _ ≤ ∫⁻ p,‖mirabolicFamilyIntegrand j φ φ w p‖ₑ+
        ‖mirabolicFamilyIntegrand j ψ ψ w p‖ₑ ∂(μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K) :=
      lintegral_mono fun p=>pair_norm_le_diagonal (φ (j p) p.1.val) (ψ (j p) p.1.val) (w p)
    _ = _ + _ := lintegral_add_left
      (continuous_mirabolicFamilyIntegrand j φ φ w hj hφc hφc hwc).measurable.enorm _
    _ < ⊤ := ENNReal.add_lt_top.mpr
      ⟨hasFiniteIntegral_iff_enorm.mp h₁.hasFiniteIntegral,hasFiniteIntegral_iff_enorm.mp h₂.hasFiniteIntegral⟩

include hj hjI hφc hφ hwc hw in
theorem whittakerFamilyIntegrand_lintegral_diagonal (μ : Measure G) [μ.IsHaarMeasure] (t : Idele K) :
    (∫⁻ q,‖whittakerFamilyIntegrand j φ φ w (q,t)‖ₑ ∂unipotentQuotientMeasure μ)=
      ∫⁻ g in mirabolicDomain n K,‖mirabolicFamilyIntegrand j φ φ w (g,t)‖ₑ ∂μ := by
  let jt (g : G) := j (g,t)
  let wt (g : G) := w (g,t)
  have hjt : Continuous jt := hj.comp (continuous_id.prodMk continuous_const)
  have hwt : Continuous wt := hwc.comp (continuous_id.prodMk continuous_const)
  have hJI : ∀ u : G,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,jt (u*g)=jt g := hjI t
  have hWI : ∀ u : G,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,wt (u*g)=wt g := hw t
  have hd := whittakerFamilyDiag_mirabolic_to_quotient jt φ wt hjt hJI hφc hφ hwt hWI μ
  calc
    _ = ∫⁻ q : Q,ENNReal.ofReal (‖globalWhittakerCoeff (φ (jt q.out⁻¹)) q.out⁻¹.val‖^2*‖wt q.out⁻¹‖)
        ∂unipotentQuotientMeasure μ := by
      apply lintegral_congr
      intro q
      rw [←ofReal_norm]
      simp [whittakerFamilyIntegrand,jt,wt,pow_two,norm_mul]
    _ = _ := hd.symm

include hj hjI hφc hψc hφ hψ hwc hw in
theorem integrable_whittakerFamilyIntegrand_of_diagonal (μ : Measure G) [μ.IsHaarMeasure]
    (h₁ : Integrable (mirabolicFamilyIntegrand j φ φ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)))
    (h₂ : Integrable (mirabolicFamilyIntegrand j ψ ψ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K))) :
    Integrable (whittakerFamilyIntegrand j φ ψ w)
      ((unipotentQuotientMeasure μ).prod (Idele.classSlice K)) := by
  let ν := unipotentQuotientMeasure μ
  let σ := Idele.classSlice K
  let H : Subgroup G:=adelicUnipotentNormOne (n+1) K
  let : IsClosed (H : Set G) := isClosed_radicalNormOne_range (Pattern.full (n+1))
  let : PolishSpace G := polish_of_lcsc_group G
  let : BorelSpace (G⧸H) := CosetSpace.borelSpace
  have hc := continuous_whittakerFamilyIntegrand j φ ψ w hj hjI hφc hψc hφ hψ hwc hw
  have hc₁ := continuous_whittakerFamilyIntegrand j φ φ w hj hjI hφc hφc hφ hφ hwc hw
  have hc₂ := continuous_whittakerFamilyIntegrand j ψ ψ w hj hjI hψc hψc hψ hψ hwc hw
  refine ⟨hc.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  calc
    _ ≤ ∫⁻ p,‖whittakerFamilyIntegrand j φ φ w p‖ₑ+‖whittakerFamilyIntegrand j ψ ψ w p‖ₑ ∂ν.prod σ :=
      lintegral_mono fun p=>pair_norm_le_diagonal
        (globalWhittakerCoeff (φ (j (p.1.out⁻¹,p.2))) p.1.out⁻¹.val)
        (globalWhittakerCoeff (ψ (j (p.1.out⁻¹,p.2))) p.1.out⁻¹.val) (w (p.1.out⁻¹,p.2))
    _ = _ + _ := lintegral_add_left hc₁.measurable.enorm _
    _ < ⊤ := by
      apply ENNReal.add_lt_top.mpr
      constructor
      · rw [lintegral_prod_symm _ hc₁.measurable.enorm.aemeasurable]
        change (∫⁻ t,∫⁻ q,‖whittakerFamilyIntegrand j φ φ w (q,t)‖ₑ ∂ν ∂σ)<⊤
        calc
          _ = ∫⁻ t,∫⁻ g in mirabolicDomain n K,‖mirabolicFamilyIntegrand j φ φ w (g,t)‖ₑ ∂μ ∂σ :=
            lintegral_congr fun t=>whittakerFamilyIntegrand_lintegral_diagonal j φ w hj hjI hφc hφ hwc hw μ t
          _ = ∫⁻ p,‖mirabolicFamilyIntegrand j φ φ w p‖ₑ ∂(μ.restrict (mirabolicDomain n K)).prod σ :=
            (lintegral_prod_symm _ h₁.aestronglyMeasurable.aemeasurable.enorm).symm
          _ < ⊤ := hasFiniteIntegral_iff_enorm.mp h₁.hasFiniteIntegral
      · rw [lintegral_prod_symm _ hc₂.measurable.enorm.aemeasurable]
        change (∫⁻ t,∫⁻ q,‖whittakerFamilyIntegrand j ψ ψ w (q,t)‖ₑ ∂ν ∂σ)<⊤
        calc
          _ = ∫⁻ t,∫⁻ g in mirabolicDomain n K,‖mirabolicFamilyIntegrand j ψ ψ w (g,t)‖ₑ ∂μ ∂σ :=
            lintegral_congr fun t=>whittakerFamilyIntegrand_lintegral_diagonal j ψ w hj hjI hψc hψ hwc hw μ t
          _ = ∫⁻ p,‖mirabolicFamilyIntegrand j ψ ψ w p‖ₑ ∂(μ.restrict (mirabolicDomain n K)).prod σ :=
            (lintegral_prod_symm _ h₂.aestronglyMeasurable.aemeasurable.enorm).symm
          _ < ⊤ := hasFiniteIntegral_iff_enorm.mp h₂.hasFiniteIntegral

include hj hjI hφc hψc hφ hψ hwc hw in
/-- Exact global Whittaker unfolding on the actual product measures
for compactly cut row-dependent representatives, with both mixed
absolute convergences controlled by the genuine diagonal integrals. -/
theorem whittakerFamily_product_integral (μ : Measure G) [μ.IsHaarMeasure]
    (h₁ : Integrable (mirabolicFamilyIntegrand j φ φ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)))
    (h₂ : Integrable (mirabolicFamilyIntegrand j ψ ψ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K))) :
    Integrable (mirabolicFamilyIntegrand j φ ψ w)
      ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)) ∧
    Integrable (whittakerFamilyIntegrand j φ ψ w)
      ((unipotentQuotientMeasure μ).prod (Idele.classSlice K)) ∧
    (∫ p,mirabolicFamilyIntegrand j φ ψ w p
      ∂(μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K))=
    ∫ p,whittakerFamilyIntegrand j φ ψ w p
      ∂(unipotentQuotientMeasure μ).prod (Idele.classSlice K) := by
  have hM := integrable_mirabolicFamilyIntegrand_of_diagonal j φ ψ w hj hφc hψc hwc μ h₁ h₂
  have hU := integrable_whittakerFamilyIntegrand_of_diagonal j φ ψ w hj hjI hφc hψc hφ hψ hwc hw μ h₁ h₂
  refine ⟨hM,hU,?_⟩
  rw [integral_prod_symm _ hM,integral_prod_symm _ hU]
  apply integral_congr_ae
  filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae] with t ht₁ ht₂
  let jt (g : G) := j (g,t)
  let wt (g : G) := w (g,t)
  have hjt : Continuous jt := hj.comp (continuous_id.prodMk continuous_const)
  have hwt : Continuous wt := hwc.comp (continuous_id.prodMk continuous_const)
  have hJI : ∀ u : G,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,jt (u*g)=jt g := hjI t
  have hWI : ∀ u : G,u.val∈mirabolicSubgroup (n+1) (Adele K)→∀ g,wt (u*g)=wt g := hw t
  exact whittakerFamilyPair_mirabolic_to_quotient jt φ ψ wt hjt hJI hφc hψc hφ hψ hwt hWI μ
      (hasFiniteIntegral_iff_enorm.mp ht₁.hasFiniteIntegral)
      (hasFiniteIntegral_iff_enorm.mp ht₂.hasFiniteIntegral)

end TruthMines.Core.NumberTheory.Automorphic.Global
end
