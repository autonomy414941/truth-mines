/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableFullWhittakerKernel
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.GlobalEulerProduct

/-! # Joint continuity of genuine variable vector tests and quotient invariance -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped RestrictedProduct
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "σ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ₂ S₂ hS₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)

local notation "G" => AdelicGL (n+1) K
local notation "Good" => {v : FinPlace K//v∉F}

private theorem compactArchCuspFamily_mem_good
    (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
    (U : (v : Good)→FinitePlaceGL (n+1) v.val→ℂ)
    (f : boundedConstituent χ μ S)
    (hf : f∈whittakerFactorClosed μ χ S {v|v∉F} U)
    (b : Rows→ℂ) (x : Rows) :
    compactArchCuspFamily μ χ S hS b f x∈whittakerFactorClosed μ χ S {v|v∉F} U := by
  unfold compactArchCuspFamily
  apply (whittakerFactorClosed μ χ S {v|v∉F} U).toSubmodule.smul_mem
  exact whittakerFactorClosed_translate μ χ S hS {v|v∉F} U
    (archUnitEmbed (archMirabolicRowSection x)⁻¹)
    (fun v=>adelicGLEval_archUnitEmbed_fin _ v.val) f hf

private theorem fullArchMirabolicRow_clear_good (g : G) :
    fullArchMirabolicRow (clearFinitePlaces (F:Set (FinPlace K))ᶜ g)=fullArchMirabolicRow g := by
  funext v i
  change (clearFinitePlaces (F:Set (FinPlace K))ᶜ g).val (Fin.last n) i (.inf v)=
    g.val (Fin.last n) i (.inf v)
  exact congrArg (fun h : PlaceGL (n+1) (.inf v)=>h.val (Fin.last n) i)
    (clearFinitePlaces_eval_inf (F:Set (FinPlace K))ᶜ g v)

set_option maxHeartbeats 800000 in
/-- Literal Euler factorization of the actual compact row-dependent
Whittaker integrand. Clearing any good finite place leaves its
Archimedean row parameter unchanged. The fixed cutoff tensor equals
the variable kernel's finite row factor on the full compact test
support, so the already established genuine Euler factorization
applies at each parameter, including repeated Satake values. -/
theorem CompactCuspRowFamily.fullWhittakerKernel_eulerFactorization
    (U V : (v : Good)→FinitePlaceGL (n+1) v.val→ℂ)
    (hU : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hU1 : ∀ v,U v 1=1) (hV1 : ∀ v,V v 1=1)
    (hUfac : f₁∈whittakerFactorClosed μ χ₁ S₁ {v|v∉F} U)
    (hVfac : f₂∈whittakerFactorClosed μ χ₂ S₂ {v|v∉F} V)
    (hdx : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1)
    (s : ℂ) (g : G) :
    (adelicGLWeilCutoff (n+1) g).toReal • D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s g =
      ((adelicGLWeilCutoff (n+1) (clearFinitePlaces (F:Set _)ᶜ g)).toReal •
        D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s (clearFinitePlaces (F:Set _)ᶜ g)) *
      ∏ᶠ v : Good,weightedLocalWhittakerKernel v.val (U v) (V v) s
        (adelicGLEval (n+1) (.fin v.val) g) := by
  let b := clearFinitePlaces (F:Set (FinPlace K))ᶜ g
  let x := fullArchMirabolicRow g
  let φ := compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x
  let ψ := compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x
  have hx : fullArchMirabolicRow b=x := fullArchMirabolicRow_clear_good (F:=F) g
  obtain ⟨T,hTf,hTa⟩ := D.exists_cutoffTensor μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
  by_cases hxs : x∈tsupport D.bump
  · have hgood (v : FinPlace K) (hv : v∉F) : T.fin v=basicVec (Fin (n+1)) v :=
      (hTf v).trans (D.finite_good v hv)
    have ht (h : G) (hh : fullArchMirabolicRow h=x) :
        T.eval (fun j=>h.val (Fin.last n) j)=
          D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ (fun j=>h.val (Fin.last n) j) := by
      unfold RestrictedTest.eval restrictedTensor CompactCuspRowFamily.finiteRowWeight
      change T.arch (fullArchMirabolicRow h)*_ =_
      rw [hh,hTa x hxs,one_mul]
      simp_rw [hTf]
    have hφc : Continuous φ.val.val := φ.val.val.continuous
    have hψc : Continuous ψ.val.val := ψ.val.val.continuous
    have hφm : φ∈whittakerFactorClosed μ χ₁ S₁ {v|v∉F} U :=
      compactArchCuspFamily_mem_good μ χ₁ S₁ hS₁ U f₁ hUfac D.bump x
    have hψm : ψ∈whittakerFactorClosed μ χ₂ S₂ {v|v∉F} V :=
      compactArchCuspFamily_mem_good μ χ₂ S₂ hS₂ V f₂ hVfac D.bump x
    have hφfac (v : Good) (h : G) (hh : adelicGLEval (n+1) (.fin v.val) h=1)
        (z : FinitePlaceGL (n+1) v.val) :
        globalWhittakerCoeff φ.val.val (h*placeGLEmbed (n+1) (.fin v.val) z)=
          globalWhittakerCoeff φ.val.val h*U v z :=
      (mem_whittakerFactorClosed_iff μ χ₁ S₁ {v|v∉F} U φ).mp hφm v h hh z
    have hψfac (v : Good) (h : G) (hh : adelicGLEval (n+1) (.fin v.val) h=1)
        (z : FinitePlaceGL (n+1) v.val) :
        globalWhittakerCoeff ψ.val.val (h*placeGLEmbed (n+1) (.fin v.val) z)=
          globalWhittakerCoeff ψ.val.val h*V v z :=
      (mem_whittakerFactorClosed_iff μ χ₂ S₂ {v|v∉F} V ψ).mp hψm v h hh z
    have heq (h : G) (hh : fullArchMirabolicRow h=x) :
        D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s h=
          Global.fullWhittakerKernel T.eval φ.val.val ψ.val.val s h := by
      dsimp only [CompactCuspRowFamily.fullWhittakerKernel]
      rw [hh]
      unfold Global.fullWhittakerKernel
      rw [ht h hh]
    rw [heq g rfl,heq b hx]
    exact Global.fullWhittakerKernel_eulerFactorization F T hgood hdx φ.val.val ψ.val.val
      hφc hψc U V hU hV hU1 hV1 hφfac hψfac s g
  · have hz : D.bump x=0 := image_eq_zero_of_notMem_tsupport hxs
    have hφz : φ.val.val=0 := by
      dsimp [φ,compactArchCuspFamily]
      rw [hz,zero_smul]
    have hzero (h : G) (hh : fullArchMirabolicRow h=x) :
        D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s h=0 := by
      dsimp only [CompactCuspRowFamily.fullWhittakerKernel]
      rw [hh,hφz]
      unfold Global.fullWhittakerKernel globalWhittakerCoeff
      simp
    rw [hzero g rfl,hzero b hx,smul_zero,smul_zero,zero_mul]

attribute [local instance] placeGL_secondCountable placeGL_locallyCompact

set_option maxHeartbeats 700000 in
/-- Exact restricted-product Euler integration with a genuine joint
exceptional block. The input pointwise factorization can be obtained
from fixed or row-dependent actual Whittaker representatives. -/
theorem integral_whittakerEuler_of_factorization
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
    (S : Finset (FinPlace K))
    (hdx : ∀ v∉S,(Place.fin v).dx (Place.fin v).subring=1)
    (W V : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→ℂ)
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (s : ℂ) {L : ℂ}
    (hL : HasProd (fun v : {v : FinPlace K // v∉S} =>
      ∫ q,intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v.val) L)
    (H : G→ℂ) (hHm : Measurable H)
    (hI₀ : Integrable H (adelicGLProductHaar (n+1) μC))
    (hpoint₀ : ∀ g,H g=H (clearFinitePlaces (S:Set _)ᶜ g)*
      ∏ᶠ v : {v : FinPlace K//v∉S},weightedLocalWhittakerKernel v.val (W v) (V v) s
        (adelicGLEval (n+1) (.fin v.val) g)) :
    Integrable (fun z : (v : eulerExceptionalBlock S)→PlaceGL (n+1) v.val=>
      H (eulerBlockMatrix (eulerExceptionalBlock S) z)) (exceptionalWhittakerMeasure S μC) ∧
    (∫ g,H g ∂adelicGLProductHaar (n+1) μC)=
      (∫ z,H (eulerBlockMatrix (eulerExceptionalBlock S) z)
        ∂exceptionalWhittakerMeasure S μC)*L := by
  letI (v : Place K) : (placeGLHaar (n+1) μC v).IsHaarMeasure := placeGLHaar_isHaar (n+1) μC v
  let B := eulerExceptionalBlock S
  let F (z : (v : B)→PlaceGL (n+1) v.val) := H (eulerBlockMatrix B z)
  let f := goodPlaceWhittakerKernel S W V s
  let η := restrictedAdelicGLHaar (K:=K) (n+1) μC
  let ν := placeGLHaar (K:=K) (n+1) μC
  let e := adelicGLRestrictedProductEquiv (n+1) K
  have hF : Measurable F := hHm.comp (continuous_eulerBlockMatrix B).measurable
  have hf (i : {v : Place K // v∉B}) : Measurable (f i) := by
    obtain ⟨j,rfl⟩ := (eulerGoodPlaceEquiv S).surjective i
    rw [show f (eulerGoodPlaceEquiv S j)=_ from goodPlaceWhittakerKernel_equiv S W V s j]
    exact weightedLocalWhittakerKernel_measurable j.val (hW j) (hV j) s
  have hf1 (i : {v : Place K // v∉B}) (g : PlaceGL (n+1) i.val)
      (hg : g∈placeGLSubgroup (n+1) i.val) : f i g=1 := by
    obtain ⟨j,rfl⟩ := (eulerGoodPlaceEquiv S).surjective i
    rw [show f (eulerGoodPlaceEquiv S j)=_ from goodPlaceWhittakerKernel_equiv S W V s j]
    exact weightedLocalWhittakerKernel_integralGroup j.val (hW j) (hV j) (hW1 j) (hV1 j)
      (placeWeilCutoff_reference_of_dx (n+1) j.val (hdx j.val j.property)) s
      (by
        change g∈placeGLSubgroup (n+1) (.fin j.val) at hg
        rw [placeGLSubgroup_fin] at hg
        exact hg)
  have hmass (i : {v : Place K // v∉B}) : ν i.val (placeGLSubgroup (n+1) i.val : Set _)=1 := by
    obtain ⟨j,rfl⟩ := (eulerGoodPlaceEquiv S).surjective i
    change finitePlaceSphericalHaar (n+1) j.val (placeGLSubgroup (n+1) (.fin j.val) : Set _)=1
    rw [placeGLSubgroup_fin]
    exact finitePlaceSphericalHaar_unitMass (n:=n+1) j.val
  have hlocal (j : {v : FinPlace K // v∉S}) :
      (∫ z,f (eulerGoodPlaceEquiv S j) z ∂ν (eulerGoodPlaceEquiv S j).val)=
      ∫ q,intrinsicEqualRankIntegrand j.val (W j) (fun g=>star (V j g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) j.val := by
    rw [show f (eulerGoodPlaceEquiv S j)=_ from goodPlaceWhittakerKernel_equiv S W V s j]
    exact (weightedLocalWhittakerKernel_integral j.val (hW j) (hV j) (hdx j.val j.property) s).2
  have hL' : HasProd (fun i : {v : Place K // v∉B} => ∫ z,f i z ∂ν i.val) L := by
    apply ((eulerGoodPlaceEquiv S).hasProd_iff).mp
    change HasProd (fun j : {v : FinPlace K // v∉S}=> ∫ z,f (eulerGoodPlaceEquiv S j) z
      ∂ν (eulerGoodPlaceEquiv S j).val) L
    suffices (fun j : {v : FinPlace K // v∉S}=> ∫ z,f (eulerGoodPlaceEquiv S j) z
      ∂ν (eulerGoodPlaceEquiv S j).val) =
      (fun j : {v : FinPlace K // v∉S}=> ∫ q,intrinsicEqualRankIntegrand j.val (W j) (fun g=>star (V j g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) j.val) by rw [this]; exact hL
    exact funext hlocal
  have hpoint (g : G) : RProd.jointBlockTensor B F f (e g)=H g := by
    have hp : (∏ᶠ i : {v : Place K // v∉B}, f i ((e g) i.val)) =
        ∏ᶠ j : {v : FinPlace K // v∉S}, weightedLocalWhittakerKernel j.val (W j) (V j) s
          (adelicGLEval (n+1) (.fin j.val) g) := by
      rw [←finprod_comp_equiv (eulerGoodPlaceEquiv S)]
      apply finprod_congr
      intro j
      rw [show f (eulerGoodPlaceEquiv S j)=_ from goodPlaceWhittakerKernel_equiv S W V s j]
      rfl
    change F (RProd.block B (adelicGLToPlaces g))*_ =H g
    rw [hp]
    change H (eulerBlockMatrix B (RProd.block B (adelicGLToPlaces g)))*_ =H g
    rw [eulerBlockMatrix_clear]
    exact (hpoint₀ g).symm
  have hfun : RProd.jointBlockTensor B F f = H ∘ e.symm := by
    funext x
    change RProd.jointBlockTensor B F f x=H (e.symm x)
    have h := hpoint (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h
  have hmPres : MeasurePreserving e.symm η (adelicGLProductHaar (n+1) μC) :=
    ⟨e.symm.continuous.measurable,rfl⟩
  have hI : Integrable (RProd.jointBlockTensor B F f) η := by
    rw [hfun]
    exact (hmPres.integrable_comp hHm.aestronglyMeasurable).mpr hI₀
  obtain ⟨hFI,hint⟩ := RProd.Projective.integral_jointBlock ν
    (restrictedAdelicGLHaar_projective (K:=K) (n+1) μC) B F hF f hf hf1 hmass hI hL'
  have hEq : (∫ x,RProd.jointBlockTensor B F f x ∂η)=
      ∫ g,H g ∂adelicGLProductHaar (n+1) μC := by
    rw [hfun]
    change (∫ x,H (e.symm x) ∂η)=_
    rw [←integral_map hmPres.measurable.aemeasurable hHm.aestronglyMeasurable,hmPres.map_eq]
  refine ⟨hFI,?_⟩
  rw [←hEq,hint]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Global
end
