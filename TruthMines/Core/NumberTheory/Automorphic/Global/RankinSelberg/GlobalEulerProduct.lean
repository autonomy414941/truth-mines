/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.EulerBlockCoordinates
public import TruthMines.Core.NumberTheory.Arith.Thesis.JointBlockIntegration

/-! # Eulerian Rankin--Selberg integral on actual adelic GL

Jacquet--Shalika, *On Euler Products and the Classification of Automorphic
Representations II*, Amer. J. Math. 103 (1981), Proposition 3.6 and its
proof, pp. 802--804. The global integral unfolds into an exact partial
Euler product times the integral over the joint finite exceptional
block, with the scalar determined solely by Haar normalizations.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal RestrictedProduct
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "G₁" => normOneGL (n+1) K

/-- The fixed Haar normalization for the global Euler integral. -/
def rankinSelbergHaarNormalization (μ : Measure G₁) [μ.IsHaarMeasure]
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure] :
    ℝ≥0∞ := (exists_globalRankinSelberg_fullWhittakerIntegral μ μC).choose

theorem rankinSelbergHaarNormalization_ne_zero (μ : Measure G₁) [μ.IsHaarMeasure]
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure] :
    rankinSelbergHaarNormalization μ μC≠0 :=
  (exists_globalRankinSelberg_fullWhittakerIntegral μ μC).choose_spec.1

theorem rankinSelbergHaarNormalization_lt_top (μ : Measure G₁) [μ.IsHaarMeasure]
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure] :
    rankinSelbergHaarNormalization μ μC<∞ :=
  (exists_globalRankinSelberg_fullWhittakerIntegral μ μC).choose_spec.2.1

/-- The exceptional factor of the actual global Whittaker kernel. It
allows arbitrary joint dependence on all archimedean and excluded
finite places, not a postulated product of local zeta integrals. -/
def exceptionalWhittakerKernel (S : Finset (FinPlace K))
    (T : RestrictedTest (Fin (n+1)) K) (φ ψ : G→ℂ) (s : ℂ)
    (z : (v : eulerExceptionalBlock S)→PlaceGL (n+1) v.val) : ℂ :=
  let g:=eulerBlockMatrix (eulerExceptionalBlock S) z
  (adelicGLWeilCutoff (n+1) g).toReal • fullWhittakerKernel T.eval φ ψ s g

/-- The joint exceptional integration measure is exactly the product
of the same local Haar measures defining the full adelic Haar. -/
def exceptionalWhittakerMeasure (S : Finset (FinPlace K))
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) :
    Measure ((v : eulerExceptionalBlock S)→PlaceGL (n+1) v.val) :=
  Measure.pi fun v=>placeGLHaar (n+1) μC v.val

/-- Reindex the actual local integrands from good finite places to
the complement of the exceptional block of all places. -/
def goodPlaceWhittakerKernel (S : Finset (FinPlace K))
    (W V : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→ℂ) (s : ℂ)
    (i : {v : Place K // v∉eulerExceptionalBlock S}) : PlaceGL (n+1) i.val→ℂ := by
  rcases i with ⟨v,hv⟩
  cases v with
  | inf w => exact (hv (place_inf_mem_eulerExceptionalBlock S w)).elim
  | fin w =>
    let j : {v : FinPlace K // v∉S} := ⟨w,by simpa using hv⟩
    exact weightedLocalWhittakerKernel w (W j) (V j) s

@[simp] theorem goodPlaceWhittakerKernel_equiv (S : Finset (FinPlace K))
    (W V : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→ℂ) (s : ℂ)
    (j : {v : FinPlace K // v∉S}) :
    goodPlaceWhittakerKernel S W V s (eulerGoodPlaceEquiv S j)=
      weightedLocalWhittakerKernel j.val (W j) (V j) s := rfl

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


set_option maxHeartbeats 800000 in
/-- Exact Eulerian factorization for the authentic global zeta integral
with actual Whittaker factors at the good places. No additional
integrability assumption on the joint exceptional factor is required. -/
theorem globalRankinSelberg_euler_product
    {μ : Measure G₁} [μ.IsHaarMeasure]
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
    (S : Finset (FinPlace K)) (T : RestrictedTest (Fin (n+1)) K)
    (hT : ∀ v∉S,T.fin v=basicVec (Fin (n+1)) v)
    (hdx : ∀ v∉S,(Place.fin v).dx (Place.fin v).subring=1)
    (ω : CFT.Hecke K) (φ ψ : GlobalRapidInput μ)
    (hφ : IsCuspidalAutomorphicFunction φ.toFun) (hψ : Continuous ψ.toFun)
    (ω₁ ω₂ : Idele K→*Circle)
    (hc₁ : ∀ t g,φ.toFun (scalarAdelicGL (n+1) t*g)=(ω₁ t:ℂ)*φ.toFun g)
    (hc₂ : ∀ t g,ψ.toFun (scalarAdelicGL (n+1) t*g)=(ω₂ t:ℂ)*ψ.toFun g)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ))
    (W V : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→ℂ)
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (hWfac : ∀ (v : {v : FinPlace K // v∉S}) (g : G),adelicGLEval (n+1) (.fin v.val) g=1 →
      ∀ x : FinitePlaceGL (n+1) v.val,
      globalWhittakerCoeff φ.toFun (g*placeGLEmbed (n+1) (.fin v.val) x)=globalWhittakerCoeff φ.toFun g*W v x)
    (hVfac : ∀ (v : {v : FinPlace K // v∉S}) (g : G),adelicGLEval (n+1) (.fin v.val) g=1 →
      ∀ x : FinitePlaceGL (n+1) v.val,
      globalWhittakerCoeff ψ.toFun (g*placeGLEmbed (n+1) (.fin v.val) x)=globalWhittakerCoeff ψ.toFun g*V v x)
    (s : ℂ) (hs : 3<s.re) {L : ℂ}
    (hL : HasProd (fun v : {v : FinPlace K // v∉S} =>
      ∫ q,intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v.val) L) :
    Integrable (exceptionalWhittakerKernel S T φ.toFun ψ.toFun s)
      (exceptionalWhittakerMeasure S μC) ∧
    globalRankinSelberg T.eval ω φ ψ s =
      (rankinSelbergHaarNormalization μ μC).toReal •
        ((∫ z,exceptionalWhittakerKernel S T φ.toFun ψ.toFun s z
          ∂exceptionalWhittakerMeasure S μC) * L) := by
  let H (g : G) := (adelicGLWeilCutoff (n+1) g).toReal •
    fullWhittakerKernel T.eval φ.toFun ψ.toFun s g
  have hTm : T.eval∈SchwartzBruhat (Fin (n+1)) K := Submodule.subset_span ⟨T,rfl⟩
  have hglobal := (exists_globalRankinSelberg_fullWhittakerIntegral μ μC).choose_spec.2.2
    T.eval hTm ω φ ψ hφ hψ ω₁ ω₂ hc₁ hc₂ hω s hs
  have hHm : Measurable H := (measurable_adelicGLWeilCutoff (n+1)).ennreal_toReal.smul
    (continuous_fullWhittakerKernel T.continuous hφ.continuous hψ s).measurable
  obtain ⟨hFI,hInt⟩ := integral_whittakerEuler_of_factorization μC S hdx W V hW hV hW1 hV1 s hL
    H hHm hglobal.1
    (fullWhittakerKernel_eulerFactorization S T hT hdx φ.toFun ψ.toFun hφ.continuous hψ
      W V hW hV hW1 hV1 hWfac hVfac s)
  refine ⟨hFI,?_⟩
  rw [hglobal.2,hInt]
  rfl


variable {E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']

set_option maxHeartbeats 600000 in
/-- The global Rankin--Selberg Euler identity with the intrinsic Satake
parameters of genuine unitary adelic actions. The excluded factor now
multiplies the actual partial Rankin--Selberg L-function, not a formal
product with postulated local integrals. -/
theorem globalRankinSelberg_partial_euler_product
    {μ : Measure G₁} [μ.IsHaarMeasure]
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
    (S : Finset (FinPlace K)) (T : RestrictedTest (Fin (n+1)) K)
    (hT : ∀ v∉S,T.fin v=basicVec (Fin (n+1)) v)
    (hdx : ∀ v∉S,(Place.fin v).dx (Place.fin v).subring=1)
    (ω : CFT.Hecke K) (φ ψ : GlobalRapidInput μ)
    (hφ : IsCuspidalAutomorphicFunction φ.toFun) (hψ : Continuous ψ.toFun)
    (ω₁ ω₂ : Idele K→*Circle)
    (hc₁ : ∀ t g,φ.toFun (scalarAdelicGL (n+1) t*g)=(ω₁ t:ℂ)*φ.toFun g)
    (hc₂ : ∀ t g,ψ.toFun (scalarAdelicGL (n+1) t*g)=(ω₂ t:ℂ)*ψ.toFun g)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ))
    (W V : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→ℂ)
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (hWfac : ∀ (v : {v : FinPlace K // v∉S}) (g : G),adelicGLEval (n+1) (.fin v.val) g=1 →
      ∀ x : FinitePlaceGL (n+1) v.val,
      globalWhittakerCoeff φ.toFun (g*placeGLEmbed (n+1) (.fin v.val) x)=globalWhittakerCoeff φ.toFun g*W v x)
    (hVfac : ∀ (v : {v : FinPlace K // v∉S}) (g : G),adelicGLEval (n+1) (.fin v.val) g=1 →
      ∀ x : FinitePlaceGL (n+1) v.val,
      globalWhittakerCoeff ψ.toFun (g*placeGLEmbed (n+1) (.fin v.val) x)=globalWhittakerCoeff ψ.toFun g*V v x)
    {ρ₁ : G→*(E→L[ℂ] E)} {ρ₂ : G→*(E'→L[ℂ] E')}
    (hu₁ : ∀ g,(ρ₁ g).adjoint=ρ₁ g⁻¹)
    (hu₂ : ∀ g,(ρ₂ g).adjoint=ρ₂ g⁻¹)
    (a b : FinPlace K→SatakeParameter (n+1))
    (α β : {v : FinPlace K // v∉S}→Fin (n+1)→ℂˣ)
    (hα : ∀ v,SatakeParameter.ofInducingValues (α v)=a v.val)
    (hβ : ∀ v,SatakeParameter.ofInducingValues (β v)=b v.val)
    (ha : ∀ v : {v : FinPlace K // v∉S},IsAdelicSatakeParameter ρ₁ v.val (a v.val))
    (hb : ∀ v : {v : FinPlace K // v∉S},IsAdelicSatakeParameter ρ₂ v.val (b v.val))
    (hχ : ∀ v : {v : FinPlace K // v∉S},IsConductorZero v.val
      (StandardCharacter.standardGenericCharacter (n:=n+1) v.val))
    (hWE : ∀ v,HasMinusculeEigenvalues v.val (α v) (W v))
    (hVE : ∀ v,HasMinusculeEigenvalues v.val (β v) (V v))
    (s : ℂ) (hs : 2 * (((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ)+1<s.re) :
    Integrable (exceptionalWhittakerKernel S T φ.toFun ψ.toFun s)
      (exceptionalWhittakerMeasure S μC) ∧
    globalRankinSelberg T.eval ω φ ψ s =
      (rankinSelbergHaarNormalization μ μC).toReal •
        ((∫ z,exceptionalWhittakerKernel S T φ.toFun ψ.toFun s z
          ∂exceptionalWhittakerMeasure S μC) *
          partialRankinSelbergL S a (fun v=>(b v).reciprocal) s) ∧
    partialRankinSelbergL S a (fun v=>(b v).reciprocal) s≠0 := by
  obtain ⟨_,hprod,hne⟩ := partialRankinSelbergL_hasProd_intrinsicWhittaker S
    hu₁ hu₂ a b α β W V hα hβ ha hb hχ hW hV hWE hVE hW1 hV1 s hs
  have hs' : 3<s.re := by
    have hN : (2:ℕ)≤(n+1)+(n+1)*(n+1)+1 := by omega
    have hR : (2:ℝ)≤(((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ) := by exact_mod_cast hN
    linarith
  obtain ⟨hI,hEq⟩ := globalRankinSelberg_euler_product μC S T hT hdx ω φ ψ hφ hψ
    ω₁ ω₂ hc₁ hc₂ hω W V hW hV hW1 hV1 hWfac hVfac s hs' hprod
  exact ⟨hI,hEq,hne⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
