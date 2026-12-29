/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableIntrinsicEuler
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalCompactMirabolicTests

/-! # Genuine variable compact-row Euler integral for cuspidal GL

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents; no analytic properties
of their Euler factors are stipulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator InnerProductSpace
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G₁" => normOneGL (n+1) K
local notation "G" => AdelicGL (n+1) K
local notation "σ" => (((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ)
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "π₁" => cuspidalSummandAction μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction μ χ₂ S₂ hS₂

/-- Genuine variable compact-row Eulerian integral and its normalized
test data. Every field refers to the actual cuspidal constituent,
restricted-product test, or intrinsic Euler product. -/
structure CompactRowEulerData (F : Finset (FinPlace K))
    (a b : FinPlace K→SatakeParameter (n+1)) (ω : CFT.Hecke K) where
  f : boundedConstituent χ₁ μ S₁
  g : boundedConstituent χ₂ μ S₂
  family : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f g
  scale : ℝ≥0∞
  scale_ne_zero : scale≠0
  scale_finite : scale<∞
  dx_good : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1
  f_normalized : boundedWhittakerAt μ χ₁ S₁ 1 f=1
  g_normalized : boundedWhittakerAt μ χ₂ S₂ 1 g=1
  common_test : ∀ v : eulerExceptionalBlock F,
    ∃ φ : mirabolicSubgroup (n+1) v.val.Completion→ℂ,
      HasCompactSupportModulo (mirabolicUnipotentInclusion n v.val.Completion) φ ∧
      f∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val φ ∧
      g∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val φ
  exceptionalIntegrable : ∀ s : ℂ,2*σ+1<s.re→
    Integrable (fun z : ((v : eulerExceptionalBlock F)→PlaceGL (n+1) v.val)=>
      (adelicGLWeilCutoff (n+1) (eulerBlockMatrix (eulerExceptionalBlock F) z)).toReal •
      family.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s (eulerBlockMatrix (eulerExceptionalBlock F) z))
      (exceptionalWhittakerMeasure F μC)
  identity : ∀ t : Idele K,Idele.moduleCharacter t≠1→∀ s : ℂ,2*σ+1<s.re→
    family.globalRaw μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω t s=
      scale.toReal • (family.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC s*
        partialRankinSelbergL F a (fun v=>(b v).reciprocal) s)

section Pair
variable {F : Finset (FinPlace K)}
variable {f : boundedConstituent χ₁ μ S₁}
variable {g : boundedConstituent χ₂ μ S₂}
local notation "I" => {v : FinPlace K//v∉F}
variable (D₀ : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f g)
include D₀

/-- Assemble the actual Eulerian identity once the native compact
test and the convergent local Euler products are given. -/
theorem CompactCuspRowFamily.exists_eulerData
    (a b : FinPlace K→SatakeParameter (n+1)) (ω : CFT.Hecke K)
    (W V : (v : I)→FinitePlaceGL (n+1) v.val→ℂ)
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (hprod : ∀ s : ℂ,2*σ+1<s.re→
      HasProd (fun v : I=>∫ q,intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v.val)
        (partialRankinSelbergL F a (fun v=>(b v).reciprocal) s))
    (hdx : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1)
    (hWfac : f∈whittakerFactorClosed μ χ₁ S₁ {v|v∉F} W)
    (hVfac : g∈whittakerFactorClosed μ χ₂ S₂ {v|v∉F} V)
    (hf : IsArchRapidSmooth μ χ₁ S₁ hS₁ f)
    (hg : IsArchRapidSmooth μ χ₂ S₂ hS₂ g)
    (ω₁ ω₂ : Idele K→*Circle)
    (hc₁ : ∀ t z,f.val.val (scalarAdelicGL (n+1) t*z)=(ω₁ t:ℂ)*f.val.val z)
    (hc₂ : ∀ t z,g.val.val (scalarAdelicGL (n+1) t*z)=(ω₂ t:ℂ)*g.val.val z)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ))
    (hf1 : boundedWhittakerAt μ χ₁ S₁ 1 f=1)
    (hg1 : boundedWhittakerAt μ χ₂ S₂ 1 g=1)
    (hc : ∀ v : eulerExceptionalBlock F,
      ∃ φ : mirabolicSubgroup (n+1) v.val.Completion→ℂ,
        HasCompactSupportModulo (mirabolicUnipotentInclusion n v.val.Completion) φ ∧
        f∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val φ ∧
        g∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val φ) :
    ∃ J : CompactRowEulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ F a b ω,J.f=f ∧ J.g=g := by
  obtain ⟨C,hC,hCf,hEq⟩ := D₀.exists_eulerIdentityOfLocalProducts μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    μC (partialRankinSelbergL F a (fun v=>(b v).reciprocal)) W V hW hV hW1 hV1
    hprod hdx hWfac hVfac hf hg ω ω₁ ω₂ hc₁ hc₂ hω
  exact ⟨⟨f,g,D₀,C,hC,hCf,hdx,hf1,hg1,hc,
    fun s hs=>(hEq (mirabolicBaseIdele K) (one_lt_mirabolicBaseIdele_moduleCharacter K).ne' s hs).1,
    fun t ht s hs=>(hEq t ht s hs).2⟩,rfl,rfl⟩

end Pair

end TruthMines.Core.NumberTheory.Automorphic.Global
end
