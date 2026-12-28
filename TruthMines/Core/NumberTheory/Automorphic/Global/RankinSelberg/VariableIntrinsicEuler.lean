/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableEulerFactorization
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalCompactMirabolicTests
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.IntrinsicWhittakerEuler

/-! # Eulerian identity of the genuine compact row-dependent integral

The standard fixed-vector integral is Jacquet--Shalika I, (4.7),
and II, proof of Proposition 3.6, (1), pp. 802--803. The present
joint-test formulation uses their mirabolic disintegration (I,
proof of Proposition 3.17, pp. 543--544) with compact row sections.
It is an extension, not the literal fixed-vector statement.
The fiberwise comparison is `CompactCuspRowFamily.fullWhittakerKernel_eulerFactorization`,
which reduces on each fixed archimedean row to the separated comparison
`Global.fullWhittakerKernel_eulerFactorization`.
See also Jacquet, *Archimedean Rankin-Selberg Integrals*, Theorem
2.3(ii) and §12.3, for the continuous tensor formulation.
The proof here uses the direct quotient estimates, not a stipulated
completed-tensor identity.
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
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G₁" => normOneGL (n+1) K
local notation "G" => AdelicGL (n+1) K
local notation "σ" => (((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ)
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "π₁" => cuspidalSummandAction μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction μ χ₂ S₂ hS₂
variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)
local notation "I" => {v : FinPlace K//v∉F}
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
/-- The exact convergent Euler product of the genuinely variable
compact row test, for the convergent product of the actual local
Whittaker integrals. -/
theorem CompactCuspRowFamily.exists_eulerIdentityOfLocalProducts
    (L : ℂ→ℂ)
    (W V : (v : I)→FinitePlaceGL (n+1) v.val→ℂ)
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (hprod : ∀ s : ℂ,2*σ+1<s.re→
      HasProd (fun v : I=>∫ q,intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v.val) (L s))
    (hdx : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1)
    (hWfac : f₁∈whittakerFactorClosed μ χ₁ S₁ {v|v∉F} W)
    (hVfac : f₂∈whittakerFactorClosed μ χ₂ S₂ {v|v∉F} V)
    (hf₁ : IsArchRapidSmooth μ χ₁ S₁ hS₁ f₁)
    (hf₂ : IsArchRapidSmooth μ χ₂ S₂ hS₂ f₂)
    (ω : CFT.Hecke K) (ω₁ ω₂ : Idele K→*Circle)
    (hc₁ : ∀ t g,f₁.val.val (scalarAdelicGL (n+1) t*g)=(ω₁ t:ℂ)*f₁.val.val g)
    (hc₂ : ∀ t g,f₂.val.val (scalarAdelicGL (n+1) t*g)=(ω₂ t:ℂ)*f₂.val.val g)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ))
    :
    ∃ C : ℝ≥0∞,C≠0 ∧ C<∞ ∧ ∀ t : Idele K,Idele.moduleCharacter t≠1→
      ∀ s : ℂ,2*σ+1<s.re→
        Integrable (fun z : ((v : eulerExceptionalBlock F)→PlaceGL (n+1) v.val)=>
          (adelicGLWeilCutoff (n+1) (eulerBlockMatrix (eulerExceptionalBlock F) z)).toReal •
          D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s (eulerBlockMatrix (eulerExceptionalBlock F) z))
          (exceptionalWhittakerMeasure F μC) ∧
        D.globalRaw μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω t s=
          C.toReal • (D.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC s*
            L s) := by
  obtain ⟨C,hC,hCf,hCeq⟩ := D.exists_fullGroup_integral μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    μC hf₁ hf₂ ω ω₁ ω₂ hc₁ hc₂ hω
  refine ⟨C,hC,hCf,fun t ht s hs=>?_⟩
  have hs' : 3<s.re := by
    have hσ : (1:ℝ)≤σ := by exact_mod_cast (by omega : 1≤(n+1)+(n+1)*(n+1)+1)
    linarith
  let H (g : G) := (adelicGLWeilCutoff (n+1) g).toReal • D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s g
  have hm : Measurable H := (measurable_adelicGLWeilCutoff (n+1)).ennreal_toReal.smul
    (D.continuous_fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s).measurable
  have hInt := hCeq t ht s hs'
  have h := integral_whittakerEuler_of_factorization μC F hdx W V hW hV hW1 hV1 s
    (hprod s hs) H hm hInt.1
    (D.fullWhittakerKernel_eulerFactorization μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ W V hW hV hW1 hV1 hWfac hVfac hdx s)
  exact ⟨h.1,hInt.2.trans (congrArg (fun z : ℂ=>C.toReal • z) h.2)⟩


end TruthMines.Core.NumberTheory.Automorphic.Global
end
