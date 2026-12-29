/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableEulerContinuation
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StrongMultiplicityOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # Genuine partial Rankin--Selberg meromorphic continuation for cuspidal GL

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents; no analytic properties
of their Euler factors are stipulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option Elab.async false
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

/-- Actual input from the compact mirabolic realization, including genuine
Satake parameters and the normalized representatives at the common
finite set of exceptional places. -/
structure CompactRowPairInput where
  excluded : Finset (FinPlace K)
  a : FinPlace K→SatakeParameter (n+1)
  b : FinPlace K→SatakeParameter (n+1)
  α : {v : FinPlace K//v∉excluded}→Fin (n+1)→ℂˣ
  β : {v : FinPlace K//v∉excluded}→Fin (n+1)→ℂˣ
  W : (v : {v : FinPlace K//v∉excluded})→FinitePlaceGL (n+1) v.val→ℂ
  V : (v : {v : FinPlace K//v∉excluded})→FinitePlaceGL (n+1) v.val→ℂ
  hα : ∀ v : {v : FinPlace K//v∉excluded},SatakeParameter.ofInducingValues (α v)=a v.val
  hβ : ∀ v : {v : FinPlace K//v∉excluded},SatakeParameter.ofInducingValues (β v)=b v.val
  ha : ∀ v : {v : FinPlace K//v∉excluded},IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v.val (a v.val)
  hb : ∀ v : {v : FinPlace K//v∉excluded},IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v.val (b v.val)
  hψ : ∀ v : {v : FinPlace K//v∉excluded},IsConductorZero v.val
    (StandardCharacter.standardGenericCharacter (n:=n+1) v.val)
  hdx : ∀ v∉excluded,(Place.fin v).dx (Place.fin v).subring=1
  hW1 : ∀ v : {v : FinPlace K//v∉excluded},W v 1=1
  hV1 : ∀ v : {v : FinPlace K//v∉excluded},V v 1=1
  hW : ∀ v : {v : FinPlace K//v∉excluded},IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v)
  hV : ∀ v : {v : FinPlace K//v∉excluded},IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v)
  hWE : ∀ v : {v : FinPlace K//v∉excluded},HasMinusculeEigenvalues v.val (α v) (W v)
  hVE : ∀ v : {v : FinPlace K//v∉excluded},HasMinusculeEigenvalues v.val (β v) (V v)
  f : boundedConstituent χ₁ μ S₁
  g : boundedConstituent χ₂ μ S₂
  hf : IsArchRapidSmooth μ χ₁ S₁ hS₁ f
  hg : IsArchRapidSmooth μ χ₂ S₂ hS₂ g
  system : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ {v|v∉excluded} W V
    (eulerExceptionalBlock excluded:Set (Place K)) f g

set_option maxHeartbeats 700000 in
/-- Select the actual common normalized input from two irreducible
cuspidal constituents. -/
theorem exists_compactRowPairInput_on_cofinal
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K)) :
    ∃ F₁ : Finset (FinPlace K), F₀⊆F₁ ∧
      ∀ F : Finset (FinPlace K),F₁⊆F →
        ∃ Q : CompactRowPairInput μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,Q.excluded=F := by
  obtain ⟨F₁,hF₁,h⟩ :=
    cuspidalConstituents_exists_compact_mirabolic_tests_on_cofinal μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
      hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀
  refine ⟨F₁,hF₁,?_⟩
  intro F hF
  obtain ⟨α,β,W,V,hgood,f,g,hf,hg,_,_,hSys⟩ := h F hF
  let I := {v : FinPlace K//v∉F}
  let a (v : FinPlace K) := if hv:v∉F then SatakeParameter.ofInducingValues (α ⟨v,hv⟩)
    else SatakeParameter.ofInducingValues (fun _ : Fin (n+1)=>1)
  let b (v : FinPlace K) := if hv:v∉F then SatakeParameter.ofInducingValues (β ⟨v,hv⟩)
    else SatakeParameter.ofInducingValues (fun _ : Fin (n+1)=>1)
  have hα (v : I) : SatakeParameter.ofInducingValues (α v)=a v.val := by simp [a,v.property]
  have hβ (v : I) : SatakeParameter.ofInducingValues (β v)=b v.val := by simp [b,v.property]
  have ha (v : I) : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v.val (a v.val) := hα v▸(hgood v).1
  have hb (v : I) : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v.val (b v.val) := hβ v▸(hgood v).2.1
  have hfdx (v : FinPlace K) (hv : v∉F) : (Place.fin v).dx (Place.fin v).subring=1 :=
    (hgood ⟨v,hv⟩).2.2.2.1
  exact ⟨⟨F,a,b,α,β,W,V,hα,hβ,ha,hb,fun v=>(hgood v).2.2.1,hfdx,
    fun v=>(hgood v).2.2.2.2.1,fun v=>(hgood v).2.2.2.2.2.1,
    fun v=>(hgood v).2.2.2.2.2.2.1,fun v=>(hgood v).2.2.2.2.2.2.2.1,
    fun v=>(hgood v).2.2.2.2.2.2.2.2.1,fun v=>(hgood v).2.2.2.2.2.2.2.2.2,
    f,g,hf,hg,hSys⟩,rfl⟩

section Pair
variable (Q : CompactRowPairInput μ χ₁ χ₂ S₁ S₂ hS₁ hS₂)

private theorem CompactRowPairInput.cross_family :
    Nonempty (CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ Q.excluded Q.f Q.g) := by
  have hfin (v : FinPlace K) (hv : v∈Q.excluded) :
      IsFinitePlaceSmoothBoundedCusp μ χ₁ S₁ hS₁ v Q.f ∧
      IsFinitePlaceSmoothBoundedCusp μ χ₂ S₂ hS₂ v Q.g :=
    Q.system.2.2.2.2.2 v (place_fin_mem_eulerExceptionalBlock Q.excluded v |>.mpr hv)
  exact nonempty_compactCuspRowFamily (K:=K) (n:=n) μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    Q.excluded Q.f Q.g Q.hf Q.hg hfin

private theorem CompactRowPairInput.cross_hasProd (s : ℂ) (hs : 2*σ+1<s.re) :
    HasProd (fun v : {v : FinPlace K//v∉Q.excluded}=>∫ q,
        intrinsicEqualRankIntegrand v.val (Q.W v) (fun z=>star (Q.V v z)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v.val)
      (partialRankinSelbergL Q.excluded Q.a (fun v=>(Q.b v).reciprocal) s) := by
  have hu₁ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁ hS₁
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hu₂ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂ hS₂
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₂)
  exact (partialRankinSelbergL_hasProd_intrinsicWhittaker (E:=S₁) (F:=S₂) Q.excluded
    hu₁ hu₂ Q.a Q.b Q.α Q.β Q.W Q.V Q.hα Q.hβ Q.ha Q.hb Q.hψ
    Q.hW Q.hV Q.hWE Q.hVE Q.hW1 Q.hV1 s hs).2.1

/-- The genuine cross-pair integral on the common exclusion set. -/
theorem CompactRowPairInput.exists_cross
    (ω : CFT.Hecke K) (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ J : CompactRowEulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ Q.excluded Q.a Q.b ω,
      J.f=Q.f ∧ J.g=Q.g := by
  obtain ⟨D⟩ := Q.cross_family μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
  have hc₁ (t : Idele K) (z : G) :
      Q.f.val.val (scalarAdelicGL (n+1) t*z)=(ω₁ t:ℂ)*Q.f.val.val z :=
    boundedConstituent_centralLaw μ χ₁ S₁ hS₁ ω₁ hω₁ Q.f t z
  have hc₂ (t : Idele K) (z : G) :
      Q.g.val.val (scalarAdelicGL (n+1) t*z)=(ω₂ t:ℂ)*Q.g.val.val z :=
    boundedConstituent_centralLaw μ χ₂ S₂ hS₂ ω₂ hω₂ Q.g t z
  have hc (v : eulerExceptionalBlock Q.excluded) :
      ∃ φ : mirabolicSubgroup (n+1) v.val.Completion→ℂ,
        HasCompactSupportModulo (mirabolicUnipotentInclusion n v.val.Completion) φ ∧
        Q.f∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val φ ∧
        Q.g∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val φ :=
    Q.system.2.2.2.2.1 v.val v.property
  exact D.exists_eulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ Q.a Q.b ω
    Q.W Q.V Q.hW Q.hV Q.hW1 Q.hV1 (Q.cross_hasProd μ χ₁ χ₂ S₁ S₂ hS₁ hS₂)
    Q.hdx Q.system.2.2.1 Q.system.2.2.2.1 Q.hf Q.hg
    ω₁ ω₂ hc₁ hc₂ hω Q.system.1 Q.system.2.1 hc

end Pair


include μC in
/-- Jacquet--Shalika II, Remark 3.8 (p.804): genuine meromorphic
continuation of the partial equal-rank Rankin--Selberg function.
Here the two actual unitary cuspidal constituents have a finite-order
central-character ratio. For every sufficiently large common finite
exclusion set the actual intrinsic Euler function continues to the
whole complex plane; on the real axis only 0 and 1 are possible
singularities for the trivial ratio, and the other ratios have none.
All analytic input is constructed by the true compact joint mirabolic
integral and its nonzero exceptional Mellin factor. -/
theorem cuspidalConstituents_exists_partialL_continuation_on_cofinal
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K))
    (ω : CFT.Hecke K) (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ F₁ : Finset (FinPlace K),F₀⊆F₁ ∧
      ∀ F : Finset (FinPlace K),F₁⊆F →
        ∃ a b : FinPlace K→SatakeParameter (n+1),
          (∀ v∉F,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v (a v)) ∧
          (∀ v∉F,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v (b v)) ∧
          ∃ M : IntrinsicPartialRS F a b,
            ∀ r : ℝ,ω≠1→AnalyticAt ℂ M.value (r:ℂ) := by
  obtain ⟨F₁,hF₁,h⟩ := exists_compactRowPairInput_on_cofinal μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀
  refine ⟨F₁,hF₁,?_⟩
  intro F hF
  obtain ⟨Q,hQ⟩ := h F hF
  subst F
  obtain ⟨J,_,_⟩ := Q.exists_cross μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω ω₁ ω₂ hω₁ hω₂ hω
  obtain ⟨M,hM,hML,_,_,_,hReal⟩ :=
    J.exists_meromorphic_partialL μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC Q.a Q.b ω Q.ha Q.hb
      (mirabolicBaseIdele K) (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  exact ⟨Q.a,Q.b,fun v hv=>Q.ha ⟨v,hv⟩,fun v hv=>Q.hb ⟨v,hv⟩,
    ⟨M,hM,hML,fun r h0 h1=>hReal r (fun _=>⟨h0,h1⟩)⟩,
    fun r hw=>hReal r (fun he=>(hw he).elim)⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
