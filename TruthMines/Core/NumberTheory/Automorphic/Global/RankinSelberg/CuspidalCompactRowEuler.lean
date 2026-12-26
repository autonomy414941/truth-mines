/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowEulerData
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StrongMultiplicityOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # Genuine variable compact-row Euler integral for cuspidal GL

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

/-- Simultaneous actual input from the compact mirabolic realization.
The good finite set and the original normalized representatives are
retained, allowing three separate Euler constructions on one set. -/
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

/-- The pair data on some finite set containing the prescribed exceptions. -/
theorem exists_compactRowPairInput
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K)) :
    ∃ Q : CompactRowPairInput μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,F₀⊆Q.excluded := by
  obtain ⟨F,hF,h⟩ := exists_compactRowPairInput_on_cofinal μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀
  obtain ⟨Q,hQ⟩ := h F (Finset.Subset.refl _)
  refine ⟨Q,?_⟩
  rw [hQ]
  exact hF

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

section Pair
variable (Q : CompactRowPairInput μ χ₁ χ₂ S₁ S₂ hS₁ hS₂)

private theorem center_self (ω : Idele K→*Circle) (t : Idele K) :
    ((1:CFT.Hecke K) t:ℂ)=(ω t:ℂ)*star (ω t:ℂ) := by
  rw [Complex.star_def,Complex.mul_conj']
  simp

private def CompactRowPairInput.diagonal₁ :
    CompactRowPairInput μ χ₁ χ₁ S₁ S₁ hS₁ hS₁ where
  excluded := Q.excluded
  a := Q.a
  b := Q.a
  α := Q.α
  β := Q.α
  W := Q.W
  V := Q.W
  hα := Q.hα
  hβ := Q.hα
  ha := Q.ha
  hb := Q.ha
  hψ := Q.hψ
  hdx := Q.hdx
  hW1 := Q.hW1
  hV1 := Q.hW1
  hW := Q.hW
  hV := Q.hW
  hWE := Q.hWE
  hVE := Q.hWE
  f := Q.f
  g := Q.f
  hf := Q.hf
  hg := Q.hf
  system := by
    obtain ⟨hf,_hg,hW,_hV,hφ,hfin⟩ := Q.system
    refine ⟨hf,hf,hW,hW,?_,?_⟩
    · intro v hv
      obtain ⟨φ,hc,hfφ,_hgφ⟩ := hφ v hv
      exact ⟨φ,hc,hfφ,hfφ⟩
    · intro v hv
      exact ⟨(hfin v hv).1,(hfin v hv).1⟩

private def CompactRowPairInput.diagonal₂ :
    CompactRowPairInput μ χ₂ χ₂ S₂ S₂ hS₂ hS₂ where
  excluded := Q.excluded
  a := Q.b
  b := Q.b
  α := Q.β
  β := Q.β
  W := Q.V
  V := Q.V
  hα := Q.hβ
  hβ := Q.hβ
  ha := Q.hb
  hb := Q.hb
  hψ := Q.hψ
  hdx := Q.hdx
  hW1 := Q.hV1
  hV1 := Q.hV1
  hW := Q.hV
  hV := Q.hV
  hWE := Q.hVE
  hVE := Q.hVE
  f := Q.g
  g := Q.g
  hf := Q.hg
  hg := Q.hg
  system := by
    obtain ⟨_hf,hg,_hW,hV,hφ,hfin⟩ := Q.system
    refine ⟨hg,hg,hV,hV,?_,?_⟩
    · intro v hv
      obtain ⟨φ,hc,_hfφ,hgφ⟩ := hφ v hv
      exact ⟨φ,hc,hgφ,hgφ⟩
    · intro v hv
      exact ⟨(hfin v hv).2,(hfin v hv).2⟩

/-- The first self-pair uses the same actual vector in both slots. -/
theorem CompactRowPairInput.exists_self₁
    (ω₁ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁) :
    ∃ J : CompactRowEulerData μ μC χ₁ χ₁ S₁ S₁ hS₁ hS₁ Q.excluded Q.a Q.a 1,
      J.f=J.g := by
  obtain ⟨J,hf,hg⟩ := (Q.diagonal₁ μ χ₁ χ₂ S₁ S₂ hS₁ hS₂).exists_cross
    μ μC χ₁ χ₁ S₁ S₁ hS₁ hS₁ 1 ω₁ ω₁ hω₁ hω₁ (center_self ω₁)
  exact ⟨J,hf.trans hg.symm⟩

/-- The second self-pair uses the same actual vector in both slots. -/
theorem CompactRowPairInput.exists_self₂
    (ω₂ : Idele K→*Circle)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂) :
    ∃ J : CompactRowEulerData μ μC χ₂ χ₂ S₂ S₂ hS₂ hS₂ Q.excluded Q.b Q.b 1,
      J.f=J.g := by
  obtain ⟨J,hf,hg⟩ := (Q.diagonal₂ μ χ₁ χ₂ S₁ S₂ hS₁ hS₂).exists_cross
    μ μC χ₂ χ₂ S₂ S₂ hS₂ hS₂ 1 ω₂ ω₂ hω₂ hω₂ (center_self ω₂)
  exact ⟨J,hf.trans hg.symm⟩

end Pair
/-- The two genuine Satake systems and their three actual Eulerian
integrals, all on one common finite exclusion set. The two self-pairs
use the identical actual vector, not merely the same representation. -/
structure CuspidalRowEulerSystems (ω : CFT.Hecke K) where
  excluded : Finset (FinPlace K)
  a : FinPlace K→SatakeParameter (n+1)
  b : FinPlace K→SatakeParameter (n+1)
  satake₁ : ∀ v∉excluded,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v (a v)
  satake₂ : ∀ v∉excluded,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v (b v)
  cross : CompactRowEulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ excluded a b ω
  self₁ : CompactRowEulerData μ μC χ₁ χ₁ S₁ S₁ hS₁ hS₁ excluded a a 1
  self₂ : CompactRowEulerData μ μC χ₂ χ₂ S₂ S₂ hS₂ hS₂ excluded b b 1
  self₁_same : self₁.f=self₁.g
  self₂_same : self₂.f=self₂.g

/-- One common finite set suffices for the cross-pair and both
self-pairs of two genuine irreducible cuspidal constituents. All
three local products are the intrinsic Euler factors on that same
set, avoiding any later removal of potentially singular factors. -/
theorem cuspidalConstituents_exists_compactRowEulerSystems_on_cofinal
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
        ∃ J : CuspidalRowEulerSystems μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω,J.excluded=F := by
  obtain ⟨F₁,hF₁,h⟩ := exists_compactRowPairInput_on_cofinal μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀
  refine ⟨F₁,hF₁,?_⟩
  intro F hF
  obtain ⟨Q,hQ⟩ := h F hF
  obtain ⟨J,_,_⟩ := Q.exists_cross μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω ω₁ ω₂ hω₁ hω₂ hω
  obtain ⟨J₁,hJ₁⟩ := Q.exists_self₁ μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω₁ hω₁
  obtain ⟨J₂,hJ₂⟩ := Q.exists_self₂ μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω₂ hω₂
  exact ⟨⟨Q.excluded,Q.a,Q.b,fun v hv=>Q.ha ⟨v,hv⟩,fun v hv=>Q.hb ⟨v,hv⟩,
    J,J₁,J₂,hJ₁,hJ₂⟩,hQ⟩

/-- The three integral systems on a common finite exception set. -/
theorem cuspidalConstituents_exists_compactRowEulerSystems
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
    ∃ J : CuspidalRowEulerSystems μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω,F₀⊆J.excluded := by
  obtain ⟨F,hF,h⟩ := cuspidalConstituents_exists_compactRowEulerSystems_on_cofinal μ μC
    χ₁ χ₂ S₁ S₂ hS₁ hS₂ hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀ ω ω₁ ω₂ hω₁ hω₂ hω
  obtain ⟨J,hJ⟩ := h F (Finset.Subset.refl _)
  refine ⟨J,?_⟩
  rw [hJ]
  exact hF

end TruthMines.Core.NumberTheory.Automorphic.Global
end
