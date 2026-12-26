/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FactorComparison
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # Strong multiplicity one for global cuspidal GL

The direct Piatetski–Shapiro argument compares the true unramified
spherical evaluations at almost all finite places. Full central
characters are forced to agree by weak approximation. The remaining
local factors are synchronized on actual bounded cusp vectors using
compact finite-place and Archimedean Fourier synthesis. Genuine
mirabolic Whittaker injectivity then identifies the forms and therefore
their closed irreducible Petersson constituents.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]

section Single
variable (χ : Multiplicative ℝ→*Circle)
variable (S : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "B" => boundedConstituent χ μ S
local notation "π" => cuspidalSummandAction μ χ S hS

private theorem boundedConstituent_centralLaw (ω : Idele K→*Circle)
    (hω : HasCentralAction (E:=S) π (scalarAdelicGL (n+1)) ω) (f : B) :
    ∀ t g,f.val.val (scalarAdelicGL (n+1) t*g)=(ω t:ℂ)*f.val.val g := by
  let F := boundedConstituentToActual χ μ S f
  have hF : cuspidalPeterssonVector χ μ F∈S := f.property.1.2
  apply fixedCusp_centralLaw_of_scalarAction μ χ F ω
  intro t
  exact congrArg Subtype.val (hω t ⟨cuspidalPeterssonVector χ μ F,hF⟩)

private theorem boundedConstituent_ne_zero_at_some_point (f : B)
    (hf : boundedWhittakerAt μ χ S 1 f=1) : ∃ g,f.val.val g≠0 := by
  by_contra! h
  have he : f=0 := by apply Subtype.ext; apply Subtype.ext; ext g; exact h g
  rw [he,map_zero] at hf
  exact zero_ne_one hf

private theorem boundedConstituent_petersson_ne_zero (f : B)
    (hf : boundedWhittakerAt μ χ S 1 f=1) : boundedCuspToPetersson μ f.val≠0 := by
  intro hz
  let F := boundedConstituentToActual χ μ S f
  have hF : F=0 := by
    apply centralCuspToL2_injective (Nat.succ_pos n) χ μ
    rw [map_zero]
    exact congrArg Subtype.val hz
  have he : f=0 := by
    apply Subtype.ext
    apply Subtype.ext
    ext g
    exact congrArg (fun x : squareCuspWithCharacter χ μ=>x.val.val.val g) hF
  rw [he,map_zero] at hf
  exact zero_ne_one hf

private theorem unique_cuspConstituent_parameter
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R→R≤S→R≠⊥→R=S)
    (v : FinPlace K) (a b : SatakeParameter (n+1))
    (ha : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) π v a) (hb : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) π v b) : a=b := by
  letI : CompleteSpace S := S.isClosed.completeSpace_coe
  letI := ha.1
  obtain ⟨c,_,hc⟩ := existsUnique_adelicSatakeParameter (E:=S) π
    (closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ) S hS
      (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ))
    (cuspConstituent_cyclic μ (Nat.succ_pos n) χ S hS hmin) v
  exact (hc a ha).trans (hc b hb).symm

end Single

variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "π₁" => cuspidalSummandAction μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction μ χ₂ S₂ hS₂

set_option maxHeartbeats 1200000 in
private theorem boundedConstituent_eq_of_same_center_and_mirabolic
    (ω : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω)
    (x₁ : B₁) (x₂ : B₂)
    (h : CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ univ x₁ x₂) :
    x₁.val=x₂.val := by
  let f₁ := boundedCuspToCusp x₁.val
  let f₂ := boundedCuspToCusp x₂.val
  let f := f₁-f₂
  let ω' := Circle.toUnits.comp (ω.comp Idele.unitsEquiv.symm.toMonoidHom)
  have hcent (g : G) (z : (Adele K)ˣ) :
      f.val (g*Gn.scalar (n+1) z)=(ω' z:ℂ)*f.val g := by
    let t := Idele.unitsEquiv.symm z
    have hz : scalarAdelicGL (n+1) t=Gn.scalar (n+1) z := by
      change Gn.scalar (n+1) (Idele.unitsEquiv t)=_
      rw [Idele.unitsEquiv.apply_symm_apply]
    have hcomm : Commute (scalarAdelicGL (n+1) t) g := GeneralLinearGroup.scalar_commute _ _
    rw [←hz,←hcomm.eq]
    change f₁.val (scalarAdelicGL (n+1) t*g)-f₂.val (scalarAdelicGL (n+1) t*g)=_
    rw [show f₁.val (scalarAdelicGL (n+1) t*g)= (ω t:ℂ)*f₁.val g from
      boundedConstituent_centralLaw μ χ₁ S₁ hS₁ ω hω₁ x₁ t g,
      show f₂.val (scalarAdelicGL (n+1) t*g)= (ω t:ℂ)*f₂.val g from
      boundedConstituent_centralLaw μ χ₂ S₂ hS₂ ω hω₂ x₂ t g]
    change (ω t:ℂ)*f₁.val g-(ω t:ℂ)*f₂.val g=(ω t:ℂ)*(f₁.val g-f₂.val g)
    ring
  have hzero (g : G) (hg : g∈mirabolicSubgroup (n+1) (Adele K)) :
      globalWhittakerCoeff f.val g=0 := by
    have he := congrFun (congrArg Subtype.val ((cuspidalWhittakerTransform (n+1) K).map_sub f₁ f₂)) g
    change globalWhittakerCoeff f.val g=globalWhittakerCoeff f₁.val g-globalWhittakerCoeff f₂.val g at he
    rw [he,sub_eq_zero]
    exact commonPlaceFactors_eq_mirabolic μ χ₁ χ₂ S₁ S₂ x₁ x₂ h g hg
  have hF := f.property.eq_zero_of_mirabolic_whittaker_zero n ω' hcent hzero
  apply Subtype.ext
  ext g
  exact sub_eq_zero.mp (congrFun hF g)

private structure CommonGoodFactorData where
  good : Set (FinPlace K)
  cofinite_good : good∈cofinite
  U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ
  x₁ : B₁
  x₂ : B₂
  hF₁ : x₁∈whittakerFactorClosed μ χ₁ S₁ good U
  hF₂ : x₂∈whittakerFactorClosed μ χ₂ S₂ good U
  hx₁ : boundedWhittakerAt μ χ₁ S₁ 1 x₁=1
  hx₂ : boundedWhittakerAt μ χ₂ S₂ 1 x₂=1

set_option maxHeartbeats 900000 in
private theorem matched_intrinsic_factors
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (v : FinPlace K) (a : SatakeParameter (n+1))
    (ha₁ : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v a)
    (ha₂ : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v a)
    (α₁ α₂ : Fin (n+1)→ℂˣ) (U₁ U₂ : FinitePlaceGL (n+1) v→ℂ)
    (hD₁ : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v (SatakeParameter.ofInducingValues α₁) ∧
      IsConductorZero v (StandardCharacter.standardGenericCharacter (n:=n+1) v) ∧ U₁ 1=1 ∧
      IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) U₁ ∧
      HasMinusculeEigenvalues v α₁ U₁)
    (hD₂ : IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v (SatakeParameter.ofInducingValues α₂) ∧
      IsConductorZero v (StandardCharacter.standardGenericCharacter (n:=n+1) v) ∧ U₂ 1=1 ∧
      IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) U₂ ∧
      HasMinusculeEigenvalues v α₂ U₂) : U₁=U₂ := by
  obtain ⟨h₁,hψ,hW₁,hsp₁,he₁⟩ := hD₁
  obtain ⟨h₂,_,hW₂,hsp₂,he₂⟩ := hD₂
  have hα₁ := unique_cuspConstituent_parameter μ χ₁ S₁ hS₁ hmin₁ v _ _ h₁ ha₁
  have hα₂ := unique_cuspConstituent_parameter μ χ₂ S₂ hS₂ hmin₂ v _ _ h₂ ha₂
  exact intrinsicWhittaker_factor_eq_of_parameter_eq v _ _ (hα₁.trans hα₂.symm)
    _ _ hψ hsp₁ hsp₂ he₁ he₂ hW₁ hW₂

set_option maxHeartbeats 1600000 in
private theorem exists_commonGoodFactorData
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (hsat : ∀ᶠ v : FinPlace K in cofinite,∃ a : SatakeParameter (n+1),
      IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v a) :
    Nonempty (CommonGoodFactorData μ χ₁ χ₂ S₁ S₂) := by
  obtain ⟨good₁,hg₁,α₁,U₁,hU₁,x₁,hF₁,hx₁⟩ :=
    exists_boundedConstituent_normalizedFactors μ χ₁ S₁ hS₁ hc₁ hmin₁ hS₁₀
  obtain ⟨good₂,hg₂,α₂,U₂,hU₂,x₂,hF₂,hx₂⟩ :=
    exists_boundedConstituent_normalizedFactors μ χ₂ S₂ hS₂ hc₂ hmin₂ hS₂₀
  let good : Set (FinPlace K) := {v|v∈good₁ ∧ v∈good₂ ∧
    ∃ a : SatakeParameter (n+1),IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v a}
  have hg : good∈cofinite := by
    filter_upwards [hg₁,hg₂,hsat] with v h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  let U (v : good) := U₁ ⟨v.val,v.prop.1⟩
  have hUeq (v : good) : U v=U₂ ⟨v.val,v.prop.2.1⟩ := by
    obtain ⟨a,ha₁,ha₂⟩ := v.prop.2.2
    exact matched_intrinsic_factors μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hmin₁ hmin₂ v.val a ha₁ ha₂
      (α₁ ⟨v.val,v.prop.1⟩) (α₂ ⟨v.val,v.prop.2.1⟩) (U₁ ⟨v.val,v.prop.1⟩) (U₂ ⟨v.val,v.prop.2.1⟩)
      (hU₁ ⟨v.val,v.prop.1⟩) (hU₂ ⟨v.val,v.prop.2.1⟩)
  refine ⟨⟨good,hg,U,x₁,x₂,?_,?_,hx₁,hx₂⟩⟩
  · apply (mem_whittakerFactorClosed_iff μ χ₁ S₁ good U x₁).mpr
    intro v g hg q
    exact (mem_whittakerFactorClosed_iff μ χ₁ S₁ good₁ U₁ x₁).mp hF₁ ⟨v.val,v.prop.1⟩ g hg q
  · apply (mem_whittakerFactorClosed_iff μ χ₂ S₂ good U x₂).mpr
    intro v g hg q
    rw [hUeq]
    exact (mem_whittakerFactorClosed_iff μ χ₂ S₂ good₂ U₂ x₂).mp hF₂ ⟨v.val,v.prop.2.1⟩ g hg q

set_option maxHeartbeats 1200000 in
private theorem CommonGoodFactorData.sameCentralCharacters
    (D : CommonGoodFactorData μ χ₁ χ₂ S₁ S₂)
    (ω₁ ω₂ : Idele K→*Circle) (hω₁c : Continuous ω₁) (hω₂c : Continuous ω₂)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂) : ω₁=ω₂ := by
  have hωx₁ := boundedConstituent_centralLaw μ χ₁ S₁ hS₁ ω₁ hω₁ D.x₁
  have hωx₂ := boundedConstituent_centralLaw μ χ₂ S₂ hS₂ ω₂ hω₂ D.x₂
  have hp₁ := fullCentralCharacter_principal_of_nonzero ω₁ D.x₁.val.prop.left_invariant
    (boundedConstituent_ne_zero_at_some_point μ χ₁ S₁ D.x₁ D.hx₁) hωx₁
  have hp₂ := fullCentralCharacter_principal_of_nonzero ω₂ D.x₂.val.prop.left_invariant
    (boundedConstituent_ne_zero_at_some_point μ χ₂ S₂ D.x₂ D.hx₂) hωx₂
  apply fullCentralCharacter_eq_of_eventually_good ω₁ ω₂ hω₁c hω₂c hp₁ hp₂
  filter_upwards [D.cofinite_good] with v hv u
  have h₁ := globalWhittaker_factor_centerValue v (globalWhittakerCoeff D.x₁.val.val) ω₁
    (D.U ⟨v,hv⟩) ⟨1,by change boundedWhittakerAt μ χ₁ S₁ 1 D.x₁≠0; rw [D.hx₁]; exact one_ne_zero⟩
    (globalWhittakerCoeff_central ω₁ hωx₁)
    (fun g hg x=>(mem_whittakerFactorClosed_iff μ χ₁ S₁ D.good D.U D.x₁).mp D.hF₁ ⟨v,hv⟩ g hg x) u
  have h₂ := globalWhittaker_factor_centerValue v (globalWhittakerCoeff D.x₂.val.val) ω₂
    (D.U ⟨v,hv⟩) ⟨1,by change boundedWhittakerAt μ χ₂ S₂ 1 D.x₂≠0; rw [D.hx₂]; exact one_ne_zero⟩
    (globalWhittakerCoeff_central ω₂ hωx₂)
    (fun g hg x=>(mem_whittakerFactorClosed_iff μ χ₂ S₂ D.good D.U D.x₂).mp D.hF₂ ⟨v,hv⟩ g hg x) u
  exact Circle.ext (h₁.symm.trans h₂)

private theorem CommonGoodFactorData.placeFactors
    (D : CommonGoodFactorData μ χ₁ χ₂ S₁ S₂) :
    (Place.fin '' D.good : Set (Place K))∈cofinite ∧
      CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ (Place.fin '' D.good) D.x₁ D.x₂ := by
  constructor
  · apply Place.eventually_iff_fin.mpr
    filter_upwards [D.cofinite_good] with v hv
    exact ⟨v,hv,rfl⟩
  · refine ⟨D.hx₁,D.hx₂,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    let φ (p : mirabolicSubgroup (n+1) (Place.fin v).Completion) := D.U ⟨v,hv⟩ p.val
    refine ⟨φ,?_,?_⟩
    · apply (mem_whittakerPlaceFactorClosed_iff μ χ₁ S₁ (.fin v) φ _).mpr
      intro g hg q
      exact ((mem_whittakerFactorClosed_iff μ χ₁ S₁ D.good D.U _).mp D.hF₁ ⟨v,hv⟩ g hg q.val).trans (mul_comm _ _)
    · apply (mem_whittakerPlaceFactorClosed_iff μ χ₂ S₂ (.fin v) φ _).mpr
      intro g hg q
      exact ((mem_whittakerFactorClosed_iff μ χ₂ S₂ D.good D.U _).mp D.hF₂ ⟨v,hv⟩ g hg q.val).trans (mul_comm _ _)

set_option maxHeartbeats 1200000 in
/-- Piatetski–Shapiro's strong multiplicity one theorem for the
cuspidal spectrum of GL_n over every number field (positive n).
Two actual nonzero irreducible closed Petersson constituents with
equal native Satake parameters at almost all finite places are the
same constituent, and their split central characters coincide.
No unproved global Rankin–Selberg continuation, analytic
multiplicity assertion, or abstract factorization is used. -/
theorem strongMultiplicityOne_cuspidalConstituents
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (hsat : ∀ᶠ v : FinPlace K in cofinite,∃ a : SatakeParameter (n+1),
      IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v a) :
    χ₁=χ₂ ∧ S₁=S₂ := by
  obtain ⟨D⟩ := exists_commonGoodFactorData μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hc₁ hc₂ hmin₁ hmin₂ hS₁₀ hS₂₀ hsat
  obtain ⟨ω₁,hω₁c,hω₁⟩ := cuspConstituent_hasCentralCharacter μ χ₁ hc₁ S₁ hS₁ hmin₁ hS₁₀
  obtain ⟨ω₂,hω₂c,hω₂⟩ := cuspConstituent_hasCentralCharacter μ χ₂ hc₂ S₂ hS₂ hmin₂ hS₂₀
  have hωeq := CommonGoodFactorData.sameCentralCharacters μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D ω₁ ω₂ hω₁c hω₂c hω₁ hω₂
  obtain ⟨hs,hcommon⟩ := CommonGoodFactorData.placeFactors μ χ₁ χ₂ S₁ S₂ D
  obtain ⟨y₁,y₂,hy⟩ := exists_commonPlaceFactors_all μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ _ hs D.x₁ D.x₂ hcommon
  have he : y₁.val=y₂.val := boundedConstituent_eq_of_same_center_and_mirabolic μ χ₁ χ₂ S₁ S₂
    hS₁ hS₂ ω₁ hω₁ (hωeq.symm▸hω₂) y₁ y₂ hy
  obtain ⟨g,hg⟩ := boundedConstituent_ne_zero_at_some_point μ χ₁ S₁ y₁ hy.1
  have hχ : χ₁=χ₂ := by
    apply MonoidHom.ext
    intro t
    apply Circle.ext
    have h₁ := y₁.prop.1.1 g (Multiplicative.toAdd t)
    have h₂ := y₂.prop.1.1 g (Multiplicative.toAdd t)
    change y₁.val.val (g*splitCenter (n+1) (Multiplicative.toAdd t))=
      (χ₁ t:ℂ)*y₁.val.val g at h₁
    change y₂.val.val (g*splitCenter (n+1) (Multiplicative.toAdd t))=
      (χ₂ t:ℂ)*y₂.val.val g at h₂
    rw [←he] at h₂
    exact mul_right_cancel₀ hg (h₁.symm.trans h₂)
  refine ⟨hχ,?_⟩
  have hz₁ : boundedCuspToPetersson μ y₁.val∈S₁ := y₁.prop.1.2
  have hz₂ : boundedCuspToPetersson μ y₁.val∈S₂ := he.symm▸y₂.prop.1.2
  have hz₀ := boundedConstituent_petersson_ne_zero μ χ₁ S₁ y₁ hy.1
  have hI₀ : S₁⊓S₂≠⊥ := by
    intro hI
    have hm : boundedCuspToPetersson μ y₁.val∈S₁⊓S₂ := ⟨hz₁,hz₂⟩
    rw [hI,ClosedSubmodule.mem_bot] at hm
    exact hz₀ hm
  have hI₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) (S₁⊓S₂) := by
    intro a z hz
    refine ⟨hS₁ a z hz.1,?_⟩
    rw [hχ]
    exact hS₂ a z hz.2
  have hI₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) (S₁⊓S₂) := by
    rw [←hχ]; exact hI₁
  exact (hmin₁ _ hI₁ inf_le_left hI₀).symm.trans (hmin₂ _ hI₂ inf_le_right hI₀)

end TruthMines.Core.NumberTheory.Automorphic.Global
end
