/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.FibrePoleArgument
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.FibreCentralPair

/-! Arthur--Clozel III.3.1, recognition of genuine cuspidal constituents
from their common unramified cyclic base-change parameters, generalized to finite abelian
extensions using the abelian Euler projection formula. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix Filter Set Topology MeasureTheory
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open scoped Classical IsMulCommutative
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {F L : IntermediateField ℚ ℂ} [hF : NumberField F] [hL : NumberField L]
variable (e : F≤L) [letI := incAlg e; IsGalois F L]
  [letI := incAlg e; IsMulCommutative Gal(L/F)]
variable {n : ℕ}
variable (μ : Measure (normOneGL (n+1) F)) [hμ : μ.IsHaarMeasure]
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert (K:=F) (n:=n+1) μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction (K:=F) (n:=n+1) μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction (K:=F) (n:=n+1) μ (Nat.succ_pos n) χ₂) S₂)
local notation "π₁" => cuspidalSummandAction (K:=F) (n:=n) μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction (K:=F) (n:=n) μ χ₂ S₂ hS₂
local notation "C" => heckeBaseChangeKer e

private theorem eventually_choose_pairs {X A B : Type*} (f : Filter X) (a₀ : A) (b₀ : B)
    (R : X→A→B→Prop) (h : ∀ᶠ x in f,∃ a b,R x a b) :
    ∃ a : X→A,∃ b : X→B,∀ᶠ x in f,R x (a x) (b x) := by
  have hchoose (x : X) : ∃ a b,(∃ a' b',R x a' b') → R x a b := by
    by_cases hx : ∃ a' b',R x a' b'
    · obtain ⟨a,b,hab⟩ := hx
      exact ⟨a,b,fun _=>hab⟩
    · exact ⟨a₀,b₀,fun he=>False.elim (hx he)⟩
  choose a b hab using hchoose
  exact ⟨a,b,h.mono fun x hx=>hab x hx⟩

private theorem exists_finset_of_cofinite {X : Type*} {P : X→Prop}
    (h : ∀ᶠ x in cofinite,P x) : ∃ E : Finset X,∀ x∉E,P x := by
  refine ⟨(eventually_cofinite.mp h).toFinset,?_⟩
  intro x hx
  by_contra hn
  exact hx ((eventually_cofinite.mp h).mem_toFinset.mpr hn)

set_option maxHeartbeats 600000 in
include μC in
/-- Genuine abelian base-change fibres: equality of the actual unramified
base-change parameters at almost every finite place forces a single
finite-order determinant twist from the norm-kernel character group. -/
theorem cuspidalConstituents_exists_normKernel_twist
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal (K:=F) (n:=n) μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal (K:=F) (n:=n) μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (hmatch : ∀ᶠ v : FinPlace F in cofinite,∃ a b : SatakeParameter (n+1),
      IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w ∈ Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w) :
    ∃ η : C,χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂ := by
  letI := incAlg e
  let fallback : SatakeParameter (n+1) := ⟨Multiset.replicate (n+1) 1,by simp⟩
  let R : FinPlace F → SatakeParameter (n+1) → SatakeParameter (n+1) → Prop :=
    fun v a b => IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧
      IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w∈Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w
  have hmatch' : ∀ᶠ v in cofinite,∃ a b,R v a b := hmatch
  have hfamily : ∃ a : FinPlace F→SatakeParameter (n+1),∃ b : FinPlace F→SatakeParameter (n+1),
      ∀ᶠ v in cofinite,R v (a v) (b v) := by
    apply eventually_choose_pairs (f:=cofinite) (a₀:=fallback) (b₀:=fallback) (R:=R)
    exact hmatch'
  obtain ⟨a,b,hgood₀⟩ := hfamily
  have hgood : ∀ᶠ v : FinPlace F in cofinite,
      IsAdelicSatakeParameter (E:=S₁) π₁ v (a v) ∧
      IsAdelicSatakeParameter (E:=S₂) π₂ v (b v) ∧
      ∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w := hgood₀
  have hpair : ∃ ω₁ ω₂ : Idele F→*Circle,∃ ξ : CFT.Hecke F,
      HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁ ∧
      HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂ ∧
      ∀ t,(ξ t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ) := by
    apply cuspidalConstituents_central_ratio_from_cofinite_parameters
      (e:=e) (a:=a) (b:=b) (hμ:=hμ)
    · exact hc₁
    · exact hc₂
    · exact hmin₁
    · exact hmin₂
    · exact hS₁₀
    · exact hS₂₀
    · exact hgood
  obtain ⟨ω₁,ω₂,ξ,hω₁,hω₂,hξ⟩ := hpair
  obtain ⟨E₀,hE₀⟩ := exists_finset_of_cofinite (hgood.and (eventually_unramified_degree_sum e))
  apply cuspidalConstituents_recognition_from_parameters (F:=F) (L:=L) (n:=n)
    (e:=e) (μC:=μC) (hμ:=hμ) (hS₁:=hS₁) (hS₂:=hS₂) (a:=a) (b:=b) (E₀:=E₀)
    (ω₁:=ω₁) (ω₂:=ω₂) (ξ:=ξ)
  · exact hc₁
  · exact hc₂
  · exact hmin₁
  · exact hmin₂
  · exact hS₁₀
  · exact hS₂₀
  · exact fun v hv=>(hE₀ v hv).1.1
  · exact fun v hv=>(hE₀ v hv).1.2.1
  · exact fun v hv=>(hE₀ v hv).2
  · exact fun v hv=>(hE₀ v hv).1.2.2
  · exact hω₁
  · exact hω₂
  · exact hξ

/-- Twisting by a genuine norm-kernel character does not change the
cofinite base-change Satake data of an actual cuspidal representation. -/
theorem cuspidalConstituents_matching_of_normKernel_twist
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal (K:=F) (n:=n) μ χ₁ S₁) (hS₁₀ : S₁≠⊥)
    (η : C) (h : χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂) :
    ∀ᶠ v : FinPlace F in cofinite,∃ a b : SatakeParameter (n+1),
      IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w ∈ Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w := by
  obtain ⟨hχ,hT⟩ := h
  subst χ₂
  subst S₂
  letI : Nontrivial S₁ := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h=>hS₁₀ (ClosedSubmodule.toSubmodule_injective h))
  have hparam := cuspidalSummand_unramified_reciprocal μ χ₁ S₁ hS₁ hc₁
    (cuspConstituent_cyclic μ (Nat.succ_pos n) χ₁ S₁ hS₁ hmin₁)
  filter_upwards [hparam,η.val.eventually_unramified] with v hv hη
  obtain ⟨a,ha,_⟩ := hv
  refine ⟨a,a.twistHecke η.val v hη,ha.1,heckeDetTwistConstituent_satake μ χ₁ η.val S₁ hS₁ v hη a ha.1,?_⟩
  intro w hw
  exact (baseChange_twist_normKernel e η v w ((Artin.mem_above e v).mp hw) hη a).symm

set_option maxHeartbeats 350000 in
include μC in
/-- The full fibre recognition equivalence for genuine irreducible
cuspidal constituents. This is not the existence of a global lift. -/
theorem cuspidalConstituents_baseChange_fibre_iff_normKernel_twist
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal (K:=F) (n:=n) μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal (K:=F) (n:=n) μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) :
    (∀ᶠ v : FinPlace F in cofinite,∃ a b : SatakeParameter (n+1),
      IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w ∈ Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w) ↔
      ∃ η : C,χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂ :=
  ⟨cuspidalConstituents_exists_normKernel_twist (μC:=μC) e μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
      hc₁ hc₂ hmin₁ hmin₂ hS₁₀ hS₂₀,
    fun ⟨η,h⟩=>cuspidalConstituents_matching_of_normKernel_twist e μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hc₁ hmin₁ hS₁₀ η h⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
