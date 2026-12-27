/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialRSNonvanishing

/-! The exact pole order of a genuine cuspidal pair with finite central ratio. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Set
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "σ" => ((n+1+(n+1)*(n+1)+1:ℕ):ℝ)
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)

private theorem meromorphicOrderAt_eq_of_eqOn_rightHalfPlane
    {P Q : ℂ→ℂ} (hP : Meromorphic P) (hQ : Meromorphic Q)
    {c : ℝ} (he : ∀ s,c<s.re→P s=Q s) (z : ℂ) :
    meromorphicOrderAt P z=meromorphicOrderAt Q z := by
  let x : ℂ := (c+1:ℝ)
  have hx : c<x.re := by change c<Complex.re ((c+1:ℝ):ℂ); rw [Complex.ofReal_re]; linarith
  have hnear : ∀ᶠ s in 𝓝[≠] x,c<s.re :=
    (continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hx).filter_mono nhdsWithin_le_nhds
  have hzero : meromorphicOrderAt (P-Q) x=⊤ := meromorphicOrderAt_eq_top_iff.mpr
    (hnear.mono fun s hs=>by change P s-Q s=0; rw [he s hs,sub_self])
  have hm : MeromorphicOn (P-Q) univ := meromorphicOn_univ.mpr (hP.sub hQ)
  have hz := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ z) hzero
  apply meromorphicOrderAt_congr
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with s hs
  exact sub_eq_zero.mp hs

/-- If the two actual cusp constituents are identical, the cross Euler
function has the same meromorphic order as the diagonal. For distinct
constituents the nonvanishing theorem gives order zero. -/
theorem CuspidalPartialRSSystems.cross_order
    (R : CuspidalPartialRSSystems μ χ₁ χ₂ S₁ S₂ hS₁ hS₂)
    (hmin₁ : ∀ A : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) A→A≤S₁→A≠⊥→A=S₁) :
    meromorphicOrderAt R.cross.value 1=if χ₁=χ₂∧S₁=S₂ then (-1:ℤ) else 0 := by
  by_cases h : χ₁=χ₂∧S₁=S₂
  · rw [if_pos h]
    obtain ⟨hχ,hS⟩ := h
    subst χ₂
    subst S₂
    have he : ∀ v∉R.excluded,R.a v=R.b v := by
      intro v hv
      letI : CompleteSpace S₁ := S₁.isClosed.completeSpace_coe
      letI := (R.satake₁ v hv).1
      obtain ⟨b,_,hb⟩ := existsUnique_adelicSatakeParameter (E:=S₁)
        (cuspidalSummandAction μ χ₁ S₁ hS₁)
        (closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁ hS₁
          (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁))
        (cuspConstituent_cyclic μ (Nat.succ_pos n) χ₁ S₁ hS₁ hmin₁) v
      exact (hb _ (R.satake₁ v hv)).trans (hb _ (R.satake₂ v hv)).symm
    have hEq (s : ℂ) (hs : 2*σ+1<s.re) : R.cross.value s=R.self₁.value s := by
      rw [R.cross.agrees s hs,R.self₁.agrees s hs]
      exact congrFun (partialRankinSelbergL_eq_of_eq_outside R.excluded
        (fun _ _=>rfl) (fun v hv=>congrArg SatakeParameter.reciprocal (he v hv).symm)) s
    exact (meromorphicOrderAt_eq_of_eqOn_rightHalfPlane
      (meromorphicOn_univ.mp R.cross.nf.meromorphicOn)
      (meromorphicOn_univ.mp R.self₁.nf.meromorphicOn) hEq 1).trans R.self₁_simple
  · rw [if_neg h]
    have hdiff : χ₁≠χ₂∨S₁≠S₂ := by simpa only [not_and_or] using h
    exact (R.cross.nf (mem_univ 1)).meromorphicOrderAt_eq_zero_iff.mpr
      (R.cross_ne_zero μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hdiff)

variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]

set_option maxHeartbeats 400000 in
include μC in
/-- The classical real-one pole/nonvanishing dichotomy for the actual
partial equal-rank Rankin--Selberg functions of two genuine irreducible
unitary cuspidal constituents with finite-order central-character ratio.
Every sufficiently large common finite exclusion set has the same
complete order criterion: simple pole for the same constituent,
holomorphic and nonzero for distinct constituents. -/
theorem cuspidalConstituents_partialL_exact_order_on_cofinal
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K))
    (ω : CFT.Hecke K) (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) (cuspidalSummandAction μ χ₁ S₁ hS₁) (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) (cuspidalSummandAction μ χ₂ S₂ hS₂) (scalarAdelicGL (n+1)) ω₂)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ F₁ : Finset (FinPlace K),F₀⊆F₁ ∧
      ∀ F : Finset (FinPlace K),F₁⊆F →
        ∃ R : CuspidalPartialRSSystems μ χ₁ χ₂ S₁ S₂ hS₁ hS₂,R.excluded=F ∧
          meromorphicOrderAt R.cross.value 1=if χ₁=χ₂∧S₁=S₂ then (-1:ℤ) else 0 := by
  obtain ⟨F₁,hF₁,h⟩ := cuspidalConstituents_partialL_poles_and_nonvanishing_on_cofinal
    μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀ ω ω₁ ω₂ hω₁ hω₂ hω
  refine ⟨F₁,hF₁,?_⟩
  intro F hF
  obtain ⟨R,hR,_⟩ := h F hF
  exact ⟨R,hR,R.cross_order μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hmin₁⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
