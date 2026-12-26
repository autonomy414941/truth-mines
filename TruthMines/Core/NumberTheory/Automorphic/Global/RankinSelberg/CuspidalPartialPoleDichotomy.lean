/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialRSNonvanishing

/-! The exact pole order of a genuine cuspidal pair with finite central ratio. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Set
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.RepresentationTheory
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

end TruthMines.Core.NumberTheory.Automorphic.Global
