/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialSelf
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalOrthogonality
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # Genuine cuspidal equal-rank partial Rankin--Selberg continuation

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents; no analytic properties
of their Euler factors are stipulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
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
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open TruthMines.Core.Analysis.Meromorphic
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

private theorem splitCharacter_eq_of_center
    (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (he : ∀ t,(ω₁ t:ℂ)*star (ω₂ t:ℂ)=1)
    (f : boundedConstituent χ₁ μ S₁) (g : boundedConstituent χ₂ μ S₂)
    (hf : boundedWhittakerAt μ χ₁ S₁ 1 f=1)
    (hg : boundedWhittakerAt μ χ₂ S₂ 1 g=1) : χ₁=χ₂ := by
  obtain ⟨x,hx⟩ := boundedConstituent_ne_zero_at_some_point μ χ₁ S₁ f hf
  obtain ⟨y,hy⟩ := boundedConstituent_ne_zero_at_some_point μ χ₂ S₂ g hg
  apply MonoidHom.ext
  intro t
  apply Circle.ext
  let s := Multiplicative.toAdd t/(n+1:ℕ)
  let z := moduleCenter K s
  have hz : scalarAdelicGL (n+1) z=splitCenter (n+1) (Multiplicative.toAdd t) := by
    rw [scalarAdelicGL_moduleCenter (Nat.succ_pos n)]
    congr 1
    dsimp [s]
    push_cast
    field_simp
  have h₁ := boundedConstituent_centralLaw μ χ₁ S₁ hS₁ ω₁ hω₁ f z x
  have h₂ := boundedConstituent_centralLaw μ χ₂ S₂ hS₂ ω₂ hω₂ g z y
  have hcomm₁ : scalarAdelicGL (n+1) z*x=x*scalarAdelicGL (n+1) z :=
    GeneralLinearGroup.scalar_commute (Idele.unitsEquiv z) x
  have hcomm₂ : scalarAdelicGL (n+1) z*y=y*scalarAdelicGL (n+1) z :=
    GeneralLinearGroup.scalar_commute (Idele.unitsEquiv z) y
  rw [hcomm₁,hz] at h₁
  rw [hcomm₂,hz] at h₂
  have hx₁ := f.property.1.1 x (Multiplicative.toAdd t)
  have hy₂ := g.property.1.1 y (Multiplicative.toAdd t)
  change f.val.val (x*splitCenter (n+1) (Multiplicative.toAdd t))=(χ₁ t:ℂ)*f.val.val x at hx₁
  change g.val.val (y*splitCenter (n+1) (Multiplicative.toAdd t))=(χ₂ t:ℂ)*g.val.val y at hy₂
  have hxc : (χ₁ t:ℂ)=(ω₁ z:ℂ) := mul_right_cancel₀ hx (hx₁.symm.trans h₁)
  have hyc : (χ₂ t:ℂ)=(ω₂ z:ℂ) := mul_right_cancel₀ hy (hy₂.symm.trans h₂)
  rw [hxc,hyc]
  have hunit : (ω₂ z:ℂ)*star (ω₂ z:ℂ)=1 := by rw [Complex.star_def,Complex.mul_conj']; simp
  calc (ω₁ z:ℂ)=(ω₁ z:ℂ)*((ω₂ z:ℂ)*star (ω₂ z:ℂ)) := by rw [hunit,mul_one]
       _=(ω₂ z:ℂ)*((ω₁ z:ℂ)*star (ω₂ z:ℂ)) := by ring
       _=_ := by rw [he,mul_one]

section Cross

variable {F : Finset (FinPlace K)}
variable (a b : FinPlace K→SatakeParameter (n+1))

/-- The actual cross-pair is meromorphic, and at one it is
holomorphic for distinct irreducible cuspidal constituents. -/
theorem CompactRowEulerData.exists_cross_continuation
    (ω : CFT.Hecke K)
    (J : CompactRowEulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ F a b ω)
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) R→R≤S₁→R≠⊥→R=S₁)
    (hmin₂ : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) R→R≤S₂→R≠⊥→R=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (ω₁ ω₂ : Idele K→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (hω : ∀ t,(ω t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ))
    (ha : ∀ v∉F,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v (a v))
    (hb : ∀ v∉F,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v (b v)) :
    ∃ M : IntrinsicPartialRS F a b,(χ₁≠χ₂∨S₁≠S₂→AnalyticAt ℂ M.value 1) := by
  obtain ⟨M,hM,hML,hg,hE,hE1,hReal⟩ :=
    J.exists_meromorphic_partialL μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC a b ω
      (fun v=>ha v.val v.property) (fun v=>hb v.val v.property)
      (mirabolicBaseIdele K) (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hC : (J.scale.toReal:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨J.scale_ne_zero,J.scale_finite.ne⟩)
  refine ⟨⟨M,hM,hML,fun r h0 h1=>hReal r (fun _=>⟨h0,h1⟩)⟩,?_⟩
  intro hdiff
  by_cases heω : ω=1
  · have heχ := splitCharacter_eq_of_center μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω₁ ω₂ hω₁ hω₂
      (fun t=>by simpa [heω] using (hω t).symm) J.f J.g J.f_normalized J.g_normalized
    have hSR : S₁≠S₂ := hdiff.resolve_left (not_not.mpr heχ)
    subst ω
    subst χ₂
    have horth := distinctCuspidalConstituents_orthogonal μ χ₁ S₁ S₂ hS₁ hS₂ hχ₁ hmin₁ hmin₂ hS₁₀ hS₂₀ hSR F a
      ha
    exact (J.family.partialL_pole_criterion μ μC χ₁ S₁ S₂ hS₁ hS₂
      (J.scale.toReal:ℂ) hC M (hM (mem_univ 1)) (hE 1) hE1 (hg 1)).2
      (inner_eq_zero_symm.mp (horth (boundedCuspToPetersson μ J.f.val) J.f.property.1.2
        (boundedCuspToPetersson μ J.g.val) J.g.property.1.2))
  · simpa using hReal 1 (fun h=>False.elim (heω h))


end Cross


end TruthMines.Core.NumberTheory.Automorphic.Global
end
