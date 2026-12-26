/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowCrossData
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowPairInput
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StrongMultiplicityOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # Genuine variable compact-row Euler integral for cuspidal GL

The finite set and test vectors are constructed from the actual
irreducible unitary cuspidal constituents; no analytic properties
of their Euler factors are stipulated.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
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
end TruthMines.Core.NumberTheory.Automorphic.Global
end
