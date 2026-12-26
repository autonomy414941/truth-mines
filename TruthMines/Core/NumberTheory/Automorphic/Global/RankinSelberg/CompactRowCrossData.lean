/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowEulerData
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
set_option maxHeartbeats 550000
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

end TruthMines.Core.NumberTheory.Automorphic.Global
end
