/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableFullWhittakerKernel
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.GlobalEulerProduct

/-! # Fiberwise Euler factorization of the variable Whittaker kernel -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped RestrictedProduct
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "σ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ₂ S₂ hS₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)

local notation "G" => AdelicGL (n+1) K
local notation "Good" => {v : FinPlace K//v∉F}

private theorem compactArchCuspFamily_mem_good
    (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
    (U : (v : Good)→FinitePlaceGL (n+1) v.val→ℂ)
    (f : boundedConstituent χ μ S)
    (hf : f∈whittakerFactorClosed μ χ S {v|v∉F} U)
    (b : Rows→ℂ) (x : Rows) :
    compactArchCuspFamily μ χ S hS b f x∈whittakerFactorClosed μ χ S {v|v∉F} U := by
  unfold compactArchCuspFamily
  apply (whittakerFactorClosed μ χ S {v|v∉F} U).toSubmodule.smul_mem
  exact whittakerFactorClosed_translate μ χ S hS {v|v∉F} U
    (archUnitEmbed (archMirabolicRowSection x)⁻¹)
    (fun v=>adelicGLEval_archUnitEmbed_fin _ v.val) f hf

private theorem fullArchMirabolicRow_clear_good (g : G) :
    fullArchMirabolicRow (clearFinitePlaces (F:Set (FinPlace K))ᶜ g)=fullArchMirabolicRow g := by
  funext v i
  change (clearFinitePlaces (F:Set (FinPlace K))ᶜ g).val (Fin.last n) i (.inf v)=
    g.val (Fin.last n) i (.inf v)
  exact congrArg (fun h : PlaceGL (n+1) (.inf v)=>h.val (Fin.last n) i)
    (clearFinitePlaces_eval_inf (F:Set (FinPlace K))ᶜ g v)

/-- The fixed-test kernel on each actual Archimedean row fiber,
with the same finite test and a genuine pair of translated vectors.
This is the row-section form of the classical mirabolic disintegration. -/
theorem CompactCuspRowFamily.fullWhittakerKernel_fixed_on_archRow (x : Rows)
    (T : RestrictedTest (Fin (n+1)) K)
    (hTf : ∀ v,T.fin v=D.finiteTensor.fin v)
    (hTa : x∈tsupport D.bump→T.arch x=1)
    (s : ℂ) (g : G) (hg : fullArchMirabolicRow g=x) :
    D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s g =
      Global.fullWhittakerKernel T.eval
        (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val
        (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val s g := by
  dsimp only [CompactCuspRowFamily.fullWhittakerKernel]
  rw [hg]
  by_cases hx : x∈tsupport D.bump
  · have ht : T.eval (fun j=>g.val (Fin.last n) j)=
        D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ (fun j=>g.val (Fin.last n) j) := by
      unfold RestrictedTest.eval restrictedTensor CompactCuspRowFamily.finiteRowWeight
      change T.arch (fullArchMirabolicRow g)*_ =_
      rw [hg,hTa hx,one_mul]
      simp_rw [hTf]
    unfold Global.fullWhittakerKernel
    rw [ht]
  · have hz : D.bump x=0 := image_eq_zero_of_notMem_tsupport hx
    have hφz : (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val=0 := by
      dsimp [compactArchCuspFamily]
      rw [hz,zero_smul]
    rw [hφz]
    unfold Global.fullWhittakerKernel globalWhittakerCoeff
    simp

set_option maxHeartbeats 800000 in
/-- Literal Euler factorization of the actual compact row-dependent
Whittaker integrand. Clearing any good finite place leaves its
Archimedean row parameter unchanged. The fixed cutoff tensor equals
the variable kernel's finite row factor on the full compact test
support, so the already established genuine Euler factorization
applies at each parameter, including repeated Satake values. -/
theorem CompactCuspRowFamily.fullWhittakerKernel_eulerFactorization
    (U V : (v : Good)→FinitePlaceGL (n+1) v.val→ℂ)
    (hU : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hU1 : ∀ v,U v 1=1) (hV1 : ∀ v,V v 1=1)
    (hUfac : f₁∈whittakerFactorClosed μ χ₁ S₁ {v|v∉F} U)
    (hVfac : f₂∈whittakerFactorClosed μ χ₂ S₂ {v|v∉F} V)
    (hdx : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1)
    (s : ℂ) (g : G) :
    (adelicGLWeilCutoff (n+1) g).toReal • D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s g =
      ((adelicGLWeilCutoff (n+1) (clearFinitePlaces (F:Set _)ᶜ g)).toReal •
        D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s (clearFinitePlaces (F:Set _)ᶜ g)) *
      ∏ᶠ v : Good,weightedLocalWhittakerKernel v.val (U v) (V v) s
        (adelicGLEval (n+1) (.fin v.val) g) := by
  let b := clearFinitePlaces (F:Set (FinPlace K))ᶜ g
  let x := fullArchMirabolicRow g
  let φ := compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x
  let ψ := compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x
  have hx : fullArchMirabolicRow b=x := fullArchMirabolicRow_clear_good (F:=F) g
  obtain ⟨T,hTf,hTa⟩ := D.exists_cutoffTensor μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
  by_cases hxs : x∈tsupport D.bump
  · have hgood (v : FinPlace K) (hv : v∉F) : T.fin v=basicVec (Fin (n+1)) v :=
      (hTf v).trans (D.finite_good v hv)
    have hφc : Continuous φ.val.val := φ.val.val.continuous
    have hψc : Continuous ψ.val.val := ψ.val.val.continuous
    have hφm : φ∈whittakerFactorClosed μ χ₁ S₁ {v|v∉F} U :=
      compactArchCuspFamily_mem_good μ χ₁ S₁ hS₁ U f₁ hUfac D.bump x
    have hψm : ψ∈whittakerFactorClosed μ χ₂ S₂ {v|v∉F} V :=
      compactArchCuspFamily_mem_good μ χ₂ S₂ hS₂ V f₂ hVfac D.bump x
    have hφfac (v : Good) (h : G) (hh : adelicGLEval (n+1) (.fin v.val) h=1)
        (z : FinitePlaceGL (n+1) v.val) :
        globalWhittakerCoeff φ.val.val (h*placeGLEmbed (n+1) (.fin v.val) z)=
          globalWhittakerCoeff φ.val.val h*U v z :=
      (mem_whittakerFactorClosed_iff μ χ₁ S₁ {v|v∉F} U φ).mp hφm v h hh z
    have hψfac (v : Good) (h : G) (hh : adelicGLEval (n+1) (.fin v.val) h=1)
        (z : FinitePlaceGL (n+1) v.val) :
        globalWhittakerCoeff ψ.val.val (h*placeGLEmbed (n+1) (.fin v.val) z)=
          globalWhittakerCoeff ψ.val.val h*V v z :=
      (mem_whittakerFactorClosed_iff μ χ₂ S₂ {v|v∉F} V ψ).mp hψm v h hh z
    have heq (h : G) (hh : fullArchMirabolicRow h=x) :
        D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s h=
          Global.fullWhittakerKernel T.eval φ.val.val ψ.val.val s h :=
      D.fullWhittakerKernel_fixed_on_archRow μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ x T hTf
        (hTa x) s h hh
    rw [heq g rfl,heq b hx]
    exact Global.fullWhittakerKernel_eulerFactorization F T hgood hdx φ.val.val ψ.val.val
      hφc hψc U V hU hV hU1 hV1 hφfac hψfac s g
  · have hz : D.bump x=0 := image_eq_zero_of_notMem_tsupport hxs
    have hφz : φ.val.val=0 := by
      dsimp [φ,compactArchCuspFamily]
      rw [hz,zero_smul]
    have hzero (h : G) (hh : fullArchMirabolicRow h=x) :
        D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s h=0 := by
      dsimp only [CompactCuspRowFamily.fullWhittakerKernel]
      rw [hh,hφz]
      unfold Global.fullWhittakerKernel globalWhittakerCoeff
      simp
    rw [hzero g rfl,hzero b hx,smul_zero,smul_zero,zero_mul]

def CompactCuspRowFamily.exceptionalMellin
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) (s : ℂ) : ℂ :=
  ∫ z : ((v : eulerExceptionalBlock F)→PlaceGL (n+1) v.val),(adelicGLWeilCutoff (n+1) (eulerBlockMatrix (eulerExceptionalBlock F) z)).toReal •
    D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s (eulerBlockMatrix (eulerExceptionalBlock F) z)
    ∂exceptionalWhittakerMeasure F μC


end TruthMines.Core.NumberTheory.Automorphic.Global
end
