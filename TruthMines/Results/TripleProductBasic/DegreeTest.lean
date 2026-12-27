/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DegreeIsolation
public import TruthMines.Results.TripleProductBasic.SpectralCircle
public import TruthMines.Results.TripleProductBasic.Eigenfunctions
public import TruthMines.Results.TripleProductBasic.Projection

/-!
# Testing the difference of two sections by normalized Whittaker inputs
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {v} {ξ : Scale v} {α : Satake} {W : Functions v}
  {P : Parameters} {f g : Section v} {t : Base × ℤ}

public lemma zeta_support (hf : supported v f) (hw : unramified v ξ α W)
    (h : ¬ active t) : zeta v ξ f P α W t = 0 := by
  rw [zeta]
  by_cases hn : weight v P α W t.1 t.2 = 0
  · rw [hn,zero_mul]
  · have he (w y d) : f t.1 w y d = 0 := by
      by_contra hz
      exact h ⟨(hf _ _ _ _ hz).1,weight_support v P hw hn⟩
    simp only [orbital,he,zero_mul,integral_zero,mul_zero]

public lemma zeta_tag (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v ξ α W) (ha : active t) :
    zeta v ξ f P α W t = spectrum v P W (tag t).1 (tag t).2 *
      observation v ξ f t.1 (tag t).2 := by
  rw [zeta,weight_formula _ _ hc hD hw ha.1 ha.2,observation]
  simp only [tag,orderAt,frequency,add_sub_cancel_right,mul_assoc]

@[expose] public def matched (ξ : Scale v) (f g : Section v) : Prop :=
  ∀ (α : Satake) (W : Functions v), unramified v ξ α W → (∀ i, W i 1 = 1) →
    ∀ P : Parameters, (∀ i j, P.D i j = (α i j : ℂ)⁻¹) → P.integralCone (rootQ v) →
      HasSum (fun t => zeta v ξ f P α W t - zeta v ξ g P α W t) 0

@[expose] public def gapAt (ξ : Scale v) (f g : Section v) (t : Base × ℤ) : ℂ :=
  observation v ξ f t.1 (tag t).2 - observation v ξ g t.1 (tag t).2

@[expose] public def testTerm (ξ : Scale v) (f g : Section v) (D : Roots) (t : Base × ℤ) : ℂ :=
  if active t then schursAt D (rows (tag t).1 (tag t).2) * gapAt ξ f g t else 0

public lemma test_term (hf : Admissible f) (hg : Admissible g)
    (hw : unramified v ξ α W) (h1 : ∀ i, W i 1 = 1)
    {D : Roots} (hD : ∀ i j, D i j = (α i j : ℂ)⁻¹)
    {z : ℂ} (hz : z ≠ 0) (hc : (along D z).integralCone (rootQ v)) (t : Base × ℤ) :
    zeta v ξ f (along D z) α W t - zeta v ξ g (along D z) α W t =
    z ^ degreeAt t.1 t.2 * testTerm ξ f g D t := by
  by_cases h : active t
  · rw [zeta_tag (smaller_cone v hc) hD hw h,zeta_tag (smaller_cone v hc) hD hw h,
      ← mul_sub,spectrum,along_monomial _ hz,testTerm,ite_eq_left h,gapAt]
    simp only [tag,charge_eq,h1,prod_const_one,mul_one,mul_assoc]
    rfl
  · rw [zeta_support hf.support hw h,zeta_support hg.support hw h,
      testTerm,ite_eq_right h,mul_zero,sub_self]

public lemma countable_base : Countable Base := by
  let e (x : Base) := (x.T,x.κ,x.a,x.b)
  apply Function.Injective.countable (f := e)
  intro x y h
  cases x
  cases y
  simp only [e,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
