/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SeedConjugation

/-!
# Complex conjugation after the measure-preserving reflection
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

open Filter

@[expose] public def conjugateLp : Space v →ₛₗᵢ[starRingEnd ℂ] Space v where
  toFun := star
  map_add' x y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (x+y),Lp.coeFn_add (star x) (star y),Lp.coeFn_add x y,
      Lp.coeFn_star x,Lp.coeFn_star y] with a h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.star_apply,Pi.add_apply,star_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (c • x),Lp.coeFn_smul (star c) (star x),
      Lp.coeFn_smul c x,Lp.coeFn_star x] with a h₁ h₂ h₃ h₄
    simp only [h₁,h₂,h₃,h₄,Pi.star_apply,Pi.smul_apply,star_smul,starRingEnd_apply]
  norm_map' x := by
    rw [Lp.norm_def,Lp.norm_def]
    exact congrArg ENNReal.toReal (AEEqFun.eLpNorm_star (p := 2) (f := x.val))

@[expose] public def anti : Space v →ₛₗᵢ[starRingEnd ℂ] Space v :=
  (conjugateLp v).comp (Lp.compMeasurePreservingₗᵢ ℂ _ (mirror_point v))

private lemma star_pairing (x y : Space v) :
    inner ℂ (star x) (star y) = inner ℂ y x := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star x,Lp.coeFn_star y] with a hx hy
  simp only [hx,hy,Pi.star_apply,RCLike.inner_apply,starRingEnd_apply,star_star,mul_comm]

public lemma anti_inner (x y : Space v) :
    inner ℂ (anti v x) (anti v y) = inner ℂ y x := by
  let U : Space v →ₗᵢ[ℂ] Space v := Lp.compMeasurePreservingₗᵢ ℂ _ (mirror_point v)
  exact (star_pairing v (U x) (U y)).trans (U.inner_map_map y x)

variable {v}

private lemma anti_mem {f : Coordinates v → ℂ} (h : MemLp f 2 (density v)) :
    anti v (h.toLp f) = (h.comp_measurePreserving (mirror_point v)).star.toLp _ := by
  change star (Lp.compMeasurePreserving _ (mirror_point v) (h.toLp f)) = _
  rw [Lp.toLp_compMeasurePreserving h]
  have hs := h.comp_measurePreserving (mirror_point v)
  apply Lp.ext
  refine (Lp.coeFn_star _).trans (EventuallyEq.trans ?_ hs.star.coeFn_toLp.symm)
  filter_upwards [hs.coeFn_toLp] with x hx
  simp only [Pi.star_apply,hx]

public lemma anti_family {χ : Scale v} (a : Labels χ) :
    anti v (family χ a) = family χ (partner a) := by
  rw [family,family,vector,vector,dite_eq_left (a.1.property.orbit a.2),
    anti_mem,partner_sample,dite_eq_left ((a.1.property.orbit a.2).comp_measurePreserving
      (mirror_point v)).star]

end Fourier

end TruthMines.Results.TripleProductBasic
