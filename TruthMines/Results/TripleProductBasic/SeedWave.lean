/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LayerShift

/-!
# From the stabilizer law to covariance under the full upper group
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

variable {v} {χ : Scale v} {f : Gamma v → ℂ}

public lemma Seed.upper (hf : Seed χ f) (u : Uppers v) (h : ShortUppers v) (g : Gamma v) :
    f (Fourier.upper v u h * g) =
      phase v χ (start u) * f (input v (free u h) * g) := by
  obtain ⟨a,b,he,ha,hb⟩ := input_exists (free u h)
  have hz : free (u*a⁻¹) (h*b⁻¹) = 0 := by
    have hh := free_mul (u*a⁻¹) a (h*b⁻¹) b
    rw [inv_mul_cancel_right,inv_mul_cancel_right,hb] at hh
    exact add_right_cancel (hh.symm.trans (zero_add _).symm)
  have h₁ : start (u*a⁻¹) = start u := by
    have hh := start_mul (u*a⁻¹) a
    rw [inv_mul_cancel_right,ha,add_zero] at hh
    exact hh.symm
  have hx := hf.equivariant _ _ hz (Fourier.upper v a b * g)
  rw [← mul_assoc,← upper_mul,inv_mul_cancel_right,inv_mul_cancel_right,h₁] at hx
  rw [he]
  exact hx

public lemma Seed.wave (hf : Seed χ f) : Wave χ f where
  smooth := uniform_pack hf.fixed
  upper_rule u h z g := by
    obtain ⟨a,b,he,ha,hb⟩ := input_exists z
    rw [he,← mul_assoc,← upper_mul,hf.upper,start_mul,free_mul,ha,hb,zero_add]
  scale := hf.scale

public lemma input_zero (v : FinPlace K) : input v 0 = 1 := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · apply Units.ext
    simp [input,shear,Matrix.GeneralLinearGroup.transvection]
  · apply Units.ext
    simp [input,line,Matrix.GeneralLinearGroup.transvection]

public lemma Wave.equivariant (hf : Wave χ f) (u : Uppers v) (h : ShortUppers v)
    (hz : free u h = 0) (g : Gamma v) :
    f (upper v u h * g) = phase v χ (start u) * f g := by
  simpa only [hz,zero_add,input_zero,one_mul] using hf.upper_rule u h 0 g

public lemma Seed.orbit (hf : Seed χ f) (g : Gamma v) :
    MemLp (sample v (shift v f g)) 2 (density v) := hf.wave.orbit_mem hf.finite g

end Fourier

end TruthMines.Results.TripleProductBasic
