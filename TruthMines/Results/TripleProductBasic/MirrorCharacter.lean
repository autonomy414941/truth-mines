/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MirrorMeasure
public import TruthMines.Results.TripleProductBasic.SeedWave

/-!
# Conjugation of the radical character and the four free coordinates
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

@[expose] public def reflect (u : Uppers v) : Uppers v :=
  fun i => Upper.conjugate (signs v) (u i)

public lemma reflect_upper (u : Uppers v) (h : ShortUppers v) :
    mirror v * upper v u h = upper v (reflect v u) h * mirror v := by
  refine Prod.ext (funext fun i => (Upper.conjugate_mul (signs v) (u i)).symm)
    ((one_mul _).trans (mul_one _).symm)

public lemma reflect_start (u : Uppers v) : start (reflect v u) = -start u := by
  simp [reflect,start,Upper.conjugate_val,signs]

public lemma reflect_free (u : Uppers v) (h : ShortUppers v) :
    free (reflect v u) h = free u h := by
  have hl : lastRoot (reflect v u) = lastRoot u := by
    funext i
    simp [lastRoot,reflect,Upper.conjugate_val,signs]
  rw [free,free,hl]

public lemma phase_star (χ : Scale v) (z : LocalField v) :
    star (phase v χ z) = phase v χ (-z) := by
  have hn : phase v χ z ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  apply mul_left_cancel₀ hn
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,
    Complex.ofReal_one,← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]

@[expose] public def reflected (f : Gamma v → ℂ) : Gamma v → ℂ :=
  fun g => star (f (mirror v * g))

public lemma reflected_twice (f : Gamma v → ℂ) : reflected v (reflected v f) = f := by
  funext g
  rw [reflected,reflected,← mul_assoc,mirror_square,one_mul,star_star]

public lemma reflected_shift (f : Gamma v → ℂ) (a : Gamma v) :
    reflected v (shift v f a) = shift v (reflected v f) a := by
  funext g
  simp only [shift,reflected,mul_assoc]

variable {v} {χ : Scale v} {f : Gamma v → ℂ} (hf : Wave χ f)
include hf

public lemma Wave.mirror_input (z : Free v) (g : Gamma v) :
    f (mirror v * (input v z * g)) = f (input v z * (mirror v * g)) := by
  have hu (a : Uppers v) (b : ShortUppers v) (x : Gamma v) :
      f (upper v a b * x) = phase v χ (start a) * f (input v (free a b) * x) := by
    simpa only [input_zero,one_mul,zero_add] using hf.upper_rule a b 0 x
  obtain ⟨u,h,he,hs,_⟩ := input_exists z
  rw [he,← mul_assoc,reflect_upper,mul_assoc,hu,hu u,reflect_start,hs,
    neg_zero,reflect_free]

public lemma Wave.mirror_sample : sample v (reflected v f) =
    star (sample v f ∘ mirrorPoint v) := by
  funext x
  simp only [Pi.star_apply,Function.comp_apply,sample,reflected,mirrorPoint,grade_mul,
    mirror_grade,zero_add,hf.mirror_input]
  split <;> simp

end Fourier

end TruthMines.Results.TripleProductBasic
