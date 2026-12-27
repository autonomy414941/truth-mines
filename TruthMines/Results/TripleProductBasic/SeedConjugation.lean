/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MirrorCharacter

/-!
# Stability of normalized induction under sign and complex conjugation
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

public lemma Seed.reflect (hf : Seed χ f) : Seed χ (reflected v f) where
  equivariant u h hz g := by
    rw [reflected,reflected,← mul_assoc,reflect_upper,mul_assoc,hf.equivariant _ _
      ((reflect_free _ _ _).trans hz),reflect_start,star_mul',phase_star,neg_neg]
  scale l g := by
    rw [reflected,reflected,← mul_assoc,mirror_dilation,mul_assoc,hf.scale,star_mul',
      star_zpow₀,Complex.star_def,Complex.conj_ofReal]
  unit ε g := by
    rw [reflected,reflected,← mul_assoc,mirror_rotation,mul_assoc,hf.unit]
  fixed k g := by rw [reflected,reflected,← mul_assoc,hf.fixed]
  finite := by
    rw [hf.wave.mirror_sample]
    exact (hf.finite.comp_measurePreserving (mirror_point v)).star

@[expose] public def partner (a : Labels χ) : Labels χ :=
  (⟨reflected v a.1.val,a.1.property.reflect⟩,a.2)

public lemma partner_twice (a : Labels χ) : partner (partner a) = a :=
  Prod.ext (Subtype.ext (reflected_twice v a.1.val)) rfl

public lemma partner_sample (a : Labels χ) :
    sample v (shift v (partner a).1.val (partner a).2) =
      star (sample v (shift v a.1.val a.2) ∘ mirrorPoint v) := by
  rw [partner]
  change sample v (shift v (reflected v a.1.val) a.2) = _
  rw [← reflected_shift,(a.1.property.wave.translate _).mirror_sample]

end Fourier

end TruthMines.Results.TripleProductBasic
