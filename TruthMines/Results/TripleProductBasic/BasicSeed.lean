/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.RealProfiles
public import TruthMines.Results.TripleProductBasic.SeedConjugation
public import TruthMines.Results.TripleProductBasic.EnergySeries
public import TruthMines.Results.TripleProductBasic.UnitRotation

/-!
# The nonzero spherical generator and its reality under the sign involution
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

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}

private lemma amplitude_real (hr : realValues v f) (m : Level) (z : Free v) :
    star (m.amplitude v f z) = m.amplitude v f z := by
  rw [Level.amplitude]
  split
  · rw [star_mul',star_zpow₀,hr,Complex.star_def,Complex.conj_ofReal]
  · exact star_zero _

public lemma generator_real (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
    (hr : realValues v f) :
    reflected v (generator v b) = generator v b := by
  funext g
  obtain ⟨u,h,m,k,rfl⟩ := decompose v g
  obtain ⟨l,hl⟩ := mirror_pack v
  have he : mirror v * m.frame u h k = m.frame (reflect v u) h (l*k) := by
    rw [Level.frame,Level.frame,← mul_assoc,← mul_assoc,reflect_upper,
      mul_assoc _ (mirror v),mirror_torus,← mul_assoc,mul_assoc _ (mirror v),pack_mul,hl]
  rw [reflected,← Level.frame,he,m.generator_frame hb hf,m.generator_frame hb hf,
    reflect_start,reflect_free,star_mul',phase_star,neg_neg,amplitude_real hr]

variable (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
  (hc : physicalCompact v b) (hs : smooth v f) (hu : supported v f)
  (ht : standard v f) (hd : decay v f)

include hb hf hc hs hu ht hd

public lemma generator_seed : Seed χ (generator v b) where
  equivariant := (generator_wave hb hf).equivariant
  scale := (generator_wave hb hf).scale
  unit ε := generator_rotation ε hc
  fixed := generator_compact hb hf
  finite := (generator_wave hb hf).mem_iff.mpr (generator_finite hb hf hs hu ht hd)

public lemma generator_ne : vector v (generator v b) 1 ≠ 0 := by
  have hi := generator_seed hb hf hc hs hu ht hd
  have he := hi.wave.vector_norm hi.finite 1
  have hp := generator_positive hb hf hs hu ht
  have hl := ENNReal.toReal_mono (generator_finite hb hf hs hu ht hd).ne hp
  intro hz
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  rw [← he,ENNReal.toReal_one] at hl
  exact one_pos.not_ge hl

end Fourier

end TruthMines.Results.TripleProductBasic
