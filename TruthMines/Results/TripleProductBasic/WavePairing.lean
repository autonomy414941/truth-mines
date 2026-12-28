/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SeedWave

/-!
# Polarization after translating the two sections together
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

variable {v} {f h : Gamma v → ℂ}

public lemma sample_sum (f h : Gamma v → ℂ) (c : ℂ) :
    sample v (f + c • h) = sample v f + c • sample v h := by
  funext x
  by_cases hg : grade v x.1 = 0 <;> simp [sample,hg]

public lemma shift_sum (f h : Gamma v → ℂ) (c : ℂ) (g : Gamma v) :
    shift v (f + c • h) g = shift v f g + c • shift v h g := rfl

public lemma vector_sum {a : Gamma v} (c : ℂ)
    (hf : MemLp (sample v (shift v f a)) 2 (density v))
    (hh : MemLp (sample v (shift v h a)) 2 (density v)) :
    vector v (f + c • h) a = vector v f a + c • vector v h a := by
  rw [vector,vector,vector,dite_eq_left hf,dite_eq_left hh,shift_sum,sample_sum,
    dite_eq_left (hf.add (hh.const_smul c)),hf.toLp_add (hh.const_smul c),hh.toLp_const_smul c]

public lemma vector_shift (f : Gamma v → ℂ) (g a : Gamma v) :
    vector v (shift v f g) a = vector v f (a*g) := by
  have he : shift v (shift v f g) a = shift v f (a*g) := by
    funext x
    simp only [shift,mul_assoc]
  rw [vector,vector,he]

variable {χ : Scale v} (hf : Seed χ f) (hh : Seed χ h)

include hf hh

public lemma Seed.joint_norm (g k a : Gamma v) (c : ℂ) :
    ‖vector v f (a*g) + c • vector v h (a*k)‖ =
    ‖vector v f g + c • vector v h k‖ := by
  let F := shift v f g
  let H := shift v h k
  have hF : Wave χ F := hf.wave.translate g
  have hH : Wave χ H := hh.wave.translate k
  have hm : MemLp (sample v (F + c • H)) 2 (density v) := by
    rw [sample_sum]
    exact (hf.orbit g).add ((hh.orbit k).const_smul _)
  have he := (hF.add (hH.smul c)).vector_norm hm
  have hn := (he a).trans (he 1).symm
  have eqn (x : Gamma v) : vector v (F + c • H) x =
      vector v f (x*g) + c • vector v h (x*k) := by
    rw [vector_sum c (hF.orbit_mem (hf.orbit g) x) (hH.orbit_mem (hh.orbit k) x)]
    simp only [F,H,vector_shift]
  rw [eqn,eqn,one_mul,one_mul] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

public lemma Seed.inner_act (g k a : Gamma v) :
    inner ℂ (vector v f (a*g)) (vector v h (a*k)) =
    inner ℂ (vector v f g) (vector v h k) := by
  have he := hf.joint_norm hh g k a
  have hp := he 1
  simp only [one_smul] at hp
  have hn := he (-1)
  have hi := he (-RCLike.I)
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at hn hi
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four,hp,hn,hi,he RCLike.I]

end Fourier

end TruthMines.Results.TripleProductBasic
