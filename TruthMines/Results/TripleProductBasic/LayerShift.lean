/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.NormLayers

/-!
# The norm on any transverse slice and its right invariance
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

attribute [local instance] countableGL countableT

variable {v}

namespace Wave

variable {χ : Scale v} {f : Gamma v → ℂ} (hf : Wave χ f)
include hf

public lemma layer_shift (r l : ℤ) (g : Gamma v) :
    layer v (r-l) f (dilation v l * g) = Q v (9*l) * layer v r f g := by
  rw [layer,layer,grade_mul,grade_dilation,hf.mass_dilation]
  split_ifs with h hh hh
  · rfl
  · omega
  · omega
  · exact (mul_zero _).symm

public lemma layer_integral (r : ℤ) :
    (∫⁻ g, layer v r f g ∂flagMeasure v) = squareNorm v f := by
  have h := (dilation_shift v r).lintegral_comp (hf.layer_cont (r-r)).measurable
  simp only [hf.layer_shift] at h
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul _ (hf.layer_cont r).measurable,
    sub_self,← hf.square_formula] at h
  exact (Q_cancel v (9*r) _).symm.trans
    ((congrArg (Q v (-(9*r)) * ·) h).trans (Q_cancel v _ _))

public lemma norm_invariant (a : Gamma v) :
    squareNorm v (shift v f a) = squareNorm v f := by
  rw [(hf.translate a).square_formula,← hf.layer_integral (grade v a),
    ← integrate_flag (hf.layer_cont _) (hf.layer_upper _) a]
  refine lintegral_congr fun g => ?_
  simp only [layer,grade_mul,add_eq_right,fiberMass,shift,mul_assoc]

public lemma mem_iff :
    MemLp (sample v f) 2 (density v) ↔ squareNorm v f < ⊤ := by
  rw [memLp_two_iff_integrable_sq_norm hf.sample_measurable.aestronglyMeasurable,
    Integrable,and_iff_right (hf.sample_measurable.norm.pow_const
      (2 : ℕ)).aestronglyMeasurable,
    hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
  rfl

public lemma orbit_mem (h : MemLp (sample v f) 2 (density v)) (a : Gamma v) :
    MemLp (sample v (shift v f a)) 2 (density v) := by
  rw [(hf.translate a).mem_iff,hf.norm_invariant]
  exact hf.mem_iff.mp h

public lemma vector_norm (h : MemLp (sample v f) 2 (density v)) (a : Gamma v) :
    ‖vector v f a‖ ^ 2 = (squareNorm v f).toReal := by
  have hm := hf.orbit_mem h a
  rw [← hf.norm_invariant a,vector,dite_eq_left hm,norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner _ _),squareNorm]
  unfold energy
  rw [← integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ => sq_nonneg _) ((hf.translate a).sample_measurable.norm.pow_const (2 : ℕ)).aestronglyMeasurable]
  refine integral_congr_ae (hm.coeFn_toLp.mono fun c hc => ?_)
  simp only [hc,← norm_sq_eq_re_inner]

end Wave

end Fourier

end TruthMines.Results.TripleProductBasic
