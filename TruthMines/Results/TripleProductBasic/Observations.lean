/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Strata

/-!
# Normalized sections and the moment at a joint frequency

The factor is the square root of the relative cost after changing
from additive measure to probability on a box.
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

@[expose] public def index (x : Base) : ℤ :=
  -(size x.T : ℤ) - 2 * ((size x.a : ℤ) + size x.b)

@[expose] public def factor (x : Base) : ℂ := (rootQ v : ℂ) ^ index x

@[expose] public def coefficient (x : Base) : ℂ := q v ^ (-(size x.b : ℤ)) * factor v x

@[expose] public def density (f : Section v) (x : Base) (c : Free v) : ℂ :=
  factor v x * f x 1 c.1 c.2

@[expose] public def observation (ξ : Scale v) (f : Section v) (x : Base) (n : ℤ) : ℂ :=
  coefficient v x * orbital v ξ f x (orderAt x n)

@[expose] public def moment (f : Section v) (x : Base) (n : ℤ) : ℂ :=
  cumulative v x n (density v f x)

@[expose] public def piece (f : Section v) (x : Base) (n : ℤ) : ℂ :=
  ∫ c in stratum v x 1 n, density v f x c ∂law v x

public lemma root_pos : 0 < rootQ v := zero_lt_one.trans (rootQ_pos v)

public lemma factor_ne (x : Base) : factor v x ≠ 0 :=
  zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (root_pos v).ne')

public lemma factor_norm (x : Base) : ‖factor v x‖ = rootQ v ^ index x := by
  rw [factor,norm_zpow,Complex.norm_of_nonneg (root_pos v).le]

variable {v} {f : Section v} (x : Base)

public lemma in_box {w : Angles v} {c : Free v} (hu : supported v f)
    (h : f x w c.1 c.2 ≠ 0) : c ∈ rectangle v x.b := by
  obtain ⟨_,hd,hy⟩ := hu _ _ _ _ h
  refine (rectangle_mem v _ _).mpr ⟨fun i => ?_,hd⟩
  have hh := hy i
  rwa [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
    div_le_iff₀ (pow_pos v.step_pos _),one_mul] at hh

public lemma density_box (hu : supported v f) :
    (rectangle v x.b).indicator (density v f x) = density v f x := by
  funext c
  by_cases hc : c ∈ rectangle v x.b
  · exact Set.indicator_of_mem hc _
  · have hz : f x 1 c.1 c.2 = 0 := by
      by_contra hn
      exact hc (in_box x hu hn)
    rw [Set.indicator_of_notMem hc,density,hz,mul_zero]

public lemma density_free (hu : supported v f) (hm : smooth v f) :
    Integrable (density v f x) (freeMeasure v) :=
  (free_integrable x 1 hu hm).const_mul _

public lemma density_integrable (hu : supported v f) (hm : smooth v f) :
    Integrable (density v f x) (law v x) :=
  ((density_free x hu hm).restrict (s := rectangle v x.b)).smul_measure ENNReal.ofReal_ne_top

variable (ξ : Scale v) (n : ℤ) (hu : supported v f) (hm : smooth v f) (hs : spherical v f)

include hu hm hs in
public lemma wave_observation :
    q v ^ (-(size x.b : ℤ)) * waveIntegral v ξ x n (density v f x) =
      observation v ξ f x n := by
  rw [observation,coefficient,orbital_free x ξ _ hu hm hs,mul_assoc,← integral_const_mul]
  simp only [waveIntegral,density,kernel,localWave,oscillator,entry,Subgroup.coe_one,
    Units.val_one,mul_one,mul_assoc]

include hu hm hs in
public lemma moment_step :
    q v * moment v f x n - moment v f x (n+1) =
      (q v - 1) * observation v ξ f x n := by
  have hi := density_free x hu hm
  have he := density_box x hu
  have ht : ∀ (z : Angular v) c, density v f x (unitChange v z 1 c) = density v f x c :=
    fun z c => congrArg (factor v x * ·) (unit_section x z 1 hs c)
  have hk := cumulative_step x n (density v f x) ξ (by rwa [he]) (by rwa [he])
  rwa [he,wave_observation x ξ n hu hm hs] at hk

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
