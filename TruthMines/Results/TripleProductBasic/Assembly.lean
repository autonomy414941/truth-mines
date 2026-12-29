/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MomentEquivalence
public import TruthMines.Results.TripleProductBasic.LocallyConstant

/-!
# A section with one normalized value per label and stratum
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

public abbrev StratumValues := Label → ℤ → ℂ

@[expose] public def assemble (C : StratumValues) : Section v := fun x w y d =>
  if x.integral then
    (rectangle v x.b).indicator (fun c =>
      ∑ e ∈ Icc (lower (label x)) (upperBound x),
        (stratum v x w e).indicator (fun _ => (factor v x)⁻¹ * C (label x) e) c) (y,d)
  else 0

public lemma rectangle_clopen (J : Orders) : IsClopen (rectangle v J) :=
  (smooth_box v J).prod (IsUltrametricDist.isClopen_closedBall (0 : LocalField v)
    (zpow_pos v.step_pos (0 : ℤ)).ne')

variable (C : StratumValues)

public lemma assembled_smooth : smooth v (assemble v C) := by
  intro x
  by_cases hi : x.integral
  · simp only [assemble,ite_eq_left hi]
    have he : IsLocallyConstant (fun a : Domain v =>
        ∑ e ∈ Icc (lower (label x)) (upperBound x),
          (stratum v x a.1 e).indicator (fun _ => (factor v x)⁻¹ * C (label x) e) a.2) := by
      induction Icc (lower (label x)) (upperBound x) using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        exact IsLocallyConstant.const _
      | @insert e s he ih =>
        simp only [sum_insert he]
        exact (smooth_cut (stratum_clopen v x e)
          (IsLocallyConstant.const ((factor v x)⁻¹ * C (label x) e))).add ih
    exact smooth_cut ((rectangle_clopen v x.b).preimage continuous_snd) he
  · simp only [assemble,ite_eq_right hi]
    exact IsLocallyConstant.const _

public lemma assembled_support : supported v (assemble v C) := by
  intro x w y d hn
  have hi : x.integral := by by_contra h; simp [assemble,h] at hn
  have hc : (y,d) ∈ rectangle v x.b := by
    by_contra h
    simp [assemble,h] at hn
  obtain ⟨hy,hd⟩ := (rectangle_mem v _ _).mp hc
  refine ⟨hi,hd,fun i => ?_⟩
  rw [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
    div_le_iff₀ (pow_pos v.step_pos _),one_mul]
  exact hy i

variable {v} {x : Base} {w : Angles v} {c : Free v} {n : ℤ}

public lemma assembled_value (hi : x.integral) (hc : c ∈ rectangle v x.b)
    (hn : lower (label x) ≤ n) (hs : c ∈ stratum v x w n) :
    assemble v C x w c.1 c.2 = (factor v x)⁻¹ * C (label x) n := by
  obtain ⟨e,he,ha⟩ := stratum_exists v x w hi hc
  have hne := stratum_unique v x w n hn (mem_Icc.mp he).1 hs ha
  subst e
  rw [assemble,ite_eq_left hi,Set.indicator_of_mem hc,sum_eq_single_of_mem _ he,
    Set.indicator_of_mem hs]
  intro j hj hjn
  exact Set.indicator_of_notMem (fun h => hjn
    (stratum_unique v x w j (mem_Icc.mp hj).1 hn h hs)) _

public lemma assembled_density (hi : x.integral) (hc : c ∈ rectangle v x.b)
    (hn : lower (label x) ≤ n) (hs : c ∈ stratum v x 1 n) :
    density v (assemble v C) x c = C (label x) n := by
  rw [density,assembled_value C hi hc hn hs,mul_inv_cancel_left₀ (factor_ne v x)]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
