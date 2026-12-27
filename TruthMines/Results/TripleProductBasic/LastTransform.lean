/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Profile

/-!
# Integrating out the last tensor coordinate

Only the ray terms retain a phase in the off-diagonal entries of
the bottom two rows.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (χ : Scale v)
open scoped Classical

namespace Raw

variable (r : Raw) (A : Weights) (p : ℤ) (z : Angular v) (w : Angles v)

@[expose] public def residual (y : Triple v) : ℂ :=
  if r.early then if p = r.level then 1 else 0
  else if 0 ≤ p then phase v χ (∑ i, (entry v p z * fiber v r.point w i) * y i) else 0

@[expose] public def last (y : Triple v) : ℂ :=
  ∫ d, r.profile v A w y d * oscillator v χ r.point p z w y d ∂unitAdditiveHaar v

public lemma last_int (y : Triple v) :
    Integrable (fun d => r.profile v A w y d * oscillator v χ r.point p z w y d)
      (unitAdditiveHaar v) := by
  by_cases hy : y ∈ box v r.J
  · simp only [profile,ite_eq_left hy,mul_assoc]
    apply Integrable.const_mul
    by_cases he : r.early
    · simp only [shapeFunction,ite_eq_left he]
      exact band_int v χ _ _ _
    · simp only [shapeFunction,ite_eq_right he,oscillator,joint,mul_add,AddChar.map_add_eq_mul,
        ← mul_assoc]
      exact (disk_int v χ _ _).mul_const _
  · simp [profile,hy]

private lemma integrate_shape (y : Triple v) :
    (∫ d, r.shapeFunction v w y d * oscillator v χ r.point p z w y d
      ∂unitAdditiveHaar v) = r.residual v χ p z w y := by
  by_cases he : r.early
  · simp only [shapeFunction,ite_eq_left he,oscillator,joint,band_fourier,residual]
  · simp only [shapeFunction,ite_eq_right he,oscillator,joint,mul_add,AddChar.map_add_eq_mul,
      ← mul_assoc,integral_mul_const,disk_fourier,zpow_zero,residual,Finset.mul_sum]
    split <;> simp [mul_assoc]

public lemma last_eq :
    r.last v χ A p z w =
      fun y => r.amplitude v A * (box v r.J).indicator (r.residual v χ p z w) y := by
  funext y
  by_cases hy : y ∈ box v r.J
  · simp only [last,profile,ite_eq_left hy,mul_assoc,integral_const_mul,integrate_shape,
      Set.indicator_of_mem hy]
  · simp [last,profile,hy]

public lemma rows_int :
    Integrable (r.last v χ A p z w) (tensorHaar v) := by
  rw [last_eq]
  apply Integrable.const_mul
  rw [integrable_indicator_iff (box_measurable v _)]
  have hc : IsCompact (box v r.J) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  unfold tensorHaar
  apply ContinuousOn.integrableOn_compact hc
  apply Continuous.continuousOn
  unfold residual
  split_ifs <;> first
    | exact continuous_const
    | apply (phase_continuous v χ).comp
      exact continuous_finsetSum _ (fun _ _ => continuous_const.mul (continuous_apply _))

end Raw

end TruthMines.Results.TripleProductBasic
