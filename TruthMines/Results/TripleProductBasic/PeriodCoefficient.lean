/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodCharacter
public import TruthMines.Results.TripleProductBasic.AngleReduction
public import TruthMines.Results.TripleProductBasic.CellEnergy

/-!
# Simultaneous cancellation of the grading, modulus and change of measure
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

namespace Level

variable (m : Level)

@[expose] public def jacobian := (∑ i, m.gap i) + m.w

@[expose] public def coefficient (P : Parameters) (W : Functions v) :=
  eta v P (m.torus v) * (rootQ v : ℂ) ^ m.degree * ∏ i, W i (iwasawaDiagonal v (m.L i))

variable (x : Base) (p : ℤ)

private def radialPower (i : B) : ℤ :=
  -3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i

private lemma rate :
    q v ^ (fromChart x p).modulus * q v ^ (fromChart x p).jacobian *
      ((rootQ v : ℂ) ^ (p + x.mass) * (rootQ v : ℂ) ^ (fromChart x p).degree) =
        ∏ i, q v ^ radialPower x p i := by
  have hs : (rootQ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  have he := (fromChart x p).root_identity (chart_valid x p)
  rw [chart_base,chart_degree,← jacobian] at he
  have hx : radialPower x p 0 + radialPower x p 1 + radialPower x p 2 =
      2 * (x.mass : ℤ) + 3 * p - cost x := by
    simp only [radialPower,cost,Base.mass,Fin.sum_univ_three,Nat.cast_add]
    ring
  have hj : p + (x.mass : ℤ) + (fromChart x p).degree = 2 * (-x.mass - 2 * p : ℤ) := by
    rw [chart_degree]
    ring
  rw [← zpow_add₀ hs,hj,zpow_mul,zpow_ofNat,rootQ_sq,Fin.prod_univ_three,
    ← zpow_add₀ (q_ne_zero v),← zpow_add₀ (q_ne_zero v),← zpow_add₀ (q_ne_zero v),
    ← zpow_add₀ (q_ne_zero v),hx]
  congr 1
  omega

variable {v} {χ : Scale v} {α : Satake} {W : Functions v} {P : Parameters}

public lemma chart_coefficient (hw : unramified v χ α W) (hc : P.cone (rootQ v)) :
    q v ^ (fromChart x p).modulus * q v ^ (fromChart x p).jacobian *
      (fromChart x p).coefficient v P W = weight v P α W x p := by
  rw [coefficient,chart_eta v x p hc]
  simp_rw [central_twist x p hw]
  simp only [weight,radial,prod_mul_distrib]
  have he := rate v x p
  unfold radialPower at he
  rw [← he]
  ring

public lemma layer_chart (P : Parameters) (χ : Scale v) (W : Functions v)
    (f : Section v) (z : Free v) :
    (fromChart x p).layer P χ W f z = (fromChart x p).coefficient v P W *
      localWave (opposite v χ) f x p 1 1
        (change v (fromChart x p).gap (fromChart x p).w z) := by
  rw [layer,amplitude,ite_eq_left (chart_valid x p),chart_base,coefficient,
    localWave,oscillator,chart_linear]
  ring

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
