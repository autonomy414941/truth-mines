/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ChartTwists
public import TruthMines.Results.TripleProductBasic.OrdersBound

/-!
# The grading and the auxiliary zeta character on all integral orders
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

variable (x : Base) (p : ℤ)

public lemma chart_exp : (fromChart x p).t - (fromChart x p).aux = p + size x.T := by
  rw [aux,sum_add_distrib]
  change ((∑ i, high x p i) + p) -
    ((∑ i, low x i) + (∑ i, high x p i)) = _
  simp only [low,size,sum_neg_distrib,Nat.cast_sum]
  abel

public lemma chart_Y (i : B) :
    (fromChart x p).aux - (fromChart x p).t -
        v.ord (Gn.det (((fromChart x p).torus v).2.1 i)) =
      x.κ i + 2 * (x.T i : ℤ) - size x.T := by
  rw [← neg_sub (fromChart x p).t,chart_exp]
  simp only [torus,iwasawaDiagonal,Gn.det_diag,Fin.prod_univ_two,FinPlace.ord_mul,
    FinPlace.ord_zpow,FinPlace.ord_uniformizer,mul_one]
  change -(p + size x.T) - (low x i + high x p i) = _
  rw [high,low]
  ring

public lemma chart_degree : (fromChart x p).degree = -3 * (x.mass : ℤ) - 5 * p := by
  simp only [degree,aux,chart_k,chart_P,chart_R]
  change ((∑ i, high x p i) + p) + _ - _ = _
  simp only [high,low,Base.mass,Nat.cast_add,Fin.sum_univ_three]
  ring

variable {P : Parameters}

private lemma joint_parameter {S : ℂ} (hc : P.cone S) (hs : S ≠ 0) :
    P.X ^ (p + size x.T) *
      (∏ i, P.Y i ^ (x.κ i + 2 * (x.T i : ℤ) - size x.T)) * S ^ (total x + p) =
    P.X ^ p * (∏ i, P.Y i ^ x.κ i * P.Z S i ^ x.T i) * S ^ (p + x.mass) := by
  have ht : p + (x.mass : ℤ) = total x + p + size x.T := by
    simp only [Base.mass_eq,Nat.cast_add,total,size,Nat.cast_sum]
    abel
  have he (i) : P.Y i ^ (x.κ i + 2 * (x.T i : ℤ) - size x.T) =
      P.Y i ^ x.κ i * (P.Y i ^ 2) ^ x.T i / P.Y i ^ size x.T := by
    rw [zpow_sub₀ (hc.2.1 i),zpow_add₀ (hc.2.1 i),zpow_mul,zpow_natCast,
      zpow_natCast,zpow_ofNat,zpow_natCast]
  simp_rw [he]
  rw [ht,zpow_add₀ hc.1 p,zpow_add₀ hs (total x + p),zpow_natCast,zpow_natCast]
  simp only [Parameters.Z,div_pow,mul_pow,prod_div_distrib,prod_mul_distrib,prod_pow,
    prod_pow_eq_pow_sum,size]
  have hn : (∏ i, P.Y i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hc.2.1 i
  field_simp

public lemma chart_eta (hc : P.cone (rootQ v)) :
    eta v P ((fromChart x p).torus v) =
      P.X ^ p * (∏ i, P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i) *
        (rootQ v : ℂ) ^ (p + x.mass) := by
  have ht : ((fromChart x p).torus v).2.2.toAdd = (fromChart x p).t := rfl
  simp only [eta,ht,order_torus,chart_exp,chart_Y,grade_torus,chart_index]
  exact joint_parameter x p hc (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne')

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
