/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SpectralWeights
public import TruthMines.Results.TripleProductBasic.MassBound

/-!
# A common estimate after eliminating the dependent parameters

The budget keeps a square root per column. The inverse from the
actual mass estimate will be inserted only after relabeling.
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

variable {v} {P : Parameters} {R : ℝ}

public lemma budget_formula (hc : P.cone (rootQ v)) (hR : 0 < R)
    (x : Base) (n : ℤ) :
    P.budget v R x (orderAt x n) =
      ‖monomial P (label x) n‖ * ∏ i, R ^ (n + (label x).k i) := by
  have hs := root_pos v
  have he := congrArg norm (monomial_eq x (orderAt x n) hc
    (Complex.ofReal_ne_zero.mpr hs.ne'))
  rw [norm_mul,norm_mul,norm_zpow,norm_zpow,Complex.norm_of_nonneg hs.le,
    norm_prod,frequency,orderAt,sub_add_cancel,zpow_neg,zpow_natCast] at he
  simp only [norm_mul,norm_pow] at he
  have hj (i) : n - (size x.T : ℤ) + x.κ i + 2*x.T i = n + (label x).k i := by
    rw [label]
    ring
  rw [Parameters.budget_eq v P hR,orderAt,← he]
  simp_rw [hj]
  rw [mul_right_comm _ _ (rootQ v ^ size x.T),mul_assoc _ _ (rootQ v ^ size x.T),
    inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),mul_one]

public lemma budget_same (hc : P.cone (rootQ v)) (hR : 0 < R) {x y : Base}
    (h : (label x).k = (label y).k) (n : ℤ) :
    P.budget v R x (orderAt x n) = P.budget v R y (orderAt y n) := by
  rw [budget_formula hc hR,budget_formula hc hR,monomial,monomial,h]

@[expose] public def auxiliary (r : Raw) : Base := ⟨r.1.l,r.1.k,0,0⟩

public lemma auxiliary_eq (r : Raw) (h : r.Usable) :
    (label r.point).k = (label (auxiliary r)).k := by
  funext i
  obtain ⟨ht,hκ,_⟩ := r.orders h i
  simp only [label,auxiliary,r.column_sum]
  omega

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
