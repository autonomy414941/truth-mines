/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BudgetInvariant
public import TruthMines.Results.TripleProductBasic.Matching

/-!
# The residue saving survives the largest joint-coordinate ball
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

@[expose] public def reserve (x : Base) : ℤ := (x.mass / 320 + 1 : ℕ)

variable {r : Raw} {p n : ℤ}

public lemma emitted_saving (ha : r.anchor) (hm : 0 < r.point.mass) (hp : r.emits p) :
    (r.point.mass / 160 + 1 : ℕ) ≤ (size r.point.κ : ℤ) + size r.1.l + 2*p := by
  have ht := r.mass ha.1
  have hk := r.tensor_sum ha.1
  unfold Raw.emits at hp
  split at hp
  next he =>
    have hs := r.saving ha.1 he
    unfold Raw.cost at hs
    omega
  next =>
    have := hp.1
    omega

public lemma radius_saving (ha : r.anchor) (hm : 0 < r.point.mass)
    (hp : r.emits (orderAt r.point n)) :
    2 * (upperBound r.point - n) ≤
      heightIndex (label r.point) + size r.1.l - reserve r.point := by
  have hi := r.integral ha.1
  have hd := Raw.emits_dominant ha hp
  have ht := r.column_sum
  have hk := r.tensor_sum ha.1
  have hs := emitted_saving ha hm hp
  unfold orderAt at hs hd
  rw [height_formula hi,reserve]
  let E : ℤ := size r.point.κ + (size r.point.b : ℤ) + size r.1.l -
    (r.point.mass / 320 + 1 : ℕ)
  suffices upperBound r.point ≤ n + E/2 by unfold E at this; omega
  rw [upper_iff]
  unfold E
  constructor
  · omega
  · intro i
    have h₁ := hi i
    have h₂ := hd i
    have h₃ : r.point.b i ≤ size r.point.b :=
      single_le_sum (f := r.point.b) (fun _ _ => by omega) (mem_univ i)
    have h₄ : r.point.T i ≤ size r.point.T :=
      single_le_sum (f := r.point.T) (fun _ _ => by omega) (mem_univ i)
    omega

public lemma emission_coefficient (A : Weights) (hp : r.emits p) :
    coefficient v r.point * r.outputValue v A p =
    (rootQ v : ℂ) ^ (-(size r.1.l : ℤ)) * r.modulator A := by
  have hs := Complex.ofReal_ne_zero.mpr (root_pos v).ne'
  have ht : (rootQ v : ℂ) ^ (-(size r.point.T : ℤ)) * rootQ v ^ r.shift =
      (rootQ v : ℂ) ^ (-(size r.1.l : ℤ)) := by
    rw [← zpow_natCast,← zpow_add₀ hs,r.column_sum]
    congr 1
    omega
  rw [coefficient_eq,Raw.outputValue,ite_eq_left hp,Raw.amplitude,← ht]
  conv_rhs => rw [← mul_one (_ * r.modulator A),← volume_cancel v r]
  ring

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
