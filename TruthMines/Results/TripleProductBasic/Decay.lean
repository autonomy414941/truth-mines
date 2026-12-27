/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Bounds

/-!
# Uniform exponential decay relative to the spherical gauge

The anchor bound controls the number of summands. The strict
allocation inequality pays for the cost of every initial level.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open IsUltrametricDist
open scoped Classical

namespace Raw

variable (r : Raw)

private lemma exponent (h : r.Usable) (hm : 0 < r.point.mass) :
    (r.shift : ℤ) + r.extra + ((r.point.mass / 160 + 1 : ℕ) : ℤ) ≤ r.point.mass := by
  have he := r.mass h
  unfold extra
  split
  next hi =>
    have hs := r.saving h hi
    have hl := (r.initial h hi).2.1
    unfold cost at hs hl
    unfold level
    omega
  next => omega

private lemma relative (h : r.Usable) (hm : 0 < r.point.mass)
    {y : Triple v} (hy : y ∈ box v r.J) :
    r.height + r.extra ≤ gauge v r.point y - ((r.point.mass / 160 + 1 : ℕ) : ℤ) := by
  have hb : ∑ i, 2 * ((r.point.a i : ℤ) + 2 * r.point.b i - r.J i) ≤
      ∑ i, (2 * (r.point.a i : ℤ) + 4 * r.point.b i - width v r.point y i) := by
    apply Finset.sum_le_sum
    intro i _
    have hw : width v r.point y i ≤ r.J i :=
      Nat.sInf_le ⟨by have := (r.J_bounds i).1; omega,(mem_box v _ _).mp hy i⟩
    omega
  have he := r.exponent h hm
  unfold height gauge
  omega

public lemma profile_bound (A : Weights) (h : r.Usable) (hm : 0 < r.point.mass)
    (w : Angles v) (y : Triple v) (d : LocalField v) :
    ‖r.profile v A w y d‖ ≤ rootQ v ^
      (gauge v r.point y - ((r.point.mass / 160 + 1 : ℕ) : ℤ)) := by
  unfold profile
  split
  next hy =>
    rw [norm_mul]
    apply (mul_le_mul (r.amplitude_bound v A) (r.shape_bound v w y d) (norm_nonneg _)
      (zpow_pos (root_positive v) _).le).trans
    rw [← zpow_add₀ (root_positive v).ne']
    exact zpow_le_zpow_right₀ (rootQ_pos v).le (r.relative v h hm hy)
  next =>
    rw [norm_zero]
    exact (zpow_pos (root_positive v) _).le

end Raw

public lemma basic_decay (A : Weights) : decay v (basic v A) := by
  intro x w y d hm
  let C := rootQ v ^ (gauge v x y - ((x.mass / 160 + 1 : ℕ) : ℤ))
  have hp : 0 < C := zpow_pos (root_positive v) _
  have h (a : Atom) (ha : a ∈ pool x) : ‖a.val.profile v A w y d‖ ≤ C := by
    have he := (mem_pool x a).mp ha
    subst x
    exact a.val.profile_bound v A a.property.1 hm w y d
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact_mod_cast pool_card x

end TruthMines.Results.TripleProductBasic
