/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Budget
public import TruthMines.Results.TripleProductBasic.Projection

/-!
# Decay of the projected average
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Pointwise decay of the observable data

After the density correction, a single emitted value costs exactly
one power of the inverse square root per tensor order.
-/

section

@[expose] public def scaleBound (x : Base) : ℝ :=
  216 * (1 + (x.mass : ℝ)) ^ 45 *
    rootQ v ^ (heightIndex (label x) - reserve x)

public lemma scale_positive (x : Base) : 0 < scaleBound v x := by
  unfold scaleBound
  have := root_pos v
  positivity

variable (A : Weights)

private lemma unit_bound {r : Raw} (ha : r.anchor) (hm : 0 < r.point.mass) (n : ℤ) :
    ‖coefficient v r.point * r.outputValue v A (orderAt r.point n)‖ ≤
      fieldSize v ^ (n - upperBound r.point) *
      rootQ v ^ (heightIndex (label r.point) - reserve r.point) := by
  have hs := root_pos v
  by_cases he : r.emits (orderAt r.point n)
  · rw [emission_coefficient v A he,norm_mul,norm_zpow,Complex.norm_of_nonneg hs.le]
    apply (mul_le_of_le_one_right (zpow_pos hs _).le (r.modulator_bound A)).trans
    rw [← field_norm,← rootQ_sq,norm_pow,Complex.norm_of_nonneg hs.le,
      ← zpow_ofNat,← zpow_mul,← zpow_add₀ hs.ne']
    apply zpow_le_zpow_right₀ (rootQ_pos v).le
    have := radius_saving ha hm he
    omega
  · rw [Raw.outputValue,ite_eq_right he,mul_zero,norm_zero]
    exact mul_nonneg (zpow_pos (field_pos v) _).le (zpow_pos hs _).le

public lemma observation_size (ξ : Scale v) (x : Base) (hm : 0 < x.mass) (n : ℤ) :
    ‖observation v ξ (basic v A) x n‖ ≤ fieldSize v ^ (n - upperBound x) * scaleBound v x := by
  rw [observation,orbital_basic,mul_sum]
  apply (norm_sum_le _ _).trans
  let B := fieldSize v ^ (n - upperBound x) * rootQ v ^ (heightIndex (label x) - reserve x)
  have hp : 0 < B := mul_pos (zpow_pos (field_pos v) _) (zpow_pos (root_pos v) _)
  have h (a : Atom) (ha : a ∈ pool x) :
      ‖coefficient v x * a.val.outputValue v A (orderAt x n)‖ ≤ B := by
    have := (mem_pool x a).mp ha
    subst x
    exact unit_bound v A a.property hm n
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : ((pool x).card : ℝ) ≤ 216 * (1 + (x.mass : ℝ)) ^ 45 := by exact_mod_cast pool_card x
  apply (mul_le_mul_of_nonneg_right hc hp.le).trans
  unfold B scaleBound
  exact le_of_eq (by ring)

end

/-!
## Descent from an observation bound to every nested ball

The radial recurrence loses one factor linear in the span.
-/

section

private lemma subtract_one : ‖q v - 1‖ ≤ fieldSize v := by
  rw [← field_complex,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg]
  · linarith
  · linarith [field_two v]

variable (A : Weights) (x : Base) (hm : 0 < x.mass)
include hm

public lemma moment_size (n : ℤ) (hn : n ≤ upperBound x) :
    ‖moment v (basic v A) x n‖ ≤ (1 + ((upperBound x - n : ℤ) : ℝ)) *
      (fieldSize v ^ (n - upperBound x) * scaleBound v x) := by
  obtain ⟨ξ⟩ := scale_exists v
  have hu := basic_support v A
  have hr := basic_smooth v A
  have hs := basic_spherical v A
  apply descent (P := fun e =>
    ‖moment v (basic v A) x e‖ ≤ (1 + ((upperBound x - e : ℤ) : ℝ)) *
      (fieldSize v ^ (e - upperBound x) * scaleBound v x)) _ _ hn
  · rw [moment_end x _ ξ le_rfl hu hr hs,sub_self,Int.cast_zero,add_zero,one_mul]
    simpa only [sub_self] using observation_size v A ξ x hm (upperBound x)
  · intro e _ ih
    have ht := sub_eq_iff_eq_add.mp (moment_step x ξ e hu hr hs)
    apply le_of_mul_le_mul_left _ (field_pos v)
    rw [← field_norm,← norm_mul,ht]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (mul_le_mul (subtract_one v) (observation_size v A ξ x hm e)
      (norm_nonneg _) (field_pos v).le) ih).trans
    rw [show e+1-upperBound x = e-upperBound x+1 by omega,
      zpow_add_one₀ (field_pos v).ne',field_norm]
    push_cast
    exact le_of_eq (by ring)

private lemma close_size (n e : ℤ) (he : e ≤ n) (hi : x.integral)
    (hl : lower (label x) ≤ n) (hn : n ≤ upperBound x) (hb : n-1 ≤ e) :
    ‖moment v (basic v A) x e‖ ≤
      6 * (1 + (x.mass : ℝ)) * (share v x n * scaleBound v x) := by
  apply (moment_size v A x hm e (he.trans hn)).trans
  have ht : (1 + ((upperBound x - e : ℤ) : ℝ)) ≤ 3 * (1 + (x.mass : ℝ)) := by
    have : 1 + (upperBound x - e) ≤ 3 * (1 + (x.mass : ℤ)) := by
      have := span_bound hi hl
      omega
    exact_mod_cast this
  have hs := (zpow_le_zpow_right₀ (show 1 ≤ fieldSize v by linarith [field_two v])
    (show e - upperBound x ≤ n - upperBound x by omega)).trans (share_lower v x n hn)
  apply (mul_le_mul ht (mul_le_mul_of_nonneg_right hs (scale_positive v x).le)
    (mul_nonneg (zpow_pos (field_pos v) _).le (scale_positive v x).le) (by positivity)).trans
  exact le_of_eq (by ring)

public lemma piece_size (hi : x.integral) (n : ℤ) (hl : lower (label x) ≤ n) :
    ‖piece v (basic v A) x n‖ ≤
      12 * (1 + (x.mass : ℝ)) * scaleBound v x * share v x n := by
  have hu := basic_support v A
  have hr := basic_smooth v A
  by_cases hn : n ≤ upperBound x
  · have hs := close_size v A x hm n n le_rfl hi hl hn (by omega)
    rw [piece_formula x n hu hr]
    split
    · linarith [norm_nonneg (moment v (basic v A) x n)]
    · apply (norm_sub_le _ _).trans
      linarith [close_size v A x hm n (n-1) (by omega) hi hl hn le_rfl]
  · rw [piece_vanish x n hi (not_le.mp hn) hu hr,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (scale_positive v x).le) (share_nonneg v x n)

end

/-!
## Uniform control of weighted averages on the joint strata

Mass is comparable inside a class. The normalizing height is
constant on it, so moving between boxes costs no power of q.
-/

section

@[expose] public def classBound (x : Base) : ℝ :=
  profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
    rootQ v ^ (heightIndex (label x) - ((x.mass / 960 + 1 : ℕ) : ℤ))

variable {x y : Base}

private lemma change_box (hi : x.integral) (hj : y.integral) (he : label y = label x) :
    12 * (1 + (y.mass : ℝ)) * scaleBound v y ≤ classBound v x := by
  have h₁ := mass_le hj hi he
  have h₂ := mass_le hi hj he.symm
  have hp : 1 + (y.mass : ℝ) ≤ 3 * (1 + (x.mass : ℝ)) := by
    exact_mod_cast (show 1 + y.mass ≤ 3 * (1 + x.mass) by omega)
  have hr : ((x.mass / 960 + 1 : ℕ) : ℤ) ≤ reserve y := by unfold reserve; omega
  rw [classBound,scaleBound,he,← mul_assoc]
  apply mul_le_mul _ (zpow_le_zpow_right₀ (rootQ_pos v).le (by omega))
    (zpow_pos (root_pos v) _).le (by have := zero_lt_one.trans_le constant_one; positivity)
  calc
    _ = 216 * 12 * (1 + (y.mass : ℝ)) ^ 46 := by ring
    _ ≤ 216 * 12 * (3 * (1 + (x.mass : ℝ))) ^ 46 := by gcongr
    _ = _ := by rw [mul_pow,← mul_assoc,profileConstant]

public lemma average_size (A : Weights) (hi : x.integral) (hm : 0 < x.mass)
    {n : ℤ} (hl : lower (label x) ≤ n) (hn : n ≤ upperBound x) :
    ‖averageOf v (basic v A) (label x) n‖ ≤ classBound v x := by
  have hx : x ∈ members (label x) := mem_members.mpr ⟨hi,rfl⟩
  have hp := lt_of_lt_of_le (share_pos v x n hn) (share_le hx n)
  rw [averageOf,norm_div,Complex.norm_of_nonneg hp.le,div_le_iff₀ hp,totalShare,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y hy
  obtain ⟨hj,he⟩ := mem_members.mp hy
  have hmy : 0 < y.mass := by have := mass_le hi hj he.symm; omega
  apply (piece_size v A y hmy hj n (by rwa [he])).trans
  exact mul_le_mul_of_nonneg_right (change_box v hi hj he) (share_nonneg v y n)

end

/-!
## Exponential decay for the canonical function in the physical gauge

The factor undone on each box restores exactly the worst-case
exponent allowed by the integral bounds on the free variables.
-/

private lemma gauge_bound {x : Base} {c : Free v} (hi : x.integral)
    (hc : c ∈ rectangle v x.b) :
    -index x + heightIndex (label x) ≤ gauge v x c.1 := by
  have hw (i : B) : width v x c.1 i ≤ x.b i :=
    Nat.sInf_le ⟨by omega,((rectangle_mem v _ _).mp hc).1 i⟩
  rw [index,height_formula hi,gauge,Base.mass_eq]
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  have := hw 0
  have := hw 1
  have := hw 2
  omega

private lemma restore {x : Base} {c : Free v} (hi : x.integral)
    (hc : c ∈ rectangle v x.b) :
    ‖(factor v x)⁻¹‖ * classBound v x ≤
      profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
        rootQ v ^ (gauge v x c.1 - ((x.mass / 960 + 1 : ℕ) : ℤ)) := by
  have hp := root_pos v
  have ht := zero_lt_one.trans_le constant_one
  rw [norm_inv,factor_norm,classBound,mul_left_comm,← zpow_neg,← zpow_add₀ hp.ne']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply zpow_le_zpow_right₀ (rootQ_pos v).le
  rw [← add_sub_assoc]
  exact sub_le_sub (gauge_bound v hi hc) le_rfl

private lemma restore_average (A : Weights) (x : Base) (w : Angles v)
    (c : Free v) (hm : 0 < x.mass)
    (hz : project v (basic v A) x w c.1 c.2 ≠ 0) :
    ‖project v (basic v A) x w c.1 c.2‖ ≤
      profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
        rootQ v ^ (gauge v x c.1 - ((x.mass / 960 + 1 : ℕ) : ℤ)) := by
  have hu : supported v (project v (basic v A)) := assembled_support v _
  have hi := (hu _ _ _ _ hz).1
  have hc := in_box (c := c) x hu hz
  obtain ⟨n,hn,hs⟩ := stratum_exists v x w hi hc
  obtain ⟨hl,hn⟩ := mem_Icc.mp hn
  rw [project,assembled_value _ hi hc hl hs,norm_mul]
  exact (mul_le_mul_of_nonneg_left (average_size v A hi hm hl hn)
    (norm_nonneg _)).trans (restore v hi hc)

public lemma projected_decay (A : Weights) : decay v (project v (basic v A)) := by
  intro x w y d hm
  by_cases hz : project v (basic v A) x w y d = 0
  · rw [hz,norm_zero]
    have hp := root_pos v
    have ht := zero_lt_one.trans_le constant_one
    positivity
  exact restore_average v A x w (y,d) hm hz

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
