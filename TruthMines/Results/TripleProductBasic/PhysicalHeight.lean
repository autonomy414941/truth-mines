/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Physical
public import TruthMines.Results.TripleProductBasic.HeightBound

/-!
# The logarithmic height on all matrix frames

The integral row and entry bounds pay for the inverse off-diagonal
and the quotient coordinate d / [c] as well as both diagonal bounds.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

namespace Geometry

variable {x : Base} {y : Triple v} {d : LocalField v}

private lemma mass_at (x : Base) (i : B) : x.T i ≤ x.mass := by
  have h : x.κ i + x.T i ≤ x.mass :=
    single_le_sum (f := fun j => x.κ j + x.T j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

private lemma bottom (hx : x.integral) (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    lowerLevel v x y ≤ x.mass := by
  apply Finset.sup_le
  intro i _
  have h := hy i
  have hu : depth v (y i) ≤ x.b i := by
    apply Nat.sInf_le
    change ‖y i‖ ≤ v.step ^ x.b i
    rwa [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at h
  have hw : depth v (y i * power v ((x.b i : ℤ) - x.a i)) ≤ x.a i := by
    apply Nat.sInf_le
    change ‖y i * power v ((x.b i : ℤ) - x.a i)‖ ≤ v.step ^ x.a i
    rw [norm_mul,norm_power,neg_sub,sub_eq_add_neg,zpow_add₀ v.step_pos.ne',
      mul_comm (v.step ^ (x.a i : ℤ)),← mul_assoc,zpow_natCast]
    rw [norm_mul,norm_power] at h
    exact mul_le_of_le_one_left (pow_pos v.step_pos _).le h
  have := hx i
  have := mass_at x i
  omega

private lemma row (x : Base) (w : Angles v) (hd : ‖d‖ ≤ 1) :
    rowLevel v x w d ≤ x.mass := by
  have hk : (∑ i, x.κ i) ≤ x.mass := sum_le_sum fun i _ => Nat.le_add_right _ _
  refine max_le (Finset.sup_le fun i _ => mass_at x i) (max_le hk (le_trans ?_ hk))
  apply Nat.sInf_le
  change ‖d / ∏ i, fiber v x w i‖ ≤ v.step ^ ∑ i, x.κ i
  rw [norm_div,norm_prod]
  simp only [norm_fiber,zpow_neg,zpow_natCast,prod_inv_distrib,prod_pow_eq_pow_sum,
    div_inv_eq_mul]
  exact mul_le_of_le_one_left (pow_pos v.step_pos _).le hd

variable (v)

private lemma log_pos :
    0 ≤ Real.log (v.asIdeal.absNorm : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma factor_pos (n : ℕ) : 0 ≤ heightAt v n := by
  have := log_pos v
  unfold heightAt
  positivity

public lemma height_nonneg (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v) :
    0 ≤ height v x w y d :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (factor_pos v _) (factor_pos v _))
    (factor_pos v _)) (factor_pos v _)) (factor_pos v _)

variable {v}

public lemma height_le (hx : x.integral) (w : Angles v)
    (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    height v x w y d ≤ HC.sigma v x ^ 5 := by
  have hl (i : B) : 2 * x.a i + x.b i ≤ x.mass := (hx i).trans (mass_at x i)
  have he {n : ℕ} (hn : n ≤ x.mass) : heightAt v n ≤ HC.sigma v x :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (log_pos v))
  have hs := (HC.sigma_pos v x).le
  have step {a : ℝ} {j n : ℕ} (ha : a ≤ HC.sigma v x ^ j) (hn : n ≤ x.mass) :
      a * heightAt v n ≤ HC.sigma v x ^ (j+1) := by
    rw [pow_succ]
    exact mul_le_mul ha (he hn) (factor_pos v n) (pow_nonneg hs _)
  refine step ?_ (row x w hd)
  refine step ?_ (bottom hx hy)
  refine step ?_ (Finset.sup_le fun i _ => show x.a i ≤ x.mass by have := hl i; omega)
  refine step ?_ (Finset.sup_le fun i _ =>
    show ((x.a i : ℤ) - x.b i).natAbs ≤ x.mass by have := hl i; omega)
  rw [pow_one]
  exact he (Finset.sup_le fun i _ => hl i)

end Geometry

end TruthMines.Results.TripleProductBasic
