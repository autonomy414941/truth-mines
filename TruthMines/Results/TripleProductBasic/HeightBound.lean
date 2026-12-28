/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.UniformLog
public import TruthMines.Results.TripleProductBasic.XiBound

/-!
# Paying for all logarithmic powers

The integer saving n is positive and controls the total geometric
order by 960n. Thus the polynomial cost depends on just n and the
logarithm of the residue cardinality.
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

open IsUltrametricDist

namespace HC

variable (v)

public lemma sigma_formula (x : Base) :
    sigma v x = 1 + x.mass * (2 * Real.log (rootQ v)) := by
  have he : (v.asIdeal.absNorm : ℝ) = rootQ v ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  rw [sigma,he,Real.log_pow,Nat.cast_ofNat]

public lemma sigma_pos (x : Base) : 0 < sigma v x := by
  have ht := Real.log_nonneg (rootQ_pos v).le
  rw [sigma_formula]
  positivity

public lemma price (x : Base) (D : ℕ) :
    profileConstant * (1 + (x.mass : ℝ)) ^ 46 * sigma v x ^ D ≤ cost D (rootQ v) *
      (((x.mass / 960 + 1 : ℕ) : ℝ) ^ (46+D)) := by
  let n := x.mass / 960 + 1
  have hl := Real.log_nonneg (rootQ_pos v).le
  have hn : 1 + (x.mass : ℝ) ≤ 961 * (n : ℝ) := by
    exact_mod_cast (show 1 + x.mass ≤ 961*n by unfold n; omega)
  have he : sigma v x ≤ (961 * n) * (1 + 2 * Real.log (rootQ v)) := by
    rw [sigma_formula]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
    nlinarith [Nat.cast_nonneg (α := ℝ) x.mass]
  calc
    _ ≤ profileConstant * (961 * (n : ℝ)) ^ 46 * ((961 * (n : ℝ)) * (1 + 2 * Real.log (rootQ v))) ^ D := by
      have hpos := zero_lt_one.trans_le constant_one
      have := sigma_pos v x
      gcongr
    _ = _ := by
      change _ = cost D (rootQ v) * (n : ℝ) ^ (46+D)
      unfold cost
      rw [mul_pow _ _ D,← mul_assoc, mul_assoc (profileConstant : ℝ),← pow_add, mul_pow _ _ (46+D)]
      rw [← mul_assoc,mul_assoc, mul_comm ((n : ℝ) ^ (46+D)),← mul_assoc]

variable {v} {f : Section v}

public lemma positive_order (hf : decay v f) (D : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ n : ℕ, 1 ≤ n → cost D (rootQ v) * (n : ℝ) ^ (46+D) ≤ C * rootQ v ^ n)
    {x : Base} {y : Triple v} (w : Angles v) (d : LocalField v) (hx : 0 < x.mass)
    (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ (-(∑ i, (x.κ i : ℤ))) * ‖f x w y d‖ * sigma v x ^ D ≤ C * xi v x y := by
  let n := x.mass / 960 + 1
  have h₁ := hf x w y d hx
  have h₂ := (price v x D).trans (hc n (Nat.succ_pos _))
  have h₃ := lower (x := x) (y := y) hy
  have hp := root_positive v
  have hs := sigma_pos v x
  let k := ∑ i, (x.κ i : ℤ)
  let e := gauge v x y
  let R := rootQ v
  calc
    _ ≤ R ^ (-k) * (profileConstant * (1 + (x.mass : ℝ)) ^ 46 * R ^ (e - n)) * sigma v x ^ D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (zpow_pos hp _).le)
        (pow_pos hs D).le
    _ = (profileConstant * (1 + (x.mass : ℝ)) ^ 46 * sigma v x ^ D) * R ^ (-k) * R ^ (e - n) := by
      ring
    _ ≤ (C * R ^ n) * R ^ (-k) * R ^ (e - n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (zpow_pos hp _).le)
        (zpow_pos hp _).le
    _ = C * R ^ (e - k) := by
      rw [mul_assoc,mul_assoc,← zpow_natCast,← zpow_add₀ hp.ne',← zpow_add₀ hp.ne']
      congr 2
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hC)

end HC

end TruthMines.Results.TripleProductBasic
