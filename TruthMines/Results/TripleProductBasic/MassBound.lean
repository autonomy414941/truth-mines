/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.RadialBound
public import TruthMines.Results.TripleProductBasic.ChartL1

/-!
# Cancellation of the absolute volume factors

After integrating absolute values only a factor two and the square
root per column order need to be paid in addition to the spectral
bounds. This is uniform in the allocating table.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset
open scoped Classical

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}

private lemma paid (r : Raw) (A : Weights) :
    r.point.density v * r.expense v A ≤ 2 * (rootQ v ^ size r.point.T * rootQ v ^ (-(size r.1.l : ℤ))) := by
  have he := congrArg norm (volume_cancel v r)
  simp only [norm_mul,norm_prod,norm_one] at he
  rw [Base.density,Raw.expense,Raw.amplitude,norm_mul,norm_prod,norm_mul,norm_pow,
    Complex.norm_of_nonneg (root_positive v).le]
  have hs : ‖r.modulator A‖ * rootQ v ^ r.shift ≤
      rootQ v ^ size r.point.T * rootQ v ^ (-(size r.1.l : ℤ)) := by
    rw [r.column_sum,pow_add,zpow_neg,zpow_natCast,
      mul_inv_cancel_right₀ (pow_ne_zero _ (root_positive v).ne')]
    exact mul_le_of_le_one_left (pow_nonneg (root_positive v).le _) (r.modulator_bound A)

  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num))
  conv_rhs => rw [← mul_one (2 * _),← he]
  exact le_of_eq (by ring)

namespace Parameters

@[expose] public def budget (P : Parameters) (R : ℝ) (x : Base) (p : ℤ) : ℝ :=
  (‖P.X‖ * R ^ 3) ^ p *
    ∏ i, ((‖P.Y i‖ * R) ^ x.κ i * (‖P.Z (rootQ v) i‖ * rootQ v * R ^ 2) ^ x.T i)

public lemma budget_eq (P : Parameters) {R : ℝ} (hr : 0 < R) (x : Base) (p : ℤ) :
    P.budget v R x p =
      ‖P.X‖ ^ p * (∏ i, ‖P.Y i‖ ^ x.κ i * ‖P.Z (rootQ v) i‖ ^ x.T i) *
      (∏ i, R ^ (p + x.κ i + 2 * x.T i : ℤ)) * rootQ v ^ size x.T := by
  have he : (R ^ 3) ^ p = (R ^ p) ^ 3 := by
    rw [← zpow_ofNat R 3,← zpow_mul,zpow_mul',zpow_ofNat]
  simp only [budget,mul_zpow,he,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,size,
    zpow_add₀ hr.ne',zpow_mul,zpow_ofNat,zpow_natCast,prod_const,card_univ]
  rw [show Fintype.card B = 3 from rfl]
  ring

end Parameters

public lemma expense_bound (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
    (hw : unramified v χ α W) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < R)
    (hb : ∀ i j, ‖P.D i j‖ ≤ ρ) :
    ∃ C ≥ 0, ∀ (r : Raw) (p : ℤ) (A : Weights), r.anchor → r.point.dominant p →
      ‖weight v P α W r.point p‖ * r.expense v A ≤
        C * (P.budget v R r.point p * rootQ v ^ (-(size r.1.l : ℤ))) := by
  obtain ⟨C,hC,hbnd⟩ := radial_bound v hD hw hρ hr hb
  refine ⟨C * 2,by positivity,?_⟩
  intro r p A ha hd
  have hR := hρ.trans_lt hr
  rw [weight,norm_mul,norm_zpow,norm_prod]
  simp only [norm_mul]
  rw [prod_mul_distrib,← mul_assoc,mul_assoc]
  have he : 0 ≤ r.expense v A := by
    unfold Raw.expense
    exact mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hf : 0 ≤ ∏ i, ‖P.Y i ^ r.point.κ i‖ * ‖P.Z (rootQ v) i ^ r.point.T i‖ :=
    prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hx := mul_nonneg (zpow_nonneg (norm_nonneg P.X) p) hf
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hbnd r.point p (r.integral ha.1) hd) he) hx).trans
  rw [Parameters.budget_eq v P hR]
  have hp := prod_nonneg (s := univ) (fun (i : B) _ =>
    (zpow_pos hR (p + r.point.κ i + 2 * r.point.T i : ℤ)).le)
  have hu := mul_le_mul_of_nonneg_left (paid v r A)
    (mul_nonneg hx (mul_nonneg hC hp))
  simp only [norm_pow] at *
  convert hu using 1 <;> ring

end TruthMines.Results.TripleProductBasic
