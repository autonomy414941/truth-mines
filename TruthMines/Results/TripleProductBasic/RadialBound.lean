/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Matching
import Mathlib.Tactic.FinCases

/-!
# Control of the full Whittaker weight before any cancellations

A complex-polydisc bound handles arbitrary repeated roots. The
vanishing outside the dominant cone is intrinsic to the function.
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

namespace Base

variable {x : Base} {p : ℤ}

@[expose] public def partition (hi : x.integral) (hd : x.dominant p) (i : B) :
    SchurPartition 3 := by
  refine ⟨x.highest p i,Fin.antitone_iff_succ_le.mpr ?_⟩
  intro a
  have := hi i
  have := hd i
  fin_cases a
  · change x.T i - x.a i ≤ ((x.T i : ℤ) + p + x.κ i - x.b i).toNat
    omega
  · change x.a i + x.b i ≤ x.T i - x.a i
    omega

public lemma degree (hi : x.integral) (hd : x.dominant p) (i : B) :
    ((∑ j, (partition hi hd i).val j : ℕ) : ℤ) = p + x.κ i + 2 * x.T i := by
  rw [Fin.sum_univ_three]
  change ((((x.T i : ℤ) + p + x.κ i - x.b i).toNat + (x.T i - x.a i) +
    (x.a i + x.b i) : ℕ) : ℤ) = _
  have := hi i
  have := hd i
  omega

@[expose] public def density (x : Base) : ℝ :=
  ∏ i, ‖q v ^ (-(x.a i : ℤ) - 2 * x.b i)‖

end Base

public lemma weight_support (P : Parameters) (hw : unramified v χ α W)
    {x : Base} {p : ℤ} (hn : weight v P α W x p ≠ 0) : x.dominant p := by
  intro i
  by_contra hi
  have ha : ¬Antitone (x.orders p i) := by
    intro h
    have hb := h (by decide : (1 : B) ≤ 2)
    change (x.b i : ℤ) - p - x.κ i ≤ x.a i at hb
    omega
  apply hn
  rw [weight,mul_eq_zero]
  right
  apply prod_eq_zero (mem_univ i)
  rw [radial,(hw i).1.casselmanShalika v
    (conductorScaledCharacter_isConductorZero v χ.val χ.property) _ (hw i).2,
    dite_eq_right ha,mul_zero,mul_zero]

public lemma radial_bound (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
    (hw : unramified v χ α W) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < R)
    (hb : ∀ i j, ‖P.D i j‖ ≤ ρ) :
    ∃ C ≥ 0, ∀ (x : Base) (p : ℤ), x.integral → x.dominant p →
      (∏ i, ‖radial v (α i) (W i) x p i‖) ≤
        C * x.density v * ∏ i, R ^ (p + x.κ i + 2 * x.T i : ℤ) := by
  obtain ⟨c,hc,hs⟩ := schur_uniform_bound (n := 3) hρ hr
  refine ⟨∏ i, ‖W i 1‖ * c,prod_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) hc),?_⟩
  intro x p hi hd
  rw [Base.density,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have he : (fun j => (α i j : ℂ)⁻¹) = P.D i := funext fun j => (hD i j).symm
  rw [radial_value v hw hi hd i (Base.partition hi hd i) rfl,he,norm_mul,norm_mul,
    ← Base.degree hi hd,zpow_natCast]
  apply (mul_le_mul_of_nonneg_left (hs _ _ (hb i))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
  ring

end TruthMines.Results.TripleProductBasic
