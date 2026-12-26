-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Automorphic/LocalEuler.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Local.PowerSum
public import TruthMines.Results.TwistPatterns.Reflection.Functions

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace TruthMines.Results.TwistPatterns.LocalTheory

def psumL (S : Multiset ℂ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, (S.map (· ^ (k + 1))).sum * w ^ (k + 1) / ((k : ℂ) + 1)

theorem norm_mul_lt {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ < 1) : ‖a * w‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hw

theorem hasSum_psumL {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (S.map (· ^ (k + 1))).sum * w ^ (k + 1) / ((k : ℂ) + 1))
      (S.map fun a => -Complex.log (1 - a * w)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have h1 := Complex.hasSum_taylorSeries_neg_log' (norm_mul_lt (hS a (Multiset.mem_cons_self _ _)) hw)
    have h2 := ih fun b hb => hS b (Multiset.mem_cons_of_mem hb)
    have := h1.add h2
    simp only [Multiset.map_cons, Multiset.sum_cons]
    convert this using 1
    funext k
    ring

theorem exp_sum_neg_log {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (S.map fun a => -Complex.log (1 - a * w)).sum =
      (S.map fun a => (1 - a * w)⁻¹).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.exp_add, Multiset.map_cons,
      Multiset.prod_cons, ih fun b hb => hS b (Multiset.mem_cons_of_mem hb)]
    congr 1
    have hne : 1 - a * w ≠ 0 := by
      intro h
      have h1 := norm_mul_lt (hS a (Multiset.mem_cons_self _ _)) hw
      rw [← sub_eq_zero.mp h] at h1
      simp at h1
    rw [Complex.exp_neg, Complex.exp_log hne]

theorem exp_psumL {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (psumL S w) = (S.map fun a => (1 - a * w)⁻¹).prod := by
  rw [psumL, (hasSum_psumL hS hw).tsum_eq, exp_sum_neg_log hS hw]

end TruthMines.Results.TwistPatterns.LocalTheory
