/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Real linear extension of the rational dyadic stencil

Extending the exact weights by scalar multiplication gives the genuine
small-background map on normed Lie algebra coordinates. Its pointwise
operator bound is the same half-edge weight, without assumptions about
periodicity or a finite-volume norm.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def interpReal (J : Finset (Fin 4)) (f : SiteZ4 → V)
    (y : SiteZ4) : V :=
  ∑ δ, (weight J (parity y) δ : ℝ) • f (addBits (coarseSite y) δ)

theorem interpReal_norm_le (J : Finset (Fin 4)) (f : SiteZ4 → V) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C) (y : SiteZ4) :
    ‖interpReal J f y‖ ≤ (1/2 : ℝ)^J.card * C := by
  have hs : (∑ δ, (weight J (parity y) δ : ℝ)) = (1/2 : ℝ)^J.card := by
    have he := congrArg (fun r : ℚ => (r : ℝ)) (weight_sum J (parity y))
    push_cast at he
    exact he
  unfold interpReal
  calc
    _ ≤ ∑ δ, ‖(weight J (parity y) δ : ℝ) • f (addBits (coarseSite y) δ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ δ, (weight J (parity y) δ : ℝ) * C := by
      apply Finset.sum_le_sum
      intro δ _
      have hw : (0:ℝ) ≤ (weight J (parity y) δ : ℝ) := by exact_mod_cast weight_nonneg J (parity y) δ
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (h _) hw
    _ = _ := by rw [← Finset.sum_mul,hs]

noncomputable def I₁Real (A : LinkField V) (p : LinkZ4) : V :=
  interpReal {p.2} (fun x => A (x,p.2)) p.1

theorem I₁Real_norm_le (A : LinkField V) (C : ℝ) (h : ∀ p, ‖A p‖ ≤ C)
    (p : LinkZ4) : ‖I₁Real A p‖ ≤ C/2 := by
  have hh := interpReal_norm_le {p.2} (fun x => A (x,p.2)) C (fun x => h (x,p.2)) p.1
  norm_num [I₁Real] at hh ⊢
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
