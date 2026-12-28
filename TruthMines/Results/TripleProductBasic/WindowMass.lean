/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.UniformTransform

/-!
# Sizes of joint balls and a finite descent principle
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

attribute [local instance] probability

public lemma descent {P : ℤ → Prop} {N n : ℤ}
    (base : P N) (step : ∀ e, e < N → P (e+1) → P e) (h : n ≤ N) : P n := by
  induction n using Int.inductionOn' (b := N) with
  | zero => exact base
  | succ k hk _ => omega
  | pred k hk ih =>
    apply step _ (by omega)
    rw [sub_add_cancel]
    exact ih hk

variable (x : Base) {n : ℤ}

public lemma unit_value (hn : n ≤ upperBound x) :
    cumulative v x n 1 = q v ^ (n - upperBound x) := by
  apply descent (P := fun e => cumulative v x e 1 = q v ^ (e - upperBound x)) _ _ hn
  · rw [cumulative_tail x _ _ le_rfl,sub_self,zpow_zero]
    simp
  · intro e he ih
    have ht := rectangle_step v x e
    rw [ite_eq_right (not_le.mpr he),mul_zero,ih,show e+1-upperBound x = e-upperBound x+1 by
      omega,zpow_add_one₀ (q_ne_zero v),mul_comm _ (q v)] at ht
    exact mul_left_cancel₀ (q_ne_zero v) (sub_eq_zero.mp ht)

@[expose] public def fieldSize : ℝ := v.asIdeal.absNorm

public lemma field_two : 2 ≤ fieldSize v := by
  unfold fieldSize
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)

public lemma field_pos : 0 < fieldSize v := lt_of_lt_of_le (by norm_num) (field_two v)

public lemma field_complex : (fieldSize v : ℂ) = q v := by simp [fieldSize,q]

public lemma field_norm : ‖q v‖ = fieldSize v := by
  rw [← field_complex,Complex.norm_of_nonneg (field_pos v).le]

public lemma field_real (n : ℤ) : (Q v n).toReal = fieldSize v ^ n := by
  rw [← Q_norm,norm_zpow,field_norm]

public lemma window_mass (hn : n ≤ upperBound x) :
    (law v x).real (window v x 1 n) = fieldSize v ^ (n - upperBound x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zpow,field_complex,← unit_value v x hn]
  simp [cumulative,Complex.real_smul]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
