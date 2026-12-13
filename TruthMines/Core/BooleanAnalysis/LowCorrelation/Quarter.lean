-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.MonotoneCompression
public import TruthMines.Core.BooleanAnalysis.LowCorrelation.Bulk
public import TruthMines.Core.BooleanAnalysis.LowCorrelation.NearDictator
public import TruthMines.Core.BooleanAnalysis.LowCorrelation.Hull

/-!
# Low-Correlation Closure (`|ρ| ≤ 1/4`) on General Finite Hypercubes

Assembles monotone coordinate compression (`compression_main`), the bulk series/hypercontractive
regime (`bulk_main`), the near-dictator quadratic-minorant regime (`near_dictator`), and the
extreme-point hull lifting (`hull_ineq`, `hull_strict`) across all correlations `|ρ| ≤ 1/4`
on arbitrary finite coordinate sets `ι`.
-/

@[expose] public section

namespace TruthMines.Core.BooleanAnalysis.LowCorrelation

open TruthMines.Core.BooleanAnalysis

private theorem isBounded_of_isBoolean_A {ι : Type*} {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> simp [h]

private theorem reflectMask_invol_A {ι : Type*} (m x : ι → Bool) :
    reflectMask m (reflectMask m x) = x := by
  funext i
  simp only [reflectMask]
  cases x i <;> cases m i <;> rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `T_0 f` is the constant `E f`. -/
theorem T_zero_A (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 0 f x = E f := by
  have h : ∀ y : ι → Bool, (∏ i, kfac 0 (x i) (y i)) = (1 / 2) ^ Fintype.card ι := by
    intro y
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [kfac]
  simp only [T, h, E, ← Finset.mul_sum]
  rw [one_div, inv_pow, inv_mul_eq_div]

/-- Reduction to `ρ ≥ 0`: `E D(T_ρ f) = E D(T_{|ρ|} f)`. -/
theorem E_D_T_abs (f : (ι → Bool) → ℝ) (ρ : ℝ) :
    E (fun x => D (T ρ f x)) = E (fun x => D (T |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hT : ∀ x, T ρ f x = T (-ρ) f (fun i => !x i) := by
      intro x
      have := T_neg (-ρ) f x
      rwa [neg_neg] at this
    simp_rw [hT]
    exact E_comp_not (fun y => D (T (-ρ) f y))

/-- Dictators attain equality: `E D(T_ρ (±x_i)) = D(|ρ|)`. -/
theorem dictator_eq {f : (ι → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ) :
    E (fun x => D (T ρ f x)) = D |ρ| := by
  have key : ∀ x, D (T ρ f x) = D |ρ| := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf
    · have hfe : f = fun y => sgn (y i) := funext hi
      rw [hfe, T_sgn, D_abs]
      unfold sgn
      split_ifs <;> simp [D_neg]
    · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
      rw [hfe, T_smul, T_sgn, D_abs]
      unfold sgn
      split_ifs <;> simp [D_neg]
  simp_rw [key]
  exact E_const _

/-- Positive-correlation `0 < ρ ≤ 1/4` closure for balanced Boolean functions with strict dictator uniqueness. -/
theorem quarter_pos {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    D ρ ≤ E (fun x => D (T ρ f x)) ∧
      (E (fun x => D (T ρ f x)) = D ρ → IsDictator f) := by
  obtain ⟨g, hgB, hgmono, hgE, hgle, hgeq⟩ := compression_main hB hρ0.le (by linarith)
  have hgbal : E g = 0 := hgE.trans hbal
  have hne : Nonempty ι := by
    by_contra hne
    have : IsEmpty ι := not_nonempty_iff.mp hne
    have hE : E g = g default := by
      simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
      exact congrArg g (Subsingleton.elim _ _)
    rcases hgB default with h1 | h1 <;> rw [hE, h1] at hgbal <;> norm_num at hgbal
  obtain ⟨i0, -, hi0⟩ :=
    Finset.exists_max_image Finset.univ (fun j => fc g {j}) Finset.univ_nonempty
  have hmax : ∀ j, fc g {j} ≤ fc g {i0} := fun j => hi0 j (Finset.mem_univ j)
  have ha1 : fc g {i0} ≤ 1 := (abs_le.mp (abs_fc_le_one (isBounded_of_isBoolean_A hgB) {i0})).2
  by_cases hA : fc g {i0} = 1
  · have hgd : ∀ x, g x = sgn (x i0) := eq_sgn_of_fc_singleton_eq_one hgB hA
    have hEg : E (fun x => D (T ρ g x)) = D ρ := by
      rw [dictator_eq ⟨i0, Or.inl hgd⟩ ρ, abs_of_pos hρ0]
    refine ⟨hEg.symm.le.trans hgle, fun heq => ?_⟩
    obtain ⟨m, hm⟩ := hgeq hρ0 (by linarith) (hEg.trans heq.symm)
    have hf : ∀ x, f x = sgn (xor (x i0) (m i0)) := by
      intro x
      have h := hm (reflectMask m x)
      rw [reflectMask_invol_A, hgd] at h
      exact h.symm
    refine ⟨i0, ?_⟩
    cases hmi : m i0
    · left
      intro x
      rw [hf x, hmi, Bool.xor_false]
    · right
      intro x
      rw [hf x, hmi, Bool.xor_true]
      cases x i0 <;> simp [sgn]
  · have hlt : fc g {i0} < 1 := lt_of_le_of_ne ha1 hA
    have hstrict : D ρ < E (fun x => D (T ρ g x)) := by
      rcases le_or_gt (fc g {i0}) (9 / 10) with h9 | h9
      · exact bulk_main hgB hgbal hgmono hmax h9 hρ0 hρ1
      · exact near_dictator hgB hgbal hgmono hmax h9.le hlt hρ0 hρ1
    have hlt' := hstrict.trans_le hgle
    exact ⟨hlt'.le, fun heq => absurd heq hlt'.ne'⟩

/-- Balanced Boolean low-correlation inequality across `|ρ| ≤ 1/4`. -/
theorem boolean_quarter_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ : |ρ| ≤ 1 / 4) :
    D |ρ| ≤ E (fun x => D (T ρ f x)) := by
  rw [E_D_T_abs]
  rcases (abs_nonneg ρ).eq_or_lt with h0 | h0
  · rw [← h0]
    have hT : ∀ x, T 0 f x = 0 := fun x => by rw [T_zero_A, hbal]
    simp_rw [hT, E_const, le_refl]
  · exact (quarter_pos hB hbal h0 hρ).1

/-- Balanced Boolean low-correlation equality characterization across `0 < |ρ| ≤ 1/4`. -/
theorem boolean_quarter_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 1 / 4) (heq : E (fun x => D (T ρ f x)) = D |ρ|) :
    IsDictator f := by
  rw [E_D_T_abs] at heq
  exact (quarter_pos hB hbal hρ0 hρ).2 heq

/-- Balanced bounded (`[-1, 1]`-valued) low-correlation inequality across `|ρ| ≤ 1/4` on any finite hypercube. -/
theorem bounded_quarter_ineq {f : (ι → Bool) → ℝ} (hbd : IsBounded f) (hbal : E f = 0) {ρ : ℝ}
    (hρ : |ρ| ≤ 1 / 4) :
    D |ρ| ≤ E (fun x => D (T ρ f x)) := by
  by_cases hne : Nonempty ι
  · exact hull_ineq (by linarith) (fun g hg hgb => boolean_quarter_ineq hg hgb hρ) hbd hbal
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hf0 : f = fun _ => 0 := by
      funext x
      have hE : E f = f x := by
        simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
        exact congrArg f (Subsingleton.elim _ _)
      rw [← hE, hbal]
    have hT : ∀ x, T ρ f x = 0 := fun x => by rw [hf0, T_const]
    simp_rw [hT, D_zero, E_const]
    exact D_le_sqrt_two |ρ|

/-- Balanced bounded (`[-1, 1]`-valued) low-correlation dictator uniqueness across `0 < |ρ| ≤ 1/4`. -/
theorem bounded_quarter_eq {f : (ι → Bool) → ℝ} (hbd : IsBounded f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ 1 / 4) :
    E (fun x => D (T ρ f x)) = D |ρ| ↔ IsDictator f := by
  refine ⟨fun heq => ?_, fun hd => dictator_eq hd ρ⟩
  by_cases hne : Nonempty ι
  · by_cases hfB : IsBoolean f
    · exact boolean_quarter_eq hfB hbal hρ0 hρ heq
    · have hlt := hull_strict (by linarith) (abs_pos.mp hρ0)
        (fun g hg hgb => boolean_quarter_ineq hg hgb hρ) hbd hbal hfB
      exact absurd heq hlt.ne'
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hf0 : f = fun _ => 0 := by
      funext x
      have hE : E f = f x := by
        simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
        exact congrArg f (Subsingleton.elim _ _)
      rw [← hE, hbal]
    have hT : ∀ x, T ρ f x = 0 := fun x => by rw [hf0, T_const]
    simp_rw [hT, D_zero, E_const] at heq
    have hlt : D |ρ| < Real.sqrt 2 :=
      D_lt_sqrt_two (by rw [abs_abs]; exact hρ0) (by rw [abs_abs]; linarith)
    exact absurd heq hlt.ne'

end TruthMines.Core.BooleanAnalysis.LowCorrelation

end
