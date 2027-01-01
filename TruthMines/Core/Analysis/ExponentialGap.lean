-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), PadicSchanuel/GrowthScale/PowerBounds.
-- Modified for Truth Mines and Lean 4.35.0. Use a relative estimate for
-- arbitrary absolute values and specialize the scale to the exponential.
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Relative exponential decay

A strict gap in the growth exponents admits a positive loss in the
exponent. This lets us add finitely many estimates with different rates.
The reference sequence need not stay away from zero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Analysis

open Filter Real

variable {K : Type*} [Field K]

def ExpGap (v : AbsoluteValue K ℝ) (l : Filter ℕ) (x y : ℕ → K) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in l, v (x n) ≤ exp (-(d * n)) * v (y n)

namespace ExpGap

variable {v : AbsoluteValue K ℝ} {l : Filter ℕ} {x x' y y' z : ℕ → K}

theorem zero : ExpGap v l 0 y := by
  refine ⟨1, zero_lt_one, .of_forall fun n => ?_⟩
  rw [Pi.zero_apply, map_zero]
  exact mul_nonneg (exp_pos _).le (v.nonneg _)

theorem of_le (h : ExpGap v l x y) (hx : ∀ᶠ n in l, v (x' n) ≤ v (x n)) :
    ExpGap v l x' y := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,(hx.and h).mono fun _ hh => hh.1.trans hh.2⟩

theorem congr (h : ExpGap v l x y) (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    ExpGap v l x' y' := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd, by filter_upwards [h,hx,hy] with n hn h₁ h₂; rwa [← h₁, ← h₂]⟩

theorem mul (h : ExpGap v l x y) (t : ℕ → K) : ExpGap v l (x * t) (y * t) := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with n hn
  rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (v.nonneg _)

theorem neg (h : ExpGap v l x y) : ExpGap v l (-x) y :=
  h.of_le (.of_forall fun _ => (v.map_neg _).le)

theorem add (h : ExpGap v l x y) (g : ExpGap v l z y) (hl : l ≤ atTop) :
    ExpGap v l (x + z) y := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  let d := min a b / 2
  have hd : 0 < d := half_pos (lt_min ha hb)
  have ht := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop hd)
  refine ⟨d,hd,?_⟩
  filter_upwards [h,g,(ht.eventually (eventually_ge_atTop 2)).filter_mono hl] with n hn gn ht'
  refine (v.add_le ..).trans ((add_le_add hn gn).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (v.nonneg _)
  have he (r : ℝ) (hr : min a b ≤ r) : exp (-(r * n)) ≤ exp (-(2 * d * n)) := by
    apply exp_le_exp.mpr
    rw [show 2 * d = min a b by dsimp [d]; ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  refine (add_le_add (he a (min_le_left ..)) (he b (min_le_right ..))).trans ?_
  rw [← two_mul, show -(d * n) = d * n + -(2 * d * n) by ring, exp_add]
  exact mul_le_mul_of_nonneg_right ht' (exp_pos _).le

theorem sub (h : ExpGap v l x y) (g : ExpGap v l z y) (hl : l ≤ atTop) :
    ExpGap v l (x - z) y := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hl

theorem sum {J : Type*} {s : Finset J} {f : J → ℕ → K}
    (hl : l ≤ atTop) (h : ∀ j ∈ s, ExpGap v l (f j) y) :
    ExpGap v l (∑ j ∈ s, f j) y := by
  induction s using Finset.cons_induction with
  | empty => simpa using (zero : ExpGap v l 0 y)
  | cons j s hj ih =>
    rw [Finset.sum_cons]
    exact (h j (by simp)).add (ih fun i hi => h i (by simp [hi])) hl

theorem not_self [l.NeBot] (hl : l ≤ atTop) (hy : ∀ᶠ n in l, y n ≠ 0) :
    ¬ ExpGap v l y y := by
  rintro ⟨d,hd,h⟩
  obtain ⟨n,hn,he,hp⟩ := (h.and (hy.and ((eventually_gt_atTop 0).filter_mono hl))).exists
  exact hn.not_gt (mul_lt_of_lt_one_left (v.pos he) (exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (mul_pos hd (Nat.cast_pos.mpr hp)))))

end ExpGap

end TruthMines.Core.Analysis
