module

public import TruthMines.Results.RandomTranslateCoverage.BlockLoss
public import TruthMines.Results.RandomTranslateCoverage.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common parameter range for the finite counts
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section

open Filter

/-- L and h are the two successive logarithms. We use the real budget T
for counting candidates, and the auxiliary scale u = k^(1/8) for comparing
the probabilities of exceptional events. -/
structure Window (N : ℕ) (k L h C T u : ℝ) : Prop where
  hh : 1024 ≤ h
  hl : h ^ 2 ≤ L
  el : exp h = L
  ek : exp L = k
  eu : exp (L / 8) = u
  hN : k ^ 2 ≤ N
  hc : 1 ≤ C
  ht : T = C * N / k
  range : N * exp (2 * C) * h ^ 20 ≤ k ^ 2 * L

lemma eventual_window :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ^ 2 ≤ N → ∀ C : ℝ, 1 ≤ C →
      let h := log (log k)
      N * exp (2 * C) * h ^ 20 ≤ (k : ℝ) ^ 2 * log k →
      Window N k (log k) h C (C * N / k) (exp (log k / 8)) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : ∀ᶠ k : ℕ in atTop, 1024 ≤ log (log k) :=
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop _)
  have he : ∀ᶠ k : ℕ in atTop, log (log k) / log k ^ (1 / 2 : ℝ) < 1 :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      ht).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hh, he, ht.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with k hk he hL hpos
  intro N hn C hc h hr
  change 0 < log k at hL
  rw [div_lt_one (rpow_pos_of_pos hL _), ← sqrt_eq_rpow] at he
  exact ⟨hk, (le_sqrt (by linarith : 0 ≤ log (log k)) hL.le).mp he.le, exp_log hL,
    exp_log (by positivity), rfl, by exact_mod_cast hn, hc, rfl, hr⟩

namespace Window
variable {N : ℕ} [NeZero N] {k L h C T u : ℝ}
variable (w : Window N k L h C T u)
include w

omit [NeZero N] in
lemma sizes : 1 ≤ h ∧ h ≤ L ∧ 1024 ≤ L ∧ L ^ 16 ≤ u ∧ L ^ 2 ≤ u ∧ L ≤ u ∧
    1024 ≤ u ∧ u ^ 8 = k ∧ u ≤ k ∧ L ^ 2 ≤ k ∧ L ≤ k := by
  have hh := w.hh
  have hl := w.hl
  have hL : 1024 ≤ L := by nlinarith
  have h16 : L ^ 16 ≤ u := by
    rw [← w.eu, ← w.el, ← exp_nat_mul, exp_le_exp, w.el]
    norm_num
    nlinarith
  have hl' : 1 ≤ L := by linarith
  have h2 := (pow_le_pow_right₀ hl' (show 2 ≤ (16 : ℕ) by decide)).trans h16
  have hu : L ≤ u := (le_self_pow₀ hl' (by decide : 2 ≠ 0)).trans h2
  have he : u ^ 8 = k := by
    rw [← w.eu, ← exp_nat_mul, ← w.ek]
    congr 1
    norm_num
    ring
  have hk : u ≤ k := le_trans (le_self_pow₀ (by linarith : 1 ≤ u) (by decide : 8 ≠ 0)) he.le
  exact ⟨by linarith, by nlinarith, hL, h16, h2, hu, by linarith, he, hk,
    h2.trans hk, hu.trans hk⟩

omit [NeZero N] in
lemma upow : u ^ 8 = k := w.sizes.2.2.2.2.2.2.2.1
omit [NeZero N] in
lemma kp : 0 < k := w.ek ▸ exp_pos L
omit [NeZero N] in
lemma up : 0 < u := w.eu ▸ exp_pos (L/8)
omit [NeZero N] in
lemma hp : 0 < h := by linarith [w.hh]
omit [NeZero N] in
lemma lp : 0 < L := w.el ▸ exp_pos h
omit [NeZero N] in
lemma cp : 0 < C := by linarith [w.hc]

omit [NeZero N] in
lemma core : exp C ^ 2 * h ^ 20 ≤ L := by
  apply (mul_le_mul_iff_right₀ (pow_pos w.kp 2)).mp
  rw [sq (exp C), ← exp_add, ← two_mul, ← mul_assoc]
  have hn := w.hN
  exact le_trans (by gcongr) w.range

omit [NeZero N] in
lemma c_le : C ≤ h := by
  have he := (range_bounds w.kp w.hN w.hc (by linarith [w.hh]) w.range).2
  rw [← w.el, exp_le_exp] at he
  linarith [w.hc]

omit [NeZero N] in
lemma e1 : 1 ≤ exp C := one_le_exp_iff.mpr w.cp.le

omit [NeZero N] in
lemma block_range : 1 ≤ exp C * h ^ 7 ∧ 2 * exp C * h ^ 7 ≤ L := by
  have hh := w.sizes.1
  constructor
  · exact one_le_mul_of_one_le_of_one_le w.e1 (one_le_pow₀ hh)
  calc
    _ ≤ h * exp C * h ^ 7 := by have := w.hh; gcongr; linarith
    _ = exp C * h ^ 8 := by ring
    _ ≤ exp C ^ 2 * h ^ 20 := mul_le_mul
      (le_self_pow₀ w.e1 (by decide)) (pow_le_pow_right₀ hh (by decide))
      (by positivity) (by positivity)
    _ ≤ L := w.core

omit [NeZero N] in
lemma tol : 0 < tolerance C h ∧ tolerance C h ≤ 1 ∧ 1 / L ≤ tolerance C h := by
  have hh := w.sizes.1
  have hl := w.lp
  unfold tolerance
  refine ⟨by positivity, (div_le_one (by positivity)).mpr
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w.e1) (one_le_pow₀ hh)), ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide : 10 ≤ (20 : ℕ)))
    (sq_nonneg (exp C))).trans w.core

omit [NeZero N] in
lemma upperN : (N : ℝ) ≤ k ^ 2 * L := by
  have he : 1 ≤ exp (2 * C) := one_le_exp_iff.mpr (by linarith [w.hc])
  exact ((le_mul_of_one_le_right (Nat.cast_nonneg N) he).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w.sizes.1))).trans w.range

omit [NeZero N] in
lemma lk : L ≤ k := w.sizes.2.2.2.2.2.2.2.2.2.2
omit [NeZero N] in
lemma logN : (N : ℝ) ≤ exp (3*L) := by
  rw [show 3 * L = 2 * L + L by ring, exp_add, two_mul, exp_add, w.ek, ← sq]
  exact w.upperN.trans (mul_le_mul_of_nonneg_left w.lk (sq_nonneg _))

omit [NeZero N] in
lemma budget : k ≤ T ∧ T ≤ k * L ^ 2 := by
  have hk := w.kp
  have hl := w.lp
  rw [w.ht, le_div_iff₀ hk, div_le_iff₀ hk]
  constructor
  · rw [← sq]
    exact w.hN.trans (le_mul_of_one_le_left (by positivity) w.hc)
  calc
    _ ≤ L * (k ^ 2 * L) := mul_le_mul (w.c_le.trans w.sizes.2.1) w.upperN
      (by positivity) hl.le
    _ = _ := by ring

omit [NeZero N] in
lemma tp : 0 < T := w.kp.trans_le w.budget.1

lemma ratio : T / N = C / k := by
  have hk := w.kp
  have hn := NeZero.pos N
  rw [w.ht]
  field_simp

end Window

end

end TruthMines.Results.RandomTranslateCoverage
