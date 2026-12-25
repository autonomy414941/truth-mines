module

public import TruthMines.Results.RandomTranslateCoverage.Exceptional
public import TruthMines.Results.RandomTranslateCoverage.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accumulating the cost of all representative assignments
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section


/-- Failure budget for m backwards steps, excluding irregular prefixes. -/
def risk (u : ℝ) (m : ℕ) := exp (m * (4 * u ^ 4) - u ^ 6)

namespace Window
variable {N : ℕ} [NeZero N] {k L h C T u : ℝ}
variable (w : Window N k L h C T u)
include w

omit [NeZero N] in
lemma family_size {n : ℕ} (ht : (n : ℝ) ≤ T) :
    (((n + 1) * N ^ ⌈k ^ (1/3 : ℝ)⌉₊ : ℕ) : ℝ) ≤ exp (u ^ 4) := by
  obtain ⟨_,_,hl,_,h2,hlu,hu,_,_,_,_⟩ := w.sizes
  have hp := w.up
  have hk := w.kp
  have hL := w.lp
  have ha : (n : ℝ) + 1 ≤ exp (3*L) := by
    have hh : 1 ≤ exp (2*L) := one_le_exp_iff.mpr (by linarith)
    have h3 : 2 ≤ exp L := by linarith [add_one_le_exp L]
    rw [show 3*L = 2*L+L by ring, exp_add]
    linarith [ht.trans w.budget_exp, mul_le_mul_of_nonneg_left h3 (exp_pos (2*L)).le]
  have hb : (⌈k ^ (1/3 : ℝ)⌉₊ : ℝ) ≤ u ^ 3 + 1 := by
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    have he : log k = L := by rw [← w.ek, log_exp]
    rw [rpow_def_of_pos hk, he, ← w.eu, ← exp_nat_mul]
    apply add_le_add_left; apply exp_le_exp.mpr
    norm_num
    linarith
  have hm : 12 * L ≤ u := by nlinarith
  push_cast
  apply (mul_le_mul ha (pow_le_pow_left₀ (by positivity) w.logN _) (by positivity)
    (exp_pos _).le).trans
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  calc
    _ ≤ 3 * L + (u ^ 3 + 1) * (3 * L) := by gcongr
    _ ≤ u ^ 3 * (12 * L) := by
      nlinarith only [hL, mul_nonneg hL.le (sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ u)
        (n := 3)))]
    _ ≤ u ^ 3 * u := by gcongr
    _ = _ := by ring

/-- A fixed family suffices at each step. Trim any unused oversized sets. -/
lemma family {a : ℕ} (ha : (a : ℝ) = k)
    {rep : Finset (ZMod N) → Finset (ZMod N)} (hr : Approximates a rep) :
    ∃ S : Finset (Finset (ZMod N)), S.card ≤ exp (u ^ 4) ∧
      (∀ R ∈ S, R.card ≤ T) ∧ (∀ B, B.card ≤ ⌊T⌋₊ → rep B ∈ S) := by
  obtain ⟨F,hF,h⟩ := hr.2.2 ⌊T⌋₊
  rw [ha] at hF
  have ht := Nat.floor_le w.tp.le
  refine ⟨F.filter (fun R => R.card ≤ T), (Nat.cast_le.mpr
    ((card_filter_le _ _).trans hF)).trans (w.family_size ht),
    fun _ hR => (mem_filter.mp hR).2, ?_⟩
  intro B hB
  exact mem_filter.mpr ⟨h B hB, by rw [hr.1]; exact (Nat.cast_le.mpr hB).trans ht⟩

lemma accurate {s : ℕ} (hs : (s : ℝ) ≤ k) (hsize : (s : ℝ) ≤ 2 * k / (exp C * h ^ 7))
    (W : ZMod N → ℝ) (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (R : Finset (ZMod N)) (hR : R.card ≤ T) :
    Typically (fun y : Word N s => Function.Injective y →
      Accurate W (univ.image y) R (tolerance C h)) (exp (-(u ^ 6))) := by
  have hk := w.kp
  have hc := w.cp
  have hh := w.hh
  have hξ := w.tol
  have hsmall := collision_tolerance hk (by linarith : 32 ≤ h) w.hc w.c_le
    (Nat.cast_nonneg s) hsize
  have h₁ : tolerance C h ≤ 2 * k * (C / k) := by
    apply hξ.2.1.trans
    field_simp
    linarith [w.hc]
  apply (accurate_typically W R hW hk (div_pos hc hk) hs hξ.1.le hξ.2.1 h₁
    ((div_le_div_of_nonneg_right hR (Nat.cast_nonneg N)).trans_eq w.ratio)
    (by rw [← mul_div_assoc]; linarith)).weaken
  have hu := w.up
  have hu' := w.sizes.2.2.2.2.2.2.1
  have he : 2 * u ^ 6 ≤ tolerance C h ^ 2 / (4 * k * (C/k)^2) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp
    have h₂ : 8 * C ^ 2 ≤ u * (u * tolerance C h ^ 2) := by
      apply le_trans _ (le_mul_of_one_le_left (by positivity) (show 1 ≤ u by linarith))
      linarith [w.energy_margin, sq_nonneg C]
    rw [← w.upow]
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ u ^ 6 by positivity)]
  have hf : 4 ≤ exp (u ^ 6) := by
    linarith [add_one_le_exp (u ^ 6), le_self_pow₀ (by linarith : 1 ≤ u) (by decide : 6 ≠ 0)]
  apply (mul_le_mul_of_nonneg_right hf (exp_pos _).le).trans
  rw [← exp_add, neg_div, exp_le_exp]
  linarith

omit [NeZero N] in
lemma risk_step {b : ℝ} (hb' : b ≤ exp (u ^ 4)) (m : ℕ) :
    exp (-k) + b * (exp (-(u^6)) + risk u m) ≤ risk u (m+1) := by
  have hu := w.sizes.2.2.2.2.2.2.1
  have h1 : 1 ≤ u := by linarith
  have h2 : exp (-(u^6)) ≤ risk u m :=
    exp_le_exp.mpr (by linarith [show 0 ≤ (m : ℝ) * (4 * u ^ 4) by positivity])
  have h3 : exp (-k) ≤ risk u m := (exp_le_exp.mpr (neg_le_neg
    ((pow_le_pow_right₀ h1 (by decide : 6 ≤ (8 : ℕ))).trans_eq w.upow))).trans h2
  have h4 : 1 ≤ exp (u^4) := one_le_exp_iff.mpr (by positivity)
  have h5 : 3 ≤ exp (3 * u ^ 4) :=
    by linarith [add_one_le_exp (3*u^4), one_le_pow₀ h1 (n := 4)]
  have hr : 0 < risk u m := exp_pos _
  calc
    _ ≤ risk u m + exp (u ^ 4) * (risk u m + risk u m) := by gcongr
    _ ≤ 3 * exp (u ^ 4) * risk u m := by nlinarith
    _ ≤ exp (3*u ^ 4) * exp (u ^ 4) * risk u m := by gcongr
    _ = risk u (m+1) := by
      unfold risk
      rw [← exp_add, ← exp_add, Nat.cast_succ]
      congr 1
      ring

omit [NeZero N] in
lemma risk_total {m : ℕ} (hm : (m : ℝ) ≤ L) :
    2 * h * (m * exp (-8 * L) + risk u m) ≤ 1 := by
  obtain ⟨_,hhl,hl,_,_,hlu,hu,_,_,_,_⟩ := w.sizes
  have hL := w.lp
  have hh := w.hp
  have h1 : 1 ≤ u := by linarith
  have hr : risk u m ≤ exp (-8*L) := by
    apply exp_le_exp.mpr
    calc
      _ ≤ u * (4*u^4) - u^6 := by have := hm.trans hlu; gcongr
      _ ≤ -8*L := by
        have h5 : u ≤ u ^ 5 := le_self_pow₀ h1 (by decide)
        linarith [mul_nonneg (show 0 ≤ u-12 by linarith)
          (show 0 ≤ u ^ 5 by positivity)]
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hm
    (exp_pos _).le) hr) (by positivity : 0 ≤ 2 * h)).trans
  rw [neg_mul, exp_neg, ← add_one_mul, ← mul_assoc, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  have ha : 2 * h ≤ exp (4 * L) := by linarith [add_one_le_exp (4*L)]
  have hb : L + 1 ≤ exp (4 * L) := by linarith [add_one_le_exp (4*L)]
  rw [show 8 * L = 4 * L + 4 * L by ring, exp_add]
  gcongr

end Window

end

end TruthMines.Results.RandomTranslateCoverage
