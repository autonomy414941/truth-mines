module

public import TruthMines.Results.ZetaMultiplicity.Archimedean
public import TruthMines.Results.ZetaMultiplicity.Probe
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic.Linarith

/-!
# A two-step shift of the archimedean factors

The shift is a product of linear factors and a constant. This avoids
any estimates of the gamma function in the vertical direction.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open Complex Finset

namespace TruthMines.ZetaMultiplicity

/-- Form of the multiplier in the shift by two. -/
def multiplier (c : ℂ) (a b : ℕ) (s : ℂ) := c * (s - 0) ^ a * (s - (-1)) ^ b

variable {K : Type} [Field K] [NumberField K]

private lemma shift_factor (w : InfinitePlace K) :
    ∃ (c : ℂ) (a b : ℕ), c ≠ 0 ∧ a + b = w.mult ∧ ∀ s : ℂ, 0 < s.re →
      (1 : Hecke K).gammaFactor w (s+2) =
        (1 : Hecke K).gammaFactor w s * multiplier c a b s := by
  let c : ℂ := 1 / 2 / (Real.pi : ℂ)
  have hc : c ≠ 0 := by
    have := ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold c
    exact div_ne_zero (by norm_num) this
  by_cases hw : w.IsReal
  · refine ⟨c, 1, 0, hc, (InfinitePlace.mult_isReal ⟨w, hw⟩).symm, fun s hs => ?_⟩
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    simp only [Hecke.gammaFactor, ite_eq_left hw, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Gammaℝ_add_two hn, multiplier, c, div_eq_mul_inv]
    ring
  · refine ⟨c*c, 1, 1, mul_ne_zero hc hc,
        (InfinitePlace.mult_isComplex ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩).symm, fun s hs => ?_⟩
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    have hu : s + 1 ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp only [add_re, one_re, zero_re] at this
      linarith
    simp only [Hecke.gammaFactor, ite_eq_right hw, multiplier, c, div_eq_mul_inv]
    rw [show s + 2 = s + 1 + 1 by ring, Gammaℂ_add_one hu, Gammaℂ_add_one hn]
    simp only [div_eq_mul_inv]
    ring

theorem shift_arch (K : Type) [Field K] [NumberField K] :
    ∃ (c : ℂ) (a b : ℕ), c ≠ 0 ∧ a + b = Module.finrank ℚ K ∧ ∀ s : ℂ, 0 < s.re →
      arch K (s + 2) = arch K s * multiplier c a b s := by
  classical
  rw [← InfinitePlace.sum_mult_eq]
  unfold arch
  induction (univ : Finset (InfinitePlace K)) using Finset.induction_on with
  | empty => exact ⟨1, 0, 0, one_ne_zero, by simp, fun _ _ => by simp [multiplier]⟩
  | @insert w t hw ih =>
    obtain ⟨c, a, b, hc, ht, he⟩ := ih
    obtain ⟨d, m, n, hd, hr, hu⟩ := shift_factor w
    refine ⟨d*c, m+a, n+b, mul_ne_zero hd hc, by rw [sum_insert hw, ← ht, ← hr]; omega, fun s hs => ?_⟩
    rw [prod_insert hw, prod_insert hw, he s hs, hu s hs]
    simp only [multiplier, pow_add]
    ring

variable {c s : ℂ} {a b : ℕ}

private lemma clear_factors (hs : 0 < s.re) :
    Clear (fun z => z - 0) s ∧ Clear (fun z => z - (-1)) s := by
  constructor <;> refine ⟨analyticAt_id.sub analyticAt_const, sub_ne_zero.mpr ?_⟩ <;>
    rintro rfl <;> norm_num at hs

theorem multiplier_clear (hc : c ≠ 0) (a b : ℕ) (hs : 0 < s.re) :
    Clear (multiplier c a b) s := by
  obtain ⟨h₁, h₂⟩ := clear_factors hs
  have hh : Clear (fun _ => c) s := ⟨analyticAt_const, hc⟩
  have hp := (hh.mul (h₁.zpow a)).mul (h₂.zpow b)
  simp only [zpow_natCast] at hp
  exact hp

theorem multiplier_triangle (hc : c ≠ 0) (a b N : ℕ) (hs : 0 < s.re) (ht : 2 ≤ |s.im|) :
    |triangle N (multiplier c a b) s| ≤ (a + (b : ℝ)) * N := by
  obtain ⟨h₁, h₂⟩ := clear_factors hs
  have hh : Clear (fun _ => c) s := ⟨analyticAt_const, hc⟩
  have he : multiplier c a b = ((fun _ => c) * ((fun z => z - 0) ^ (a : ℤ))) *
      ((fun z => z - (-1)) ^ (b : ℤ)) := by ext1 z; simp [multiplier]
  have hl : 2 ≤ ‖s - 0‖ := le_trans (by simpa) (abs_im_le_norm _)
  have hr : 2 ≤ ‖s - (-1)‖ := le_trans (by simpa) (abs_im_le_norm _)
  rw [he, triangle_mul N (hh.mul (h₁.zpow _)) (h₂.zpow _), triangle_mul N hh (h₁.zpow _),
    triangle_const, zero_add, triangle_zpow N h₁, triangle_zpow N h₂,
    triangle_linear N (sub_ne_zero.mp h₁.ne), triangle_linear N (sub_ne_zero.mp h₂.ne)]
  push_cast
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (fejer_small N hl) (by positivity))
    (mul_le_mul_of_nonneg_left (fejer_small N hr) (by positivity))

theorem multiplier_log (hc : c ≠ 0) (a b : ℕ) (hs : s.re = 3 / 2) :
    Real.log ‖multiplier c a b s‖ ≤ Real.log ‖c‖ + (a + (b : ℝ)) * Real.log (|s.im| + 3) := by
  have hx : 0 < s.re := by linarith
  obtain ⟨h₁, h₂⟩ := clear_factors hx
  have hp : 0 < ‖s - 0‖ := norm_pos_iff.mpr h₁.ne
  have hq : 0 < ‖s - (-1)‖ := norm_pos_iff.mpr h₂.ne
  have hl : ‖s - 0‖ ≤ |s.im| + 3 := by
    rw [sub_zero]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_pos hx]
    linarith
  have hr : ‖s - (-1)‖ ≤ |s.im| + 3 := by
    apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [hs]
    linarith
  rw [multiplier, norm_mul, norm_mul, norm_pow, norm_pow, Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp.ne')) (pow_ne_zero _ hq.ne'),
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp.ne'), Real.log_pow, Real.log_pow,
    add_assoc, add_mul]
  exact add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hp hl) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.log_le_log hq hr) (by positivity))) _

end TruthMines.ZetaMultiplicity
