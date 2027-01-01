module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ShiftSpace

/-!
# Carrying into small parameters

A variable power of an exponentially small parameter agrees at a
prescribed precision either with zero or with a fixed power. This
absorbs the entire quotient when a variable position is reduced
modulo 2n.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling along)

open Core.NumberTheory.Transcendence Filter Finset

variable {F : IntermediateField ℚ ℂ}

variable {B : Finset Radix} {ι : Type} {x : ι → ℕ → ℚ}

theorem shift_norm (B : Finset Radix) (s : Positions) (n : ℕ) :
    ‖complexify (shift B s) n‖ ≤ 1 := by
  simp only [complexify_apply, shift, Rat.cast_prod, Rat.cast_pow, Rat.cast_inv,
    Rat.cast_natCast, norm_prod, norm_pow, norm_inv, Complex.norm_natCast]
  exact prod_le_one₀ (fun _ _ => by positivity) fun b _ =>
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast b.property.le))

variable [Sampling]

theorem residue_growth (B : Finset Radix) (s : Positions) :
    complexify (residue B s) ∈ growth 0 := by
  apply mem_growth
  simp only [scale_zero]
  exact Eventually.of_forall fun n => shift_norm B _ n

private theorem clocks (h : ∀ b ∈ B, complexify b.clock ∈ parameters F x)
    (d : Positions) (w : ℝ) :
    ∃ z ∈ level F x 0, (fun n => ∏ b : B, complexify b.val.clock n ^ d b.val n) - z ∈ growth (-w) := by
  obtain ⟨K, hK⟩ := exists_nat_gt w
  have hc (b : B) : ∀ᶠ n in along, ‖complexify b.val.clock n‖ ^ K ≤ scale (-w) n := by
    have hh := growth.bound (growth.pow b.val.small K)
      (by rw [mul_neg, mul_one]; exact neg_lt_neg hK : (K : ℝ) * -1 < -w)
    simpa only [Pi.pow_apply, norm_pow] using hh
  have h₀ (b : B) (n : ℕ) : ‖complexify b.val.clock n‖ ≤ 1 := by
    simp only [complexify_apply, Radix.clock, Rat.cast_inv, Rat.cast_natCast, norm_inv,
      Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast b.val.step_pos n)
  by_cases hh : ∀ᶠ n in along, ∀ b : B, d b.val n < K
  · have hb : ∃ c : B → Fin K, ∀ᶠ n in along, ∀ b : B, d b.val n = (c b).val := by
      apply Ultrafilter.eventually_exists_iff.mp
      exact hh.mono fun n hn => ⟨fun b => ⟨_, hn b⟩, fun _ => rfl⟩
    obtain ⟨c, hc⟩ := hb
    refine ⟨∏ b : B, complexify b.val.clock ^ (c b).val, ?_, ?_⟩
    · have hp (s : Finset B) : ∏ b ∈ s, complexify b.val.clock ^ (c b).val ∈ level F x 0 := by
        induction s using Finset.induction_on with
        | empty =>
          rw [prod_empty]
          apply pow_le_level
          rw [pow_zero]
          exact Submodule.one_le.mp le_rfl
        | @insert b s hb ih =>
          rw [prod_insert hb]
          refine level_mul (k := 0) (l := 0) (Submodule.mul_mem_mul ?_ ih)
          apply Submodule.mem_iSup_of_mem (c b).val
          rw [pow_zero, one_mul]
          exact Submodule.pow_mem_pow _ (h _ b.property) _
      exact hp univ
    · apply mem_growth
      filter_upwards [hc] with n hn
      simp only [Pi.sub_apply, prod_apply, Pi.pow_apply, hn, sub_self, norm_zero]
      exact (scale_pos _ _).le
  · refine ⟨0, Submodule.zero_mem _, mem_growth ?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr hh, eventually_all.mpr hc] with n hn hn'
    push Not at hn
    obtain ⟨b, hb⟩ := hn
    rw [sub_zero, norm_prod]
    have hm := prod_le_prod_of_subset_of_le_one₀ (s := {b}) (t := univ)
      (f := fun b : B => ‖complexify b.val.clock n ^ d b.val n‖)
      (subset_univ _) (fun _ _ => norm_nonneg _)
      (fun a _ _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h₀ a n))
    rw [prod_singleton, norm_pow] at hm
    exact hm.trans ((pow_le_pow_of_le_one (norm_nonneg _) (h₀ b n) hb).trans (hn' b))

omit [Sampling] in
private theorem carry_eq (B : Finset Radix) (s t : Positions) :
    complexify (residue B s) * complexify (shift B t) =
      (fun n => ∏ b : B, complexify b.val.clock n ^
        ((s b.val n % (2 * n) + t b.val n) / (2 * n))) * complexify (residue B (s + t)) := by
  funext n
  simp only [Pi.mul_apply, complexify_apply, residue, shift, Radix.clock, Radix.step, Pi.add_apply,
    Rat.cast_prod, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast, Nat.cast_pow, ← inv_pow]
  rw [prod_coe_sort B (fun b => ((b.val : ℂ)⁻¹ ^ (2 * n)) ^
    ((s b n % (2 * n) + t b n) / (2 * n))), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  rw [← pow_add, ← pow_mul, ← pow_add, ← Nat.mod_add_mod (s b n) (2 * n), Nat.div_add_mod]

theorem carry (h : ∀ b ∈ B, complexify b.clock ∈ parameters F x)
    (s t : Positions) (w : ℝ) :
    ∃ z ∈ level F x 0, complexify (residue B s) * complexify (shift B t) -
      z * complexify (residue B (s + t)) ∈ growth (-w) := by
  obtain ⟨z, hz, he⟩ := clocks h (fun b n => (s b n % (2 * n) + t b n) / (2 * n)) w
  refine ⟨z, hz, ?_⟩
  rw [carry_eq, ← sub_mul]
  simpa only [add_zero] using growth.mul he (residue_growth B (s + t))

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
