module

public import TruthMines.Results.MahlerPeriods.DigitErrors
public import TruthMines.Results.MahlerPeriods.LinearComplexity

/-!
# Approximation by changing low-complexity words

There is no restriction on the first n digits. They cost one
ordinary coordinate. On each interval from n to a fixed multiple
of n, the discrepancies cost a bounded number of variable shifts.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.MahlerPeriods.Digits
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

open Filter Finset Core.NumberTheory.Transcendence

variable [Sampling] {b K : ℕ} {x : ℝ} {y : ℕ → ℝ}

private theorem correct_tail (F : IntermediateField ℚ ℂ) (hb : 1 < b)
    (h : ∀ j : ℕ, ∃ D : ℕ, ∀ᶠ n in along, #(errors b x (y n) n (2 ^ j * n)) ≤ D)
    (w : ℝ) :
    ∃ v ∈ shifts F {⟨b, hb⟩},
      (fun n => ((rest b x n - rest b (y n) n : ℝ) : ℂ)) - v ∈ growth (-w) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt w
  let t (n : ℕ) := 2 ^ (2 * J) * n
  obtain ⟨D, hD⟩ := h (2 * J)
  obtain ⟨v, hv, he⟩ := error_shifts F hb x y t hD
  refine ⟨v, hv, 2, by norm_num, ?_⟩
  filter_upwards [he] with n hn
  have hn' : n ≤ t n := Nat.le_mul_of_pos_left _ (by positivity)
  have hl := place_small hb hJ.le
    (show 2 * J * n ≤ t n from Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  rw [Pi.sub_apply, hn hn', Complex.norm_real, Real.norm_eq_abs, two_mul]
  exact (abs_sub _ _).trans (add_le_add ((rest_bound _ _ _).trans hl)
    ((rest_bound _ _ _).trans hl))

omit [Sampling] in
private theorem tail_code (hb : 1 < b) (x : ℝ) :
    LinearHeight (fun n => (code b x n 0 : ℚ)) := by
  apply controlled_of_sized (C := 1) hb
  intro n
  exact Sized.code hb x 0 (by simp)

private theorem read_with_errors (F : IntermediateField ℚ ℂ) (hb : 1 < b)
    (hc : ∀ᶠ n in along, complexity b (y n) (4 * n) ≤ K * n)
    (he : ∀ j : ℕ, ∃ D : ℕ, ∀ᶠ n in along, #(errors b x (y n) n (2 ^ j * n)) ≤ D) :
    Representable (rest b x 0) F := by
  obtain ⟨z, hz, hr⟩ := read_tail F hb hc id
  let a : Option (Channels b K) → ℕ → ℚ := fun c =>
    c.elim (fun n => (code b x n 0 : ℚ)) z
  have ha : ∀ c, LinearHeight (a c) := by
    rintro (_ | c)
    · exact tail_code hb x
    · exact hz c
  refine ⟨_, inferInstance, a, ha, {⟨b, hb⟩}, 1, ?_⟩
  intro w
  obtain ⟨u, hu, hu'⟩ := hr w
  obtain ⟨v, hv, hv'⟩ := correct_tail F hb he w
  let L := level F a 1 * shifts F {⟨b, hb⟩}
  have hl : level F z 1 ≤ level F a 1 := by
    apply level_mono_coords
    rintro _ ⟨c, rfl⟩
    exact ⟨some c, rfl⟩
  have huL : u ∈ L := (mul_le_mul' hl le_rfl) hu
  have hvL : v ∈ L := by
    have hl' : 1 ≤ level F a 1 := (show 1 ≤ generators F a ^ 1 by
      rw [pow_one]; exact one_le_generators).trans pow_le_level
    exact (le_mul_of_one_le_left' hl') hv
  refine ⟨_, L.add_mem (shifted_coord hb a id none) (L.add_mem huL hvL), ?_⟩
  convert (growth (-w)).add_mem hu' hv' using 1
  ext n : 1
  have h₀ := rest_split hb x 0 n
  rw [zero_add] at h₀
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, place, complexify_apply, id_eq, a,
    Option.elim_none, Rat.cast_intCast, h₀, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  ring

/-- Only one complexity bound per comparison word is needed. The
number of errors can grow arbitrarily with the requested precision. -/
theorem represent_with_errors (F : IntermediateField ℚ ℂ) (hb : 1 < b)
    (hc : ∀ᶠ n in along, complexity b (y n) (4 * n) ≤ K * n)
    (he : ∀ j : ℕ, ∃ D : ℕ, ∀ᶠ n in along, #(errors b x (y n) n (2 ^ j * n)) ≤ D) :
    Representable (x : ℂ) F := by
  rw [← prefix_identity b x]
  exact (read_with_errors F hb hc he).add (Representable.of_field (⌊x⌋ : F))

theorem mem_with_errors (hb : 1 < b)
    (hc : ∀ᶠ n in along, complexity b (y n) (4 * n) ≤ K * n)
    (he : ∀ j : ℕ, ∃ D : ℕ, ∀ᶠ n in along, #(errors b x (y n) n (2 ^ j * n)) ≤ D) :
    (x : ℂ) ∈ approximationField :=
  (represent_with_errors qbar hb hc he).mem

end TruthMines.MahlerPeriods.Digits
