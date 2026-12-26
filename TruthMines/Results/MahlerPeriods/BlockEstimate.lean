module

public import TruthMines.Results.MahlerPeriods.CountPowers
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An integer approximation at an isolated block

Scale a finite sum of reciprocal powers by b^S. Terms before the
gap are multiples of b^R, terms at S contribute their multiplicity
and all later terms together contribute at most 2C/b^R. Here C is
the uniform representation bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Gaps

open Finset

variable {b q S R : ℕ} {J : Type} [Fintype J]

def multiplicity (q : ℕ) (s : Finset (J → ℕ)) (S : ℕ) : ℕ :=
  (s.filter fun f => exponent q f = S).card

theorem multiplicity_le (hq : 1 < q) (s : Finset (J → ℕ)) (S : ℕ) :
    multiplicity q s S ≤ bound (Fintype.card J) :=
  count hq _ S (fun _ hf => (mem_filter.mp hf).2)

theorem inv_le_half (hb : 1 < b) : (b : ℝ)⁻¹ ≤ 1 / 2 := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hb'

theorem geometric (hb : 1 < b) (t : Finset ℕ) :
    ∑ i ∈ t, (b : ℝ)⁻¹ ^ i ≤ 2 := by
  have hp : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hh := inv_le_half hb
  have hl : (b : ℝ)⁻¹ < 1 := by linarith
  apply ((summable_geometric_of_lt_one hp hl).sum_le_tsum t (by intros; positivity)).trans
  rw [tsum_geometric_of_lt_one hp hl, inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

private theorem late (hb : 1 < b) (hq : 1 < q) (s : Finset (J → ℕ))
    (hs : ∀ f ∈ s, S + R ≤ exponent q f) :
    ‖∑ f ∈ s, (b : ℂ)⁻¹ ^ (R + (exponent q f - (S + R)))‖ ≤
      bound (Fintype.card J) * (2 * (b : ℝ)⁻¹ ^ R) := by
  let t (f : J → ℕ) := exponent q f - (S + R)
  have hc (i : ℕ) : (s.filter fun f => t f = i).card ≤ bound (Fintype.card J) := by
    apply count hq _ (i + (S + R))
    intro f hf
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hf
    exact (Nat.sub_add_cancel (hs f h₁)).symm.trans (congrArg (· + (S + R)) h₂)
  apply (norm_sum_le _ _).trans
  simp only [norm_pow, norm_inv, Complex.norm_natCast]
  simp only [pow_add]
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image t) (g := t)
    (fun f hf => mem_image_of_mem t hf)]
  calc
    _ ≤ ∑ i ∈ s.image t, (bound (Fintype.card J) : ℝ) * ((b : ℝ)⁻¹ ^ R * (b : ℝ)⁻¹ ^ i) := by
      apply sum_le_sum
      intro i _
      apply (sum_le_card_nsmul _ _ ((b : ℝ)⁻¹ ^ R * (b : ℝ)⁻¹ ^ i) ?_).trans
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i)) (by positivity)
      · intro f hf
        rw [← (mem_filter.mp hf).2]
    _ = (bound (Fintype.card J) : ℝ) * ((b : ℝ)⁻¹ ^ R *
        ∑ i ∈ s.image t, (b : ℝ)⁻¹ ^ i) := by rw [← mul_sum, ← mul_sum]
    _ ≤ _ := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (geometric hb _) (by positivity)) (by positivity)

theorem scale_block (hb : 1 < b) (hq : 1 < q) (hR : 0 < R)
    (s : Finset (J → ℕ))
    (hs : ∀ f ∈ s, exponent q f + R ≤ S ∨ exponent q f = S ∨ S + R ≤ exponent q f) :
    ∃ k : ℤ, ‖(b : ℂ) ^ S * (∑ f ∈ s, (b : ℂ)⁻¹ ^ exponent q f) -
      ((b : ℂ) ^ R * k + multiplicity q s S)‖ ≤
        bound (Fintype.card J) * (2 * (b : ℝ)⁻¹ ^ R) := by
  let k (v : ℕ) := if v + R ≤ S then (b : ℤ) ^ (S - (v + R)) else 0
  let e (v : ℕ) := (b : ℂ)⁻¹ ^ (R + (v - (S + R)))
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he (v : ℕ) (hv : v + R ≤ S ∨ v = S ∨ S + R ≤ v) :
      (b : ℂ) ^ S * (b : ℂ)⁻¹ ^ v =
        ((b : ℂ) ^ R * (k v : ℂ) + if v = S then 1 else 0) +
          if S + R ≤ v then e v else 0 := by
    rcases hv with h | rfl | h
    · simp only [k, ite_eq_left h, ite_eq_right (by omega : v ≠ S), ite_eq_right (by omega : ¬ S + R ≤ v),
        Int.cast_pow, Int.cast_natCast, add_zero]
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hb'), ← pow_add, ← pow_add]
      congr 1
      omega
    · simp [k, show ¬v + R ≤ v by omega, hb']
    · simp only [k, ite_eq_right (by omega : ¬ v + R ≤ S), ite_eq_right (by omega : v ≠ S), ite_eq_left h,
        Int.cast_zero, mul_zero, zero_add, e, inv_pow]
      rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hb'), ← div_eq_inv_mul,
        eq_div_iff (pow_ne_zero _ hb'), ← pow_add]
      congr 1
      omega
  refine ⟨∑ f ∈ s, k (exponent q f), ?_⟩
  rw [mul_sum, sum_congr rfl (fun f hf => he _ (hs f hf)), sum_add_distrib, sum_add_distrib,
    ← mul_sum, sum_boole, Int.cast_sum, multiplicity, add_sub_cancel_left, ← sum_filter]
  exact late hb hq _ (fun _ hf => (mem_filter.mp hf).2)

end TruthMines.MahlerPeriods.Gaps
