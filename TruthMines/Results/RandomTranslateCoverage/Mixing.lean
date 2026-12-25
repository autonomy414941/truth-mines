module

public import Mathlib.Analysis.Fourier.ZMod
public import TruthMines.Results.RandomTranslateCoverage.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common Fourier estimates for candidate lists and replacement

All transforms have counting measure normalization. No primality assumption
is needed for the orthogonality identity.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset ZMod
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

private lemma dft_energy (f : ZMod N → ℂ) :
    ∑ r, ‖𝓕 f r‖ ^ 2 = (N : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h (r : ZMod N) : 𝓕 f r * conj (𝓕 f r) =
      ∑ x, f x * conj (stdAddChar (r * x) * 𝓕 f r) := by
    conv_lhs => lhs; rw [dft_apply]
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, mul_comm x, AddChar.map_neg_eq_conj, map_mul (starRingEnd ℂ)]
    ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hi : ∑ r, stdAddChar (r * x) * 𝓕 f r = (N : ℂ) * f x := by
    simpa [dft_apply, smul_eq_mul] using congrFun (dft_dft f) (-x)
  rw [← mul_sum, ← map_sum, hi, map_mul, map_natCast, mul_left_comm]

/-- Character sums of a set of shifts in positive phase. -/
noncomputable def phaseSum (P : Finset (ZMod N)) (r : ZMod N) : ℂ :=
  ∑ a ∈ P, stdAddChar (a * r)

private lemma dft_shift (P : Finset (ZMod N)) (f : ZMod N → ℂ) (r : ZMod N) :
    𝓕 (fun b => ∑ a ∈ P, f (a + b)) r = phaseSum P r * 𝓕 f r := by
  simp only [dft_apply, smul_eq_mul, phaseSum, mul_sum]
  rw [sum_comm]
  rw [← mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro x
  rw [Equiv.coe_addLeft, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

private lemma dft_constant (c : ℂ) (r : ZMod N) :
    𝓕 (fun _ : ZMod N => c) r = if r = 0 then N * c else 0 := by
  simp only [dft_apply, smul_eq_mul, ← sum_mul, ← mul_neg]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), ZMod.card]
  by_cases h : r = 0 <;> simp [h]

private lemma multiplier_energy (f g : ZMod N → ℂ) (A : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hm : ∀ r, ‖𝓕 g r‖ ≤ A * ‖𝓕 f r‖) :
    ∑ x, ‖g x‖ ^ 2 ≤ A ^ 2 * N := by
  have hn := NeZero.pos N
  have hl : ∑ x, ‖f x‖ ^ 2 ≤ (N : ℝ) := by
    have := sum_le_card_nsmul univ (fun x => ‖f x‖ ^ 2) 1
      (fun x _ => pow_le_one₀ (norm_nonneg _) (hf x))
    simpa [ZMod.card] using this
  have h := sum_le_sum (s := univ) (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hm r) 2)
  simp_rw [mul_pow] at h
  rw [← mul_sum, dft_energy, dft_energy, mul_left_comm (A ^ 2)] at h
  exact ((mul_le_mul_iff_right₀ (show (0 : ℝ) < N by positivity)).mp h).trans
    (mul_le_mul_of_nonneg_left hl (sq_nonneg _))

/-- The mean-square bound used for the difference between a shift set and
its representative, uniform in the test on the group. -/
theorem replacement_energy (B R : Finset (ZMod N)) (f : ZMod N → ℂ)
    {A : ℝ} (hf : ∀ x, ‖f x‖ ≤ 1) (hm : ∀ r, ‖phaseSum B r - phaseSum R r‖ ≤ A) :
    ∑ x, ‖(∑ b ∈ B, f (b + x)) - ∑ b ∈ R, f (b + x)‖ ^ 2 ≤ A ^ 2 * N := by
  apply multiplier_energy f _ A hf
  intro r
  change ‖𝓕 ((fun x => ∑ b ∈ B, f (b + x)) - (fun x => ∑ b ∈ R, f (b + x))) r‖ ≤ _
  rw [map_sub, Pi.sub_apply, dft_shift, dft_shift, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hm r) (norm_nonneg _)

/-- The energy bound used to list shifts, with the trivial character removed. -/
theorem centered_energy (P : Finset (ZMod N)) (f : ZMod N → ℂ)
    {A : ℝ} (hf : ∀ x, ‖f x‖ ≤ 1) (hA : 0 ≤ A) (hm : ∀ r ≠ 0, ‖phaseSum P r‖ ≤ A) :
    ∑ b, ‖(∑ a ∈ P, f (a + b)) - P.card * ((∑ x, f x) / N)‖ ^ 2 ≤ A ^ 2 * N := by
  apply multiplier_energy f _ A hf
  intro r
  change ‖𝓕 ((fun b => ∑ a ∈ P, f (a + b)) - (fun _ => P.card * ((∑ x, f x) / N))) r‖ ≤ _
  rw [map_sub, Pi.sub_apply, dft_shift, dft_constant]
  by_cases hr : r = 0
  · have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [hr, ite_eq_left rfl, dft_apply_zero]
    have h : phaseSum P 0 = P.card := by simp [phaseSum, AddChar.map_zero_eq_one]
    rw [h, mul_left_comm (N : ℂ), mul_div_cancel₀ _ hn, sub_self, norm_zero]
    exact mul_nonneg hA (norm_nonneg _)
  · simp only [hr, ite_false, sub_zero, norm_mul]
    exact mul_le_mul_of_nonneg_right (hm _ hr) (norm_nonneg _)

lemma count_large (F : ZMod N → ℂ) (s : Finset (ZMod N)) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ b ∈ s, r ≤ ‖F b‖) : s.card * r ^ 2 ≤ ∑ b, ‖F b‖ ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun b hb => pow_le_pow_left₀ hr (hs b hb) 2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _)

/-- For each net point the list of unsampled shifts with large score is small.
The score only uses S, the known part of the list. -/
theorem list_bound (W : ZMod N → ℝ) (P S : Finset (ZMod N)) (z : ℂ)
    {A k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ 1)
    (hA : 0 ≤ A) (hm : ∀ j ≠ 0, ‖phaseSum P j‖ ≤ A)
    (s : Finset (ZMod N)) (hs : ∀ b ∈ s, b ∉ S ∧ r ≤ ‖discrepancy W P S b k z‖) :
    (s.card : ℝ) ≤ A ^ 2 * N / (r * k) ^ 2 := by
  let f (x : ZMod N) := (W x : ℂ) * z ^ hits P S x
  have hf (x : ZMod N) : ‖f x‖ ≤ 1 := by
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hW x).1, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hW x).2).trans
      (pow_le_one₀ (norm_nonneg _) hz)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (centered_energy P f hf hA hm)
  apply count_large _ s (by positivity)
  intro b hb
  obtain ⟨hb', hd⟩ := hs b hb
  rw [discrepancy, erase_eq_of_notMem hb', norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hk, le_div_iff₀ hk] at hd
  exact hd

end TruthMines.Results.RandomTranslateCoverage
