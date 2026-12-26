module

public import TruthMines.Results.MahlerPeriods.BlockEstimate
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-cancellation of an isolated coefficient

The sum is close to an integer with a prescribed nonzero residue.
Both the residue and the error are controlled by the same weighted
sum of the representation bounds.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Gaps

open Finset

variable {I : Type} {t : Finset I} {j : I} {c : I → ℤ} {B d : I → ℕ} {a : I → ℂ}
  {b R : ℕ}

private theorem int_norm (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

private theorem residue_nonzero (hj : j ∈ t) (hc : c j ≠ 0) (hd : d j ≠ 0)
    (hu : d j ≤ B j)
    (hR : 4 * (∑ i ∈ t, (c i).natAbs * B i) < b ^ R) (k : ℤ) :
    (b : ℤ) ^ R * k + c j * d j ≠ 0 := by
  intro he
  have hh : (b : ℤ) ^ R ∣ c j * d j :=
    ⟨-k, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right he⟩
  have hl := Int.natAbs_le_of_dvd_ne_zero hh (mul_ne_zero hc (Nat.cast_ne_zero.mpr hd))
  rw [← Nat.cast_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at hl
  have h := (hl.trans (Nat.mul_le_mul_left _ hu)).trans
    (single_le_sum (f := fun i => (c i).natAbs * B i) (fun _ _ => Nat.zero_le _) hj)
  omega

private theorem error_sum (hb : 1 < b)
    (hR : 4 * (∑ i ∈ t, (c i).natAbs * B i) < b ^ R)
    {e : I → ℂ} (he : ∀ i ∈ t, ‖e i‖ ≤ B i * (2 * (b : ℝ)⁻¹ ^ R)) :
    ‖∑ i ∈ t, (c i : ℂ) * e i‖ ≤ 1 / 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let L := ∑ i ∈ t, (c i).natAbs * B i
  have h : 4 * (L : ℝ) < (b : ℝ) ^ R := by exact_mod_cast hR
  calc
    _ ≤ ∑ i ∈ t, ((c i).natAbs * B i : ℕ) * (2 * (b : ℝ)⁻¹ ^ R) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [norm_mul, int_norm, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (he i hi) (Nat.cast_nonneg _)
    _ = (L : ℝ) * (2 * (b : ℝ)⁻¹ ^ R) := by rw [← sum_mul, Nat.cast_sum]
    _ ≤ 1 / 2 := by
      rw [← mul_assoc, inv_pow, mul_inv_le_iff₀ (by positivity)]
      linarith

theorem separated_sum (hb : 1 < b) (hj : j ∈ t) (hc : c j ≠ 0) (hd : d j ≠ 0)
    (hu : d j ≤ B j) (hz : ∀ i ∈ t, i ≠ j → d i = 0)
    (hR : 4 * (∑ i ∈ t, (c i).natAbs * B i) < b ^ R)
    (ha : ∀ i ∈ t, ∃ k : ℤ, ‖a i - ((b : ℂ) ^ R * k + d i)‖ ≤
      B i * (2 * (b : ℝ)⁻¹ ^ R)) :
    1 / 2 ≤ ‖∑ i ∈ t, (c i : ℂ) * a i‖ := by
  choose! k hk using ha
  let z : ℤ := (b : ℤ) ^ R * (∑ i ∈ t, c i * k i) + c j * d j
  have hz' : z ≠ 0 := residue_nonzero hj hc hd hu hR _
  have hn : 1 ≤ ‖(z : ℂ)‖ := by
    rw [int_norm]
    exact_mod_cast Int.natAbs_pos.mpr hz'
  have he : (z : ℂ) = ∑ i ∈ t, (c i : ℂ) * ((b : ℂ) ^ R * k i + d i) := by
    have hh : ∑ i ∈ t, (c i : ℂ) * (d i : ℂ) = (c j : ℂ) * d j :=
      sum_eq_single_of_mem j hj (fun i hi hij => by rw [hz i hi hij]; simp)
    simp only [z, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      mul_add, sum_add_distrib, hh, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have herr := error_sum hb hR hk
  simp only [mul_sub, sum_sub_distrib, ← he] at herr
  have h := norm_le_insert' (z : ℂ) (∑ i ∈ t, (c i : ℂ) * a i)
  rw [norm_sub_rev] at h
  linarith

end TruthMines.MahlerPeriods.Gaps
