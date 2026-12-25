module

public import TruthMines.Results.RandomTranslateCoverage.Backward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical bounds for the penalty, block sizes and relative error

Throughout this file L is log k and h is log L when applying the bounds
to the random translate problem. The explicit estimates only need h ≥ 32.
-/

@[expose] public section

open Real Finset

namespace TruthMines.Results.RandomTranslateCoverage

variable {N : ℕ} [NeZero N]
variable {k C L h : ℝ}

omit [NeZero N] in
lemma range_bounds (hk : 0 < k) (hN : k ^ 2 ≤ N) (hC : 1 ≤ C)
    (hh : 32 ≤ h) (hr : N * exp (2 * C) * h ^ 20 ≤ k ^ 2 * L) :
    exp C * h ^ 6 ≤ L ∧ exp (2 * C) ≤ L := by
  have he : 1 ≤ exp C := one_le_exp_iff.mpr (by linarith)
  have he' : exp C ≤ exp (2 * C) := exp_le_exp.mpr (by linarith)
  have hh' : 1 ≤ h := by linarith
  have ht : exp (2 * C) * h ^ 20 ≤ L := by
    apply (mul_le_mul_iff_right₀ (pow_pos hk 2)).mp
    rw [← mul_assoc]
    exact le_trans (by gcongr) hr
  constructor
  · exact le_trans (mul_le_mul he' (pow_le_pow_right₀ hh' (by decide)) (by positivity)
      (exp_pos _).le) ht
  · exact le_trans (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hh')) ht

/-- Sufficient margin for the removal of one block. -/
lemma margin_bound {p s T n : ℝ} (hk : 0 < k) (hn : 0 < n) (hC : 1 ≤ C)
    (hh : 32 ≤ h) (hr : exp C * h ^ 6 ≤ L) (hCH : C ≤ h) (hp : p ≤ k)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (ht : k * T / n ≤ C)
    (hs' : s ≤ 2 * k / (exp C * h ^ 7)) :
    k / L + s + p * (s * T / n) ≤ k / h ^ 2 * (1 / (exp C * h ^ 2)) := by
  have hh' : 0 < h := by linarith
  have ht' : p * (s * T / n) ≤ s * C := calc
    _ ≤ k * (s * T / n) := by gcongr
    _ = s * (k * T / n) := by ring
    _ ≤ s * C := by gcongr
  calc
    _ ≤ k / (exp C * h ^ 6) + 2 * k / (exp C * h ^ 7) +
        2 * k / (exp C * h ^ 7) * h := by
      exact add_le_add (add_le_add (by gcongr) hs')
        (ht'.trans (mul_le_mul hs' hCH (by linarith) (by positivity)))
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ h ^ 2 - 3 by nlinarith) (show 0 ≤ h - 1 by linarith)]

/-- Tolerance in the exceptional-row test. -/
noncomputable def tolerance (C h : ℝ) : ℝ := 1 / (exp C ^ 2 * h ^ 10)

private lemma exp_half_le_two : exp (1 / 2) ≤ 2 := by
  have h := add_one_le_exp (-(1 / 2))
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  linarith

lemma total_error_bound {m : ℝ}
    (hh : 32 ≤ h) (hm : 0 ≤ m) (hm' : m ≤ 2 * exp C * h ^ 7) :
    exp (C + 1 / 2) * (2 * m * tolerance C h + m * (tolerance C h + 2 * tolerance C h)) ≤
      1 / h ^ 2 := by
  have hh' : 1 ≤ h := by linarith
  have hp : 0 < tolerance C h := by unfold tolerance; positivity
  rw [exp_add]
  calc
    _ ≤ exp C * 2 * (2 * (2 * exp C * h ^ 7) * tolerance C h +
        2 * exp C * h ^ 7 * (tolerance C h + 2 * tolerance C h)) := by
      gcongr
      exact exp_half_le_two
    _ ≤ _ := by
      unfold tolerance
      field_simp
      linarith

lemma relative_error_bound {d E : ℝ} (hh : 32 ≤ h)
    (hd : d ≤ 1 / (2 * h)) (hE : E ≤ 1 / h ^ 2) :
    1 - 1 / h ≤ exp (-d) * (1 - E) - exp C * (1 / (exp C * h ^ 2)) := by
  have hh' : 0 < h := by linarith
  have he : 1 - 1 / (2 * h) ≤ exp (-d) := by linarith [add_one_le_exp (-d)]
  have he' : 0 ≤ 1 - 1 / h ^ 2 := by
    apply sub_nonneg.mpr
    rw [div_le_one (by positivity)]
    nlinarith
  apply le_trans _ (sub_le_sub_right
    (mul_le_mul he (sub_le_sub_left hE 1) he' (exp_pos _).le) _)
  field_simp
  nlinarith

/-- A partition in reverse order with the prescribed size bound. -/
def PartitionBound (k C h : ℝ) : List (Finset (ZMod N)) → Prop
  | [] => True
  | Q :: qs =>
    Disjoint (rows qs) Q ∧
    (Q.card : ℝ) ≤ 2 * k / (exp C * h ^ 7) ∧
    PartitionBound k C h qs

theorem smallBlocks_of_partition {T : ℕ} (hk : 0 < k) (hC : 1 ≤ C) (hh : 32 ≤ h)
    (hr : exp C * h ^ 6 ≤ L) (hCH : C ≤ h) (ht : k * T / N ≤ C)
    (qs : List (Finset (ZMod N))) (hs : PartitionBound k C h qs)
    (hc : ((rows qs).card : ℝ) ≤ k) :
    SmallBlocks T (k / L) (k / h ^ 2) (1 / (exp C * h ^ 2)) qs := by
  induction qs with
  | nil => trivial
  | cons Q qs ih =>
    rw [PartitionBound] at hs
    rw [rows, card_union_of_disjoint hs.1, Nat.cast_add] at hc
    have hp : ((rows qs).card : ℝ) ≤ k := by
      exact (le_add_of_nonneg_right (by positivity)).trans hc
    rw [SmallBlocks]
    have hn := NeZero.pos N
    exact ⟨hs.1, margin_bound hk (by positivity) hC hh hr hCH hp (by positivity)
      (by positivity) ht hs.2.1, ih hs.2.2 hp⟩

lemma numerical_budget {T n : ℝ} (hh : 32 ≤ h) (hCH : 2 * C ≤ h)
    (ht : k * T / n ≤ C) :
    k / h ^ 2 * T / n ≤ 1 / (2 * h) ∧ (k + k / h ^ 2) * T / n ≤ C + 1 / 2 := by
  have hh' : 0 < h := by linarith
  have hd : k / h ^ 2 * T / n ≤ 1 / (2 * h) := by
    rw [show k / h ^ 2 * T / n = k * T / n / h ^ 2 by ring]
    apply le_trans (div_le_div_of_nonneg_right ht (sq_nonneg h))
    field_simp
    linarith
  refine ⟨hd, ?_⟩
  rw [add_mul, add_div]
  exact add_le_add ht (hd.trans (by gcongr; linarith))

/-- The uniform form of the collision tolerance used in the block recursion. -/
lemma collision_tolerance {s : ℝ} (hk : 0 < k) (hh : 32 ≤ h) (hC : 1 ≤ C)
    (hCH : C ≤ h) (hs : 0 ≤ s) (hs' : s ≤ 2 * k / (exp C * h ^ 7)) :
    (s * C / k) ^ 2 + tolerance C h ≤ 2 * tolerance C h := by
  have hh' : 0 < h := by linarith
  have hc : 0 ≤ C := by linarith
  have h : (s * C / k) ^ 2 ≤ tolerance C h := by
    apply le_trans (b := ((2 * k / (exp C * h ^ 7)) * h / k) ^ 2) (by gcongr)
    unfold tolerance
    field_simp
    nlinarith
  linarith

end TruthMines.Results.RandomTranslateCoverage
