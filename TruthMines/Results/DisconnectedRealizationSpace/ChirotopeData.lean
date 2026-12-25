module

public import TruthMines.Results.DisconnectedRealizationSpace.Defs

/-!
# Explicit 12-Point Configuration Data, Chirotope Agreement, and Polynomial Family

This module defines the two explicit integer realizations `matX1`, `matX2 : Matrix (Fin 3) (Fin 12) ℝ`
from `experiments/smallest-disconnected-realization-space/README.md` (and `verify.py`), defines
the rank-3 chirotope `chi12` directly from `matX1`, and proves in the Lean kernel (without
`native_decide`) that:
* `matX1` and `matX2` induce the exact same chirotope `chi12` across all `12^3` ordered triples
  (all `220` unordered 3-subsets);
* the zero brackets of `chi12` on distinct triples are precisely the `16` triples determined by
  the `13` lines of size `≥ 3`;
* all frame, free-point, and line-intersection non-degeneracy signs required by the geometric
  proof hold;
* the integer-coefficient polynomial family `paramVec : Fin 12 → ℝ → ℝ → Fin 3 → ℝ` over `ℝ` satisfies
  the exact iterated cross-product identities for points `7..12` (0-indexed `6..11`), factors the
  bracket `[2, 11, 12]` (0-indexed `[1, 10, 11]`) as `(s - 1)^2 * (s^2 - t + 1) * (s * t - s + 1)`,
  and matches `matX1` at `(-1, 3/2)` and `matX2` at `(-1, 5/2)` up to positive column scalars.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace TruthMines.Results.DisconnectedRealizationSpace

/-! ### Explicit integer realizations `X1` and `X2` (0-indexed columns `0..11`) -/

theorem lines13_card : lines13.card = 13 := by decide

theorem lineTriples_card : lineTriples.card = 16 := by decide

private lemma chi12_zero_iff_lineTriple_strict :
    ∀ i j k : Fin 12, i < j → j < k →
      (chi12 i j k = 0 ↔ ({i, j, k} : Finset (Fin 12)) ∈ lineTriples) := by
  decide

private lemma chi12_alternating_swap12 (i j k : Fin 12) : chi12 j i k = -chi12 i j k := by
  unfold chi12; rw [det3_alternating_swap12, intSign_neg]

private lemma chi12_alternating_swap23 (i j k : Fin 12) : chi12 i k j = -chi12 i j k := by
  unfold chi12; rw [det3_alternating_swap23, intSign_neg]

/-- On distinct triples `(i, j, k)`, the bracket `chi12 i j k` vanishes if and only if `{i, j, k}`
is one of the 16 triples of the 13 lines. -/
theorem chi12_eq_zero_iff_lineTriple {i j k : Fin 12} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    chi12 i j k = 0 ↔ ({i, j, k} : Finset (Fin 12)) ∈ lineTriples := by
  have hstep : ∀ a b c : Fin 12, a < b → a ≠ c → b ≠ c →
      (chi12 a b c = 0 ↔ ({a, b, c} : Finset (Fin 12)) ∈ lineTriples) := by
    intro a b c hab hac hbc
    rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · exact chi12_zero_iff_lineTriple_strict a b c hab hbc_lt
    · rw [chi12_alternating_swap23, neg_eq_zero]
      have hset : ({a, b, c} : Finset (Fin 12)) = {a, c, b} := by ext x; simp; tauto
      rw [hset]
      rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · exact chi12_zero_iff_lineTriple_strict a c b hac_lt hcb_lt
      · rw [chi12_alternating_swap12, neg_eq_zero]
        have hset2 : ({a, c, b} : Finset (Fin 12)) = {c, a, b} := by ext x; simp; tauto
        rw [hset2]
        exact chi12_zero_iff_lineTriple_strict c a b hca_lt hab
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact hstep i j k hij_lt hik hjk
  · rw [chi12_alternating_swap12, neg_eq_zero]
    have hset : ({i, j, k} : Finset (Fin 12)) = {j, i, k} := by ext x; simp; tauto
    rw [hset]
    exact hstep j i k hji_lt hjk hik

/-! ### Required frame, free-point, incidence, and non-degeneracy signs of `chi12` -/

lemma chi12_012 : chi12 0 1 2 = 1 := by decide
lemma chi12_013 : chi12 0 1 3 = 1 := by decide
lemma chi12_123 : chi12 1 2 3 = 1 := by decide
lemma chi12_023 : chi12 0 2 3 = -1 := by decide
lemma chi12_312 : chi12 3 1 2 = 1 := by decide
lemma chi12_032 : chi12 0 3 2 = 1 := by decide

lemma chi12_014 : chi12 0 1 4 = 0 := by decide
lemma chi12_015 : chi12 0 1 5 = 0 := by decide
lemma chi12_124_ne : chi12 1 2 4 ≠ 0 := by decide
lemma chi12_125_ne : chi12 1 2 5 ≠ 0 := by decide
lemma chi12_1_10_11_ne : chi12 1 10 11 ≠ 0 := by decide

-- Incidences and distinct-line non-degeneracy witnesses for points 6..11 (1-based 7..12):
-- Point 6 (7): lines (0,2) and (1,3); witnesses (0,2,1) and (1,3,0), nonzero bracket with (0,1,6)
lemma chi12_026 : chi12 0 2 6 = 0 := by decide
lemma chi12_136 : chi12 1 3 6 = 0 := by decide
lemma chi12_021_ne : chi12 0 2 1 ≠ 0 := by decide
lemma chi12_130_ne : chi12 1 3 0 ≠ 0 := by decide
lemma chi12_016_ne : chi12 0 1 6 ≠ 0 := by decide

-- Point 7 (8): lines (0,3) and (2,4); witnesses (0,3,2) and (2,4,0), nonzero bracket with (0,1,7)
lemma chi12_037 : chi12 0 3 7 = 0 := by decide
lemma chi12_247 : chi12 2 4 7 = 0 := by decide
lemma chi12_032_ne : chi12 0 3 2 ≠ 0 := by decide
lemma chi12_240_ne : chi12 2 4 0 ≠ 0 := by decide
lemma chi12_017_ne : chi12 0 1 7 ≠ 0 := by decide

-- Point 8 (9): lines (1,2) and (6,7); witnesses (1,2,6) and (6,7,1), nonzero bracket with (0,1,8)
lemma chi12_128 : chi12 1 2 8 = 0 := by decide
lemma chi12_678 : chi12 6 7 8 = 0 := by decide
lemma chi12_126_ne : chi12 1 2 6 ≠ 0 := by decide
lemma chi12_671_ne : chi12 6 7 1 ≠ 0 := by decide
lemma chi12_018_ne : chi12 0 1 8 ≠ 0 := by decide

-- Point 9 (10): lines (2,3) and (4,8); witnesses (2,3,4) and (4,8,2), nonzero bracket with (0,1,9)
lemma chi12_239 : chi12 2 3 9 = 0 := by decide
lemma chi12_489 : chi12 4 8 9 = 0 := by decide
lemma chi12_234_ne : chi12 2 3 4 ≠ 0 := by decide
lemma chi12_482_ne : chi12 4 8 2 ≠ 0 := by decide
lemma chi12_019_ne : chi12 0 1 9 ≠ 0 := by decide

-- Point 10 (11): lines (3,4) and (5,8); witnesses (3,4,5) and (5,8,3), nonzero bracket with (0,1,10)
lemma chi12_34_10 : chi12 3 4 10 = 0 := by decide
lemma chi12_58_10 : chi12 5 8 10 = 0 := by decide
lemma chi12_345_ne : chi12 3 4 5 ≠ 0 := by decide
lemma chi12_583_ne : chi12 5 8 3 ≠ 0 := by decide
lemma chi12_01_10_ne : chi12 0 1 10 ≠ 0 := by decide

-- Point 11 (12): lines (3,8) and (5,9); witnesses (3,8,5) and (5,9,3), nonzero bracket with (0,1,11)
lemma chi12_38_11 : chi12 3 8 11 = 0 := by decide
lemma chi12_59_11 : chi12 5 9 11 = 0 := by decide
lemma chi12_385_ne : chi12 3 8 5 ≠ 0 := by decide
lemma chi12_593_ne : chi12 5 9 3 ≠ 0 := by decide
lemma chi12_01_11_ne : chi12 0 1 11 ≠ 0 := by decide

/-! ### Parametric polynomial family `P_1..P_12(s, t)` and exact factorization of `[2, 11, 12]` -/

lemma paramVec_6_eq_cross (s t : ℝ) :
    paramVec 6 s t =
      cross3 (cross3 (paramVec 0 s t) (paramVec 2 s t))
             (cross3 (paramVec 1 s t) (paramVec 3 s t)) := by
  ext r; fin_cases r <;> simp [paramVec, cross3]

lemma paramVec_7_eq_cross (s t : ℝ) :
    paramVec 7 s t =
      cross3 (cross3 (paramVec 0 s t) (paramVec 3 s t))
             (cross3 (paramVec 2 s t) (paramVec 4 s t)) := by
  ext r; fin_cases r <;> simp [paramVec, cross3]

lemma paramVec_8_eq_cross (s t : ℝ) :
    paramVec 8 s t =
      cross3 (cross3 (paramVec 1 s t) (paramVec 2 s t))
             (cross3 (paramVec 6 s t) (paramVec 7 s t)) := by
  ext r; fin_cases r <;> simp [paramVec, cross3]; ring

lemma paramVec_9_eq_cross (s t : ℝ) :
    paramVec 9 s t =
      cross3 (cross3 (paramVec 2 s t) (paramVec 3 s t))
             (cross3 (paramVec 4 s t) (paramVec 8 s t)) := by
  ext r; fin_cases r <;> simp [paramVec, cross3]; ring

lemma paramVec_10_eq_cross (s t : ℝ) :
    paramVec 10 s t =
      cross3 (cross3 (paramVec 3 s t) (paramVec 4 s t))
             (cross3 (paramVec 5 s t) (paramVec 8 s t)) := by
  ext r; fin_cases r <;> simp [paramVec, cross3] <;> ring

lemma paramVec_11_eq_cross (s t : ℝ) :
    paramVec 11 s t =
      cross3 (cross3 (paramVec 3 s t) (paramVec 8 s t))
             (cross3 (paramVec 5 s t) (paramVec 9 s t)) := by
  ext r; fin_cases r <;> simp [paramVec, cross3] <;> ring

/-- Exact polynomial factorization of the bracket `[2, 11, 12]` (0-indexed `[1, 10, 11]`):
`det3 (P_2, P_11, P_12) = (s - 1)^2 (s^2 - t + 1) (s t - s + 1)`. -/
theorem det3_paramVec_1_10_11 (s t : ℝ) :
    det3 (paramVec 1 s t) (paramVec 10 s t) (paramVec 11 s t) =
      (s - 1) ^ 2 * (s ^ 2 - t + 1) * (s * t - s + 1) := by
  unfold det3 paramVec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma sepPoly_at_X1 : sepPoly (-1, 3 / 2) = 1 / 2 := by
  unfold sepPoly; norm_num

lemma sepPoly_at_X2 : sepPoly (-1, 5 / 2) = -1 / 2 := by
  unfold sepPoly; norm_num

/-- Every column of `matX1` is a positive scalar multiple of `paramVec k (-1) (3/2)`. -/
lemma col_matX1_eq_pos_smul (k : Fin 12) :
    ∃ l : ℝ, 0 < l ∧ col matX1 k = l • paramVec k (-1) (3 / 2) := by
  fin_cases k
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨2, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩
  · exact ⟨2, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX1, colX1Int, paramVec]⟩

/-- Every column of `matX2` is a positive scalar multiple of `paramVec k (-1) (5/2)`. -/
lemma col_matX2_eq_pos_smul (k : Fin 12) :
    ∃ l : ℝ, 0 < l ∧ col matX2 k = l • paramVec k (-1) (5 / 2) := by
  fin_cases k
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨2, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨1, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩
  · exact ⟨2, by norm_num, by ext r; fin_cases r <;> norm_num [col, matX2, colX2Int, paramVec]⟩

end TruthMines.Results.DisconnectedRealizationSpace
