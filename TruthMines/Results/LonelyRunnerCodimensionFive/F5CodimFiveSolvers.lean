module

public import TruthMines.Results.LonelyRunnerCodimensionFive.F5CodimFiveMasks
public import TruthMines.Results.LonelyRunnerCodimensionFive.F5CodimFiveS1Masks0
public import TruthMines.Results.LonelyRunnerCodimensionFive.F5CodimFiveS1Masks1
public import TruthMines.Results.LonelyRunnerCodimensionFive.F5CodimFiveS1Masks2
public import TruthMines.Results.LonelyRunnerCodimensionFive.FiveRunners

set_option autoImplicit false

/-!
# `𝔽_5` Shift-Scale Solvers for `s ∈ {1, 2, 3}` in Codimension Five

Provides the real-to-`ZMod 5` `3`-good / `4`-good coset lifting lemmas and the `s ∈ {1, 2, 3}`
shift-scale solvers over `ZMod 5` used in `CodimensionFiveCollapse.lean` once mod-`5` zero-column
and mod-`5` proportional-column reductions guarantee that `R : Fin (5 - s) → Fin k → ZMod 5`
(`k ≥ 3`) has no zero row, every column of weight `≥ 2`, and no two columns proportional:

1. **`exists_f5_shift_s3_codim5` (`s = 3`)**: `3 × 3 × 3` `25`-bit mask solver (`c = 1`).
2. **`exists_f5_shift_s2_rank1` & `exists_f5_shift_scale_s2_rank2` (`s = 2`)**: `3 × 4 × 4`
   `125`-bit mask solver at `c = 1` when `rank_ℚ(A_0, A_1) = 1`, and `4 × 3 × 3` `125`-bit
   shift-scale solver (`c ∈ {1..5}`) when `rank_ℚ(A_0, A_1) = 2`.
3. **`s1_column_triple_dichotomy` & `exists_f5_shift_scale_s1_mask` &
   `exists_f5_line_hit_good` (`s = 1`)**: structural reduction of any `4 × k` (`k ≥ 3`) matrix `R`
   into either (I) a `4 × 3` `625`-bit mask-certified triple `(σ_0, σ_1, σ_2)`, (II) a `two_e0`
   decoupled triple, or (III) three globally proportional rows across `Fin k`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFive

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open TruthMines.LonelyRunnerCodimensionFour

/-! ### Section 1: `ZMod 5` `3`-Good and `4`-Good Coset Lifting for Threshold `1 / 6` -/

def listZ5 : List (ZMod 5) := [0, 1, 2, 3, 4]

lemma fin2_eq_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

lemma fin4_eq_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

lemma zmod5_eq_cases (z : ZMod 5) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
  revert z; decide

lemma four_ne_one_z5 : (4 : ZMod 5) ≠ 1 := by decide

lemma one_ne_zero_z5 : (1 : ZMod 5) ≠ 0 := by decide

lemma inj_vec3 {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → α) := by
  intro i j h
  rcases fin3_eq_cases i with rfl | rfl | rfl <;>
    rcases fin3_eq_cases j with rfl | rfl | rfl <;>
    first
    | rfl
    | exact False.elim (hab h)
    | exact False.elim (hac h)
    | exact False.elim (hbc h)
    | exact False.elim (hab h.symm)
    | exact False.elim (hac h.symm)
    | exact False.elim (hbc h.symm)

lemma mem_listZ5 (z : ZMod 5) : z ∈ listZ5 := by
  revert z; decide

lemma mem_list5_val (z : ZMod 5) : z.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
  revert z; decide

def isGood123 (z : ZMod 5) : Bool :=
  decide (z = 1 ∨ z = 2 ∨ z = 3)

lemma isGood123_four_sub (z : ZMod 5) : isGood123 (4 - z) = isGood123 z := by
  revert z; decide

lemma isGood123_of_sub_mod (p t : ZMod 5) :
    1 ≤ (p.val + 5 - t.val) % 5 ∧ (p.val + 5 - t.val) % 5 ≤ 3 →
      isGood123 (p - t) = true := by
  revert p t; decide

lemma ne_of_sub_mod_ne_zero (p t : ZMod 5) :
    (p.val + 5 - t.val) % 5 ≠ 0 → p ≠ t := by
  revert p t; decide

noncomputable def qMod5 (α : ℝ) : ZMod 5 :=
  (⌊5 * Int.fract α⌋ : ZMod 5)

lemma sixth_le_distInt_of_isGood123 (α : ℝ) (z : ZMod 5)
    (hg : isGood123 (z + qMod5 α) = true) :
    (1 : ℝ) / 6 ≤ distInt (α + (z.val : ℝ) / 5) := by
  let y : ℝ := Int.fract α
  have hy0 : 0 ≤ y := Int.fract_nonneg α
  have hy1 : y < 1 := Int.fract_lt_one α
  let qZ : ℤ := ⌊5 * y⌋
  let θ : ℝ := Int.fract (5 * y)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg (5 * y)
  have hθ1 : θ < 1 := Int.fract_lt_one (5 * y)
  have h5y : (qZ : ℝ) + θ = 5 * y := Int.floor_add_fract (5 * y)
  have hα : (⌊α⌋ : ℝ) + y = α := Int.floor_add_fract α
  let M : ZMod 5 := z + qMod5 α
  have hM_eq : (((z.val : ℤ) + qZ : ℤ) : ZMod 5) = M := by
    dsimp [M, qMod5, qZ, y]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hdvd : (5 : ℤ) ∣ ((z.val : ℤ) + qZ - (M.val : ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) + qZ - (M.val : ℤ)) 5).mp
    have hcast : (((z.val : ℤ) + qZ - (M.val : ℤ) : ℤ) : ZMod 5) =
        (((z.val : ℤ) + qZ : ℤ) : ZMod 5) - (M.val : ZMod 5) := by
      push_cast; ring
    rw [hcast, hM_eq, ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨c, hc⟩
  have hsum_int : (z.val : ℝ) + (qZ : ℝ) = 5 * (c : ℝ) + (M.val : ℝ) := by
    have hZ : (z.val : ℤ) + qZ = 5 * c + (M.val : ℤ) := by linarith
    exact_mod_cast hZ
  have hdecomp : α + (z.val : ℝ) / 5 =
      ((M.val : ℝ) + θ) / 5 + (((⌊α⌋ + c : ℤ)) : ℝ) := by
    push_cast
    have hy_div : y = ((qZ : ℝ) + θ) / 5 := by linarith
    calc α + (z.val : ℝ) / 5 = (⌊α⌋ : ℝ) + ((qZ : ℝ) + θ) / 5 + (z.val : ℝ) / 5 := by
          linarith [hα, hy_div]
      _ = (⌊α⌋ : ℝ) + (((z.val : ℝ) + (qZ : ℝ)) + θ) / 5 := by ring
      _ = ((M.val : ℝ) + θ) / 5 + ((⌊α⌋ : ℝ) + (c : ℝ)) := by rw [hsum_int]; ring
  rw [hdecomp, distInt_add_int]
  have hM123 : M = 1 ∨ M = 2 ∨ M = 3 := of_decide_eq_true hg
  have h1 : (1 : ZMod 5).val = 1 := rfl
  have h2 : (2 : ZMod 5).val = 2 := rfl
  have h3 : (3 : ZMod 5).val = 3 := rfl
  have hval_bounds : (1 : ℝ) ≤ (M.val : ℝ) ∧ (M.val : ℝ) ≤ 3 := by
    rcases hM123 with hM | hM | hM
    · rw [hM, h1]; norm_num
    · rw [hM, h2]; norm_num
    · rw [hM, h3]; norm_num
  set w : ℝ := ((M.val : ℝ) + θ) / 5
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w < 1 := by dsimp [w]; linarith
  have hfl : ⌊w⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hw0, by simpa using hw1⟩
  unfold distInt
  rw [Int.fract, hfl]
  simp only [Int.cast_zero, sub_zero, le_min_iff]
  dsimp [w]
  constructor <;> linarith

lemma sixth_le_distInt_zmod5_div5 {z : ZMod 5} (hz : z ≠ 0) :
    (1 : ℝ) / 6 ≤ distInt ((z.val : ℝ) / 5) := by
  have h01 : ∀ {x : ℝ}, 0 ≤ x → x < 1 → distInt x = min x (1 - x) := by
    intro x h0 h1
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    unfold distInt; rw [Int.fract, hfl]; simp
  rcases zmod5_eq_cases z with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hz rfl)
  · rw [(by decide : (1 : ZMod 5).val = 1), Nat.cast_one, h01 (by norm_num) (by norm_num)]; norm_num
  · rw [(by decide : (2 : ZMod 5).val = 2), Nat.cast_ofNat, h01 (by norm_num) (by norm_num)]; norm_num
  · rw [(by decide : (3 : ZMod 5).val = 3), Nat.cast_ofNat, h01 (by norm_num) (by norm_num)]; norm_num
  · rw [(by decide : (4 : ZMod 5).val = 4), Nat.cast_ofNat, h01 (by norm_num) (by norm_num)]; norm_num

lemma sixth_le_distInt_mul_sixth {c : ℕ} (hc1 : 1 ≤ c) (hc5 : c ≤ 5) :
    (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * (1 / 6 : ℝ)) := by
  have h01 : ∀ {x : ℝ}, 0 ≤ x → x < 1 → distInt x = min x (1 - x) := by
    intro x h0 h1
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    unfold distInt; rw [Int.fract, hfl]; simp
  interval_cases c <;>
    (push_cast; rw [h01 (by norm_num) (by norm_num)]; norm_num)


lemma exists_c_one_to_five_distInt_le_sixth (y : ℝ) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 5 ∧ distInt ((c : ℝ) * y) ≤ 1 / 6 := by
  by_cases h1 : distInt y ≤ 1 / 6
  · exact ⟨1, by norm_num, by norm_num, by simpa using h1⟩
  · have hgt : 1 / 6 < distInt y := lt_of_not_ge h1
    let f : ℝ := Int.fract y
    have hf_lo : 1 / 6 < f := lt_of_lt_of_le hgt (min_le_left _ _)
    have hf_hi : f < 5 / 6 := by
      have : 1 / 6 < 1 - f := lt_of_lt_of_le hgt (min_le_right _ _)
      linarith
    have hhalf : ∀ u : ℝ, 1 / 6 < u → u ≤ 1 / 2 →
        ∃ c : ℕ, 1 ≤ c ∧ c ≤ 5 ∧ distInt ((c : ℝ) * u) ≤ 1 / 6 := by
      intro u hu_lo hu_hi
      by_cases hA : u ≤ 7 / 30
      · refine ⟨5, by norm_num, by norm_num, ?_⟩
        refine le_trans (distInt_le_abs_sub_int ((5 : ℝ) * u) 1) ?_
        push_cast; rw [abs_le]; constructor <;> linarith
      · by_cases hB : u ≤ 7 / 24
        · refine ⟨4, by norm_num, by norm_num, ?_⟩
          refine le_trans (distInt_le_abs_sub_int ((4 : ℝ) * u) 1) ?_
          push_cast; rw [abs_le]; constructor <;> linarith
        · by_cases hC : u ≤ 11 / 30
          · refine ⟨3, by norm_num, by norm_num, ?_⟩
            refine le_trans (distInt_le_abs_sub_int ((3 : ℝ) * u) 1) ?_
            push_cast; rw [abs_le]; constructor <;> linarith
          · by_cases hD : u ≤ 5 / 12
            · refine ⟨5, by norm_num, by norm_num, ?_⟩
              refine le_trans (distInt_le_abs_sub_int ((5 : ℝ) * u) 2) ?_
              push_cast; rw [abs_le]; constructor <;> linarith
            · refine ⟨2, by norm_num, by norm_num, ?_⟩
              refine le_trans (distInt_le_abs_sub_int ((2 : ℝ) * u) 1) ?_
              push_cast; rw [abs_le]; constructor <;> linarith
    by_cases hfh : f ≤ 1 / 2
    · rcases hhalf f hf_lo hfh with ⟨c, hc1, hc5, hcf⟩
      refine ⟨c, hc1, hc5, ?_⟩
      rwa [distInt_mul_nat_eq_mul_fract y c]
    · rcases hhalf (1 - f) (by linarith) (by linarith) with ⟨c, hc1, hc5, hcf⟩
      refine ⟨c, hc1, hc5, ?_⟩
      rw [distInt_mul_nat_eq_mul_fract y c]
      have heq : (c : ℝ) * (1 - f) = -((c : ℝ) * f) + ((c : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, distInt_add_int, distInt_neg] at hcf
      exact hcf

lemma exists_badMod5_of_distInt_five_mul_le_sixth (α : ℝ)
    (h5 : distInt (5 * α) ≤ 1 / 6) :
    ∃ bad : ZMod 5, ∀ z : ZMod 5, z ≠ bad →
      (1 : ℝ) / 6 ≤ distInt (α + (z.val : ℝ) / 5) := by
  let y : ℝ := Int.fract α
  let qZ : ℤ := ⌊5 * y⌋
  let θ : ℝ := Int.fract (5 * y)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg (5 * y)
  have hθ1 : θ < 1 := Int.fract_lt_one (5 * y)
  have h5y : (qZ : ℝ) + θ = 5 * y := Int.floor_add_fract (5 * y)
  have hα : (⌊α⌋ : ℝ) + y = α := Int.floor_add_fract α
  have h5α_dist : distInt (5 * α) = min θ (1 - θ) := by
    have h5α : 5 * α = θ + ((5 * ⌊α⌋ + qZ : ℤ) : ℝ) := by
      push_cast; linarith
    rw [h5α, distInt_add_int]
    have hfl : ⌊θ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hθ0, by simpa using hθ1⟩
    unfold distInt; rw [Int.fract, hfl]; simp
  rw [h5α_dist] at h5
  let q5 : ZMod 5 := (qZ : ZMod 5)
  have hdecomp : ∀ z : ZMod 5,
      distInt (α + (z.val : ℝ) / 5) = distInt ((((z + q5).val : ℝ) + θ) / 5) := by
    intro z
    let M : ZMod 5 := z + q5
    have hM_eq : (((z.val : ℤ) + qZ : ℤ) : ZMod 5) = M := by
      dsimp [M, q5]; push_cast; rw [ZMod.natCast_zmod_val]
    have hdvd : (5 : ℤ) ∣ ((z.val : ℤ) + qZ - (M.val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      dsimp [M, q5]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rcases hdvd with ⟨c, hc⟩
    have hsum_int : (z.val : ℝ) + (qZ : ℝ) = 5 * (c : ℝ) + (M.val : ℝ) := by
      have hZ : (z.val : ℤ) + qZ = 5 * c + (M.val : ℤ) := by linarith
      exact_mod_cast hZ
    have heq : α + (z.val : ℝ) / 5 =
        ((M.val : ℝ) + θ) / 5 + (((⌊α⌋ + c : ℤ)) : ℝ) := by
      push_cast
      have hy_div : y = ((qZ : ℝ) + θ) / 5 := by linarith
      linarith [hα, hy_div, hsum_int]
    rw [heq, distInt_add_int]
  rcases min_le_iff.mp h5 with hθ_lo | hθ_hi
  · -- `θ ≤ 1 / 6`: `bad = -q5` (`z + q5 ≠ 0`, so `1 ≤ (z + q5).val ≤ 4`):
    refine ⟨-q5, fun z hz ↦ ?_⟩
    rw [hdecomp z]
    let M : ZMod 5 := z + q5
    have hM_nz : M ≠ 0 := fun h0 ↦ hz (eq_neg_of_add_eq_zero_left h0)
    have hM_lt5 : M.val < 5 := ZMod.val_lt M
    have hM_ne0 : M.val ≠ 0 := fun h0 ↦ hM_nz ((ZMod.val_eq_zero M).mp h0)
    have h1 : (1 : ℝ) ≤ (M.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ M.val)
    have h4 : (M.val : ℝ) ≤ 4 := by exact_mod_cast (by omega : M.val ≤ 4)
    set w : ℝ := ((M.val : ℝ) + θ) / 5
    have hfl : ⌊w⌋ = 0 := Int.floor_eq_iff.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
    unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_zero, sub_zero, le_min_iff]
    dsimp [w]; constructor <;> linarith
  · -- `5 / 6 ≤ θ`: `bad = 4 - q5` (`z + q5 ≠ 4`, so `0 ≤ (z + q5).val ≤ 3`):
    refine ⟨4 - q5, fun z hz ↦ ?_⟩
    rw [hdecomp z]
    let M : ZMod 5 := z + q5
    have hM_ne4 : M ≠ 4 := fun h4 ↦ hz (by rw [← h4]; ring)
    have hM_le3 : M.val ≤ 3 := by
      rcases zmod5_eq_cases M with hM | hM | hM | hM | hM
      · rw [hM]; decide
      · rw [hM]; decide
      · rw [hM]; decide
      · rw [hM]; decide
      · exact False.elim (hM_ne4 hM)
    have h0 : (0 : ℝ) ≤ (M.val : ℝ) := Nat.cast_nonneg M.val
    have h3 : (M.val : ℝ) ≤ 3 := by exact_mod_cast hM_le3
    set w : ℝ := ((M.val : ℝ) + θ) / 5
    have hfl : ⌊w⌋ = 0 := Int.floor_eq_iff.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
    unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_zero, sub_zero, le_min_iff]
    dsimp [w]; constructor <;> linarith

/-! ### Section 2: Finite `ZMod 5` Hitting Helpers and `s = 3` (`3 × 3 × 3`) Solver -/

lemma zmod5_exists_good (q : ZMod 5) :
    ∃ y : ZMod 5, isGood123 (y + q) = true := by
  refine ⟨1 - q, ?_⟩
  have : (1 - q) + q = 1 := sub_add_cancel 1 q
  rw [this]; decide

private lemma zmod5_1d_pair_good_bool :
    (listZ5.all fun a ↦
      if a = 0 then true
      else listZ5.all fun q0 ↦ listZ5.all fun q1 ↦
        listZ5.any fun y0 ↦
          isGood123 (y0 + q0) && isGood123 (a * y0 + q1)) = true := by
  decide

lemma zmod5_1d_pair_good (a q0 q1 : ZMod 5) (ha : a ≠ 0) :
    ∃ y0 : ZMod 5,
      isGood123 (y0 + q0) = true ∧ isGood123 (a * y0 + q1) = true := by
  have h := zmod5_1d_pair_good_bool
  rw [List.all_eq_true] at h; have h1 := h a (mem_listZ5 a)
  simp only [ha, ↓reduceIte] at h1
  rw [List.all_eq_true] at h1; have h2 := h1 q0 (mem_listZ5 q0)
  rw [List.all_eq_true] at h2; have h3 := h2 q1 (mem_listZ5 q1)
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨y0, _, hy0⟩
  simp only [Bool.and_eq_true] at hy0
  exact ⟨y0, hy0.1, hy0.2⟩

private lemma zmod5_line_hit_unit_bool :
    (listZ5.all fun d1 ↦ listZ5.all fun d2 ↦
      if d1 = d2 then true
      else listZ5.all fun s ↦ listZ5.all fun q4 ↦
        listZ5.any fun u1 ↦ listZ5.any fun u2 ↦
          decide (u1 ≠ 0) && decide (u2 ≠ 0) &&
          decide (u1 + u2 = s) && isGood123 (d1 * u1 + d2 * u2 + q4)) = true := by
  decide

lemma exists_f5_line_hit_good (b1 b2 c1 c2 s_star q4 : ZMod 5)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hdet : c1 * b2 - c2 * b1 ≠ 0) :
    ∃ y1 y2 : ZMod 5,
      y1 ≠ 0 ∧ y2 ≠ 0 ∧
      b1 * y1 + b2 * y2 = s_star ∧
      isGood123 (c1 * y1 + c2 * y2 + q4) = true := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d1 : ZMod 5 := c1 * b1⁻¹
  let d2 : ZMod 5 := c2 * b2⁻¹
  have hd_ne : d1 ≠ d2 := by
    intro heq
    apply hdet
    have h1 : c1 = d1 * b1 := by dsimp [d1]; rw [mul_assoc, inv_mul_cancel₀ hb1, mul_one]
    have h2 : c2 = d2 * b2 := by dsimp [d2]; rw [mul_assoc, inv_mul_cancel₀ hb2, mul_one]
    rw [h1, h2, heq]; ring
  have h := zmod5_line_hit_unit_bool
  rw [List.all_eq_true] at h; have h1 := h d1 (mem_listZ5 d1)
  rw [List.all_eq_true] at h1; have h2 := h1 d2 (mem_listZ5 d2)
  simp only [hd_ne, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2; have h3 := h2 s_star (mem_listZ5 s_star)
  rw [List.all_eq_true] at h3; have h4 := h3 q4 (mem_listZ5 q4)
  rw [List.any_eq_true] at h4; rcases h4 with ⟨u1, _, hu1⟩
  rw [List.any_eq_true] at hu1; rcases hu1 with ⟨u2, _, hu2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu2
  refine ⟨b1⁻¹ * u1, b2⁻¹ * u2,
    mul_ne_zero (inv_ne_zero hb1) hu2.1.1.1,
    mul_ne_zero (inv_ne_zero hb2) hu2.1.1.2, ?_, ?_⟩
  · rw [← mul_assoc, mul_inv_cancel₀ hb1, one_mul, ← mul_assoc, mul_inv_cancel₀ hb2, one_mul]
    exact hu2.1.2
  · have hc1 : c1 * (b1⁻¹ * u1) = d1 * u1 := by dsimp [d1]; ring
    have hc2 : c2 * (b2⁻¹ * u2) = d2 * u2 := by dsimp [d2]; ring
    rw [hc1, hc2]; exact hu2.2

lemma isGood123_of_mem_123 {u : ℕ} (hu : u ∈ ([1, 2, 3] : List ℕ)) :
    isGood123 (u : ZMod 5) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> decide

lemma zmod5_ne_zero_of_mem_1234 {u : ℕ} (hu : u ∈ ([1, 2, 3, 4] : List ℕ)) :
    (u : ZMod 5) ≠ 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> decide

lemma zmod5_val_mod5_dot2 (a b : ZMod 5) (y1 y2 : ℕ) :
    (a.val * y1 + b.val * y2) % 5 = (a * (y1 : ZMod 5) + b * (y2 : ZMod 5)).val := by
  have hcast : (((a.val * y1 + b.val * y2 : ℕ) : ZMod 5)) =
      a * (y1 : ZMod 5) + b * (y2 : ZMod 5) := by
    push_cast; simp
  rw [← hcast, ZMod.val_natCast]

lemma zmod5_val_mod5_dot3 (r0 r1 r2 : ZMod 5) (x0 x1 x2 : ℕ) :
    dot3Mod5 (r0.val, r1.val, r2.val) x0 x1 x2 =
      (r0 * (x0 : ZMod 5) + r1 * (x1 : ZMod 5) + r2 * (x2 : ZMod 5)).val := by
  have hcast : (((r0.val * x0 + r1.val * x1 + r2.val * x2 : ℕ) : ZMod 5)) =
      r0 * (x0 : ZMod 5) + r1 * (x1 : ZMod 5) + r2 * (x2 : ZMod 5) := by
    push_cast; simp
  unfold dot3Mod5
  change (r0.val * x0 + r1.val * x1 + r2.val * x2) % 5 = _
  rw [← hcast, ZMod.val_natCast]

lemma exists_f5_2x2_box_good (a b c d q0 q1 : ZMod 5)
    (hr0 : ¬ (a = 0 ∧ b = 0)) (hr1 : ¬ (c = 0 ∧ d = 0))
    (hc0 : ¬ (a = 0 ∧ c = 0)) (hc1 : ¬ (b = 0 ∧ d = 0)) :
    ∃ y1 y2 : ZMod 5,
      y1 ≠ 0 ∧ y2 ≠ 0 ∧
      isGood123 (a * y1 + b * y2 + q0) = true ∧
      isGood123 (c * y1 + d * y2 + q1) = true := by
  have hall := f5_2x2_box_ok
  rw [List.all_eq_true] at hall; have h1 := hall a.val (mem_list5_val a)
  rw [List.all_eq_true] at h1; have h2 := h1 b.val (mem_list5_val b)
  rw [List.all_eq_true] at h2; have h3 := h2 c.val (mem_list5_val c)
  rw [List.all_eq_true] at h3; have h4 := h3 d.val (mem_list5_val d)
  have hcond : ¬ ((a.val = 0 ∧ b.val = 0) ∨ (c.val = 0 ∧ d.val = 0) ∨
      (a.val = 0 ∧ c.val = 0) ∨ (b.val = 0 ∧ d.val = 0)) := by
    simp only [ZMod.val_eq_zero]; tauto
  simp only [hcond, ↓reduceIte, check2x2BoxNat, decide_eq_true_eq] at h4
  let t0 : ZMod 5 := -q0
  let t1 : ZMod 5 := -q1
  have htb : full25Mask.testBit (5 * t0.val + t1.val) = true :=
    full25Mask_bit_ok t0.val (ZMod.val_lt t0) t1.val (ZMod.val_lt t1)
  rw [← h4] at htb
  rcases testBit_foldl2_or [1, 2, 3, 4] [1, 2, 3, 4] _ _ htb with ⟨u1, hu1, u2, hu2, hbit⟩
  change ((mY2D ((a.val * u1 + b.val * u2) % 5)) *
    (mZ1D ((c.val * u1 + d.val * u2) % 5))).testBit (5 * t0.val + t1.val) = true at hbit
  rw [zmod5_val_mod5_dot2 a b u1 u2, zmod5_val_mod5_dot2 c d u1 u2] at hbit
  let p0 : ZMod 5 := a * (u1 : ZMod 5) + b * (u2 : ZMod 5)
  let p1 : ZMod 5 := c * (u1 : ZMod 5) + d * (u2 : ZMod 5)
  rw [mask2D_bit_iff p0.val (ZMod.val_lt p0) p1.val (ZMod.val_lt p1)
    t0.val (ZMod.val_lt t0) t1.val (ZMod.val_lt t1), decide_eq_true_eq] at hbit
  have hg0 : isGood123 (p0 - t0) = true := isGood123_of_sub_mod p0 t0 ⟨hbit.1, hbit.2.1⟩
  have hg1 : isGood123 (p1 - t1) = true := isGood123_of_sub_mod p1 t1 ⟨hbit.2.2.1, hbit.2.2.2⟩
  refine ⟨(u1 : ZMod 5), (u2 : ZMod 5),
    zmod5_ne_zero_of_mem_1234 hu1, zmod5_ne_zero_of_mem_1234 hu2, ?_, ?_⟩
  · simpa [p0, t0, sub_neg_eq_add] using hg0
  · simpa [p1, t1, sub_neg_eq_add] using hg1

private def check3x3x3Box2Nat (r0 r1 : Vec3Nat) : Bool :=
  let step (acc u0 u1 u2 : ℕ) : ℕ :=
    let p0 := dot3Mod5 r0 u0 u1 u2
    let p1 := dot3Mod5 r1 u0 u1 u2
    Nat.lor acc (Nat.mul (mY2D p0) (mZ1D p1))
  let acc :=
    ([1, 2, 3] : List ℕ).foldl
      (fun acc0 u0 ↦ ([1, 2, 3] : List ℕ).foldl
        (fun acc1 u1 ↦ ([1, 2, 3] : List ℕ).foldl
          (fun acc2 u2 ↦ step acc2 u0 u1 u2) acc1) acc0) 0
  Nat.beq acc full25Mask

private def isProp2x3B (r0 r1 : Vec3Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.mul r0.1 r1.2.1) 5) (Nat.mod (Nat.mul r0.2.1 r1.1) 5) ||
  Nat.beq (Nat.mod (Nat.mul r0.1 r1.2.2) 5) (Nat.mod (Nat.mul r0.2.2 r1.1) 5) ||
  Nat.beq (Nat.mod (Nat.mul r0.2.1 r1.2.2) 5) (Nat.mod (Nat.mul r0.2.2 r1.2.1) 5)

private lemma f5_s3_3x3x3_ok :
    (([1, 2] : List ℕ).all fun a0 ↦
      ([1, 2] : List ℕ).all fun b0 ↦
        ([1, 2] : List ℕ).all fun c0 ↦
          ([1, 2] : List ℕ).all fun a1 ↦
            ([1, 2, 3, 4] : List ℕ).all fun b1 ↦
              ([1, 2, 3, 4] : List ℕ).all fun c1 ↦
                check3x3x3Box2Nat (a0, b0, c0) (a1, b1, c1) ||
                  isProp2x3B (a0, b0, c0) (a1, b1, c1)) = true := by
  decide

private lemma sign12_of_ne_zero (z : ZMod 5) (hz : z ≠ 0) :
    ∃ s : ZMod 5, (s = 1 ∨ s = 4) ∧ ((s * z).val ∈ ([1, 2] : List ℕ)) := by
  rcases zmod5_eq_cases z with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hz rfl)
  · exact ⟨1, Or.inl rfl, by decide⟩
  · exact ⟨1, Or.inl rfl, by decide⟩
  · exact ⟨4, Or.inr rfl, by decide⟩
  · exact ⟨4, Or.inr rfl, by decide⟩

private lemma val_mem_1234_of_ne_zero (z : ZMod 5) (hz : z ≠ 0) :
    z.val ∈ ([1, 2, 3, 4] : List ℕ) := by
  rcases zmod5_eq_cases z with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hz rfl)
  · decide
  · decide
  · decide
  · decide

private lemma neg_eq_four_mul_z5 (z : ZMod 5) : 4 * z = -z := by
  have : (4 : ZMod 5) = -1 := by decide
  rw [this]; ring


private lemma sign_ne_zero_z5 {s : ZMod 5} (hs : s = 1 ∨ s = 4) : s ≠ 0 := by
  rcases hs with rfl | rfl <;> decide


private lemma sum_three_plus_tail {k : ℕ} {σ₀ σ₁ σ₂ : Fin k}
    (h01 : σ₀ ≠ σ₁) (h02 : σ₀ ≠ σ₂) (h12 : σ₁ ≠ σ₂)
    (f : Fin k → ZMod 5) :
    (∑ a : Fin k, f a) =
      f σ₀ + f σ₁ + f σ₂ +
        ∑ a ∈ (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).erase σ₂, f a := by
  have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
  have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
  have hm2 : σ₂ ∈ ((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ σ₂⟩⟩
  rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1,
    ← Finset.add_sum_erase _ _ hm2]
  ring

private def pick3Vec {k : ℕ} (σ₀ σ₁ σ₂ : Fin k) (v0 v1 v2 : ZMod 5) (a : Fin k) : ZMod 5 :=
  if a = σ₀ then v0 else if a = σ₁ then v1 else if a = σ₂ then v2 else 1

private lemma pick3Vec_0 {k : ℕ} {σ₀ σ₁ σ₂ : Fin k} (v0 v1 v2 : ZMod 5) :
    pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 σ₀ = v0 := by
  simp [pick3Vec]

private lemma pick3Vec_1 {k : ℕ} {σ₀ σ₁ σ₂ : Fin k} (h01 : σ₀ ≠ σ₁) (v0 v1 v2 : ZMod 5) :
    pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 σ₁ = v1 := by
  simp [pick3Vec, h01.symm]

private lemma pick3Vec_2 {k : ℕ} {σ₀ σ₁ σ₂ : Fin k} (h02 : σ₀ ≠ σ₂) (h12 : σ₁ ≠ σ₂)
    (v0 v1 v2 : ZMod 5) :
    pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 σ₂ = v2 := by
  simp [pick3Vec, h02.symm, h12.symm]

private lemma pick3Vec_other {k : ℕ} {σ₀ σ₁ σ₂ a : Fin k}
    (ha0 : a ≠ σ₀) (ha1 : a ≠ σ₁) (ha2 : a ≠ σ₂) (v0 v1 v2 : ZMod 5) :
    pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 a = 1 := by
  simp [pick3Vec, ha0, ha1, ha2]

private lemma sum_mul_pick3Vec {k : ℕ} {σ₀ σ₁ σ₂ : Fin k}
    (h01 : σ₀ ≠ σ₁) (h02 : σ₀ ≠ σ₂) (h12 : σ₁ ≠ σ₂)
    (r : Fin k → ZMod 5) (v0 v1 v2 : ZMod 5) :
    (∑ a : Fin k, r a * pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 a) =
      r σ₀ * v0 + r σ₁ * v1 + r σ₂ * v2 +
        ∑ a ∈ (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).erase σ₂, r a := by
  rw [sum_three_plus_tail h01 h02 h12 (fun a ↦ r a * pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 a),
    pick3Vec_0, pick3Vec_1 h01, pick3Vec_2 h02 h12]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha2 : a ≠ σ₂ := (Finset.mem_erase.mp ha).1
  have ha1 : a ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  have ha0 : a ≠ σ₀ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
  rw [pick3Vec_other ha0 ha1 ha2, mul_one]

private lemma basis_sign_good {s : ZMod 5} (hs : s = 1 ∨ s = 4) {u : ℕ}
    (hu : u ∈ ([1, 2, 3] : List ℕ)) (α : ℝ) :
    (1 : ℝ) / 6 ≤
      distInt (α +
        (((s * (u : ZMod 5) + (if s = 1 then -qMod5 α else 4 - qMod5 α)).val : ℕ) : ℝ) / 5) := by
  apply sixth_le_distInt_of_isGood123 α
  rcases hs with rfl | rfl
  · simp [isGood123_of_mem_123 hu]
  · simp only [four_ne_one_z5, ↓reduceIte]
    have heq : (4 : ZMod 5) * (u : ZMod 5) + (4 - qMod5 α) + qMod5 α = 4 - (u : ZMod 5) := by
      rw [neg_eq_four_mul_z5]; ring
    rw [heq, isGood123_four_sub]
    exact isGood123_of_mem_123 hu

/-- **`s = 3` Shift Solver over `ZMod 5` (`c = 1`, All `k ≥ 3`)**:
when `R : Fin 2 → Fin k → ZMod 5` has every column of weight `2` (so all entries nonzero) and no
two columns proportional, any `ψ : Fin k → ℝ` supported on `{σ₀, σ₁, σ₂}` (`σ₀, σ₁, σ₂` pairwise
distinct) admits `y : Fin k → ZMod 5` making all `k` basis shifts and both `R`-row shifts at least
`1 / 6` from `ℤ`. -/
theorem exists_f5_shift_s3_codim5 {k : ℕ}
    (σ₀ σ₁ σ₂ : Fin k) (h01 : σ₀ ≠ σ₁) (h02 : σ₀ ≠ σ₂) (h12 : σ₁ ≠ σ₂)
    (ψ : Fin k → ℝ)
    (hψ_zero : ∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → a ≠ σ₂ → ψ a = 0)
    (β : Fin 2 → ℝ) (R : Fin 2 → Fin k → ZMod 5)
    (hall_nz : ∀ (i : Fin 2) (a : Fin k), R i a ≠ 0)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 2, R i b = μ * R i a) :
    ∃ y : Fin k → ZMod 5,
      (∀ a : Fin k, (1 : ℝ) / 6 ≤ distInt (ψ a + ((y a).val : ℝ) / 5)) ∧
      (∀ i : Fin 2, (1 : ℝ) / 6 ≤ distInt (β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases sign12_of_ne_zero (R 0 σ₀) (hall_nz 0 σ₀) with ⟨sc0, hsc0, h00⟩
  rcases sign12_of_ne_zero (R 0 σ₁) (hall_nz 0 σ₁) with ⟨sc1, hsc1, h01_m⟩
  rcases sign12_of_ne_zero (R 0 σ₂) (hall_nz 0 σ₂) with ⟨sc2, hsc2, h02_m⟩
  rcases sign12_of_ne_zero (sc0 * R 1 σ₀)
    (mul_ne_zero (sign_ne_zero_z5 hsc0) (hall_nz 1 σ₀)) with ⟨sr1, hsr1, h10⟩
  let r00 : ZMod 5 := sc0 * R 0 σ₀
  let r01 : ZMod 5 := sc1 * R 0 σ₁
  let r02 : ZMod 5 := sc2 * R 0 σ₂
  let r10 : ZMod 5 := sr1 * (sc0 * R 1 σ₀)
  let r11 : ZMod 5 := sr1 * (sc1 * R 1 σ₁)
  let r12 : ZMod 5 := sr1 * (sc2 * R 1 σ₂)
  have hr11 : r11.val ∈ ([1, 2, 3, 4] : List ℕ) :=
    val_mem_1234_of_ne_zero _ (mul_ne_zero (sign_ne_zero_z5 hsr1)
      (mul_ne_zero (sign_ne_zero_z5 hsc1) (hall_nz 1 σ₁)))
  have hr12 : r12.val ∈ ([1, 2, 3, 4] : List ℕ) :=
    val_mem_1234_of_ne_zero _ (mul_ne_zero (sign_ne_zero_z5 hsr1)
      (mul_ne_zero (sign_ne_zero_z5 hsc2) (hall_nz 1 σ₂)))
  have hnot_prop : isProp2x3B (r00.val, r01.val, r02.val) (r10.val, r11.val, r12.val) = false := by
    unfold isProp2x3B
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff]
    have hpair : ∀ (a b : Fin k) (sa sb : ZMod 5),
        a ≠ b → (sa = 1 ∨ sa = 4) → (sb = 1 ∨ sb = 4) →
        Nat.beq (Nat.mod (Nat.mul (sa * R 0 a).val (sr1 * (sb * R 1 b)).val) 5)
          (Nat.mod (Nat.mul (sb * R 0 b).val (sr1 * (sa * R 1 a)).val) 5) = false := by
      intro a b sa sb hab hsa hsb
      apply Bool.eq_false_iff.mpr
      intro hbeq
      have hnat := Nat.eq_of_beq_eq_true hbeq
      have hcast : (((sa * R 0 a).val * (sr1 * (sb * R 1 b)).val % 5 : ℕ) : ZMod 5) =
          (((sb * R 0 b).val * (sr1 * (sa * R 1 a)).val % 5 : ℕ) : ZMod 5) :=
        congrArg Nat.cast hnat
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul] at hcast
      repeat rw [ZMod.natCast_zmod_val] at hcast
      have hmul : (sa * sb * sr1) * (R 0 a * R 1 b) = (sa * sb * sr1) * (R 0 b * R 1 a) := by
        linear_combination hcast
      have hs_nz : sa * sb * sr1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sign_ne_zero_z5 hsa) (sign_ne_zero_z5 hsb))
          (sign_ne_zero_z5 hsr1)
      have hdet0 : R 0 a * R 1 b = R 0 b * R 1 a := mul_left_cancel₀ hs_nz hmul
      apply hcol_nonprop a b hab
      refine ⟨R 0 b * (R 0 a)⁻¹, fun i ↦ ?_⟩
      rcases fin2_eq_cases i with rfl | rfl
      · rw [mul_assoc, inv_mul_cancel₀ (hall_nz 0 a), mul_one]
      · calc R 1 b = (R 0 a)⁻¹ * (R 0 a * R 1 b) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hall_nz 0 a), one_mul]
          _ = (R 0 a)⁻¹ * (R 0 b * R 1 a) := by rw [hdet0]
          _ = R 0 b * (R 0 a)⁻¹ * R 1 a := by ring
    exact ⟨⟨hpair σ₀ σ₁ sc0 sc1 h01 hsc0 hsc1, hpair σ₀ σ₂ sc0 sc2 h02 hsc0 hsc2⟩,
      hpair σ₁ σ₂ sc1 sc2 h12 hsc1 hsc2⟩
  have hall := f5_s3_3x3x3_ok
  rw [List.all_eq_true] at hall; have g1 := hall r00.val h00
  rw [List.all_eq_true] at g1; have g2 := g1 r01.val h01_m
  rw [List.all_eq_true] at g2; have g3 := g2 r02.val h02_m
  rw [List.all_eq_true] at g3; have g4 := g3 r10.val h10
  rw [List.all_eq_true] at g4; have g5 := g4 r11.val hr11
  rw [List.all_eq_true] at g5; have g6 := g5 r12.val hr12
  rw [hnot_prop, Bool.or_false] at g6
  unfold check3x3x3Box2Nat at g6
  have hacc : ([1, 2, 3] : List ℕ).foldl
      (fun acc0 u0 ↦ ([1, 2, 3] : List ℕ).foldl
        (fun acc1 u1 ↦ ([1, 2, 3] : List ℕ).foldl
          (fun acc2 u2 ↦
            Nat.lor acc2 (Nat.mul
              (mY2D (dot3Mod5 (r00.val, r01.val, r02.val) u0 u1 u2))
              (mZ1D (dot3Mod5 (r10.val, r11.val, r12.val) u0 u1 u2)))) acc1) acc0) 0 =
      full25Mask := Nat.eq_of_beq_eq_true g6
  let tailSet : Finset (Fin k) :=
    (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).erase σ₂
  let q0_b : ZMod 5 := qMod5 (ψ σ₀)
  let q1_b : ZMod 5 := qMod5 (ψ σ₁)
  let q2_b : ZMod 5 := qMod5 (ψ σ₂)
  let off0 : ZMod 5 := if sc0 = 1 then -q0_b else 4 - q0_b
  let off1 : ZMod 5 := if sc1 = 1 then -q1_b else 4 - q1_b
  let off2 : ZMod 5 := if sc2 = 1 then -q2_b else 4 - q2_b
  let δ : Fin 2 → ZMod 5 := fun i ↦
    R i σ₀ * off0 + R i σ₁ * off1 + R i σ₂ * off2 + ∑ a ∈ tailSet, R i a
  let t0 : ZMod 5 := -(δ 0 + qMod5 (β 0))
  let t1 : ZMod 5 := if sr1 = 1 then -(δ 1 + qMod5 (β 1)) else (δ 1 + qMod5 (β 1)) - 4
  have htb : full25Mask.testBit (5 * t0.val + t1.val) = true :=
    full25Mask_bit_ok t0.val (ZMod.val_lt t0) t1.val (ZMod.val_lt t1)
  rw [← hacc] at htb
  rcases testBit_foldl3_or [1, 2, 3] [1, 2, 3] [1, 2, 3] _ _ htb with
    ⟨u0, hu0, u1, hu1, u2, hu2, hbit⟩
  change ((mY2D (dot3Mod5 (r00.val, r01.val, r02.val) u0 u1 u2)) *
    (mZ1D (dot3Mod5 (r10.val, r11.val, r12.val) u0 u1 u2))).testBit (5 * t0.val + t1.val) =
      true at hbit
  rw [zmod5_val_mod5_dot3 r00 r01 r02 u0 u1 u2,
    zmod5_val_mod5_dot3 r10 r11 r12 u0 u1 u2] at hbit
  let p0 : ZMod 5 := r00 * (u0 : ZMod 5) + r01 * (u1 : ZMod 5) + r02 * (u2 : ZMod 5)
  let p1 : ZMod 5 := r10 * (u0 : ZMod 5) + r11 * (u1 : ZMod 5) + r12 * (u2 : ZMod 5)
  rw [mask2D_bit_iff p0.val (ZMod.val_lt p0) p1.val (ZMod.val_lt p1)
    t0.val (ZMod.val_lt t0) t1.val (ZMod.val_lt t1), decide_eq_true_eq] at hbit
  have hg_row0 : isGood123 (p0 - t0) = true := isGood123_of_sub_mod p0 t0 ⟨hbit.1, hbit.2.1⟩
  have hg_row1 : isGood123 (p1 - t1) = true := isGood123_of_sub_mod p1 t1 ⟨hbit.2.2.1, hbit.2.2.2⟩
  clear hacc htb hbit hall g1 g2 g3 g4 g5 g6
  let v0 : ZMod 5 := sc0 * (u0 : ZMod 5) + off0
  let v1 : ZMod 5 := sc1 * (u1 : ZMod 5) + off1
  let v2 : ZMod 5 := sc2 * (u2 : ZMod 5) + off2
  refine ⟨pick3Vec σ₀ σ₁ σ₂ v0 v1 v2, ?_, ?_⟩
  · intro a
    by_cases ha0 : a = σ₀
    · rw [ha0, pick3Vec_0]; exact basis_sign_good hsc0 hu0 (ψ σ₀)
    · by_cases ha1 : a = σ₁
      · rw [ha1, pick3Vec_1 h01]; exact basis_sign_good hsc1 hu1 (ψ σ₁)
      · by_cases ha2 : a = σ₂
        · rw [ha2, pick3Vec_2 h02 h12]; exact basis_sign_good hsc2 hu2 (ψ σ₂)
        · rw [hψ_zero a ha0 ha1 ha2, zero_add, pick3Vec_other ha0 ha1 ha2]
          exact sixth_le_distInt_zmod5_div5 one_ne_zero_z5
  · intro i
    have hsum_y : (∑ a : Fin k, R i a * pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 a) =
        R i σ₀ * (sc0 * (u0 : ZMod 5)) + R i σ₁ * (sc1 * (u1 : ZMod 5)) +
          R i σ₂ * (sc2 * (u2 : ZMod 5)) + δ i := by
      rw [sum_mul_pick3Vec h01 h02 h12 (R i) v0 v1 v2]
      dsimp [v0, v1, v2, δ, tailSet]; ring
    apply sixth_le_distInt_of_isGood123 (β i)
    rw [hsum_y]
    rcases fin2_eq_cases i with rfl | rfl
    · have hp0_eq : R 0 σ₀ * (sc0 * (u0 : ZMod 5)) + R 0 σ₁ * (sc1 * (u1 : ZMod 5)) +
          R 0 σ₂ * (sc2 * (u2 : ZMod 5)) + δ 0 + qMod5 (β 0) = p0 - t0 := by
        dsimp [p0, r00, r01, r02, t0]; ring
      rw [hp0_eq]; exact hg_row0
    · rcases hsr1 with hsr1_1 | hsr1_4
      · have hp1_eq : R 1 σ₀ * (sc0 * (u0 : ZMod 5)) + R 1 σ₁ * (sc1 * (u1 : ZMod 5)) +
            R 1 σ₂ * (sc2 * (u2 : ZMod 5)) + δ 1 + qMod5 (β 1) = p1 - t1 := by
          dsimp [p1, r10, r11, r12, t1]; simp only [hsr1_1, ↓reduceIte]; ring
        rw [hp1_eq]; exact hg_row1
      · have hp1_eq : 4 - (R 1 σ₀ * (sc0 * (u0 : ZMod 5)) + R 1 σ₁ * (sc1 * (u1 : ZMod 5)) +
            R 1 σ₂ * (sc2 * (u2 : ZMod 5)) + δ 1 + qMod5 (β 1)) = p1 - t1 := by
          dsimp [p1, r10, r11, r12, t1]
          simp only [hsr1_4, four_ne_one_z5, ↓reduceIte]
          repeat rw [neg_eq_four_mul_z5]
          ring
        rw [← isGood123_four_sub, hp1_eq]
        exact hg_row1

/-! ### Section 3: `ZMod 5` Normalization Bridges and `s = 2` Solvers (Rank-`1` and Rank-`2`) -/

private lemma sign012_exists (a : ZMod 5) :
    ∃ s : ZMod 5, (s = 1 ∨ s = 4) ∧
      ((s * a).val = 0 ∨ (s * a).val = 1 ∨ (s * a).val = 2) := by
  rcases zmod5_eq_cases a with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨1, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨4, Or.inr rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨4, Or.inr rfl, Or.inr (Or.inl rfl)⟩

private lemma sign_norm_vec3_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      if a = 0 ∧ b = 0 ∧ c = 0 then true
      else ([1, 4] : List (ZMod 5)).any fun ε ↦
        decide (((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign62Nat)) = true := by
  decide

private lemma sign_norm_vec3_exists (a b c : ZMod 5) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∃ ε : ZMod 5, (ε = 1 ∨ ε = 4) ∧
      ((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign62Nat := by
  have hall := sign_norm_vec3_bool
  rw [List.all_eq_true] at hall; have h1 := hall a (mem_listZ5 a)
  rw [List.all_eq_true] at h1; have h2 := h1 b (mem_listZ5 b)
  rw [List.all_eq_true] at h2; have h3 := h2 c (mem_listZ5 c)
  simp only [h, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h3
  rcases h3 with ⟨ε, hε_mem, hmem⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hε_mem
  exact ⟨ε, hε_mem, hmem⟩

private lemma sign_norm_vec3_sign60_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      if b = 0 ∧ c = 0 then true
      else ([1, 4] : List (ZMod 5)).any fun ε ↦
        decide (((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign60Nat)) = true := by
  decide

private lemma sign_norm_vec3_sign60_exists (a b c : ZMod 5) (h : ¬ (b = 0 ∧ c = 0)) :
    ∃ ε : ZMod 5, (ε = 1 ∨ ε = 4) ∧
      ((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign60Nat := by
  have hall := sign_norm_vec3_sign60_bool
  rw [List.all_eq_true] at hall; have h1 := hall a (mem_listZ5 a)
  rw [List.all_eq_true] at h1; have h2 := h1 b (mem_listZ5 b)
  rw [List.all_eq_true] at h2; have h3 := h2 c (mem_listZ5 c)
  simp only [h, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h3
  rcases h3 with ⟨ε, hε_mem, hmem⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hε_mem
  exact ⟨ε, hε_mem, hmem⟩

private lemma eqVec3B_iff (u v : Vec3Nat) : eqVec3B u v = true ↔ u = v := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  unfold eqVec3B
  simp only [Bool.and_eq_true, Nat.beq_eq, Prod.mk.injEq]
  tauto

private lemma eqVec4B_iff (u v : Vec4Nat) : eqVec4B u v = true ↔ u = v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  unfold eqVec4B
  simp only [Bool.and_eq_true, Nat.beq_eq, Prod.mk.injEq]
  tauto

private lemma projLine3_eq_projLine3B :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      decide (projLine3 (a.val, b.val, c.val) = projLine3B (a.val, b.val, c.val))) = true := by
  decide

private lemma projLine3B_scalar_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      if a = 0 ∧ b = 0 ∧ c = 0 then true
      else listZ5.any fun s ↦
        decide (s ≠ 0) &&
          decide (projLine3B (a.val, b.val, c.val) =
            ((s * a).val, (s * b).val, (s * c).val))) = true := by
  decide

private lemma projLine3B_eq_imp_prop (u v : Fin 3 → ZMod 5)
    (hu : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0))
    (hv : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0))
    (heq : projLine3B ((u 0).val, (u 1).val, (u 2).val) =
      projLine3B ((v 0).val, (v 1).val, (v 2).val)) :
    ∃ μ : ZMod 5, μ ≠ 0 ∧ ∀ i : Fin 3, v i = μ * u i := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hget : ∀ w : Fin 3 → ZMod 5, ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0) →
      ∃ s : ZMod 5, s ≠ 0 ∧
        projLine3B ((w 0).val, (w 1).val, (w 2).val) =
          ((s * w 0).val, (s * w 1).val, (s * w 2).val) := by
    intro w hw
    have hall := projLine3B_scalar_bool
    rw [List.all_eq_true] at hall; have h1 := hall (w 0) (mem_listZ5 _)
    rw [List.all_eq_true] at h1; have h2 := h1 (w 1) (mem_listZ5 _)
    rw [List.all_eq_true] at h2; have h3 := h2 (w 2) (mem_listZ5 _)
    simp only [hw, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 with ⟨s, _, hsnz, hp⟩
    exact ⟨s, hsnz, hp⟩
  rcases hget u hu with ⟨su, hsu, hpu⟩
  rcases hget v hv with ⟨sv, hsv, hpv⟩
  rw [hpu, hpv] at heq
  have hinj : ∀ x y : ZMod 5, x.val = y.val → x = y := fun _ _ h ↦ ZMod.val_injective 5 h
  have h0 : sv * v 0 = su * u 0 := hinj _ _ (congrArg Prod.fst heq).symm
  have h1 : sv * v 1 = su * u 1 := hinj _ _ (congrArg (fun p ↦ p.2.1) heq).symm
  have h2 : sv * v 2 = su * u 2 := hinj _ _ (congrArg (fun p ↦ p.2.2) heq).symm
  refine ⟨sv⁻¹ * su, mul_ne_zero (inv_ne_zero hsv) hsu, fun i ↦ ?_⟩
  have hi : sv * v i = su * u i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  calc v i = sv⁻¹ * (sv * v i) := by rw [← mul_assoc, inv_mul_cancel₀ hsv, one_mul]
    _ = (sv⁻¹ * su) * u i := by rw [hi, mul_assoc]

private lemma projLine4B_scalar_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦ listZ5.all fun d ↦
      if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then true
      else listZ5.any fun s ↦
        decide (s ≠ 0) &&
          decide (projLine4B (a.val, b.val, c.val, d.val) =
            ((s * a).val, (s * b).val, (s * c).val, (s * d).val))) = true := by
  decide

private lemma projLine4B_eq_imp_prop (u v : Fin 4 → ZMod 5)
    (hu : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0))
    (hv : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0))
    (heq : projLine4B ((u 0).val, (u 1).val, (u 2).val, (u 3).val) =
      projLine4B ((v 0).val, (v 1).val, (v 2).val, (v 3).val)) :
    ∃ μ : ZMod 5, μ ≠ 0 ∧ ∀ i : Fin 4, v i = μ * u i := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hget : ∀ w : Fin 4 → ZMod 5, ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0) →
      ∃ s : ZMod 5, s ≠ 0 ∧
        projLine4B ((w 0).val, (w 1).val, (w 2).val, (w 3).val) =
          ((s * w 0).val, (s * w 1).val, (s * w 2).val, (s * w 3).val) := by
    intro w hw
    have hall := projLine4B_scalar_bool
    rw [List.all_eq_true] at hall; have h1 := hall (w 0) (mem_listZ5 _)
    rw [List.all_eq_true] at h1; have h2 := h1 (w 1) (mem_listZ5 _)
    rw [List.all_eq_true] at h2; have h3 := h2 (w 2) (mem_listZ5 _)
    rw [List.all_eq_true] at h3; have h4 := h3 (w 3) (mem_listZ5 _)
    simp only [hw, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h4
    rcases h4 with ⟨s, _, hsnz, hp⟩
    exact ⟨s, hsnz, hp⟩
  rcases hget u hu with ⟨su, hsu, hpu⟩
  rcases hget v hv with ⟨sv, hsv, hpv⟩
  rw [hpu, hpv] at heq
  have hinj : ∀ x y : ZMod 5, x.val = y.val → x = y := fun _ _ h ↦ ZMod.val_injective 5 h
  have h0 : sv * v 0 = su * u 0 := hinj _ _ (congrArg Prod.fst heq).symm
  have h1 : sv * v 1 = su * u 1 := hinj _ _ (congrArg (fun p ↦ p.2.1) heq).symm
  have h2 : sv * v 2 = su * u 2 := hinj _ _ (congrArg (fun p ↦ p.2.2.1) heq).symm
  have h3 : sv * v 3 = su * u 3 := hinj _ _ (congrArg (fun p ↦ p.2.2.2) heq).symm
  refine ⟨sv⁻¹ * su, mul_ne_zero (inv_ne_zero hsv) hsu, fun i ↦ ?_⟩
  have hi : sv * v i = su * u i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  calc v i = sv⁻¹ * (sv * v i) := by rw [← mul_assoc, inv_mul_cancel₀ hsv, one_mul]
    _ = (sv⁻¹ * su) * u i := by rw [hi, mul_assoc]

private lemma wt3_ge2_iff_two_nz (u : Fin 3 → ZMod 5) :
    2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun i ↦ u i ≠ 0)).card ↔
      ¬ ((u 0 = 0 ∧ u 1 = 0) ∨ (u 0 = 0 ∧ u 2 = 0) ∨ (u 1 = 0 ∧ u 2 = 0)) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> by_cases h2 : u 2 = 0 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]

private lemma wtVec3B_blt2_iff (a b c : ZMod 5) :
    Nat.blt (wtVec3B (a.val, b.val, c.val)) 2 = true ↔
      (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by
  revert a b c; decide

private lemma wtVec4B_blt2_iff (a b c d : ZMod 5) :
    Nat.blt (wtVec4B (a.val, b.val, c.val, d.val)) 2 = true ↔
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 0) ∨
      (a = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 0) := by
  revert a b c d; decide

private lemma fin3_third_nz (u : Fin 3 → ZMod 5)
    (hn2 : ¬ ((u 0 = 0 ∧ u 1 = 0) ∨ (u 0 = 0 ∧ u 2 = 0) ∨ (u 1 = 0 ∧ u 2 = 0)))
    {i j : Fin 3} (hij : i ≠ j) (hi : u i = 0) : u j ≠ 0 := by
  intro hj
  rcases fin3_eq_cases i with rfl | rfl | rfl <;>
    rcases fin3_eq_cases j with rfl | rfl | rfl <;> tauto

private lemma exists_other_two_fin3_eq (i₀ : Fin 3) :
    ∃ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
  revert i₀; decide

private lemma fin3_cases_of_perm {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (i : Fin 3) :
    i = i₀ ∨ i = i₁ ∨ i = i₂ := by
  revert i₀ i₁ i₂ h01 h02 h12 i; decide

private lemma exists_two_cols_no_zero_row_three {k : ℕ} (hk3 : 3 ≤ k)
    (σ₀ : Fin k) (R : Fin 3 → Fin k → ZMod 5)
    (hnz_row : ∀ i : Fin 3, ∃ a : Fin k, R i a ≠ 0)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun i ↦ R i a ≠ 0)).card) :
    ∃ σ₁ σ₂ : Fin k, σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
      ∀ i : Fin 3, R i σ₀ ≠ 0 ∨ R i σ₁ ≠ 0 ∨ R i σ₂ ≠ 0 := by
  have hnot2 : ¬ ((R 0 σ₀ = 0 ∧ R 1 σ₀ = 0) ∨ (R 0 σ₀ = 0 ∧ R 2 σ₀ = 0) ∨
      (R 1 σ₀ = 0 ∧ R 2 σ₀ = 0)) :=
    (wt3_ge2_iff_two_nz (fun i ↦ R i σ₀)).mp (hcol_wt σ₀)
  by_cases hall : ∀ i : Fin 3, R i σ₀ ≠ 0
  · have hc1 : 0 < ((Finset.univ : Finset (Fin k)).erase σ₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hc1 with ⟨σ₁, hσ₁⟩
    have h01 : σ₀ ≠ σ₁ := (Finset.mem_erase.mp hσ₁).1.symm
    have hc2 : 0 < (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).card := by
      rw [Finset.card_erase_of_mem hσ₁, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
        Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hc2 with ⟨σ₂, hσ₂⟩
    have h12 : σ₁ ≠ σ₂ := (Finset.mem_erase.mp hσ₂).1.symm
    have h02 : σ₀ ≠ σ₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂).2).1.symm
    exact ⟨σ₁, σ₂, h01, h02, h12, fun i ↦ Or.inl (hall i)⟩
  · rcases Classical.not_forall.mp hall with ⟨i₀, hi₀⟩
    have hi₀_0 : R i₀ σ₀ = 0 := Classical.not_not.mp hi₀
    rcases hnz_row i₀ with ⟨σ₁, hσ₁_nz⟩
    have h01 : σ₀ ≠ σ₁ := fun h ↦ hσ₁_nz (h ▸ hi₀_0)
    have hσ₁_mem : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
    have hc2 : 0 < (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).card := by
      rw [Finset.card_erase_of_mem hσ₁_mem, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
        Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hc2 with ⟨σ₂, hσ₂⟩
    have h12 : σ₁ ≠ σ₂ := (Finset.mem_erase.mp hσ₂).1.symm
    have h02 : σ₀ ≠ σ₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂).2).1.symm
    refine ⟨σ₁, σ₂, h01, h02, h12, fun i ↦ ?_⟩
    by_cases hii₀ : i = i₀
    · subst hii₀; exact Or.inr (Or.inl hσ₁_nz)
    · apply Or.inl
      intro h0
      fin_cases i <;> fin_cases i₀ <;> tauto

private lemma exists_third_col_no_zero_row_three {k : ℕ} (hk3 : 3 ≤ k)
    (σ₀ σ₁ : Fin k) (h01 : σ₀ ≠ σ₁) (R : Fin 3 → Fin k → ZMod 5)
    (hnz_row : ∀ i : Fin 3, ∃ a : Fin k, R i a ≠ 0)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun i ↦ R i a ≠ 0)).card) :
    ∃ σ₂ : Fin k, σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
      ∀ i : Fin 3, R i σ₂ ≠ 0 ∨ R i σ₀ ≠ 0 ∨ R i σ₁ ≠ 0 := by
  have hnot2 : ¬ ((R 0 σ₀ = 0 ∧ R 1 σ₀ = 0) ∨ (R 0 σ₀ = 0 ∧ R 2 σ₀ = 0) ∨
      (R 1 σ₀ = 0 ∧ R 2 σ₀ = 0)) :=
    (wt3_ge2_iff_two_nz (fun i ↦ R i σ₀)).mp (hcol_wt σ₀)
  by_cases hall : ∀ i : Fin 3, R i σ₀ ≠ 0 ∨ R i σ₁ ≠ 0
  · have hσ₁_mem : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
    have hc2 : 0 < (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).card := by
      rw [Finset.card_erase_of_mem hσ₁_mem, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
        Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hc2 with ⟨σ₂, hσ₂⟩
    have h12 : σ₁ ≠ σ₂ := (Finset.mem_erase.mp hσ₂).1.symm
    have h02 : σ₀ ≠ σ₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂).2).1.symm
    exact ⟨σ₂, h02, h12, fun i ↦ Or.inr (hall i)⟩
  · rcases Classical.not_forall.mp hall with ⟨i₀, hi₀⟩
    have hi₀_0 : R i₀ σ₀ = 0 := Classical.not_not.mp fun h ↦ hi₀ (Or.inl h)
    have hi₀_1 : R i₀ σ₁ = 0 := Classical.not_not.mp fun h ↦ hi₀ (Or.inr h)
    rcases hnz_row i₀ with ⟨σ₂, hσ₂_nz⟩
    have h02 : σ₀ ≠ σ₂ := fun h ↦ hσ₂_nz (h ▸ hi₀_0)
    have h12 : σ₁ ≠ σ₂ := fun h ↦ hσ₂_nz (h ▸ hi₀_1)
    refine ⟨σ₂, h02, h12, fun i ↦ ?_⟩
    by_cases hii₀ : i = i₀
    · subst hii₀; exact Or.inl hσ₂_nz
    · apply Or.inr; apply Or.inl
      intro h0
      fin_cases i <;> fin_cases i₀ <;> tauto

private lemma lift_check3x3CubeNat (v : Fin 3 → Fin 3 → ZMod 5)
    (hcube : check3x3CubeNat
      ((v 0 0).val, (v 0 1).val, (v 0 2).val)
      ((v 1 0).val, (v 1 1).val, (v 1 2).val)
      ((v 2 0).val, (v 2 1).val, (v 2 2).val) = true)
    (q_row : Fin 3 → ZMod 5) :
    ∃ (u0 : ℕ) (y1 y2 : ZMod 5),
      u0 ∈ ([1, 2, 3] : List ℕ) ∧ y1 ≠ 0 ∧ y2 ≠ 0 ∧
      ∀ m : Fin 3,
        isGood123 (v m 0 * (u0 : ZMod 5) + v m 1 * y1 + v m 2 * y2 + q_row m) = true := by
  unfold check3x3CubeNat at hcube
  rw [decide_eq_true_eq] at hcube
  let t : Fin 3 → ZMod 5 := fun m ↦ -(q_row m)
  have htb : full125Mask.testBit (25 * (t 0).val + 5 * (t 1).val + (t 2).val) = true :=
    full125Mask_bit_ok (t 0).val (ZMod.val_lt _) (t 1).val (ZMod.val_lt _)
      (t 2).val (ZMod.val_lt _)
  rw [← hcube] at htb
  rcases testBit_foldl3_or [1, 2, 3] [1, 2, 3, 4] [1, 2, 3, 4] _ _ htb with
    ⟨u0, hu0, u1, hu1, u2, hu2, hbit⟩
  change (mX3D (((v 0 0).val * u0 + (v 0 1).val * u1 + (v 0 2).val * u2) % 5) *
    mY2D (((v 1 0).val * u0 + (v 1 1).val * u1 + (v 1 2).val * u2) % 5) *
    mZ1D (((v 2 0).val * u0 + (v 2 1).val * u1 + (v 2 2).val * u2) % 5)).testBit
      (25 * (t 0).val + 5 * (t 1).val + (t 2).val) = true at hbit
  have hd : ∀ m : Fin 3,
      ((v m 0).val * u0 + (v m 1).val * u1 + (v m 2).val * u2) % 5 =
        (v m 0 * (u0 : ZMod 5) + v m 1 * (u1 : ZMod 5) + v m 2 * (u2 : ZMod 5)).val := by
    intro m
    exact zmod5_val_mod5_dot3 (v m 0) (v m 1) (v m 2) u0 u1 u2
  rw [hd 0, hd 1, hd 2] at hbit
  let p : Fin 3 → ZMod 5 := fun m ↦
    v m 0 * (u0 : ZMod 5) + v m 1 * (u1 : ZMod 5) + v m 2 * (u2 : ZMod 5)
  rw [mask3D_bit_iff (p 0).val (ZMod.val_lt _) (p 1).val (ZMod.val_lt _)
    (p 2).val (ZMod.val_lt _) (t 0).val (ZMod.val_lt _) (t 1).val (ZMod.val_lt _)
    (t 2).val (ZMod.val_lt _), decide_eq_true_eq] at hbit
  refine ⟨u0, (u1 : ZMod 5), (u2 : ZMod 5), hu0,
    zmod5_ne_zero_of_mem_1234 hu1, zmod5_ne_zero_of_mem_1234 hu2, fun m ↦ ?_⟩
  have hgm : isGood123 (p m - t m) = true := by
    rcases fin3_eq_cases m with rfl | rfl | rfl
    · exact isGood123_of_sub_mod (p 0) (t 0) ⟨hbit.1, hbit.2.1⟩
    · exact isGood123_of_sub_mod (p 1) (t 1) ⟨hbit.2.2.1, hbit.2.2.2.1⟩
    · exact isGood123_of_sub_mod (p 2) (t 2) ⟨hbit.2.2.2.2.1, hbit.2.2.2.2.2⟩
  simpa [p, t, sub_neg_eq_add] using hgm

private lemma not_two_eRow_of_hn2 {a0 a1 a2 b0 b1 b2 : ZMod 5}
    (ha : ¬ ((a0 = 0 ∧ a1 = 0) ∨ (a0 = 0 ∧ a2 = 0) ∨ (a1 = 0 ∧ a2 = 0))) :
    (if (a0 = 0 && b0 = 0) then 1 else 0) +
      (if (a1 = 0 && b1 = 0) then 1 else 0) +
      (if (a2 = 0 && b2 = 0) then 1 else 0) < 2 := by
  by_cases h0 : a0 = 0 ∧ b0 = 0 <;>
    by_cases h1 : a1 = 0 ∧ b1 = 0 <;>
    by_cases h2 : a2 = 0 ∧ b2 = 0
  · exact False.elim (ha (Or.inl ⟨h0.1, h1.1⟩))
  · exact False.elim (ha (Or.inl ⟨h0.1, h1.1⟩))
  · exact False.elim (ha (Or.inr (Or.inl ⟨h0.1, h2.1⟩)))
  · have f1 : (a1 = 0 && b1 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h1)
    have f2 : (a2 = 0 && b2 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h2)
    rw [f1, f2]; cases (decide (a0 = 0) && decide (b0 = 0)) <;> decide
  · exact False.elim (ha (Or.inr (Or.inr ⟨h1.1, h2.1⟩)))
  · have f0 : (a0 = 0 && b0 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h0)
    have f2 : (a2 = 0 && b2 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h2)
    rw [f0, f2]; cases (decide (a1 = 0) && decide (b1 = 0)) <;> decide
  · have f0 : (a0 = 0 && b0 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h0)
    have f1 : (a1 = 0 && b1 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h1)
    rw [f0, f1]; cases (decide (a2 = 0) && decide (b2 = 0)) <;> decide
  · have f0 : (a0 = 0 && b0 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h0)
    have f1 : (a1 = 0 && b1 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h1)
    have f2 : (a2 = 0 && b2 = 0) = false := Bool.eq_false_iff.mpr (by simpa using h2)
    rw [f0, f1, f2]; decide

private lemma isExc3x3_false_of_wt2_nonprop (v : Fin 3 → Fin 3 → ZMod 5)
    (hr_nz : ∀ m : Fin 3, ¬ (v m 0 = 0 ∧ v m 1 = 0 ∧ v m 2 = 0))
    (hcol_wt : ∀ b : Fin 3,
      2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun m ↦ v m b ≠ 0)).card)
    (hcol_nonprop : ∀ b1 b2 : Fin 3, b1 ≠ b2 →
      ¬ ∃ μ : ZMod 5, ∀ m : Fin 3, v m b2 = μ * v m b1) :
    isExc3x3
      ((v 0 0).val, (v 0 1).val, (v 0 2).val)
      ((v 1 0).val, (v 1 1).val, (v 1 2).val)
      ((v 2 0).val, (v 2 1).val, (v 2 2).val) = false := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hn2 : ∀ b : Fin 3,
      ¬ ((v 0 b = 0 ∧ v 1 b = 0) ∨ (v 0 b = 0 ∧ v 2 b = 0) ∨ (v 1 b = 0 ∧ v 2 b = 0)) :=
    fun b ↦ (wt3_ge2_iff_two_nz (fun m ↦ v m b)).mp (hcol_wt b)
  unfold isExc3x3
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, isE1Row, isE2Row, ZMod.val_eq_zero]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨h0, h1, _⟩; exact hn2 0 (Or.inl ⟨h0, h1⟩)
  · rintro ⟨h0, h1, _⟩; exact hn2 1 (Or.inl ⟨h0, h1⟩)
  · rintro ⟨h0, h1, _⟩; exact hn2 2 (Or.inl ⟨h0, h1⟩)
  · exact not_le_of_gt (not_two_eRow_of_hn2 (hn2 0))
  · exact not_le_of_gt (not_two_eRow_of_hn2 (hn2 0))
  · rintro ⟨hp10, hp20⟩
    have hpb : ∀ m : Fin 3,
        projLine3 ((v m 0).val, (v m 1).val, (v m 2).val) =
          projLine3B ((v m 0).val, (v m 1).val, (v m 2).val) := by
      intro m
      have h := projLine3_eq_projLine3B
      rw [List.all_eq_true] at h; have h1 := h (v m 0) (mem_listZ5 _)
      rw [List.all_eq_true] at h1; have h2 := h1 (v m 1) (mem_listZ5 _)
      rw [List.all_eq_true] at h2; have h3 := h2 (v m 2) (mem_listZ5 _)
      exact of_decide_eq_true h3
    rw [hpb 0, hpb 1] at hp10
    rw [hpb 0, hpb 2] at hp20
    rcases projLine3B_eq_imp_prop (v 0) (v 1) (hr_nz 0) (hr_nz 1) hp10.symm with ⟨μ1, _, hμ1⟩
    rcases projLine3B_eq_imp_prop (v 0) (v 2) (hr_nz 0) (hr_nz 2) hp20.symm with ⟨μ2, _, hμ2⟩
    have hex_b : ∃ b1 b2 : Fin 3, b1 ≠ b2 ∧ v 0 b1 ≠ 0 := by
      by_cases hb0 : v 0 0 ≠ 0
      · exact ⟨0, 1, by decide, hb0⟩
      · have hb0' : v 0 0 = 0 := Classical.not_not.mp hb0
        by_cases hb1 : v 0 1 ≠ 0
        · exact ⟨1, 0, by decide, hb1⟩
        · have hb1' : v 0 1 = 0 := Classical.not_not.mp hb1
          have hb2 : v 0 2 ≠ 0 := fun hb2' ↦ hr_nz 0 ⟨hb0', hb1', hb2'⟩
          exact ⟨2, 0, by decide, hb2⟩
    rcases hex_b with ⟨b1, b2, hb12, hv0b1⟩
    apply hcol_nonprop b1 b2 hb12
    refine ⟨v 0 b2 * (v 0 b1)⁻¹, fun m ↦ ?_⟩
    rcases fin3_eq_cases m with rfl | rfl | rfl
    · rw [mul_assoc, inv_mul_cancel₀ hv0b1, mul_one]
    · rw [hμ1 b1, hμ1 b2]
      calc μ1 * v 0 b2 = μ1 * (v 0 b2 * ((v 0 b1)⁻¹ * v 0 b1)) := by
            rw [inv_mul_cancel₀ hv0b1, mul_one]
        _ = v 0 b2 * (v 0 b1)⁻¹ * (μ1 * v 0 b1) := by ring
    · rw [hμ2 b1, hμ2 b2]
      calc μ2 * v 0 b2 = μ2 * (v 0 b2 * ((v 0 b1)⁻¹ * v 0 b1)) := by
            rw [inv_mul_cancel₀ hv0b1, mul_one]
        _ = v 0 b2 * (v 0 b1)⁻¹ * (μ2 * v 0 b1) := by ring

private lemma scaled_sub3x3_wt_nonprop {k : ℕ}
    (R : Fin 3 → Fin k → ZMod 5)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 3, R i b = μ * R i a)
    (ρ : Equiv.Perm (Fin 3)) (σ : Fin 3 → Fin k) (hσ_inj : Function.Injective σ)
    (ε : Fin 3 → ZMod 5) (hε : ∀ m : Fin 3, ε m ≠ 0)
    (sc : Fin 3 → ZMod 5) (hsc : ∀ b : Fin 3, sc b ≠ 0) :
    let v : Fin 3 → Fin 3 → ZMod 5 := fun m b ↦ ε m * (sc b * R (ρ m) (σ b))
    (∀ b : Fin 3, 2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun m ↦ v m b ≠ 0)).card) ∧
    (∀ b1 b2 : Fin 3, b1 ≠ b2 → ¬ ∃ μ : ZMod 5, ∀ m : Fin 3, v m b2 = μ * v m b1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro v
  refine ⟨?_, ?_⟩
  · intro b
    let S0 := (Finset.univ : Finset (Fin 3)).filter (fun i ↦ R i (σ b) ≠ 0)
    let S1 := (Finset.univ : Finset (Fin 3)).filter (fun m ↦ v m b ≠ 0)
    have himg : S0 = S1.image ρ := by
      ext i
      simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hnz
        refine ⟨ρ.symm i, ?_, ρ.apply_symm_apply i⟩
        dsimp [v]; rw [ρ.apply_symm_apply]
        exact mul_ne_zero (hε _) (mul_ne_zero (hsc b) hnz)
      · rintro ⟨m, hvm, rfl⟩
        intro h0; apply hvm; dsimp [v]; rw [h0, mul_zero, mul_zero]
    have hcard : S0.card = S1.card := by
      rw [himg, Finset.card_image_of_injective _ ρ.injective]
    rw [← hcard]; exact hcol_wt (σ b)
  · intro b1 b2 hb12 ⟨μ, hμ⟩
    apply hcol_nonprop (σ b1) (σ b2) (fun h ↦ hb12 (hσ_inj h))
    refine ⟨(sc b2)⁻¹ * μ * sc b1, fun i ↦ ?_⟩
    have hm := hμ (ρ.symm i)
    dsimp [v] at hm
    rw [ρ.apply_symm_apply] at hm
    have hm' : sc b2 * R i (σ b2) = μ * (sc b1 * R i (σ b1)) := by
      have : ε (ρ.symm i) * (sc b2 * R i (σ b2)) =
          ε (ρ.symm i) * (μ * (sc b1 * R i (σ b1))) := by linear_combination hm
      exact mul_left_cancel₀ (hε (ρ.symm i)) this
    calc R i (σ b2) = (sc b2)⁻¹ * (sc b2 * R i (σ b2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hsc b2), one_mul]
      _ = (sc b2)⁻¹ * (μ * (sc b1 * R i (σ b1))) := by rw [hm']
      _ = (sc b2)⁻¹ * μ * sc b1 * R i (σ b1) := by ring

/-- **`s = 2` Rank-`1` Shift Solver over `ZMod 5` (`c = 1`, All `k ≥ 3`)**:
when `ψ : Fin k → ℝ` is supported on a single coordinate `σ₀` (`∀ a ≠ σ₀, ψ a = 0`) and
`R : Fin 3 → Fin k → ZMod 5` (`k ≥ 3`) has no zero row, every column of weight `≥ 2`, and no two
columns proportional, there exists `y : Fin k → ZMod 5` making all `k` basis shifts and all `3`
`R`-row shifts at least `1 / 6` from `ℤ` at `c = 1`. -/
theorem exists_f5_shift_s2_rank1 {k : ℕ} (hk3 : 3 ≤ k)
    (σ₀ : Fin k) (ψ : Fin k → ℝ) (hψ_zero : ∀ a : Fin k, a ≠ σ₀ → ψ a = 0)
    (β : Fin 3 → ℝ) (R : Fin 3 → Fin k → ZMod 5)
    (hnz_row : ∀ i : Fin 3, ∃ a : Fin k, R i a ≠ 0)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 3, R i b = μ * R i a) :
    ∃ y : Fin k → ZMod 5,
      (∀ a : Fin k, (1 : ℝ) / 6 ≤ distInt (ψ a + ((y a).val : ℝ) / 5)) ∧
      (∀ i : Fin 3, (1 : ℝ) / 6 ≤ distInt (β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases exists_two_cols_no_zero_row_three hk3 σ₀ R hnz_row hcol_wt with
    ⟨σ₁, σ₂, h01, h02, h12, hno_zr⟩
  let tailSet : Finset (Fin k) :=
    (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).erase σ₂
  -- Case 1: Some row `i₀` vanishes on both `σ₁` and `σ₂` (`R i₀ σ₁ = 0 ∧ R i₀ σ₂ = 0`):
  by_cases hex_e0 : ∃ i₀ : Fin 3, R i₀ σ₁ = 0 ∧ R i₀ σ₂ = 0
  · rcases hex_e0 with ⟨i₀, hi₀1, hi₀2⟩
    have hi₀0 : R i₀ σ₀ ≠ 0 := by
      rcases hno_zr i₀ with h | h | h
      · exact h
      · exact False.elim (h hi₀1)
      · exact False.elim (h hi₀2)
    rcases exists_other_two_fin3_eq i₀ with ⟨i₁, i₂, h01_r, h02_r, h12_r⟩
    have hn2_1 := (wt3_ge2_iff_two_nz (fun i ↦ R i σ₁)).mp (hcol_wt σ₁)
    have hn2_2 := (wt3_ge2_iff_two_nz (fun i ↦ R i σ₂)).mp (hcol_wt σ₂)
    have hi₁_1 : R i₁ σ₁ ≠ 0 := fin3_third_nz (fun i ↦ R i σ₁) hn2_1 h01_r hi₀1
    have hi₂_1 : R i₂ σ₁ ≠ 0 := fin3_third_nz (fun i ↦ R i σ₁) hn2_1 h02_r hi₀1
    have hi₁_2 : R i₁ σ₂ ≠ 0 := fin3_third_nz (fun i ↦ R i σ₂) hn2_2 h01_r hi₀2
    have hi₂_2 : R i₂ σ₂ ≠ 0 := fin3_third_nz (fun i ↦ R i σ₂) hn2_2 h02_r hi₀2
    let t_sum (i : Fin 3) : ZMod 5 := ∑ a ∈ tailSet, R i a
    rcases zmod5_1d_pair_good (R i₀ σ₀) (qMod5 (ψ σ₀)) (t_sum i₀ + qMod5 (β i₀)) hi₀0 with
      ⟨y₀, hy₀_good, hi₀_good⟩
    rcases exists_f5_2x2_box_good (R i₁ σ₁) (R i₁ σ₂) (R i₂ σ₁) (R i₂ σ₂)
      (R i₁ σ₀ * y₀ + t_sum i₁ + qMod5 (β i₁))
      (R i₂ σ₀ * y₀ + t_sum i₂ + qMod5 (β i₂))
      (fun h ↦ hi₁_1 h.1) (fun h ↦ hi₂_1 h.1) (fun h ↦ hi₁_1 h.1) (fun h ↦ hi₁_2 h.1) with
      ⟨y₁, y₂, hy₁_nz, hy₂_nz, hi₁_good, hi₂_good⟩
    refine ⟨pick3Vec σ₀ σ₁ σ₂ y₀ y₁ y₂, ?_, ?_⟩
    · intro a
      by_cases ha0 : a = σ₀
      · rw [ha0, pick3Vec_0]; exact sixth_le_distInt_of_isGood123 (ψ σ₀) y₀ hy₀_good
      · rw [hψ_zero a ha0, zero_add]
        by_cases ha1 : a = σ₁
        · rw [ha1, pick3Vec_1 h01]; exact sixth_le_distInt_zmod5_div5 hy₁_nz
        · by_cases ha2 : a = σ₂
          · rw [ha2, pick3Vec_2 h02 h12]; exact sixth_le_distInt_zmod5_div5 hy₂_nz
          · rw [pick3Vec_other ha0 ha1 ha2]
            exact sixth_le_distInt_zmod5_div5 one_ne_zero_z5
    · intro i
      have hsum_y : (∑ a : Fin k, R i a * pick3Vec σ₀ σ₁ σ₂ y₀ y₁ y₂ a) =
          R i σ₀ * y₀ + R i σ₁ * y₁ + R i σ₂ * y₂ + t_sum i :=
        sum_mul_pick3Vec h01 h02 h12 (R i) y₀ y₁ y₂
      apply sixth_le_distInt_of_isGood123 (β i)
      rw [hsum_y]
      rcases fin3_cases_of_perm h01_r h02_r h12_r i with rfl | rfl | rfl
      · rw [hi₀1, hi₀2]; simpa [add_assoc] using hi₀_good
      · convert hi₁_good using 2; ring
      · convert hi₂_good using 2; ring
  -- Case 2: Every row `i : Fin 3` has `¬ (R i σ₁ = 0 ∧ R i σ₂ = 0)` (`sign60Nat` + `check3x3CubeNat`):
  · have hno_e0 : ∀ i : Fin 3, ¬ (R i σ₁ = 0 ∧ R i σ₂ = 0) :=
      fun i h ↦ hex_e0 ⟨i, h⟩
    have hex_i₀ : ∃ i₀ : Fin 3, R i₀ σ₁ ≠ 0 := by
      have hn2 := (wt3_ge2_iff_two_nz (fun i ↦ R i σ₁)).mp (hcol_wt σ₁)
      by_cases h0 : R 0 σ₁ ≠ 0
      · exact ⟨0, h0⟩
      · have h0' : R 0 σ₁ = 0 := Classical.not_not.mp h0
        refine ⟨1, fun h1' ↦ hn2 (Or.inl ⟨h0', h1'⟩)⟩
    rcases hex_i₀ with ⟨i₀, hi₀_1⟩
    let σ_fn : Fin 3 → Fin k := ![σ₀, σ₁, σ₂]
    have hσ_inj : Function.Injective σ_fn := inj_vec3 h01 h02 h12
    rcases sign012_exists (R i₀ σ₀) with ⟨sc0, hsc0, ha0_012⟩
    let sc1 : ZMod 5 := (R i₀ σ₁)⁻¹
    have hsc1_nz : sc1 ≠ 0 := inv_ne_zero hi₀_1
    -- Subcase 2a (`R i₀ σ₂ ≠ 0`, `f5_s1_caseA_ok_{0,1,2}`):
    -- Subcase 2b (`R i₀ σ₂ = 0`, `f5_s1_caseB_ok_{0,1,2}`):
    have hex_norm : ∃ (ρ : Equiv.Perm (Fin 3)) (sc2 : ZMod 5) (ε : Fin 3 → ZMod 5),
        sc2 ≠ 0 ∧ (∀ m : Fin 3, ε m = 1 ∨ ε m = 4) ∧
        check3x3CubeNat
          ((ε 0 * (sc0 * R (ρ 0) σ₀)).val, (ε 0 * (sc1 * R (ρ 0) σ₁)).val,
            (ε 0 * (sc2 * R (ρ 0) σ₂)).val)
          ((ε 1 * (sc0 * R (ρ 1) σ₀)).val, (ε 1 * (sc1 * R (ρ 1) σ₁)).val,
            (ε 1 * (sc2 * R (ρ 1) σ₂)).val)
          ((ε 2 * (sc0 * R (ρ 2) σ₀)).val, (ε 2 * (sc1 * R (ρ 2) σ₁)).val,
            (ε 2 * (sc2 * R (ρ 2) σ₂)).val) = true := by
      by_cases hi₀_2 : R i₀ σ₂ ≠ 0
      · let ρ0 : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
        let sc2 : ZMod 5 := (R i₀ σ₂)⁻¹
        have hsc2_nz : sc2 ≠ 0 := inv_ne_zero hi₀_2
        have hrow_ne0 : ∀ m : Fin 3,
            ¬ (sc1 * R (ρ0 m) σ₁ = 0 ∧ sc2 * R (ρ0 m) σ₂ = 0) := by
          intro m ⟨h1, h2⟩
          exact hno_e0 (ρ0 m)
            ⟨(mul_eq_zero.mp h1).resolve_left hsc1_nz, (mul_eq_zero.mp h2).resolve_left hsc2_nz⟩
        rcases sign_norm_vec3_sign60_exists (sc0 * R (ρ0 1) σ₀)
          (sc1 * R (ρ0 1) σ₁) (sc2 * R (ρ0 1) σ₂) (hrow_ne0 1) with ⟨e1, he1, hm1⟩
        rcases sign_norm_vec3_sign60_exists (sc0 * R (ρ0 2) σ₀)
          (sc1 * R (ρ0 2) σ₁) (sc2 * R (ρ0 2) σ₂) (hrow_ne0 2) with ⟨e2, he2, hm2⟩
        let r1N : Vec3Nat :=
          ((e1 * (sc0 * R (ρ0 1) σ₀)).val, (e1 * (sc1 * R (ρ0 1) σ₁)).val,
            (e1 * (sc2 * R (ρ0 1) σ₂)).val)
        let r2N : Vec3Nat :=
          ((e2 * (sc0 * R (ρ0 2) σ₀)).val, (e2 * (sc1 * R (ρ0 2) σ₁)).val,
            (e2 * (sc2 * R (ρ0 2) σ₂)).val)
        have hpair_ok :
            (if isExc3x3 ((sc0 * R i₀ σ₀).val, 1, 1) r1N r2N then true
              else check3x3CubeNat ((sc0 * R i₀ σ₀).val, 1, 1) r1N r2N) = true ∨
            (if isExc3x3 ((sc0 * R i₀ σ₀).val, 1, 1) r2N r1N then true
              else check3x3CubeNat ((sc0 * R i₀ σ₀).val, 1, 1) r2N r1N) = true := by
          rcases ha0_012 with ha0 | ha0 | ha0
          · rw [ha0]; exact of_allUnorderedPairsVec f5_s1_caseA_ok_0 hm1 hm2
          · rw [ha0]; exact of_allUnorderedPairsVec f5_s1_caseA_ok_1 hm1 hm2
          · rw [ha0]; exact of_allUnorderedPairsVec f5_s1_caseA_ok_2 hm1 hm2
        have hρ0_0 : ρ0 0 = i₀ := Equiv.swap_apply_left 0 i₀
        have hv0_1 : (1 * (sc1 * R (ρ0 0) σ₁)).val = 1 := by
          rw [hρ0_0, one_mul]; dsimp [sc1]; rw [inv_mul_cancel₀ hi₀_1]; rfl
        have hv0_2 : (1 * (sc2 * R (ρ0 0) σ₂)).val = 1 := by
          rw [hρ0_0, one_mul]; dsimp [sc2]; rw [inv_mul_cancel₀ hi₀_2]; rfl
        rcases hpair_ok with h12_ok | h21_ok
        · let ε : Fin 3 → ZMod 5 := ![1, e1, e2]
          have hε : ∀ m : Fin 3, ε m = 1 ∨ ε m = 4 := by
            intro m; fin_cases m
            · exact Or.inl rfl
            · exact he1
            · exact he2
          let sc_fn : Fin 3 → ZMod 5 := ![sc0, sc1, sc2]
          have hsc_nz : ∀ b : Fin 3, sc_fn b ≠ 0 := by
            intro b; fin_cases b
            · exact sign_ne_zero_z5 hsc0
            · exact hsc1_nz
            · exact hsc2_nz
          rcases scaled_sub3x3_wt_nonprop R hcol_wt hcol_nonprop ρ0 σ_fn hσ_inj
            ε (fun m ↦ sign_ne_zero_z5 (hε m)) sc_fn hsc_nz with ⟨hwt_v, hnp_v⟩
          have hr_nz_v : ∀ m : Fin 3,
              ¬ (ε m * (sc_fn 0 * R (ρ0 m) (σ_fn 0)) = 0 ∧
                 ε m * (sc_fn 1 * R (ρ0 m) (σ_fn 1)) = 0 ∧
                 ε m * (sc_fn 2 * R (ρ0 m) (σ_fn 2)) = 0) := by
            intro m ⟨z0, z1, z2⟩
            have h1 := (mul_eq_zero.mp z1).resolve_left (sign_ne_zero_z5 (hε m))
            have h2 := (mul_eq_zero.mp z2).resolve_left (sign_ne_zero_z5 (hε m))
            exact (hrow_ne0 m) ⟨h1, h2⟩
          have hexc_f := isExc3x3_false_of_wt2_nonprop _ hr_nz_v hwt_v hnp_v
          dsimp [ε, sc_fn, σ_fn] at hexc_f
          rw [hv0_1, hv0_2, hρ0_0, one_mul] at hexc_f
          change isExc3x3 ((sc0 * R i₀ σ₀).val, 1, 1) r1N r2N = false at hexc_f
          rw [hexc_f] at h12_ok
          simp only [Bool.false_eq_true, ↓reduceIte] at h12_ok
          refine ⟨ρ0, sc2, ε, hsc2_nz, hε, ?_⟩
          dsimp [ε]; rw [hv0_1, hv0_2, hρ0_0, one_mul]; exact h12_ok
        · let ρ1 : Equiv.Perm (Fin 3) := (Equiv.swap (1 : Fin 3) 2).trans ρ0
          let ε : Fin 3 → ZMod 5 := ![1, e2, e1]
          have hε : ∀ m : Fin 3, ε m = 1 ∨ ε m = 4 := by
            intro m; fin_cases m
            · exact Or.inl rfl
            · exact he2
            · exact he1
          let sc_fn : Fin 3 → ZMod 5 := ![sc0, sc1, sc2]
          have hsc_nz : ∀ b : Fin 3, sc_fn b ≠ 0 := by
            intro b; fin_cases b
            · exact sign_ne_zero_z5 hsc0
            · exact hsc1_nz
            · exact hsc2_nz
          rcases scaled_sub3x3_wt_nonprop R hcol_wt hcol_nonprop ρ1 σ_fn hσ_inj
            ε (fun m ↦ sign_ne_zero_z5 (hε m)) sc_fn hsc_nz with ⟨hwt_v, hnp_v⟩
          have hr_nz_v : ∀ m : Fin 3,
              ¬ (ε m * (sc_fn 0 * R (ρ1 m) (σ_fn 0)) = 0 ∧
                 ε m * (sc_fn 1 * R (ρ1 m) (σ_fn 1)) = 0 ∧
                 ε m * (sc_fn 2 * R (ρ1 m) (σ_fn 2)) = 0) := by
            intro m ⟨_, z1, z2⟩
            have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp z1).resolve_left
              (sign_ne_zero_z5 (hε m)))).resolve_left hsc1_nz
            have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp z2).resolve_left
              (sign_ne_zero_z5 (hε m)))).resolve_left hsc2_nz
            exact hno_e0 (ρ1 m) ⟨h1, h2⟩
          have hρ1_0 : ρ1 0 = i₀ := by dsimp [ρ1]; exact hρ0_0
          have hρ1_1 : ρ1 1 = ρ0 2 := rfl
          have hρ1_2 : ρ1 2 = ρ0 1 := rfl
          have hexc_f := isExc3x3_false_of_wt2_nonprop _ hr_nz_v hwt_v hnp_v
          dsimp [ε, sc_fn, σ_fn] at hexc_f
          rw [hρ1_0, hρ1_1, hρ1_2] at hexc_f
          have hv1 : (1 * (sc1 * R i₀ σ₁)).val = 1 := by
            rw [one_mul]; dsimp [sc1]; rw [inv_mul_cancel₀ hi₀_1]; rfl
          have hv2 : (1 * (sc2 * R i₀ σ₂)).val = 1 := by
            rw [one_mul]; dsimp [sc2]; rw [inv_mul_cancel₀ hi₀_2]; rfl
          rw [hv1, hv2, one_mul] at hexc_f
          change isExc3x3 ((sc0 * R i₀ σ₀).val, 1, 1) r2N r1N = false at hexc_f
          rw [hexc_f] at h21_ok
          simp only [Bool.false_eq_true, ↓reduceIte] at h21_ok
          refine ⟨ρ1, sc2, ε, hsc2_nz, hε, ?_⟩
          dsimp [ε]; rw [hρ1_0, hρ1_1, hρ1_2, hv1, hv2, one_mul]; exact h21_ok
      · -- Subcase 2b: `R i₀ σ₂ = 0`; since `wt(c_{σ₂}) ≥ 2`, `R (ρ0 1) σ₂ ≠ 0`:
        have hi₀_2_0 : R i₀ σ₂ = 0 := Classical.not_not.mp hi₀_2
        let ρ0 : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
        have hρ0_0 : ρ0 0 = i₀ := Equiv.swap_apply_left 0 i₀
        have hρ0_1_ne : ρ0 1 ≠ i₀ := fun h ↦ by
          have := ρ0.injective (h.trans hρ0_0.symm)
          exact absurd this (by decide)
        have hn2_2 := (wt3_ge2_iff_two_nz (fun i ↦ R i σ₂)).mp (hcol_wt σ₂)
        have hρ1_2_nz : R (ρ0 1) σ₂ ≠ 0 :=
          fin3_third_nz (fun i ↦ R i σ₂) hn2_2 hρ0_1_ne.symm hi₀_2_0
        let sc2 : ZMod 5 := (R (ρ0 1) σ₂)⁻¹
        have hsc2_nz : sc2 ≠ 0 := inv_ne_zero hρ1_2_nz
        have hrow2_ne0 : ¬ (sc1 * R (ρ0 2) σ₁ = 0 ∧ sc2 * R (ρ0 2) σ₂ = 0) := by
          rintro ⟨h1, h2⟩
          exact hno_e0 (ρ0 2)
            ⟨(mul_eq_zero.mp h1).resolve_left hsc1_nz, (mul_eq_zero.mp h2).resolve_left hsc2_nz⟩
        rcases sign_norm_vec3_sign60_exists (sc0 * R (ρ0 2) σ₀)
          (sc1 * R (ρ0 2) σ₁) (sc2 * R (ρ0 2) σ₂) hrow2_ne0 with ⟨e2, he2, hm2⟩
        let a1 : ZMod 5 := sc0 * R (ρ0 1) σ₀
        let b1 : ZMod 5 := sc1 * R (ρ0 1) σ₁
        let r2N : Vec3Nat :=
          ((e2 * (sc0 * R (ρ0 2) σ₀)).val, (e2 * (sc1 * R (ρ0 2) σ₁)).val,
            (e2 * (sc2 * R (ρ0 2) σ₂)).val)
        have hB_ok :
            (if isExc3x3 ((sc0 * R i₀ σ₀).val, 1, 0) (a1.val, b1.val, 1) r2N then true
              else check3x3CubeNat ((sc0 * R i₀ σ₀).val, 1, 0) (a1.val, b1.val, 1) r2N) = true := by
          have hb_all : ∀ a0_val : ℕ,
              (([0, 1, 2, 3, 4] : List ℕ).all fun x1 ↦
                ([0, 1, 2, 3, 4] : List ℕ).all fun y1 ↦
                  sign60Nat.all fun r2 ↦
                    if isExc3x3 (a0_val, 1, 0) (x1, y1, 1) r2 then true
                    else check3x3CubeNat (a0_val, 1, 0) (x1, y1, 1) r2) = true →
              (if isExc3x3 (a0_val, 1, 0) (a1.val, b1.val, 1) r2N then true
                else check3x3CubeNat (a0_val, 1, 0) (a1.val, b1.val, 1) r2N) = true := by
            intro a0_val h
            rw [List.all_eq_true] at h; have h1 := h a1.val (mem_list5_val a1)
            rw [List.all_eq_true] at h1; have h2 := h1 b1.val (mem_list5_val b1)
            rw [List.all_eq_true] at h2; exact h2 r2N hm2
          rcases ha0_012 with ha0 | ha0 | ha0
          · rw [ha0]; exact hb_all 0 f5_s1_caseB_ok_0
          · rw [ha0]; exact hb_all 1 f5_s1_caseB_ok_1
          · rw [ha0]; exact hb_all 2 f5_s1_caseB_ok_2
        let ε : Fin 3 → ZMod 5 := ![1, 1, e2]
        have hε : ∀ m : Fin 3, ε m = 1 ∨ ε m = 4 := by
          intro m; fin_cases m
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact he2
        let sc_fn : Fin 3 → ZMod 5 := ![sc0, sc1, sc2]
        have hsc_nz : ∀ b : Fin 3, sc_fn b ≠ 0 := by
          intro b; fin_cases b
          · exact sign_ne_zero_z5 hsc0
          · exact hsc1_nz
          · exact hsc2_nz
        rcases scaled_sub3x3_wt_nonprop R hcol_wt hcol_nonprop ρ0 σ_fn hσ_inj
          ε (fun m ↦ sign_ne_zero_z5 (hε m)) sc_fn hsc_nz with ⟨hwt_v, hnp_v⟩
        have hr_nz_v : ∀ m : Fin 3,
            ¬ (ε m * (sc_fn 0 * R (ρ0 m) (σ_fn 0)) = 0 ∧
               ε m * (sc_fn 1 * R (ρ0 m) (σ_fn 1)) = 0 ∧
               ε m * (sc_fn 2 * R (ρ0 m) (σ_fn 2)) = 0) := by
          intro m ⟨_, z1, z2⟩
          have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp z1).resolve_left
            (sign_ne_zero_z5 (hε m)))).resolve_left hsc1_nz
          have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp z2).resolve_left
            (sign_ne_zero_z5 (hε m)))).resolve_left hsc2_nz
          exact hno_e0 (ρ0 m) ⟨h1, h2⟩
        have hexc_f := isExc3x3_false_of_wt2_nonprop _ hr_nz_v hwt_v hnp_v
        dsimp [ε, sc_fn, σ_fn] at hexc_f
        have hv0_1 : (1 * (sc1 * R (ρ0 0) σ₁)).val = 1 := by
          rw [hρ0_0, one_mul]; dsimp [sc1]; rw [inv_mul_cancel₀ hi₀_1]; rfl
        have hv0_2 : (1 * (sc2 * R (ρ0 0) σ₂)).val = 0 := by
          rw [hρ0_0, hi₀_2_0, mul_zero, mul_zero]; rfl
        have hv1_2 : (1 * (sc2 * R (ρ0 1) σ₂)).val = 1 := by
          rw [one_mul]; dsimp [sc2]; rw [inv_mul_cancel₀ hρ1_2_nz]; rfl
        rw [hv0_1, hv0_2, hv1_2, hρ0_0, one_mul, one_mul, one_mul] at hexc_f
        change isExc3x3 ((sc0 * R i₀ σ₀).val, 1, 0) (a1.val, b1.val, 1) r2N = false at hexc_f
        rw [hexc_f] at hB_ok
        simp only [Bool.false_eq_true, ↓reduceIte] at hB_ok
        refine ⟨ρ0, sc2, ε, hsc2_nz, hε, ?_⟩
        dsimp [ε]; rw [hv0_1, hv0_2, hv1_2, hρ0_0, one_mul, one_mul, one_mul]; exact hB_ok
    rcases hex_norm with ⟨ρ, sc2, ε, hsc2_nz, hε, hcube_ok⟩
    let v : Fin 3 → Fin 3 → ZMod 5 := fun m b ↦
      ε m * ((![sc0, sc1, sc2] : Fin 3 → ZMod 5) b * R (ρ m) (σ_fn b))
    let q0_b : ZMod 5 := qMod5 (ψ σ₀)
    let off0 : ZMod 5 := if sc0 = 1 then -q0_b else 4 - q0_b
    let δ : Fin 3 → ZMod 5 := fun i ↦ R i σ₀ * off0 + ∑ a ∈ tailSet, R i a
    let q_row : Fin 3 → ZMod 5 := fun m ↦
      if ε m = 1 then δ (ρ m) + qMod5 (β (ρ m))
      else 4 - (δ (ρ m) + qMod5 (β (ρ m)))
    rcases lift_check3x3CubeNat v hcube_ok q_row with
      ⟨u0, y1_raw, y2_raw, hu0, hy1_nz, hy2_nz, hrows_good⟩
    let v0 : ZMod 5 := sc0 * (u0 : ZMod 5) + off0
    let v1 : ZMod 5 := sc1 * y1_raw
    let v2 : ZMod 5 := sc2 * y2_raw
    refine ⟨pick3Vec σ₀ σ₁ σ₂ v0 v1 v2, ?_, ?_⟩
    · intro a
      by_cases ha0 : a = σ₀
      · rw [ha0, pick3Vec_0]; exact basis_sign_good hsc0 hu0 (ψ σ₀)
      · rw [hψ_zero a ha0, zero_add]
        by_cases ha1 : a = σ₁
        · rw [ha1, pick3Vec_1 h01]; exact sixth_le_distInt_zmod5_div5 (mul_ne_zero hsc1_nz hy1_nz)
        · by_cases ha2 : a = σ₂
          · rw [ha2, pick3Vec_2 h02 h12]
            exact sixth_le_distInt_zmod5_div5 (mul_ne_zero hsc2_nz hy2_nz)
          · rw [pick3Vec_other ha0 ha1 ha2]
            exact sixth_le_distInt_zmod5_div5 one_ne_zero_z5
    · intro i
      let m : Fin 3 := ρ.symm i
      have hρm : ρ m = i := ρ.apply_symm_apply i
      have hgm := hrows_good m
      have hsum_y : (∑ a : Fin k, R i a * pick3Vec σ₀ σ₁ σ₂ v0 v1 v2 a) =
          R i σ₀ * (sc0 * (u0 : ZMod 5)) + R i σ₁ * (sc1 * y1_raw) +
            R i σ₂ * (sc2 * y2_raw) + δ i := by
        rw [sum_mul_pick3Vec h01 h02 h12 (R i) v0 v1 v2]
        dsimp [v0, v1, v2, δ, tailSet]; ring
      apply sixth_le_distInt_of_isGood123 (β i)
      rw [hsum_y]
      dsimp [v, σ_fn, q_row] at hgm
      rw [hρm] at hgm
      rcases hε m with hm1 | hm4
      · simp only [hm1, ↓reduceIte, one_mul] at hgm
        convert hgm using 2; ring
      · simp only [hm4, four_ne_one_z5, ↓reduceIte] at hgm
        rw [← isGood123_four_sub]
        convert hgm using 2
        repeat rw [neg_eq_four_mul_z5]
        ring


/-! ### Section 3 (cont.): `s = 2` Rank-`2` Shift-Scale Solver (`4 × 3 × 3`, `c ∈ {1..5}`) -/

private def perm3Rot2 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma isExcS2B_false_of_wt2_nonprop (v : Fin 3 → Fin 3 → ZMod 5)
    (hcol_wt : ∀ b : Fin 3,
      2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun m ↦ v m b ≠ 0)).card)
    (hcol_nonprop : ∀ b1 b2 : Fin 3, b1 ≠ b2 →
      ¬ ∃ μ : ZMod 5, ∀ m : Fin 3, v m b2 = μ * v m b1) :
    isExcS2B
      ((v 0 0).val, (v 0 1).val, (v 0 2).val)
      ((v 1 0).val, (v 1 1).val, (v 1 2).val)
      ((v 2 0).val, (v 2 1).val, (v 2 2).val) = false := by
  have hn2 : ∀ b : Fin 3,
      ¬ ((v 0 b = 0 ∧ v 1 b = 0) ∨ (v 0 b = 0 ∧ v 2 b = 0) ∨ (v 1 b = 0 ∧ v 2 b = 0)) :=
    fun b ↦ (wt3_ge2_iff_two_nz (fun m ↦ v m b)).mp (hcol_wt b)
  have hcnz : ∀ b : Fin 3, ¬ (v 0 b = 0 ∧ v 1 b = 0 ∧ v 2 b = 0) :=
    fun b ⟨h0, h1, _⟩ ↦ hn2 b (Or.inl ⟨h0, h1⟩)
  have hblt : ∀ b : Fin 3,
      Nat.blt (wtVec3B ((v 0 b).val, (v 1 b).val, (v 2 b).val)) 2 = false := by
    intro b
    apply Bool.eq_false_iff.mpr
    intro htrue
    exact hn2 b ((wtVec3B_blt2_iff (v 0 b) (v 1 b) (v 2 b)).mp htrue)
  have hpeq : ∀ b1 b2 : Fin 3, b1 ≠ b2 →
      eqVec3B (projLine3B ((v 0 b1).val, (v 1 b1).val, (v 2 b1).val))
        (projLine3B ((v 0 b2).val, (v 1 b2).val, (v 2 b2).val)) = false := by
    intro b1 b2 hb12
    apply Bool.eq_false_iff.mpr
    intro htrue
    have heq := (eqVec3B_iff _ _).mp htrue
    rcases projLine3B_eq_imp_prop (fun m ↦ v m b1) (fun m ↦ v m b2)
      (hcnz b1) (hcnz b2) heq with ⟨μ, _, hμ⟩
    exact hcol_nonprop b1 b2 hb12 ⟨μ, hμ⟩
  unfold isExcS2B
  dsimp only
  rw [hblt 0, hblt 1, hblt 2]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [hpeq 0 1 (by decide), hpeq 0 2 (by decide), hpeq 1 2 (by decide)]
  rfl

private lemma lift_checkS2First4B (v : Fin 3 → Fin 3 → ZMod 5)
    (hchk : checkS2First4B
      ((v 0 0).val, (v 0 1).val, (v 0 2).val)
      ((v 1 0).val, (v 1 1).val, (v 1 2).val)
      ((v 2 0).val, (v 2 1).val, (v 2 2).val) = true)
    (t0 q1 q2 : ZMod 5) :
    ∃ (x0 : ZMod 5) (u1 u2 : ℕ),
      x0 ≠ 0 ∧ u1 ∈ ([1, 2, 3] : List ℕ) ∧ u2 ∈ ([1, 2, 3] : List ℕ) ∧
      (v 0 0 * x0 + v 0 1 * (u1 : ZMod 5) + v 0 2 * (u2 : ZMod 5)) ≠ t0 ∧
      isGood123 (v 1 0 * x0 + v 1 1 * (u1 : ZMod 5) + v 1 2 * (u2 : ZMod 5) + q1) = true ∧
      isGood123 (v 2 0 * x0 + v 2 1 * (u1 : ZMod 5) + v 2 2 * (u2 : ZMod 5) + q2) = true := by
  unfold checkS2First4B at hchk
  have hacc := Nat.eq_of_beq_eq_true hchk
  let t1 : ZMod 5 := -q1
  let t2 : ZMod 5 := -q2
  have htb : full125Mask.testBit (25 * t0.val + (5 * t1.val + t2.val)) = true := by
    have h := full125Mask_bit_ok t0.val (ZMod.val_lt t0) t1.val (ZMod.val_lt t1)
      t2.val (ZMod.val_lt t2)
    rwa [Nat.add_assoc] at h
  rw [← hacc] at htb
  rcases testBit_foldl3_or [1, 2, 3, 4] [1, 2, 3] [1, 2, 3] _ _ htb with
    ⟨u0, hu0, u1, hu1, u2, hu2, hbit⟩
  change (m4_3D (dot3Mod5 ((v 0 0).val, (v 0 1).val, (v 0 2).val) u0 u1 u2) *
    (mY2D (dot3Mod5 ((v 1 0).val, (v 1 1).val, (v 1 2).val) u0 u1 u2) *
     mZ1D (dot3Mod5 ((v 2 0).val, (v 2 1).val, (v 2 2).val) u0 u1 u2))).testBit
      (25 * t0.val + (5 * t1.val + t2.val)) = true at hbit
  rw [zmod5_val_mod5_dot3 (v 0 0) (v 0 1) (v 0 2) u0 u1 u2,
    zmod5_val_mod5_dot3 (v 1 0) (v 1 1) (v 1 2) u0 u1 u2,
    zmod5_val_mod5_dot3 (v 2 0) (v 2 1) (v 2 2) u0 u1 u2] at hbit
  let p : Fin 3 → ZMod 5 := fun m ↦
    v m 0 * (u0 : ZMod 5) + v m 1 * (u1 : ZMod 5) + v m 2 * (u2 : ZMod 5)
  rw [mask3D_433_bit_iff (ZMod.val_lt (p 0)) (ZMod.val_lt (p 1))
    (ZMod.val_lt (p 2)) (ZMod.val_lt t0) (ZMod.val_lt t1)
    (ZMod.val_lt t2), Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbit
  refine ⟨(u0 : ZMod 5), u1, u2, zmod5_ne_zero_of_mem_1234 hu0, hu1, hu2,
    ne_of_sub_mod_ne_zero (p 0) t0 hbit.1, ?_, ?_⟩
  · have hg1 := isGood123_of_sub_mod (p 1) t1 ⟨hbit.2.1, hbit.2.2.1⟩
    simpa [p, t1, sub_neg_eq_add] using hg1
  · have hg2 := isGood123_of_sub_mod (p 2) t2 ⟨hbit.2.2.2.1, hbit.2.2.2.2⟩
    simpa [p, t2, sub_neg_eq_add] using hg2

private lemma sign_mul_mem_14 {s1 s2 : ZMod 5}
    (h1 : s1 = 1 ∨ s1 = 4) (h2 : s2 = 1 ∨ s2 = 4) :
    s1 * s2 = 1 ∨ s1 * s2 = 4 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

/-- **`s = 2` Rank-`2` Shift-Scale Solver over `ZMod 5` (`c ∈ {1..5}`, All `k ≥ 3`)**:
when `ψ : Fin k → ℝ` is supported on two distinct coordinates `{σ₀, σ₁}` and
`R : Fin 3 → Fin k → ZMod 5` (`k ≥ 3`) has no zero row, every column of weight `≥ 2`, and no two
columns proportional, there exist `c ∈ {1, 2, 3, 4, 5}` and `y : Fin k → ZMod 5` making all `k`
scaled basis shifts and all `3` scaled `R`-row shifts at least `1 / 6` from `ℤ`. -/
theorem exists_f5_shift_scale_s2_rank2 {k : ℕ} (hk3 : 3 ≤ k)
    (σ₀ σ₁ : Fin k) (h01 : σ₀ ≠ σ₁)
    (ψ : Fin k → ℝ) (hψ_zero : ∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → ψ a = 0)
    (β : Fin 3 → ℝ) (R : Fin 3 → Fin k → ZMod 5)
    (hnz_row : ∀ i : Fin 3, ∃ a : Fin k, R i a ≠ 0)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 3, R i b = μ * R i a) :
    ∃ (c : ℕ) (y : Fin k → ZMod 5),
      1 ≤ c ∧ c ≤ 5 ∧
      (∀ a : Fin k, (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * ψ a + ((y a).val : ℝ) / 5)) ∧
      (∀ i : Fin 3,
        (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases exists_third_col_no_zero_row_three hk3 σ₀ σ₁ h01 R hnz_row hcol_wt with
    ⟨σ₂, h02, h12, hno_zr⟩
  have hex_i₀ : ∃ i₀ : Fin 3, R i₀ σ₂ ≠ 0 := by
    have hn2 := (wt3_ge2_iff_two_nz (fun i ↦ R i σ₂)).mp (hcol_wt σ₂)
    by_cases h0 : R 0 σ₂ ≠ 0
    · exact ⟨0, h0⟩
    · have h0' : R 0 σ₂ = 0 := Classical.not_not.mp h0
      exact ⟨1, fun h1' ↦ hn2 (Or.inl ⟨h0', h1'⟩)⟩
  rcases hex_i₀ with ⟨i₀, hi₀_2⟩
  let sc0 : ZMod 5 := (R i₀ σ₂)⁻¹
  have hsc0_nz : sc0 ≠ 0 := inv_ne_zero hi₀_2
  rcases sign012_exists (R i₀ σ₀) with ⟨sa, hsa, ha_012⟩
  rcases sign012_exists (R i₀ σ₁) with ⟨sb, hsb, hb_012⟩
  -- Order `(τ₁, τ₂)` among `(σ₀, σ₁)` so `(sc1 * R i₀ τ₁).val ≤ (sc2 * R i₀ τ₂).val`:
  have hex_ord : ∃ (τ₁ τ₂ : Fin k) (sc1 sc2 : ZMod 5),
      σ₂ ≠ τ₁ ∧ σ₂ ≠ τ₂ ∧ τ₁ ≠ τ₂ ∧
      (∀ a : Fin k, a ≠ τ₁ → a ≠ τ₂ → ψ a = 0) ∧
      (sc1 = 1 ∨ sc1 = 4) ∧ (sc2 = 1 ∨ sc2 = 4) ∧
      ((sc1 * R i₀ τ₁).val = 0 ∨ (sc1 * R i₀ τ₁).val = 1 ∨ (sc1 * R i₀ τ₁).val = 2) ∧
      ((sc2 * R i₀ τ₂).val = 0 ∨ (sc2 * R i₀ τ₂).val = 1 ∨ (sc2 * R i₀ τ₂).val = 2) ∧
      (sc1 * R i₀ τ₁).val ≤ (sc2 * R i₀ τ₂).val ∧
      (∀ i : Fin 3, R i σ₂ ≠ 0 ∨ R i τ₁ ≠ 0 ∨ R i τ₂ ≠ 0) := by
    by_cases hle : (sa * R i₀ σ₀).val ≤ (sb * R i₀ σ₁).val
    · exact ⟨σ₀, σ₁, sa, sb, h02.symm, h12.symm, h01, hψ_zero, hsa, hsb,
        ha_012, hb_012, hle, hno_zr⟩
    · refine ⟨σ₁, σ₀, sb, sa, h12.symm, h02.symm, h01.symm,
        fun a ha1 ha0 ↦ hψ_zero a ha0 ha1, hsb, hsa, hb_012, ha_012, by omega, fun i ↦ ?_⟩
      rcases hno_zr i with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  rcases hex_ord with
    ⟨τ₁, τ₂, sc1, sc2, h21, h22, h12_t, hψ_t, hsc1, hsc2, hb0_012, hc0_012, hbc_le, hno_zr_t⟩
  let σ_fn : Fin 3 → Fin k := ![σ₂, τ₁, τ₂]
  have hσ_inj : Function.Injective σ_fn := inj_vec3 h21 h22 h12_t
  let sc_fn : Fin 3 → ZMod 5 := ![sc0, sc1, sc2]
  have hsc_nz : ∀ b : Fin 3, sc_fn b ≠ 0 := by
    intro b; fin_cases b
    · exact hsc0_nz
    · exact sign_ne_zero_z5 hsc1
    · exact sign_ne_zero_z5 hsc2
  let ρ_init : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  have hρ_init_0 : ρ_init 0 = i₀ := Equiv.swap_apply_left 0 i₀
  have hrow_nz : ∀ m : Fin 3,
      ¬ (sc0 * R (ρ_init m) σ₂ = 0 ∧ sc1 * R (ρ_init m) τ₁ = 0 ∧ sc2 * R (ρ_init m) τ₂ = 0) := by
    intro m ⟨z0, z1, z2⟩
    rcases hno_zr_t (ρ_init m) with h | h | h
    · exact h ((mul_eq_zero.mp z0).resolve_left hsc0_nz)
    · exact h ((mul_eq_zero.mp z1).resolve_left (sign_ne_zero_z5 hsc1))
    · exact h ((mul_eq_zero.mp z2).resolve_left (sign_ne_zero_z5 hsc2))
  rcases sign_norm_vec3_exists _ _ _ (hrow_nz 1) with ⟨e1, he1, hm1⟩
  rcases sign_norm_vec3_exists _ _ _ (hrow_nz 2) with ⟨e2, he2, hm2⟩
  let b0 : ℕ := (sc1 * R i₀ τ₁).val
  let c0 : ℕ := (sc2 * R i₀ τ₂).val
  have hs2_all : allUnorderedPairsVec (s2PairPred b0 c0) sign62Nat = true := by
    dsimp [b0, c0] at hb0_012 hc0_012 hbc_le ⊢
    rcases hb0_012 with hb | hb | hb <;> rcases hc0_012 with hc | hc | hc <;>
      rw [hb, hc] at hbc_le ⊢
    · exact f5_s2_ok_00
    · exact f5_s2_ok_01
    · exact f5_s2_ok_02
    · omega
    · exact f5_s2_ok_11
    · exact f5_s2_ok_12
    · omega
    · omega
    · exact f5_s2_ok_22
  have hex_any : ∃ (ρ1 : Equiv.Perm (Fin 3)) (ε1 : Fin 3 → ZMod 5),
      (∀ m : Fin 3, ε1 m = 1 ∨ ε1 m = 4) ∧
      checkS2Any4B
        ((ε1 0 * (sc0 * R (ρ1 0) σ₂)).val, (ε1 0 * (sc1 * R (ρ1 0) τ₁)).val,
          (ε1 0 * (sc2 * R (ρ1 0) τ₂)).val)
        ((ε1 1 * (sc0 * R (ρ1 1) σ₂)).val, (ε1 1 * (sc1 * R (ρ1 1) τ₁)).val,
          (ε1 1 * (sc2 * R (ρ1 1) τ₂)).val)
        ((ε1 2 * (sc0 * R (ρ1 2) σ₂)).val, (ε1 2 * (sc1 * R (ρ1 2) τ₁)).val,
          (ε1 2 * (sc2 * R (ρ1 2) τ₂)).val) = true := by
    have hv0_0 : (1 * (sc0 * R (ρ_init 0) σ₂)).val = 1 := by
      rw [hρ_init_0, one_mul]; dsimp [sc0]; rw [inv_mul_cancel₀ hi₀_2]; rfl
    rcases of_allUnorderedPairsVec hs2_all hm1 hm2 with hp12 | hp21
    · let ε1 : Fin 3 → ZMod 5 := ![1, e1, e2]
      have hε1 : ∀ m : Fin 3, ε1 m = 1 ∨ ε1 m = 4 := by
        intro m; fin_cases m
        · exact Or.inl rfl
        · exact he1
        · exact he2
      rcases scaled_sub3x3_wt_nonprop R hcol_wt hcol_nonprop ρ_init σ_fn hσ_inj
        ε1 (fun m ↦ sign_ne_zero_z5 (hε1 m)) sc_fn hsc_nz with ⟨hwt_v, hnp_v⟩
      have hexc := isExcS2B_false_of_wt2_nonprop _ hwt_v hnp_v
      dsimp [ε1, sc_fn, σ_fn] at hexc
      unfold s2PairPred at hp12
      dsimp [b0, c0] at hp12
      rw [hv0_0, hρ_init_0, one_mul, one_mul] at hexc
      rw [hexc, Bool.or_false] at hp12
      refine ⟨ρ_init, ε1, hε1, ?_⟩
      dsimp [ε1]; rw [hv0_0, hρ_init_0, one_mul, one_mul]; exact hp12
    · let ρ1 : Equiv.Perm (Fin 3) := ρ_init * Equiv.swap 1 2
      let ε1 : Fin 3 → ZMod 5 := ![1, e2, e1]
      have hε1 : ∀ m : Fin 3, ε1 m = 1 ∨ ε1 m = 4 := by
        intro m; fin_cases m
        · exact Or.inl rfl
        · exact he2
        · exact he1
      have hρ1_0 : ρ1 0 = i₀ := by
        change ρ_init (Equiv.swap 1 2 0) = i₀
        have : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
        rw [this, hρ_init_0]
      have hρ1_1 : ρ1 1 = ρ_init 2 := by
        change ρ_init (Equiv.swap 1 2 1) = ρ_init 2; rfl
      have hρ1_2 : ρ1 2 = ρ_init 1 := by
        change ρ_init (Equiv.swap 1 2 2) = ρ_init 1; rfl
      rcases scaled_sub3x3_wt_nonprop R hcol_wt hcol_nonprop ρ1 σ_fn hσ_inj
        ε1 (fun m ↦ sign_ne_zero_z5 (hε1 m)) sc_fn hsc_nz with ⟨hwt_v, hnp_v⟩
      have hexc := isExcS2B_false_of_wt2_nonprop _ hwt_v hnp_v
      dsimp [ε1, sc_fn, σ_fn] at hexc
      have hv0_0' : (1 * (sc0 * R (ρ1 0) σ₂)).val = 1 := by
        rw [hρ1_0, one_mul]; dsimp [sc0]; rw [inv_mul_cancel₀ hi₀_2]; rfl
      unfold s2PairPred at hp21
      dsimp [b0, c0] at hp21
      rw [hv0_0', hρ1_0, hρ1_1, hρ1_2, one_mul, one_mul] at hexc
      rw [hexc, Bool.or_false] at hp21
      refine ⟨ρ1, ε1, hε1, ?_⟩
      dsimp [ε1]; rw [hv0_0', hρ1_0, hρ1_1, hρ1_2, one_mul, one_mul]; exact hp21
  rcases hex_any with ⟨ρ1, ε1, hε1, hany⟩
  unfold checkS2Any4B at hany
  simp only [Bool.or_eq_true] at hany
  have hex_first : ∃ (ρ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ZMod 5),
      (∀ m : Fin 3, ε m = 1 ∨ ε m = 4) ∧
      checkS2First4B
        ((ε 0 * (sc0 * R (ρ 0) σ₂)).val, (ε 0 * (sc1 * R (ρ 0) τ₁)).val,
          (ε 0 * (sc2 * R (ρ 0) τ₂)).val)
        ((ε 1 * (sc0 * R (ρ 1) σ₂)).val, (ε 1 * (sc1 * R (ρ 1) τ₁)).val,
          (ε 1 * (sc2 * R (ρ 1) τ₂)).val)
        ((ε 2 * (sc0 * R (ρ 2) σ₂)).val, (ε 2 * (sc1 * R (ρ 2) τ₁)).val,
          (ε 2 * (sc2 * R (ρ 2) τ₂)).val) = true := by
    rcases hany with (hc0_ok | hc1_ok) | hc2_ok
    · exact ⟨ρ1, ε1, hε1, hc0_ok⟩
    · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      refine ⟨ρ1 * τ, fun m ↦ ε1 (τ m), fun m ↦ hε1 (τ m), ?_⟩
      have h0 : τ 0 = 1 := rfl
      have h1 : τ 1 = 0 := rfl
      have h2 : τ 2 = 2 := rfl
      change checkS2First4B
        ((ε1 (τ 0) * (sc0 * R (ρ1 (τ 0)) σ₂)).val, (ε1 (τ 0) * (sc1 * R (ρ1 (τ 0)) τ₁)).val,
          (ε1 (τ 0) * (sc2 * R (ρ1 (τ 0)) τ₂)).val)
        ((ε1 (τ 1) * (sc0 * R (ρ1 (τ 1)) σ₂)).val, (ε1 (τ 1) * (sc1 * R (ρ1 (τ 1)) τ₁)).val,
          (ε1 (τ 1) * (sc2 * R (ρ1 (τ 1)) τ₂)).val)
        ((ε1 (τ 2) * (sc0 * R (ρ1 (τ 2)) σ₂)).val, (ε1 (τ 2) * (sc1 * R (ρ1 (τ 2)) τ₁)).val,
          (ε1 (τ 2) * (sc2 * R (ρ1 (τ 2)) τ₂)).val) = true
      rw [h0, h1, h2]; exact hc1_ok
    · let τ : Equiv.Perm (Fin 3) := perm3Rot2
      refine ⟨ρ1 * τ, fun m ↦ ε1 (τ m), fun m ↦ hε1 (τ m), ?_⟩
      have h0 : τ 0 = 2 := rfl
      have h1 : τ 1 = 0 := rfl
      have h2 : τ 2 = 1 := rfl
      change checkS2First4B
        ((ε1 (τ 0) * (sc0 * R (ρ1 (τ 0)) σ₂)).val, (ε1 (τ 0) * (sc1 * R (ρ1 (τ 0)) τ₁)).val,
          (ε1 (τ 0) * (sc2 * R (ρ1 (τ 0)) τ₂)).val)
        ((ε1 (τ 1) * (sc0 * R (ρ1 (τ 1)) σ₂)).val, (ε1 (τ 1) * (sc1 * R (ρ1 (τ 1)) τ₁)).val,
          (ε1 (τ 1) * (sc2 * R (ρ1 (τ 1)) τ₂)).val)
        ((ε1 (τ 2) * (sc0 * R (ρ1 (τ 2)) σ₂)).val, (ε1 (τ 2) * (sc1 * R (ρ1 (τ 2)) τ₁)).val,
          (ε1 (τ 2) * (sc2 * R (ρ1 (τ 2)) τ₂)).val) = true
      rw [h0, h1, h2]; exact hc2_ok
  rcases hex_first with ⟨ρ, ε, hε, hfirst⟩
  rcases exists_c_one_to_five_distInt_le_sixth (5 * β (ρ 0)) with ⟨c, hc1, hc5, hc_le⟩
  have hc_le' : distInt (5 * ((c : ℝ) * β (ρ 0))) ≤ 1 / 6 := by
    have : 5 * ((c : ℝ) * β (ρ 0)) = (c : ℝ) * (5 * β (ρ 0)) := by ring
    rwa [this]
  rcases exists_badMod5_of_distInt_five_mul_le_sixth ((c : ℝ) * β (ρ 0)) hc_le' with
    ⟨bad0, hbad0⟩
  let tailSet : Finset (Fin k) :=
    (((Finset.univ : Finset (Fin k)).erase σ₂).erase τ₁).erase τ₂
  let q1_b : ZMod 5 := qMod5 ((c : ℝ) * ψ τ₁)
  let q2_b : ZMod 5 := qMod5 ((c : ℝ) * ψ τ₂)
  let off1 : ZMod 5 := if sc1 = 1 then -q1_b else 4 - q1_b
  let off2 : ZMod 5 := if sc2 = 1 then -q2_b else 4 - q2_b
  let δ : Fin 3 → ZMod 5 := fun i ↦
    R i τ₁ * off1 + R i τ₂ * off2 + ∑ a ∈ tailSet, R i a
  let t0 : ZMod 5 := ε 0 * (bad0 - δ (ρ 0))
  let q_row (m : Fin 3) : ZMod 5 :=
    if ε m = 1 then δ (ρ m) + qMod5 ((c : ℝ) * β (ρ m))
    else 4 - (δ (ρ m) + qMod5 ((c : ℝ) * β (ρ m)))
  let v : Fin 3 → Fin 3 → ZMod 5 := fun m b ↦
    ε m * (sc_fn b * R (ρ m) (σ_fn b))
  rcases lift_checkS2First4B v hfirst t0 (q_row 1) (q_row 2) with
    ⟨x0_raw, u1, u2, hx0_nz, hu1, hu2, hp0_ne, hg1, hg2⟩
  let v0 : ZMod 5 := sc0 * x0_raw
  let v1 : ZMod 5 := sc1 * (u1 : ZMod 5) + off1
  let v2 : ZMod 5 := sc2 * (u2 : ZMod 5) + off2
  refine ⟨c, pick3Vec σ₂ τ₁ τ₂ v0 v1 v2, hc1, hc5, ?_, ?_⟩
  · intro a
    by_cases ha_s2 : a = σ₂
    · rw [ha_s2, hψ_t σ₂ h21 h22, mul_zero, zero_add, pick3Vec_0]
      exact sixth_le_distInt_zmod5_div5 (mul_ne_zero hsc0_nz hx0_nz)
    · by_cases ha_t1 : a = τ₁
      · rw [ha_t1, pick3Vec_1 h21]; exact basis_sign_good hsc1 hu1 ((c : ℝ) * ψ τ₁)
      · by_cases ha_t2 : a = τ₂
        · rw [ha_t2, pick3Vec_2 h22 h12_t]; exact basis_sign_good hsc2 hu2 ((c : ℝ) * ψ τ₂)
        · rw [hψ_t a ha_t1 ha_t2, mul_zero, zero_add, pick3Vec_other ha_s2 ha_t1 ha_t2]
          exact sixth_le_distInt_zmod5_div5 one_ne_zero_z5
  · intro i
    have hsum_y : (∑ a : Fin k, R i a * pick3Vec σ₂ τ₁ τ₂ v0 v1 v2 a) =
        R i σ₂ * (sc0 * x0_raw) + R i τ₁ * (sc1 * (u1 : ZMod 5)) +
          R i τ₂ * (sc2 * (u2 : ZMod 5)) + δ i := by
      rw [sum_mul_pick3Vec h21 h22 h12_t (R i) v0 v1 v2]
      dsimp [v0, v1, v2, δ, tailSet]; ring
    have hρm : ρ (ρ.symm i) = i := ρ.apply_symm_apply i
    rcases fin3_eq_cases (ρ.symm i) with hm | hm | hm
    · have hi0 : ρ 0 = i := by rw [← hm, hρm]
      rw [← hi0]
      apply hbad0
      intro hS_eq
      apply hp0_ne
      dsimp [v, sc_fn, σ_fn, t0]
      rw [hi0] at hS_eq ⊢
      have hsub : R i σ₂ * (sc0 * x0_raw) + R i τ₁ * (sc1 * (u1 : ZMod 5)) +
          R i τ₂ * (sc2 * (u2 : ZMod 5)) = bad0 - δ i := by
        linear_combination -hsum_y + hS_eq
      calc ε 0 * (sc0 * R i σ₂) * x0_raw + ε 0 * (sc1 * R i τ₁) * (u1 : ZMod 5) +
            ε 0 * (sc2 * R i τ₂) * (u2 : ZMod 5)
          = ε 0 * (R i σ₂ * (sc0 * x0_raw) + R i τ₁ * (sc1 * (u1 : ZMod 5)) +
              R i τ₂ * (sc2 * (u2 : ZMod 5))) := by ring
        _ = ε 0 * (bad0 - δ i) := by rw [hsub]
    · have hi1 : ρ 1 = i := by rw [← hm, hρm]
      apply sixth_le_distInt_of_isGood123 ((c : ℝ) * β i)
      rw [hsum_y]
      dsimp [v, sc_fn, σ_fn, q_row] at hg1
      rw [hi1] at hg1
      rcases hε 1 with hm1 | hm4
      · simp only [hm1, ↓reduceIte, one_mul] at hg1
        convert hg1 using 2; ring
      · simp only [hm4, four_ne_one_z5, ↓reduceIte] at hg1
        rw [← isGood123_four_sub]
        convert hg1 using 2
        repeat rw [neg_eq_four_mul_z5]
        ring
    · have hi2 : ρ 2 = i := by rw [← hm, hρm]
      apply sixth_le_distInt_of_isGood123 ((c : ℝ) * β i)
      rw [hsum_y]
      dsimp [v, sc_fn, σ_fn, q_row] at hg2
      rw [hi2] at hg2
      rcases hε 2 with hm1 | hm4
      · simp only [hm1, ↓reduceIte, one_mul] at hg2
        convert hg2 using 2; ring
      · simp only [hm4, four_ne_one_z5, ↓reduceIte] at hg2
        rw [← isGood123_four_sub]
        convert hg2 using 2
        repeat rw [neg_eq_four_mul_z5]
        ring

/-! ### Section 4: `s = 1` Column-Triple Dichotomy and `625`-Bit Shift-Scale Mask Solver -/

/-- A column triple `(σ₀, σ₁, σ₂)` of `R : Fin 4 → Fin k → ZMod 5` is **`s = 1` mask-good** when
the `3` columns are distinct, the `4 × 3` submatrix has no zero row, at most `1` row vanishes on
both `σ₁` and `σ₂`, and no `3` rows are proportional on `(σ₀, σ₁, σ₂)`. -/
def IsS1MaskGoodTriple {k : ℕ} (R : Fin 4 → Fin k → ZMod 5) (σ₀ σ₁ σ₂ : Fin k) : Prop :=
  σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
  (∀ i : Fin 4, R i σ₀ ≠ 0 ∨ R i σ₁ ≠ 0 ∨ R i σ₂ ≠ 0) ∧
  (∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ →
    ¬ (R i₁ σ₁ = 0 ∧ R i₁ σ₂ = 0 ∧ R i₂ σ₁ = 0 ∧ R i₂ σ₂ = 0)) ∧
  ¬ ∃ (i₀ i₁ i₂ : Fin 4) (μ₁ μ₂ : ZMod 5),
      i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      (R i₁ σ₀ = μ₁ * R i₀ σ₀ ∧ R i₁ σ₁ = μ₁ * R i₀ σ₁ ∧ R i₁ σ₂ = μ₁ * R i₀ σ₂) ∧
      (R i₂ σ₀ = μ₂ * R i₀ σ₀ ∧ R i₂ σ₁ = μ₂ * R i₀ σ₁ ∧ R i₂ σ₂ = μ₂ * R i₀ σ₂)

private lemma IsS1MaskGoodTriple.swap12 {k : ℕ} {R : Fin 4 → Fin k → ZMod 5}
    {σ₀ σ₁ σ₂ : Fin k} (h : IsS1MaskGoodTriple R σ₀ σ₁ σ₂) :
    IsS1MaskGoodTriple R σ₀ σ₂ σ₁ := by
  rcases h with ⟨h01, h02, h12, hnz, hno_e0, hno_p3⟩
  refine ⟨h02, h01, h12.symm, fun i ↦ ?_, fun i₁ i₂ hi ⟨a, b, c, d⟩ ↦ hno_e0 i₁ i₂ hi ⟨b, a, d, c⟩,
    fun ⟨i₀, i₁, i₂, μ₁, μ₂, d01, d02, d12, ⟨p0, p2, p1⟩, ⟨q0, q2, q1⟩⟩ ↦
      hno_p3 ⟨i₀, i₁, i₂, μ₁, μ₂, d01, d02, d12, ⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩⟩⟩
  rcases hnz i with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private lemma exists_other_two_fin4 {i₀ i₁ : Fin 4} (h01 : i₀ ≠ i₁) :
    ∃ i₂ i₃ : Fin 4, i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
  revert i₀ i₁ h01; decide

private lemma exists_fourth_fin4 {i₀ i₁ i₂ : Fin 4}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∃ i₃ : Fin 4, i₀ ≠ i₃ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
  revert i₀ i₁ i₂ h01 h02 h12; decide

private def mkPerm4 (i₀ i₁ i₂ i₃ : Fin 4)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) : Equiv.Perm (Fin 4) where
  toFun := ![i₀, i₁, i₂, i₃]
  invFun j := if j = i₀ then 0 else if j = i₁ then 1 else if j = i₂ then 2 else 3
  left_inv m := by
    revert i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23 m; decide
  right_inv j := by
    revert i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23 j; decide

private lemma wt4_ge2_no_three_zeros {u : Fin 4 → ZMod 5}
    (hwt : 2 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i ↦ u i ≠ 0)).card)
    {i₀ i₁ i₂ : Fin 4} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ¬ (u i₀ = 0 ∧ u i₁ = 0 ∧ u i₂ = 0) := by
  rintro ⟨z0, z1, z2⟩
  let S := (Finset.univ : Finset (Fin 4)).filter (fun i ↦ u i ≠ 0)
  let T := (((Finset.univ : Finset (Fin 4)).erase i₀).erase i₁).erase i₂
  have hsub : S ⊆ T := by
    intro i hi
    have hnz := (Finset.mem_filter.mp hi).2
    refine Finset.mem_erase.mpr ⟨fun h ↦ hnz (h ▸ z2), Finset.mem_erase.mpr
      ⟨fun h ↦ hnz (h ▸ z1), Finset.mem_erase.mpr ⟨fun h ↦ hnz (h ▸ z0), Finset.mem_univ i⟩⟩⟩
  have hm1 : i₁ ∈ (Finset.univ : Finset (Fin 4)).erase i₀ :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩
  have hm2 : i₂ ∈ ((Finset.univ : Finset (Fin 4)).erase i₀).erase i₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i₂⟩⟩
  have hcardT : T.card = 1 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hle : S.card ≤ T.card := Finset.card_le_card hsub
  have hge : 2 ≤ S.card := hwt
  omega

private lemma exists_two_cols_no_zero_row_four {k : ℕ} (hk3 : 3 ≤ k)
    (σ₀ : Fin k) (R : Fin 4 → Fin k → ZMod 5)
    (hnz_row : ∀ i : Fin 4, ∃ a : Fin k, R i a ≠ 0)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i a ≠ 0)).card) :
    ∃ σ₁ σ₂ : Fin k, σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
      ∀ i : Fin 4, R i σ₀ ≠ 0 ∨ R i σ₁ ≠ 0 ∨ R i σ₂ ≠ 0 := by
  let Z0 : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i σ₀ = 0)
  have hZ0_le2 : Z0.card ≤ 2 := by
    let NZ0 : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i σ₀ ≠ 0)
    have hdisj : Disjoint Z0 NZ0 := by
      rw [Finset.disjoint_left]
      intro i hiZ hiNZ
      exact (Finset.mem_filter.mp hiNZ).2 (Finset.mem_filter.mp hiZ).2
    have hle4 : (Z0 ∪ NZ0).card ≤ 4 := by
      calc (Z0 ∪ NZ0).card ≤ (Finset.univ : Finset (Fin 4)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 4 := by rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj] at hle4
    have hge2 : 2 ≤ NZ0.card := hcol_wt σ₀
    omega
  have hpick_two : ∃ a1 a2 : Fin k, σ₀ ≠ a1 ∧ σ₀ ≠ a2 ∧ a1 ≠ a2 := by
    have hc1 : 0 < ((Finset.univ : Finset (Fin k)).erase σ₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hc1 with ⟨a1, ha1⟩
    have h01 : σ₀ ≠ a1 := (Finset.mem_erase.mp ha1).1.symm
    have hc2 : 0 < (((Finset.univ : Finset (Fin k)).erase σ₀).erase a1).card := by
      rw [Finset.card_erase_of_mem ha1, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
        Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hc2 with ⟨a2, ha2⟩
    exact ⟨a1, a2, h01, (Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2).1.symm,
      (Finset.mem_erase.mp ha2).1.symm⟩
  have hpick_one : ∀ σ₁ : Fin k, σ₀ ≠ σ₁ → ∃ σ₂ : Fin k, σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ := by
    intro σ₁ h01
    have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
    have hc2 : 0 < (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).card := by
      rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
        Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hc2 with ⟨σ₂, hσ₂⟩
    exact ⟨σ₂, (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂).2).1.symm,
      (Finset.mem_erase.mp hσ₂).1.symm⟩
  by_cases h0 : Z0.card = 0
  · rcases hpick_two with ⟨σ₁, σ₂, h01, h02, h12⟩
    have hZ0_emp : Z0 = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨σ₁, σ₂, h01, h02, h12, fun i ↦ Or.inl fun hz ↦ ?_⟩
    have : i ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
    rw [hZ0_emp] at this; exact Finset.notMem_empty i this
  · by_cases h1 : Z0.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨z1, hz1⟩
      have hz1_0 : R z1 σ₀ = 0 := by
        have : z1 ∈ Z0 := by rw [hz1]; exact Finset.mem_singleton_self z1
        exact (Finset.mem_filter.mp this).2
      rcases hnz_row z1 with ⟨σ₁, hσ₁_nz⟩
      have h01 : σ₀ ≠ σ₁ := fun h ↦ hσ₁_nz (h ▸ hz1_0)
      rcases hpick_one σ₁ h01 with ⟨σ₂, h02, h12⟩
      refine ⟨σ₁, σ₂, h01, h02, h12, fun i ↦ ?_⟩
      by_cases hiz : i = z1
      · subst hiz; exact Or.inr (Or.inl hσ₁_nz)
      · refine Or.inl fun hz ↦ hiz ?_
        have : i ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
        rw [hz1] at this; exact Finset.mem_singleton.mp this
    · have h2 : Z0.card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨z1, z2, _, hz12⟩
      have hz1_0 : R z1 σ₀ = 0 := by
        have : z1 ∈ Z0 := by rw [hz12]; exact Finset.mem_insert_self z1 {z2}
        exact (Finset.mem_filter.mp this).2
      have hz2_0 : R z2 σ₀ = 0 := by
        have : z2 ∈ Z0 := by
          rw [hz12]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z2)
        exact (Finset.mem_filter.mp this).2
      rcases hnz_row z1 with ⟨σ₁, hσ₁_nz⟩
      have h01 : σ₀ ≠ σ₁ := fun h ↦ hσ₁_nz (h ▸ hz1_0)
      by_cases hz2_1 : R z2 σ₁ ≠ 0
      · rcases hpick_one σ₁ h01 with ⟨σ₂, h02, h12⟩
        refine ⟨σ₁, σ₂, h01, h02, h12, fun i ↦ ?_⟩
        by_cases hiz1 : i = z1
        · subst hiz1; exact Or.inr (Or.inl hσ₁_nz)
        · by_cases hiz2 : i = z2
          · subst hiz2; exact Or.inr (Or.inl hz2_1)
          · refine Or.inl fun hz ↦ ?_
            have : i ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
            rw [hz12] at this
            rcases Finset.mem_insert.mp this with rfl | hmem
            · exact hiz1 rfl
            · exact hiz2 (Finset.mem_singleton.mp hmem)
      · have hz2_1_0 : R z2 σ₁ = 0 := Classical.not_not.mp hz2_1
        rcases hnz_row z2 with ⟨σ₂, hσ₂_nz⟩
        have h02 : σ₀ ≠ σ₂ := fun h ↦ hσ₂_nz (h ▸ hz2_0)
        have h12 : σ₁ ≠ σ₂ := fun h ↦ hσ₂_nz (h ▸ hz2_1_0)
        refine ⟨σ₁, σ₂, h01, h02, h12, fun i ↦ ?_⟩
        by_cases hiz1 : i = z1
        · subst hiz1; exact Or.inr (Or.inl hσ₁_nz)
        · by_cases hiz2 : i = z2
          · subst hiz2; exact Or.inr (Or.inr hσ₂_nz)
          · refine Or.inl fun hz ↦ ?_
            have : i ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
            rw [hz12] at this
            rcases Finset.mem_insert.mp this with rfl | hmem
            · exact hiz1 rfl
            · exact hiz2 (Finset.mem_singleton.mp hmem)

private lemma fin4_three_classify (i₀ i₁ i₂ : Fin 4)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ((0 : Fin 4) ∈ ({i₀, i₁, i₂} : Finset (Fin 4)) ∧
     (1 : Fin 4) ∈ ({i₀, i₁, i₂} : Finset (Fin 4)) ∧
     (2 : Fin 4) ∈ ({i₀, i₁, i₂} : Finset (Fin 4))) ∨
    ((3 : Fin 4) ∈ ({i₀, i₁, i₂} : Finset (Fin 4)) ∧
     ∃ a b : Fin 4,
       (a = 0 ∨ a = 1 ∨ a = 2) ∧ (b = 0 ∨ b = 1 ∨ b = 2) ∧ a ≠ b ∧
       a ∈ ({i₀, i₁, i₂} : Finset (Fin 4)) ∧
       b ∈ ({i₀, i₁, i₂} : Finset (Fin 4))) := by
  revert i₀ i₁ i₂ h01 h02 h12; decide

private lemma prop3_equiv_of_mem {u : Fin 4 → Fin 3 → ZMod 5}
    (hnz : ∀ m : Fin 4, u m 0 ≠ 0 ∨ u m 1 ≠ 0 ∨ u m 2 ≠ 0)
    {i₀ i₁ i₂ : Fin 4} {μ₁ μ₂ : ZMod 5}
    (hp1 : ∀ b : Fin 3, u i₁ b = μ₁ * u i₀ b)
    (hp2 : ∀ b : Fin 3, u i₂ b = μ₂ * u i₀ b)
    {x y : Fin 4}
    (hx : x ∈ ({i₀, i₁, i₂} : Finset (Fin 4)))
    (hy : y ∈ ({i₀, i₁, i₂} : Finset (Fin 4))) :
    ∃ ν : ZMod 5, ν ≠ 0 ∧ ∀ b : Fin 3, u y b = ν * u x b := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hμ1_nz : μ₁ ≠ 0 := by
    intro h0
    rcases hnz i₁ with h | h | h
    · exact h (by rw [hp1 0, h0, zero_mul])
    · exact h (by rw [hp1 1, h0, zero_mul])
    · exact h (by rw [hp1 2, h0, zero_mul])
  have hμ2_nz : μ₂ ≠ 0 := by
    intro h0
    rcases hnz i₂ with h | h | h
    · exact h (by rw [hp2 0, h0, zero_mul])
    · exact h (by rw [hp2 1, h0, zero_mul])
    · exact h (by rw [hp2 2, h0, zero_mul])
  have hfrom0 : ∀ z ∈ ({i₀, i₁, i₂} : Finset (Fin 4)),
      ∃ α : ZMod 5, α ≠ 0 ∧ ∀ b : Fin 3, u z b = α * u i₀ b := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, one_ne_zero, fun b ↦ (one_mul _).symm⟩
    · exact ⟨μ₁, hμ1_nz, hp1⟩
    · exact ⟨μ₂, hμ2_nz, hp2⟩
  rcases hfrom0 x hx with ⟨αx, hαx, hux⟩
  rcases hfrom0 y hy with ⟨αy, hαy, huy⟩
  refine ⟨αy * αx⁻¹, mul_ne_zero hαy (inv_ne_zero hαx), fun b ↦ ?_⟩
  rw [huy b, hux b]
  calc αy * u i₀ b = αy * ((αx⁻¹ * αx) * u i₀ b) := by
        rw [inv_mul_cancel₀ hαx, one_mul]
    _ = αy * αx⁻¹ * (αx * u i₀ b) := by ring

private lemma fin3_two_eq_pairs {α : Type*} (w : Fin 3 → α)
    {a1 b1 a2 b2 : Fin 3} (h1 : a1 ≠ b1) (h2 : a2 ≠ b2)
    (hw1 : w a1 = w b1) (hw2 : w a2 = w b2) : w a1 = w a2 := by
  by_cases ha : a1 = a2
  · rw [ha]
  · by_cases hb : a1 = b2
    · rw [hb, hw2.symm]
    · by_cases hc : b1 = a2
      · rw [hw1, hc]
      · have hd : b1 = b2 := by
          rcases fin3_eq_cases a1 with rfl | rfl | rfl <;>
            rcases fin3_eq_cases b1 with rfl | rfl | rfl <;>
            rcases fin3_eq_cases a2 with rfl | rfl | rfl <;>
            rcases fin3_eq_cases b2 with rfl | rfl | rfl <;> tauto
        rw [hw1, hd, hw2.symm]

/-- **`s = 1` Column-Triple Dichotomy (`k ≥ 3`)**:
given `σ₀ : Fin k` and `R : Fin 4 → Fin k → ZMod 5` (`k ≥ 3`) with no zero row, every column of
weight `≥ 2`, and no two columns proportional, one of three mutually decoupled structures occurs:
- **(I)** an `s = 1` mask-good triple `(σ₀, σ₁, σ₂)` (`IsS1MaskGoodTriple R σ₀ σ₁ σ₂`);
- **(II)** a `two_e0` decoupled triple `(σ₀, σ₁, σ₂)` where `R` vanishes on `{ρ 0, ρ 1} × {σ₁, σ₂}`
  and is nowhere zero on `{ρ 0, ρ 1} × {σ₀}` or `{ρ 2, ρ 3} × {σ₁, σ₂}`;
- **(III)** three globally proportional rows `ρ 0, ρ 1, ρ 2` across all `a : Fin k` together with
  `σ₁, σ₂` (`σ₀, σ₁, σ₂` distinct) where `R (ρ 0)` is nonzero on `{σ₁, σ₂}` and row `ρ 3` is
  non-proportional to row `ρ 0` on `{σ₁, σ₂}`. -/
theorem s1_column_triple_dichotomy {k : ℕ} (hk3 : 3 ≤ k)
    (σ₀ : Fin k) (R : Fin 4 → Fin k → ZMod 5)
    (hnz_row : ∀ i : Fin 4, ∃ a : Fin k, R i a ≠ 0)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 4, R i b = μ * R i a) :
    (∃ σ₁ σ₂ : Fin k, IsS1MaskGoodTriple R σ₀ σ₁ σ₂) ∨
    (∃ (σ₁ σ₂ : Fin k) (ρ : Equiv.Perm (Fin 4)),
      σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
      R (ρ 0) σ₀ ≠ 0 ∧ R (ρ 1) σ₀ ≠ 0 ∧
      R (ρ 0) σ₁ = 0 ∧ R (ρ 0) σ₂ = 0 ∧ R (ρ 1) σ₁ = 0 ∧ R (ρ 1) σ₂ = 0 ∧
      R (ρ 2) σ₁ ≠ 0 ∧ R (ρ 2) σ₂ ≠ 0 ∧ R (ρ 3) σ₁ ≠ 0 ∧ R (ρ 3) σ₂ ≠ 0) ∨
    (∃ (σ₁ σ₂ : Fin k) (ρ : Equiv.Perm (Fin 4)) (μ₁ μ₂ : ZMod 5),
      σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧ μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧
      (∀ a : Fin k, R (ρ 1) a = μ₁ * R (ρ 0) a ∧ R (ρ 2) a = μ₂ * R (ρ 0) a) ∧
      R (ρ 0) σ₁ ≠ 0 ∧ R (ρ 0) σ₂ ≠ 0 ∧
      R (ρ 3) σ₁ * R (ρ 0) σ₂ - R (ρ 3) σ₂ * R (ρ 0) σ₁ ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmake_branch2 : ∀ (a₁ a₂ : Fin k),
      σ₀ ≠ a₁ → σ₀ ≠ a₂ → a₁ ≠ a₂ →
      (∀ i : Fin 4, R i σ₀ ≠ 0 ∨ R i a₁ ≠ 0 ∨ R i a₂ ≠ 0) →
      (∃ i₀ i₁ : Fin 4, i₀ ≠ i₁ ∧ R i₀ a₁ = 0 ∧ R i₀ a₂ = 0 ∧ R i₁ a₁ = 0 ∧ R i₁ a₂ = 0) →
      ∃ (σ₁ σ₂ : Fin k) (ρ : Equiv.Perm (Fin 4)),
        σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
        R (ρ 0) σ₀ ≠ 0 ∧ R (ρ 1) σ₀ ≠ 0 ∧
        R (ρ 0) σ₁ = 0 ∧ R (ρ 0) σ₂ = 0 ∧ R (ρ 1) σ₁ = 0 ∧ R (ρ 1) σ₂ = 0 ∧
        R (ρ 2) σ₁ ≠ 0 ∧ R (ρ 2) σ₂ ≠ 0 ∧ R (ρ 3) σ₁ ≠ 0 ∧ R (ρ 3) σ₂ ≠ 0 := by
    intro a₁ a₂ h01 h02 h12 hnz ⟨i₀, i₁, d01, z01, z02, z11, z12⟩
    rcases exists_other_two_fin4 d01 with ⟨i₂, i₃, d02, d03, d12, d13, d23⟩
    let ρ := mkPerm4 i₀ i₁ i₂ i₃ d01 d02 d03 d12 d13 d23
    have hr0_0 : R i₀ σ₀ ≠ 0 := by
      rcases hnz i₀ with h | h | h
      · exact h
      · exact False.elim (h z01)
      · exact False.elim (h z02)
    have hr1_0 : R i₁ σ₀ ≠ 0 := by
      rcases hnz i₁ with h | h | h
      · exact h
      · exact False.elim (h z11)
      · exact False.elim (h z12)
    refine ⟨a₁, a₂, ρ, h01, h02, h12, hr0_0, hr1_0, z01, z02, z11, z12,
      fun z21 ↦ wt4_ge2_no_three_zeros (hcol_wt a₁) d01 d02 d12 ⟨z01, z11, z21⟩,
      fun z22 ↦ wt4_ge2_no_three_zeros (hcol_wt a₂) d01 d02 d12 ⟨z02, z12, z22⟩,
      fun z31 ↦ wt4_ge2_no_three_zeros (hcol_wt a₁) d01 d03 d13 ⟨z01, z11, z31⟩,
      fun z32 ↦ wt4_ge2_no_three_zeros (hcol_wt a₂) d01 d03 d13 ⟨z02, z12, z32⟩⟩
  rcases exists_two_cols_no_zero_row_four hk3 σ₀ R hnz_row hcol_wt with
    ⟨σ₁, σ₂, h01, h02, h12, hno_zr⟩
  by_cases he0 : ∃ i₀ i₁ : Fin 4, i₀ ≠ i₁ ∧
      R i₀ σ₁ = 0 ∧ R i₀ σ₂ = 0 ∧ R i₁ σ₁ = 0 ∧ R i₁ σ₂ = 0
  · exact Or.inr (Or.inl (hmake_branch2 σ₁ σ₂ h01 h02 h12 hno_zr he0))
  · by_cases hp3 : ∃ (i₀ i₁ i₂ : Fin 4) (μ₁ μ₂ : ZMod 5),
        i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        (R i₁ σ₀ = μ₁ * R i₀ σ₀ ∧ R i₁ σ₁ = μ₁ * R i₀ σ₁ ∧ R i₁ σ₂ = μ₁ * R i₀ σ₂) ∧
        (R i₂ σ₀ = μ₂ * R i₀ σ₀ ∧ R i₂ σ₁ = μ₂ * R i₀ σ₁ ∧ R i₂ σ₂ = μ₂ * R i₀ σ₂)
    · rcases hp3 with ⟨i₀, i₁, i₂, μ₁, μ₂, d01, d02, d12, ⟨p10, p11, p12⟩, ⟨p20, p21, p22⟩⟩
      rcases exists_fourth_fin4 d01 d02 d12 with ⟨i₃, d03, d13, d23⟩
      let ρ := mkPerm4 i₀ i₁ i₂ i₃ d01 d02 d03 d12 d13 d23
      have hμ₁_nz : μ₁ ≠ 0 := by
        intro h0
        rcases hno_zr i₁ with h | h | h
        · exact h (by rw [p10, h0, zero_mul])
        · exact h (by rw [p11, h0, zero_mul])
        · exact h (by rw [p12, h0, zero_mul])
      have hμ₂_nz : μ₂ ≠ 0 := by
        intro h0
        rcases hno_zr i₂ with h | h | h
        · exact h (by rw [p20, h0, zero_mul])
        · exact h (by rw [p21, h0, zero_mul])
        · exact h (by rw [p22, h0, zero_mul])
      have hr0_1 : R i₀ σ₁ ≠ 0 := fun z ↦
        wt4_ge2_no_three_zeros (hcol_wt σ₁) d01 d02 d12
          ⟨z, by rw [p11, z, mul_zero], by rw [p21, z, mul_zero]⟩
      have hr0_2 : R i₀ σ₂ ≠ 0 := fun z ↦
        wt4_ge2_no_three_zeros (hcol_wt σ₂) d01 d02 d12
          ⟨z, by rw [p12, z, mul_zero], by rw [p22, z, mul_zero]⟩
      have hdet3 : R i₃ σ₁ * R i₀ σ₂ - R i₃ σ₂ * R i₀ σ₁ ≠ 0 := by
        intro hdet0
        have heq_det : R i₃ σ₁ * R i₀ σ₂ = R i₃ σ₂ * R i₀ σ₁ := sub_eq_zero.mp hdet0
        apply hcol_nonprop σ₁ σ₂ h12
        refine ⟨R i₀ σ₂ * (R i₀ σ₁)⁻¹, fun i ↦ ?_⟩
        rw [← ρ.apply_symm_apply i]
        rcases fin4_eq_cases (ρ.symm i) with hm | hm | hm | hm <;> rw [hm]
        · change R i₀ σ₂ = R i₀ σ₂ * (R i₀ σ₁)⁻¹ * R i₀ σ₁
          rw [mul_assoc, inv_mul_cancel₀ hr0_1, mul_one]
        · change R i₁ σ₂ = R i₀ σ₂ * (R i₀ σ₁)⁻¹ * R i₁ σ₁
          rw [p11, p12]
          calc μ₁ * R i₀ σ₂ = μ₁ * (R i₀ σ₂ * ((R i₀ σ₁)⁻¹ * R i₀ σ₁)) := by
                rw [inv_mul_cancel₀ hr0_1, mul_one]
            _ = R i₀ σ₂ * (R i₀ σ₁)⁻¹ * (μ₁ * R i₀ σ₁) := by ring
        · change R i₂ σ₂ = R i₀ σ₂ * (R i₀ σ₁)⁻¹ * R i₂ σ₁
          rw [p21, p22]
          calc μ₂ * R i₀ σ₂ = μ₂ * (R i₀ σ₂ * ((R i₀ σ₁)⁻¹ * R i₀ σ₁)) := by
                rw [inv_mul_cancel₀ hr0_1, mul_one]
            _ = R i₀ σ₂ * (R i₀ σ₁)⁻¹ * (μ₂ * R i₀ σ₁) := by ring
        · change R i₃ σ₂ = R i₀ σ₂ * (R i₀ σ₁)⁻¹ * R i₃ σ₁
          calc R i₃ σ₂ = (R i₀ σ₁)⁻¹ * (R i₃ σ₂ * R i₀ σ₁) := by
                rw [mul_comm (R i₃ σ₂), ← mul_assoc, inv_mul_cancel₀ hr0_1, one_mul]
            _ = (R i₀ σ₁)⁻¹ * (R i₃ σ₁ * R i₀ σ₂) := by rw [← heq_det]
            _ = R i₀ σ₂ * (R i₀ σ₁)⁻¹ * R i₃ σ₁ := by ring
      by_cases hglob : ∀ a : Fin k, R i₁ a = μ₁ * R i₀ a ∧ R i₂ a = μ₂ * R i₀ a
      · exact Or.inr (Or.inr ⟨σ₁, σ₂, ρ, μ₁, μ₂, h01, h02, h12, hμ₁_nz, hμ₂_nz,
          hglob, hr0_1, hr0_2, hdet3⟩)
      · rcases Classical.not_forall.mp hglob with ⟨t, ht_not⟩
        have ht0 : σ₀ ≠ t := fun h ↦ ht_not (h ▸ ⟨p10, p20⟩)
        have ht1 : σ₁ ≠ t := fun h ↦ ht_not (h ▸ ⟨p11, p21⟩)
        have ht2 : σ₂ ≠ t := fun h ↦ ht_not (h ▸ ⟨p12, p22⟩)
        let μ_fn : Fin 3 → ZMod 5 := ![1, μ₁, μ₂]
        have hμ_fn_nz : ∀ m : Fin 3, μ_fn m ≠ 0 := by
          intro m; fin_cases m
          · exact one_ne_zero
          · exact hμ₁_nz
          · exact hμ₂_nz
        have hrow_scale : ∀ (m : Fin 3) (s₁ : Fin k), (s₁ = σ₁ ∨ s₁ = σ₂) →
            R (ρ m.castSucc) σ₀ = μ_fn m * R i₀ σ₀ ∧
            R (ρ m.castSucc) s₁ = μ_fn m * R i₀ s₁ := by
          intro m s₁ hs₁
          fin_cases m <;> rcases hs₁ with rfl | rfl
          · exact ⟨(one_mul _).symm, (one_mul _).symm⟩
          · exact ⟨(one_mul _).symm, (one_mul _).symm⟩
          · exact ⟨p10, p11⟩
          · exact ⟨p10, p12⟩
          · exact ⟨p20, p21⟩
          · exact ⟨p20, p22⟩
        let w : Fin 3 → ZMod 5 := fun m ↦ (μ_fn m)⁻¹ * R (ρ m.castSucc) t
        have hp3_imp_eq : ∀ (s₁ : Fin k), (s₁ = σ₁ ∨ s₁ = σ₂) →
            (∀ i : Fin 4, R i σ₀ ≠ 0 ∨ R i s₁ ≠ 0 ∨ R i t ≠ 0) →
            (∃ (j₀ j₁ j₂ : Fin 4) (ν₁ ν₂ : ZMod 5),
              j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ ∧
              (R j₁ σ₀ = ν₁ * R j₀ σ₀ ∧ R j₁ s₁ = ν₁ * R j₀ s₁ ∧ R j₁ t = ν₁ * R j₀ t) ∧
              (R j₂ σ₀ = ν₂ * R j₀ σ₀ ∧ R j₂ s₁ = ν₂ * R j₀ s₁ ∧ R j₂ t = ν₂ * R j₀ t)) →
            R i₃ s₁ ≠ 0 ∧ R i₃ t ≠ 0 ∧
            ∃ m_a m_b : Fin 3, m_a ≠ m_b ∧ w m_a = w m_b ∧
              R i₃ t * R i₀ s₁ = w m_a * R i₃ s₁ := by
          intro s₁ hs₁ hnz_s ⟨j₀, j₁, j₂, ν₁, ν₂, dj01, dj02, dj12, hpj1, hpj2⟩
          have hr0_s1 : R i₀ s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> assumption
          let u : Fin 4 → Fin 3 → ZMod 5 := fun m ↦ ![R (ρ m) σ₀, R (ρ m) s₁, R (ρ m) t]
          have hu_nz : ∀ m : Fin 4, u m 0 ≠ 0 ∨ u m 1 ≠ 0 ∨ u m 2 ≠ 0 :=
            fun m ↦ hnz_s (ρ m)
          let k₀ : Fin 4 := ρ.symm j₀
          let k₁ : Fin 4 := ρ.symm j₁
          let k₂ : Fin 4 := ρ.symm j₂
          have dk01 : k₀ ≠ k₁ := fun h ↦ dj01 (ρ.symm.injective h)
          have dk02 : k₀ ≠ k₂ := fun h ↦ dj02 (ρ.symm.injective h)
          have dk12 : k₁ ≠ k₂ := fun h ↦ dj12 (ρ.symm.injective h)
          have hpk1 : ∀ b : Fin 3, u k₁ b = ν₁ * u k₀ b := by
            intro b; dsimp [u, k₀, k₁]; rw [ρ.apply_symm_apply, ρ.apply_symm_apply]
            fin_cases b
            · exact hpj1.1
            · exact hpj1.2.1
            · exact hpj1.2.2
          have hpk2 : ∀ b : Fin 3, u k₂ b = ν₂ * u k₀ b := by
            intro b; dsimp [u, k₀, k₂]; rw [ρ.apply_symm_apply, ρ.apply_symm_apply]
            fin_cases b
            · exact hpj2.1
            · exact hpj2.2.1
            · exact hpj2.2.2
          rcases fin4_three_classify k₀ k₁ k₂ dk01 dk02 dk12 with
            ⟨hm0, hm1, hm2⟩ | ⟨hm3, a4, b4, ha4, hb4, hab4, hma, hmb⟩
          · rcases prop3_equiv_of_mem hu_nz hpk1 hpk2 hm0 hm1 with ⟨α1, _, hα1⟩
            rcases prop3_equiv_of_mem hu_nz hpk1 hpk2 hm0 hm2 with ⟨α2, _, hα2⟩
            have hα1_eq : α1 = μ₁ := by
              have h1 := hα1 1; dsimp [u, ρ, mkPerm4] at h1
              have h1' : μ₁ * R i₀ s₁ = α1 * R i₀ s₁ := by
                rcases hs₁ with rfl | rfl
                · rw [← p11, h1]
                · rw [← p12, h1]
              exact (mul_right_cancel₀ hr0_s1 h1').symm
            have hα2_eq : α2 = μ₂ := by
              have h2 := hα2 1; dsimp [u, ρ, mkPerm4] at h2
              have h2' : μ₂ * R i₀ s₁ = α2 * R i₀ s₁ := by
                rcases hs₁ with rfl | rfl
                · rw [← p21, h2]
                · rw [← p22, h2]
              exact (mul_right_cancel₀ hr0_s1 h2').symm
            exfalso; apply ht_not
            have ht_1 := hα1 2; dsimp [u, ρ, mkPerm4] at ht_1; rw [hα1_eq] at ht_1
            have ht_2 := hα2 2; dsimp [u, ρ, mkPerm4] at ht_2; rw [hα2_eq] at ht_2
            exact ⟨ht_1, ht_2⟩
          · let toFin3 (x : Fin 4) (hx : x = 0 ∨ x = 1 ∨ x = 2) : Fin 3 :=
              if x = 0 then 0 else if x = 1 then 1 else 2
            have hcast3 : ∀ (x : Fin 4) (hx : x = 0 ∨ x = 1 ∨ x = 2),
                (toFin3 x hx).castSucc = x := by
              intro x hx; rcases hx with rfl | rfl | rfl <;> rfl
            let ma : Fin 3 := toFin3 a4 ha4
            let mb : Fin 3 := toFin3 b4 hb4
            have hmab : ma ≠ mb := by
              intro h
              have hc := congrArg Fin.castSucc h
              dsimp [ma, mb] at hc
              rw [hcast3 a4 ha4, hcast3 b4 hb4] at hc
              exact hab4 hc
            rcases prop3_equiv_of_mem hu_nz hpk1 hpk2 hma hm3 with ⟨γα, hγα_nz, hγα⟩
            rcases prop3_equiv_of_mem hu_nz hpk1 hpk2 hmb hm3 with ⟨γβ, hγβ_nz, hγβ⟩
            rw [← hcast3 a4 ha4] at hγα
            rw [← hcast3 b4 hb4] at hγβ
            have h3_eq : ρ 3 = i₃ := rfl
            have hi3_s1_nz : R i₃ s₁ ≠ 0 := by
              have h1 := hγα 1; dsimp [u] at h1
              rw [h3_eq, (hrow_scale ma s₁ hs₁).2] at h1
              rw [h1]
              exact mul_ne_zero hγα_nz (mul_ne_zero (hμ_fn_nz ma) hr0_s1)
            have hi3_t_nz : R i₃ t ≠ 0 := by
              intro hi3_t0
              have h2a := hγα 2; dsimp [u] at h2a; rw [h3_eq, hi3_t0] at h2a
              have h2b := hγβ 2; dsimp [u] at h2b; rw [h3_eq, hi3_t0] at h2b
              have hza : R (ρ ma.castSucc) t = 0 :=
                (mul_eq_zero.mp h2a.symm).resolve_left hγα_nz
              have hzb : R (ρ mb.castSucc) t = 0 :=
                (mul_eq_zero.mp h2b.symm).resolve_left hγβ_nz
              have hd_ab : ρ ma.castSucc ≠ ρ mb.castSucc :=
                fun h ↦ hmab (Fin.castSucc_injective 3 (ρ.injective h))
              have hd_a3 : ρ ma.castSucc ≠ i₃ := fun h ↦
                (Fin.castSucc_lt_last ma).ne (ρ.injective (h.trans h3_eq.symm))
              have hd_b3 : ρ mb.castSucc ≠ i₃ := fun h ↦
                (Fin.castSucc_lt_last mb).ne (ρ.injective (h.trans h3_eq.symm))
              exact wt4_ge2_no_three_zeros (hcol_wt t) hd_ab hd_a3 hd_b3 ⟨hza, hzb, hi3_t0⟩
            have h_rel : ∀ (m : Fin 3) (γ : ZMod 5),
                (∀ b : Fin 3, u 3 b = γ * u m.castSucc b) →
                R i₃ t * R i₀ s₁ = w m * R i₃ s₁ := by
              intro m γ hγ
              have hs_eq : R i₃ s₁ = γ * (μ_fn m * R i₀ s₁) := by
                have h1 := hγ 1; dsimp [u] at h1
                rw [h3_eq, (hrow_scale m s₁ hs₁).2] at h1; exact h1
              have ht_eq : R i₃ t = γ * R (ρ m.castSucc) t := by
                have h2 := hγ 2; dsimp [u] at h2; rw [h3_eq] at h2; exact h2
              dsimp [w]
              rw [ht_eq, hs_eq]
              calc γ * R (ρ m.castSucc) t * R i₀ s₁
                  = γ * ((μ_fn m)⁻¹ * μ_fn m) * R (ρ m.castSucc) t * R i₀ s₁ := by
                    rw [inv_mul_cancel₀ (hμ_fn_nz m), mul_one]
                _ = (μ_fn m)⁻¹ * R (ρ m.castSucc) t * (γ * (μ_fn m * R i₀ s₁)) := by ring
            have hra := h_rel ma γα hγα
            have hrb := h_rel mb γβ hγβ
            have hw_eq : w ma = w mb :=
              mul_right_cancel₀ hi3_s1_nz (hra.symm.trans hrb)
            exact ⟨hi3_s1_nz, hi3_t_nz, ma, mb, hmab, hw_eq, hra⟩
        have hnz_if_i3 : ∀ (s₁ : Fin k), (s₁ = σ₁ ∨ s₁ = σ₂) →
            (R i₃ σ₀ ≠ 0 ∨ R i₃ s₁ ≠ 0 ∨ R i₃ t ≠ 0) →
            ∀ i : Fin 4, R i σ₀ ≠ 0 ∨ R i s₁ ≠ 0 ∨ R i t ≠ 0 := by
          intro s₁ hs₁ hi3 i
          have hr0_s1 : R i₀ s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> assumption
          rw [← ρ.apply_symm_apply i]
          rcases fin4_eq_cases (ρ.symm i) with hm | hm | hm | hm <;> rw [hm]
          · exact Or.inr (Or.inl hr0_s1)
          · exact Or.inr (Or.inl (by
              change R i₁ s₁ ≠ 0
              rcases hs₁ with rfl | rfl
              · rw [p11]; exact mul_ne_zero hμ₁_nz hr0_1
              · rw [p12]; exact mul_ne_zero hμ₁_nz hr0_2))
          · exact Or.inr (Or.inl (by
              change R i₂ s₁ ≠ 0
              rcases hs₁ with rfl | rfl
              · rw [p21]; exact mul_ne_zero hμ₂_nz hr0_1
              · rw [p22]; exact mul_ne_zero hμ₂_nz hr0_2))
          · exact hi3
        have hex_good_s1 : ∃ s₁ : Fin k,
            σ₀ ≠ s₁ ∧ s₁ ≠ t ∧
            (∀ i : Fin 4, R i σ₀ ≠ 0 ∨ R i s₁ ≠ 0 ∨ R i t ≠ 0) ∧
            ¬ ∃ (j₀ j₁ j₂ : Fin 4) (ν₁ ν₂ : ZMod 5),
                j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ ∧
                (R j₁ σ₀ = ν₁ * R j₀ σ₀ ∧ R j₁ s₁ = ν₁ * R j₀ s₁ ∧ R j₁ t = ν₁ * R j₀ t) ∧
                (R j₂ σ₀ = ν₂ * R j₀ σ₀ ∧ R j₂ s₁ = ν₂ * R j₀ s₁ ∧ R j₂ t = ν₂ * R j₀ t) := by
          by_cases hi3_1 : R i₃ σ₁ = 0
          · have hi3_2 : R i₃ σ₂ ≠ 0 := fun z2 ↦
              hdet3 (by rw [hi3_1, z2, zero_mul, zero_mul, sub_self])
            by_cases hi3_0t : R i₃ σ₀ ≠ 0 ∨ R i₃ t ≠ 0
            · have hnz1 := hnz_if_i3 σ₁ (Or.inl rfl)
                (hi3_0t.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
              exact ⟨σ₁, h01, ht1, hnz1,
                fun hp ↦ (hp3_imp_eq σ₁ (Or.inl rfl) hnz1 hp).1 hi3_1⟩
            · have hi3_t0 : R i₃ t = 0 := Classical.not_not.mp fun h ↦ hi3_0t (Or.inr h)
              have hnz2 := hnz_if_i3 σ₂ (Or.inr rfl) (Or.inr (Or.inl hi3_2))
              exact ⟨σ₂, h02, ht2, hnz2,
                fun hp ↦ (hp3_imp_eq σ₂ (Or.inr rfl) hnz2 hp).2.1 hi3_t0⟩
          · by_cases hi3_2 : R i₃ σ₂ = 0
            · by_cases hi3_0t : R i₃ σ₀ ≠ 0 ∨ R i₃ t ≠ 0
              · have hnz2 := hnz_if_i3 σ₂ (Or.inr rfl)
                  (hi3_0t.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
                exact ⟨σ₂, h02, ht2, hnz2,
                  fun hp ↦ (hp3_imp_eq σ₂ (Or.inr rfl) hnz2 hp).1 hi3_2⟩
              · have hi3_t0 : R i₃ t = 0 := Classical.not_not.mp fun h ↦ hi3_0t (Or.inr h)
                have hnz1 := hnz_if_i3 σ₁ (Or.inl rfl) (Or.inr (Or.inl hi3_1))
                exact ⟨σ₁, h01, ht1, hnz1,
                  fun hp ↦ (hp3_imp_eq σ₁ (Or.inl rfl) hnz1 hp).2.1 hi3_t0⟩
            · have hnz1 := hnz_if_i3 σ₁ (Or.inl rfl) (Or.inr (Or.inl hi3_1))
              have hnz2 := hnz_if_i3 σ₂ (Or.inr rfl) (Or.inr (Or.inl hi3_2))
              by_cases hp_s1 : ∃ (j₀ j₁ j₂ : Fin 4) (ν₁ ν₂ : ZMod 5),
                  j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ ∧
                  (R j₁ σ₀ = ν₁ * R j₀ σ₀ ∧ R j₁ σ₁ = ν₁ * R j₀ σ₁ ∧ R j₁ t = ν₁ * R j₀ t) ∧
                  (R j₂ σ₀ = ν₂ * R j₀ σ₀ ∧ R j₂ σ₁ = ν₂ * R j₀ σ₁ ∧ R j₂ t = ν₂ * R j₀ t)
              · refine ⟨σ₂, h02, ht2, hnz2, fun hp_s2 ↦ ?_⟩
                rcases hp3_imp_eq σ₁ (Or.inl rfl) hnz1 hp_s1 with
                  ⟨_, hi3_t_nz, ma1, mb1, hm1, hw1, hrel1⟩
                rcases hp3_imp_eq σ₂ (Or.inr rfl) hnz2 hp_s2 with
                  ⟨_, _, ma2, mb2, hm2, hw2, hrel2⟩
                have hweq := fin3_two_eq_pairs w hm1 hm2 hw1 hw2
                rw [← hweq] at hrel2
                have hprod : R i₃ t * (R i₃ σ₁ * R i₀ σ₂ - R i₃ σ₂ * R i₀ σ₁) = 0 := by
                  calc R i₃ t * (R i₃ σ₁ * R i₀ σ₂ - R i₃ σ₂ * R i₀ σ₁)
                      = R i₃ σ₁ * (R i₃ t * R i₀ σ₂) - R i₃ σ₂ * (R i₃ t * R i₀ σ₁) := by ring
                    _ = R i₃ σ₁ * (w ma1 * R i₃ σ₂) - R i₃ σ₂ * (w ma1 * R i₃ σ₁) := by
                        rw [hrel1, hrel2]
                    _ = 0 := by ring
                exact hdet3 ((mul_eq_zero.mp hprod).resolve_left hi3_t_nz)
              · exact ⟨σ₁, h01, ht1, hnz1, hp_s1⟩
        rcases hex_good_s1 with ⟨s₁, h0_s1, hs1_t, hnz_s1, hno_p3_s1⟩
        by_cases he0_s1 : ∃ j₀ j₁ : Fin 4, j₀ ≠ j₁ ∧
            R j₀ s₁ = 0 ∧ R j₀ t = 0 ∧ R j₁ s₁ = 0 ∧ R j₁ t = 0
        · exact Or.inr (Or.inl (hmake_branch2 s₁ t h0_s1 ht0 hs1_t hnz_s1 he0_s1))
        · exact Or.inl ⟨s₁, t, h0_s1, ht0, hs1_t, hnz_s1,
            fun j₀ j₁ hj hp ↦ he0_s1 ⟨j₀, j₁, hj, hp⟩, hno_p3_s1⟩
    · exact Or.inl ⟨σ₁, σ₂, h01, h02, h12, hno_zr,
        fun j₀ j₁ hj hp ↦ he0 ⟨j₀, j₁, hj, hp⟩, hp3⟩

/-! ### Section 4 (cont.): `s = 1` `625`-Bit Shift-Scale Mask Solver (Cases A & B) -/

private lemma exists_two_true_of_ble2_fin4 (f : Fin 4 → Bool) :
    Nat.ble 2
      (Nat.add
        (Nat.add (if f 0 then 1 else 0) (if f 1 then 1 else 0))
        (Nat.add (if f 2 then 1 else 0) (if f 3 then 1 else 0))) = true →
    ∃ m₁ m₂ : Fin 4, m₁ ≠ m₂ ∧ f m₁ = true ∧ f m₂ = true := by
  revert f; decide

private lemma isExcS1B_false_of_good {k : ℕ}
    (R : Fin 4 → Fin k → ZMod 5)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 4, R i b = μ * R i a)
    {σ₀ τ₁ τ₂ : Fin k} (hgood : IsS1MaskGoodTriple R σ₀ τ₁ τ₂)
    (ρ : Equiv.Perm (Fin 4))
    (ε : Fin 4 → ZMod 5) (hε : ∀ m : Fin 4, ε m ≠ 0)
    (sc : Fin 3 → ZMod 5) (hsc : ∀ b : Fin 3, sc b ≠ 0) :
    let σ_fn : Fin 3 → Fin k := ![σ₀, τ₁, τ₂]
    let v : Fin 4 → Fin 3 → ZMod 5 := fun m b ↦ ε m * (sc b * R (ρ m) (σ_fn b))
    isExcS1B
      ((v 0 0).val, (v 0 1).val, (v 0 2).val)
      ((v 1 0).val, (v 1 1).val, (v 1 2).val)
      ((v 2 0).val, (v 2 1).val, (v 2 2).val)
      ((v 3 0).val, (v 3 1).val, (v 3 2).val) = false := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases hgood with ⟨h01, h02, h12, hnz, hno_e0, hno_p3⟩
  intro σ_fn v
  have hσ_inj : Function.Injective σ_fn := inj_vec3 h01 h02 h12
  have hv_col_wt : ∀ b : Fin 3,
      2 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun m ↦ v m b ≠ 0)).card := by
    intro b
    let S0 := (Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i (σ_fn b) ≠ 0)
    let S1 := (Finset.univ : Finset (Fin 4)).filter (fun m ↦ v m b ≠ 0)
    have himg : S0 = S1.image ρ := by
      ext i
      simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hr
        refine ⟨ρ.symm i, ?_, ρ.apply_symm_apply i⟩
        dsimp [v]; rw [ρ.apply_symm_apply]
        exact mul_ne_zero (hε _) (mul_ne_zero (hsc b) hr)
      · rintro ⟨m, hvm, rfl⟩
        intro h0; apply hvm; dsimp [v]; rw [h0, mul_zero, mul_zero]
    rw [← Finset.card_image_of_injective S1 ρ.injective, ← himg]
    exact hcol_wt (σ_fn b)
  have hblt4 : ∀ b : Fin 3,
      Nat.blt (wtVec4B ((v 0 b).val, (v 1 b).val, (v 2 b).val, (v 3 b).val)) 2 = false := by
    intro b
    apply Bool.eq_false_iff.mpr
    intro htrue
    rcases (wtVec4B_blt2_iff (v 0 b) (v 1 b) (v 2 b) (v 3 b)).mp htrue with
      h3 | h3 | h3 | h3
    · exact wt4_ge2_no_three_zeros (hv_col_wt b) (by decide : (0 : Fin 4) ≠ 1)
        (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2) h3
    · exact wt4_ge2_no_three_zeros (hv_col_wt b) (by decide : (0 : Fin 4) ≠ 1)
        (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 3) h3
    · exact wt4_ge2_no_three_zeros (hv_col_wt b) (by decide : (0 : Fin 4) ≠ 2)
        (by decide : (0 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 3) h3
    · exact wt4_ge2_no_three_zeros (hv_col_wt b) (by decide : (1 : Fin 4) ≠ 2)
        (by decide : (1 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 3) h3
  have hcnz : ∀ b : Fin 3, ¬ (v 0 b = 0 ∧ v 1 b = 0 ∧ v 2 b = 0 ∧ v 3 b = 0) := by
    intro b ⟨z0, z1, z2, _⟩
    exact wt4_ge2_no_three_zeros (hv_col_wt b) (by decide : (0 : Fin 4) ≠ 1)
      (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2) ⟨z0, z1, z2⟩
  have hpeq4 : ∀ b1 b2 : Fin 3, b1 ≠ b2 →
      eqVec4B (projLine4B ((v 0 b1).val, (v 1 b1).val, (v 2 b1).val, (v 3 b1).val))
        (projLine4B ((v 0 b2).val, (v 1 b2).val, (v 2 b2).val, (v 3 b2).val)) = false := by
    intro b1 b2 hb12
    apply Bool.eq_false_iff.mpr
    intro htrue
    have heq := (eqVec4B_iff _ _).mp htrue
    rcases projLine4B_eq_imp_prop (fun m ↦ v m b1) (fun m ↦ v m b2)
      (hcnz b1) (hcnz b2) heq with ⟨μ, _, hμ⟩
    apply hcol_nonprop (σ_fn b1) (σ_fn b2) (fun h ↦ hb12 (hσ_inj h))
    refine ⟨(sc b2)⁻¹ * μ * sc b1, fun i ↦ ?_⟩
    have hm := hμ (ρ.symm i)
    dsimp [v] at hm; rw [ρ.apply_symm_apply] at hm
    have hm' : sc b2 * R i (σ_fn b2) = μ * (sc b1 * R i (σ_fn b1)) := by
      have : ε (ρ.symm i) * (sc b2 * R i (σ_fn b2)) =
          ε (ρ.symm i) * (μ * (sc b1 * R i (σ_fn b1))) := by linear_combination hm
      exact mul_left_cancel₀ (hε _) this
    calc R i (σ_fn b2) = (sc b2)⁻¹ * (sc b2 * R i (σ_fn b2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hsc b2), one_mul]
      _ = (sc b2)⁻¹ * (μ * (sc b1 * R i (σ_fn b1))) := by rw [hm']
      _ = (sc b2)⁻¹ * μ * sc b1 * R i (σ_fn b1) := by ring
  have he0_false :
      Nat.ble 2
        (Nat.add
          (Nat.add (if isE0RowB ((v 0 0).val, (v 0 1).val, (v 0 2).val) then 1 else 0)
                   (if isE0RowB ((v 1 0).val, (v 1 1).val, (v 1 2).val) then 1 else 0))
          (Nat.add (if isE0RowB ((v 2 0).val, (v 2 1).val, (v 2 2).val) then 1 else 0)
                   (if isE0RowB ((v 3 0).val, (v 3 1).val, (v 3 2).val) then 1 else 0))) =
      false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    rcases exists_two_true_of_ble2_fin4
      (fun m ↦ isE0RowB ((v m 0).val, (v m 1).val, (v m 2).val)) htrue with
      ⟨m₁, m₂, hm12, he1, he2⟩
    unfold isE0RowB at he1 he2
    simp only [Bool.and_eq_true, Nat.beq_eq, ZMod.val_eq_zero] at he1 he2
    have hz : ∀ m : Fin 4, v m 1 = 0 ∧ v m 2 = 0 → R (ρ m) τ₁ = 0 ∧ R (ρ m) τ₂ = 0 := by
      intro m ⟨z1, z2⟩
      dsimp [v, σ_fn] at z1 z2
      exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp z1).resolve_left (hε m))).resolve_left (hsc 1),
        (mul_eq_zero.mp ((mul_eq_zero.mp z2).resolve_left (hε m))).resolve_left (hsc 2)⟩
    rcases hz m₁ he1 with ⟨a1, b1⟩
    rcases hz m₂ he2 with ⟨a2, b2⟩
    exact hno_e0 (ρ m₁) (ρ m₂) (fun h ↦ hm12 (ρ.injective h)) ⟨a1, b1, a2, b2⟩
  have hr_nz : ∀ m : Fin 4, ¬ (v m 0 = 0 ∧ v m 1 = 0 ∧ v m 2 = 0) := by
    intro m ⟨z0, z1, z2⟩
    dsimp [v, σ_fn] at z0 z1 z2
    rcases hnz (ρ m) with h | h | h
    · exact h ((mul_eq_zero.mp ((mul_eq_zero.mp z0).resolve_left (hε m))).resolve_left (hsc 0))
    · exact h ((mul_eq_zero.mp ((mul_eq_zero.mp z1).resolve_left (hε m))).resolve_left (hsc 1))
    · exact h ((mul_eq_zero.mp ((mul_eq_zero.mp z2).resolve_left (hε m))).resolve_left (hsc 2))
  have hnot_p3 : ∀ {m₀ m₁ m₂ : Fin 4}, m₀ ≠ m₁ → m₀ ≠ m₂ → m₁ ≠ m₂ →
      (eqVec3B (projLine3B ((v m₀ 0).val, (v m₀ 1).val, (v m₀ 2).val))
        (projLine3B ((v m₁ 0).val, (v m₁ 1).val, (v m₁ 2).val)) &&
       eqVec3B (projLine3B ((v m₀ 0).val, (v m₀ 1).val, (v m₀ 2).val))
        (projLine3B ((v m₂ 0).val, (v m₂ 1).val, (v m₂ 2).val))) = false := by
    intro m₀ m₁ m₂ d01 d02 d12
    apply Bool.eq_false_iff.mpr
    intro htrue
    rw [Bool.and_eq_true, eqVec3B_iff, eqVec3B_iff] at htrue
    rcases projLine3B_eq_imp_prop (v m₀) (v m₁) (hr_nz m₀) (hr_nz m₁) htrue.1 with ⟨ν₁, _, hν₁⟩
    rcases projLine3B_eq_imp_prop (v m₀) (v m₂) (hr_nz m₀) (hr_nz m₂) htrue.2 with ⟨ν₂, _, hν₂⟩
    have hunscale : ∀ (m : Fin 4) (ν : ZMod 5), (∀ b : Fin 3, v m b = ν * v m₀ b) →
        ∀ b : Fin 3, R (ρ m) (σ_fn b) = ((ε m)⁻¹ * ν * ε m₀) * R (ρ m₀) (σ_fn b) := by
      intro m ν hν b
      have hb := hν b
      dsimp [v] at hb
      have h1 : sc b * R (ρ m) (σ_fn b) = ((ε m)⁻¹ * ν * ε m₀) * (sc b * R (ρ m₀) (σ_fn b)) := by
        calc sc b * R (ρ m) (σ_fn b)
            = (ε m)⁻¹ * (ε m * (sc b * R (ρ m) (σ_fn b))) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hε m), one_mul]
          _ = (ε m)⁻¹ * (ν * (ε m₀ * (sc b * R (ρ m₀) (σ_fn b)))) := by rw [hb]
          _ = ((ε m)⁻¹ * ν * ε m₀) * (sc b * R (ρ m₀) (σ_fn b)) := by ring
      have h2 : sc b * R (ρ m) (σ_fn b) =
          sc b * (((ε m)⁻¹ * ν * ε m₀) * R (ρ m₀) (σ_fn b)) := by linear_combination h1
      exact mul_left_cancel₀ (hsc b) h2
    have hu1 := hunscale m₁ ν₁ hν₁
    have hu2 := hunscale m₂ ν₂ hν₂
    exact hno_p3 ⟨ρ m₀, ρ m₁, ρ m₂, (ε m₁)⁻¹ * ν₁ * ε m₀, (ε m₂)⁻¹ * ν₂ * ε m₀,
      fun h ↦ d01 (ρ.injective h), fun h ↦ d02 (ρ.injective h), fun h ↦ d12 (ρ.injective h),
      ⟨hu1 0, hu1 1, hu1 2⟩, ⟨hu2 0, hu2 1, hu2 2⟩⟩
  unfold isExcS1B
  dsimp only
  rw [hblt4 0, hblt4 1, hblt4 2]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [hpeq4 0 1 (by decide), hpeq4 0 2 (by decide), hpeq4 1 2 (by decide)]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [he0_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hnot_p3 (by decide) (by decide) (by decide),
    hnot_p3 (by decide) (by decide) (by decide),
    hnot_p3 (by decide) (by decide) (by decide),
    hnot_p3 (by decide) (by decide) (by decide)]
  rfl

private lemma lift_checkS1First4B (v : Fin 4 → Fin 3 → ZMod 5)
    (hchk : checkS1First4B
      ((v 0 0).val, (v 0 1).val, (v 0 2).val)
      ((v 1 0).val, (v 1 1).val, (v 1 2).val)
      ((v 2 0).val, (v 2 1).val, (v 2 2).val)
      ((v 3 0).val, (v 3 1).val, (v 3 2).val) = true)
    (t0 q1 q2 q3 : ZMod 5) :
    ∃ (u0 : ℕ) (x1 x2 : ZMod 5),
      u0 ∈ ([1, 2, 3] : List ℕ) ∧ x1 ≠ 0 ∧ x2 ≠ 0 ∧
      (v 0 0 * (u0 : ZMod 5) + v 0 1 * x1 + v 0 2 * x2) ≠ t0 ∧
      isGood123 (v 1 0 * (u0 : ZMod 5) + v 1 1 * x1 + v 1 2 * x2 + q1) = true ∧
      isGood123 (v 2 0 * (u0 : ZMod 5) + v 2 1 * x1 + v 2 2 * x2 + q2) = true ∧
      isGood123 (v 3 0 * (u0 : ZMod 5) + v 3 1 * x1 + v 3 2 * x2 + q3) = true := by
  unfold checkS1First4B at hchk
  have hacc := Nat.eq_of_beq_eq_true hchk
  let t1 : ZMod 5 := -q1
  let t2 : ZMod 5 := -q2
  let t3 : ZMod 5 := -q3
  have htb : full625Mask.testBit (125 * t0.val + (25 * t1.val + 5 * t2.val + t3.val)) = true := by
    have h := full625Mask_bit_ok t0.val (ZMod.val_lt t0) t1.val (ZMod.val_lt t1)
      t2.val (ZMod.val_lt t2) t3.val (ZMod.val_lt t3)
    have hidx : 125 * t0.val + 25 * t1.val + 5 * t2.val + t3.val =
        125 * t0.val + (25 * t1.val + 5 * t2.val + t3.val) := by omega
    rwa [hidx] at h
  rw [← hacc] at htb
  rcases testBit_foldl3_or [1, 2, 3] [1, 2, 3, 4] [1, 2, 3, 4] _ _ htb with
    ⟨u0, hu0, u1, hu1, u2, hu2, hbit⟩
  change (m4_4D (dot3Mod5 ((v 0 0).val, (v 0 1).val, (v 0 2).val) u0 u1 u2) *
    (mX3D (dot3Mod5 ((v 1 0).val, (v 1 1).val, (v 1 2).val) u0 u1 u2) *
      (mY2D (dot3Mod5 ((v 2 0).val, (v 2 1).val, (v 2 2).val) u0 u1 u2) *
       mZ1D (dot3Mod5 ((v 3 0).val, (v 3 1).val, (v 3 2).val) u0 u1 u2)))).testBit
      (125 * t0.val + (25 * t1.val + 5 * t2.val + t3.val)) = true at hbit
  rw [← Nat.mul_assoc (mX3D _),
    zmod5_val_mod5_dot3 (v 0 0) (v 0 1) (v 0 2) u0 u1 u2,
    zmod5_val_mod5_dot3 (v 1 0) (v 1 1) (v 1 2) u0 u1 u2,
    zmod5_val_mod5_dot3 (v 2 0) (v 2 1) (v 2 2) u0 u1 u2,
    zmod5_val_mod5_dot3 (v 3 0) (v 3 1) (v 3 2) u0 u1 u2] at hbit
  let p : Fin 4 → ZMod 5 := fun m ↦
    v m 0 * (u0 : ZMod 5) + v m 1 * (u1 : ZMod 5) + v m 2 * (u2 : ZMod 5)
  rw [mask4D_4333_bit_iff (ZMod.val_lt (p 0)) (ZMod.val_lt (p 1))
    (ZMod.val_lt (p 2)) (ZMod.val_lt (p 3))
    (ZMod.val_lt t0) (ZMod.val_lt t1)
    (ZMod.val_lt t2) (ZMod.val_lt t3),
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbit
  refine ⟨u0, (u1 : ZMod 5), (u2 : ZMod 5), hu0,
    zmod5_ne_zero_of_mem_1234 hu1, zmod5_ne_zero_of_mem_1234 hu2,
    ne_of_sub_mod_ne_zero (p 0) t0 hbit.1, ?_, ?_, ?_⟩
  · have hg1 := isGood123_of_sub_mod (p 1) t1 ⟨hbit.2.1, hbit.2.2.1⟩
    simpa [p, t1, sub_neg_eq_add] using hg1
  · have hg2 := isGood123_of_sub_mod (p 2) t2 ⟨hbit.2.2.2.1, hbit.2.2.2.2.1⟩
    simpa [p, t2, sub_neg_eq_add] using hg2
  · have hg3 := isGood123_of_sub_mod (p 3) t3 ⟨hbit.2.2.2.2.2.1, hbit.2.2.2.2.2.2⟩
    simpa [p, t3, sub_neg_eq_add] using hg3

private lemma swap12Sign_exists_sign_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      if (a.val, b.val, c.val) ∈ sign62Nat then
        ([1, 4] : List (ZMod 5)).any fun δ ↦
          decide (swap12Sign (a.val, b.val, c.val) =
            ((δ * a).val, (δ * c).val, (δ * b).val))
      else true) = true := by
  decide

private lemma swap12Sign_exists_sign (a b c : ZMod 5)
    (hmem : (a.val, b.val, c.val) ∈ sign62Nat) :
    ∃ δ : ZMod 5, (δ = 1 ∨ δ = 4) ∧
      swap12Sign (a.val, b.val, c.val) = ((δ * a).val, (δ * c).val, (δ * b).val) := by
  have hall := swap12Sign_exists_sign_bool
  rw [List.all_eq_true] at hall; have h1 := hall a (mem_listZ5 a)
  rw [List.all_eq_true] at h1; have h2 := h1 b (mem_listZ5 b)
  rw [List.all_eq_true] at h2; have h3 := h2 c (mem_listZ5 c)
  simp only [hmem, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h3
  rcases h3 with ⟨δ, hδ_mem, heq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ_mem
  exact ⟨δ, hδ_mem, heq⟩

private lemma swap12Sign_mem_invol_of_mem {v : Vec3Nat} (hv : v ∈ sign62Nat) :
    swap12Sign v ∈ sign62Nat ∧ swap12Sign (swap12Sign v) = v := by
  have hall := swap12Sign_mem_and_invol
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall v hv)

private lemma minNat_eq_min (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h]; simp [Nat.min_eq_left h]
  · have h' : ¬ Nat.ble a b = true := by rw [Nat.ble_eq]; exact h
    rw [Bool.eq_false_iff.mpr h']
    simp [Nat.min_eq_right (Nat.le_of_not_le h)]

private lemma minIdx3_perm {u : Fin 4 → Vec3Nat} {π : Equiv.Perm (Fin 4)} (hπ0 : π 0 = 0) :
    minIdx3 (u (π 1)) (u (π 2)) (u (π 3)) = minIdx3 (u 1) (u 2) (u 3) := by
  have hset : ({π 1, π 2, π 3} : Finset (Fin 4)) = {1, 2, 3} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · have hne : π 1 ≠ 0 := fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (π.injective (h.trans hπ0.symm))
        generalize π 1 = y at hne; fin_cases y <;> tauto
      · have hne : π 2 ≠ 0 := fun h ↦ (by decide : (2 : Fin 4) ≠ 0) (π.injective (h.trans hπ0.symm))
        generalize π 2 = y at hne; fin_cases y <;> tauto
      · have hne : π 3 ≠ 0 := fun h ↦ (by decide : (3 : Fin 4) ≠ 0) (π.injective (h.trans hπ0.symm))
        generalize π 3 = y at hne; fin_cases y <;> tauto
    · intro hx
      have hne0 : x ≠ 0 := by rcases hx with rfl | rfl | rfl <;> decide
      have hy : π.symm x ≠ 0 := fun h ↦ hne0 (by rw [← π.apply_symm_apply x, h, hπ0])
      have hrestore := (π.apply_symm_apply x).symm
      generalize π.symm x = z at hy hrestore
      fin_cases z
      · exact False.elim (hy rfl)
      · exact Or.inl hrestore
      · exact Or.inr (Or.inl hrestore)
      · exact Or.inr (Or.inr hrestore)
  have hmem1 : π 1 ∈ ({1, 2, 3} : Finset (Fin 4)) := by rw [← hset]; simp
  have hmem2 : π 2 ∈ ({1, 2, 3} : Finset (Fin 4)) := by rw [← hset]; simp
  have hmem3 : π 3 ∈ ({1, 2, 3} : Finset (Fin 4)) := by rw [← hset]; simp
  have hr1 : (1 : Fin 4) ∈ ({π 1, π 2, π 3} : Finset (Fin 4)) := by rw [hset]; simp
  have hr2 : (2 : Fin 4) ∈ ({π 1, π 2, π 3} : Finset (Fin 4)) := by rw [hset]; simp
  have hr3 : (3 : Fin 4) ∈ ({π 1, π 2, π 3} : Finset (Fin 4)) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3 hr1 hr2 hr3
  simp only [minIdx3, minNat_eq_min]
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · rcases hr1 with h | h | h <;> rw [← h] <;> omega
    · rcases hr2 with h | h | h <;> rw [← h] <;> omega
    · rcases hr3 with h | h | h <;> rw [← h] <;> omega
  · refine le_min ?_ (le_min ?_ ?_)
    · rcases hmem1 with h | h | h <;> rw [h] <;> omega
    · rcases hmem2 with h | h | h <;> rw [h] <;> omega
    · rcases hmem3 with h | h | h <;> rw [h] <;> omega

/-- **`s = 1` Mask-Certified Shift-Scale Solver over `ZMod 5` (`c ∈ {1..5}`, All `k ≥ 3`)**:
when `(σ₀, σ₁, σ₂)` is an `s = 1` mask-good triple (`IsS1MaskGoodTriple R σ₀ σ₁ σ₂`) of
`R : Fin 4 → Fin k → ZMod 5` (every column of weight `≥ 2`, no two columns proportional) and
`ψ : Fin k → ℝ` is supported on `σ₀`, there exist `c ∈ {1, 2, 3, 4, 5}` and `y : Fin k → ZMod 5`
making all `k` scaled basis shifts and all `4` scaled `R`-row shifts at least `1 / 6` from `ℤ`. -/
theorem exists_f5_shift_scale_s1_mask {k : ℕ}
    {σ₀ σ₁ σ₂ : Fin k}
    (ψ : Fin k → ℝ) (hψ_zero : ∀ a : Fin k, a ≠ σ₀ → ψ a = 0)
    (β : Fin 4 → ℝ) (R : Fin 4 → Fin k → ZMod 5)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 4, R i b = μ * R i a)
    (hgood : IsS1MaskGoodTriple R σ₀ σ₁ σ₂) :
    ∃ (c : ℕ) (y : Fin k → ZMod 5),
      1 ≤ c ∧ c ≤ 5 ∧
      (∀ a : Fin k, (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * ψ a + ((y a).val : ℝ) / 5)) ∧
      (∀ i : Fin 4,
        (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- Unify Case A (`∃ i₀, R i₀ σ₁ ≠ 0 ∧ R i₀ σ₂ ≠ 0`) and Case B (`∀ i, R i σ₁ = 0 ∨ R i σ₂ = 0`)
  -- into a single `checkS1Any4B = true` witness:
  have hex_any : ∃ (τ₁ τ₂ : Fin k) (sc0 sc1 sc2 : ZMod 5)
      (ρ1 : Equiv.Perm (Fin 4)) (ε1 : Fin 4 → ZMod 5),
      σ₀ ≠ τ₁ ∧ σ₀ ≠ τ₂ ∧ τ₁ ≠ τ₂ ∧
      (sc0 = 1 ∨ sc0 = 4) ∧ sc1 ≠ 0 ∧ sc2 ≠ 0 ∧
      (∀ m : Fin 4, ε1 m = 1 ∨ ε1 m = 4) ∧
      checkS1Any4B
        ((ε1 0 * (sc0 * R (ρ1 0) σ₀)).val, (ε1 0 * (sc1 * R (ρ1 0) τ₁)).val,
          (ε1 0 * (sc2 * R (ρ1 0) τ₂)).val)
        ((ε1 1 * (sc0 * R (ρ1 1) σ₀)).val, (ε1 1 * (sc1 * R (ρ1 1) τ₁)).val,
          (ε1 1 * (sc2 * R (ρ1 1) τ₂)).val)
        ((ε1 2 * (sc0 * R (ρ1 2) σ₀)).val, (ε1 2 * (sc1 * R (ρ1 2) τ₁)).val,
          (ε1 2 * (sc2 * R (ρ1 2) τ₂)).val)
        ((ε1 3 * (sc0 * R (ρ1 3) σ₀)).val, (ε1 3 * (sc1 * R (ρ1 3) τ₁)).val,
          (ε1 3 * (sc2 * R (ρ1 3) τ₂)).val) = true := by
    by_cases hcaseA : ∃ i₀ : Fin 4, R i₀ σ₁ ≠ 0 ∧ R i₀ σ₂ ≠ 0
    · -- Case A: some row `i₀` has `R i₀ σ₁ ≠ 0 ∧ R i₀ σ₂ ≠ 0`:
      rcases hcaseA with ⟨i₀, hi₀_1, hi₀_2⟩
      rcases sign012_exists (R i₀ σ₀) with ⟨sc0, hsc0, ha0_012⟩
      let ρ_init : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
      have hρ_init_0 : ρ_init 0 = i₀ := Equiv.swap_apply_left 0 i₀
      let sc1_a : ZMod 5 := (R i₀ σ₁)⁻¹
      let sc2_a : ZMod 5 := (R i₀ σ₂)⁻¹
      have hrow_nz_a : ∀ m : Fin 4,
          ¬ (sc0 * R (ρ_init m) σ₀ = 0 ∧
             sc1_a * R (ρ_init m) σ₁ = 0 ∧
             sc2_a * R (ρ_init m) σ₂ = 0) := by
        intro m ⟨z0, z1, z2⟩
        rcases hgood.2.2.2.1 (ρ_init m) with h | h | h
        · exact h ((mul_eq_zero.mp z0).resolve_left (sign_ne_zero_z5 hsc0))
        · exact h ((mul_eq_zero.mp z1).resolve_left (inv_ne_zero hi₀_1))
        · exact h ((mul_eq_zero.mp z2).resolve_left (inv_ne_zero hi₀_2))
      rcases sign_norm_vec3_exists _ _ _ (hrow_nz_a 1) with ⟨e1, he1, hm1⟩
      rcases sign_norm_vec3_exists _ _ _ (hrow_nz_a 2) with ⟨e2, he2, hm2⟩
      rcases sign_norm_vec3_exists _ _ _ (hrow_nz_a 3) with ⟨e3, he3, hm3⟩
      let r1N : Vec3Nat :=
        ((e1 * (sc0 * R (ρ_init 1) σ₀)).val, (e1 * (sc1_a * R (ρ_init 1) σ₁)).val,
         (e1 * (sc2_a * R (ρ_init 1) σ₂)).val)
      let r2N : Vec3Nat :=
        ((e2 * (sc0 * R (ρ_init 2) σ₀)).val, (e2 * (sc1_a * R (ρ_init 2) σ₁)).val,
         (e2 * (sc2_a * R (ρ_init 2) σ₂)).val)
      let r3N : Vec3Nat :=
        ((e3 * (sc0 * R (ρ_init 3) σ₀)).val, (e3 * (sc1_a * R (ρ_init 3) σ₁)).val,
         (e3 * (sc2_a * R (ρ_init 3) σ₂)).val)
      -- Orient `(τ₁, τ₂)` so `minIdx3 u1 u2 u3 ≤ minIdx3 (swap12Sign u1) ...`:
      have hex_orient : ∃ (τ₁ τ₂ : Fin k) (f1 f2 f3 : ZMod 5),
          IsS1MaskGoodTriple R σ₀ τ₁ τ₂ ∧
          R i₀ τ₁ ≠ 0 ∧ R i₀ τ₂ ≠ 0 ∧
          (f1 = 1 ∨ f1 = 4) ∧ (f2 = 1 ∨ f2 = 4) ∧ (f3 = 1 ∨ f3 = 4) ∧
          let sc1 := (R i₀ τ₁)⁻¹
          let sc2 := (R i₀ τ₂)⁻¹
          let u1 : Vec3Nat :=
            ((f1 * (sc0 * R (ρ_init 1) σ₀)).val, (f1 * (sc1 * R (ρ_init 1) τ₁)).val,
             (f1 * (sc2 * R (ρ_init 1) τ₂)).val)
          let u2 : Vec3Nat :=
            ((f2 * (sc0 * R (ρ_init 2) σ₀)).val, (f2 * (sc1 * R (ρ_init 2) τ₁)).val,
             (f2 * (sc2 * R (ρ_init 2) τ₂)).val)
          let u3 : Vec3Nat :=
            ((f3 * (sc0 * R (ρ_init 3) σ₀)).val, (f3 * (sc1 * R (ρ_init 3) τ₁)).val,
             (f3 * (sc2 * R (ρ_init 3) τ₂)).val)
          u1 ∈ sign62Nat ∧ u2 ∈ sign62Nat ∧ u3 ∈ sign62Nat ∧
          Nat.ble (minIdx3 u1 u2 u3)
            (minIdx3 (swap12Sign u1) (swap12Sign u2) (swap12Sign u3)) = true := by
        rcases ble_total_nat (minIdx3 r1N r2N r3N)
          (minIdx3 (swap12Sign r1N) (swap12Sign r2N) (swap12Sign r3N)) with hle | hge
        · exact ⟨σ₁, σ₂, e1, e2, e3, hgood, hi₀_1, hi₀_2, he1, he2, he3, hm1, hm2, hm3, hle⟩
        · rcases swap12Sign_exists_sign _ _ _ hm1 with ⟨δ1, hδ1, hsw1⟩
          rcases swap12Sign_exists_sign _ _ _ hm2 with ⟨δ2, hδ2, hsw2⟩
          rcases swap12Sign_exists_sign _ _ _ hm3 with ⟨δ3, hδ3, hsw3⟩
          rcases swap12Sign_mem_invol_of_mem hm1 with ⟨hsm1, hinv1⟩
          rcases swap12Sign_mem_invol_of_mem hm2 with ⟨hsm2, hinv2⟩
          rcases swap12Sign_mem_invol_of_mem hm3 with ⟨hsm3, hinv3⟩
          refine ⟨σ₂, σ₁, δ1 * e1, δ2 * e2, δ3 * e3, hgood.swap12, hi₀_2, hi₀_1,
            sign_mul_mem_14 hδ1 he1, sign_mul_mem_14 hδ2 he2, sign_mul_mem_14 hδ3 he3, ?_⟩
          dsimp only
          have hu1_eq : (((δ1 * e1) * (sc0 * R (ρ_init 1) σ₀)).val,
              ((δ1 * e1) * ((R i₀ σ₂)⁻¹ * R (ρ_init 1) σ₂)).val,
              ((δ1 * e1) * ((R i₀ σ₁)⁻¹ * R (ρ_init 1) σ₁)).val) = swap12Sign r1N := by
            dsimp [r1N, sc1_a, sc2_a] at hsw1 ⊢
            rw [hsw1]; simp only [mul_assoc]
          have hu2_eq : (((δ2 * e2) * (sc0 * R (ρ_init 2) σ₀)).val,
              ((δ2 * e2) * ((R i₀ σ₂)⁻¹ * R (ρ_init 2) σ₂)).val,
              ((δ2 * e2) * ((R i₀ σ₁)⁻¹ * R (ρ_init 2) σ₁)).val) = swap12Sign r2N := by
            dsimp [r2N, sc1_a, sc2_a] at hsw2 ⊢
            rw [hsw2]; simp only [mul_assoc]
          have hu3_eq : (((δ3 * e3) * (sc0 * R (ρ_init 3) σ₀)).val,
              ((δ3 * e3) * ((R i₀ σ₂)⁻¹ * R (ρ_init 3) σ₂)).val,
              ((δ3 * e3) * ((R i₀ σ₁)⁻¹ * R (ρ_init 3) σ₁)).val) = swap12Sign r3N := by
            dsimp [r3N, sc1_a, sc2_a] at hsw3 ⊢
            rw [hsw3]; simp only [mul_assoc]
          rw [hu1_eq, hu2_eq, hu3_eq, hinv1, hinv2, hinv3]
          exact ⟨hsm1, hsm2, hsm3, hge⟩
      rcases hex_orient with
        ⟨τ₁, τ₂, f1, f2, f3, hgood_t, hi₀_t1, hi₀_t2, hf1, hf2, hf3,
         hu1_m, hu2_m, hu3_m, hble_u⟩
      let sc1 : ZMod 5 := (R i₀ τ₁)⁻¹
      let sc2 : ZMod 5 := (R i₀ τ₂)⁻¹
      let a0 : ℕ := (sc0 * R i₀ σ₀).val
      have hall_A : allUnorderedTriplesVec (s1SymPred a0) sign62Nat = true := by
        dsimp [a0]
        rcases ha0_012 with ha | ha | ha <;> rw [ha]
        · exact f5_s1_codim5_caseA_0
        · exact f5_s1_codim5_caseA_1
        · exact f5_s1_codim5_caseA_2
      let f_fn : Fin 4 → ZMod 5 := ![1, f1, f2, f3]
      let u_fn : Fin 4 → Vec3Nat := fun m ↦
        ((f_fn m * (sc0 * R (ρ_init m) σ₀)).val,
         (f_fn m * (sc1 * R (ρ_init m) τ₁)).val,
         (f_fn m * (sc2 * R (ρ_init m) τ₂)).val)
      have hex_π : ∃ π : Equiv.Perm (Fin 4), π 0 = 0 ∧
          s1SymPred a0 (u_fn (π 1)) (u_fn (π 2)) (u_fn (π 3)) = true := by
        rcases of_allUnorderedTriplesVec hall_A hu1_m hu2_m hu3_m with
          hp | hp | hp | hp | hp | hp
        · exact ⟨Equiv.refl (Fin 4), rfl, hp⟩
        · exact ⟨mkPerm4 0 1 3 2 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), rfl, hp⟩
        · exact ⟨mkPerm4 0 2 1 3 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), rfl, hp⟩
        · exact ⟨mkPerm4 0 2 3 1 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), rfl, hp⟩
        · exact ⟨mkPerm4 0 3 1 2 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), rfl, hp⟩
        · exact ⟨mkPerm4 0 3 2 1 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), rfl, hp⟩
      rcases hex_π with ⟨π, hπ0, hsym_true⟩
      have hmin1 := minIdx3_perm (u := u_fn) hπ0
      have hmin2 := minIdx3_perm (u := fun m ↦ swap12Sign (u_fn m)) hπ0
      unfold s1SymPred at hsym_true
      dsimp only at hsym_true
      rw [hmin1, hmin2] at hsym_true
      change (if !(Nat.ble (minIdx3 (u_fn 1) (u_fn 2) (u_fn 3))
        (minIdx3 (swap12Sign (u_fn 1)) (swap12Sign (u_fn 2)) (swap12Sign (u_fn 3)))) then true
        else checkS1Any4B (a0, 1, 1) (u_fn (π 1)) (u_fn (π 2)) (u_fn (π 3)) ||
          isExcS1B (a0, 1, 1) (u_fn (π 1)) (u_fn (π 2)) (u_fn (π 3))) = true at hsym_true
      change Nat.ble (minIdx3 (u_fn 1) (u_fn 2) (u_fn 3))
        (minIdx3 (swap12Sign (u_fn 1)) (swap12Sign (u_fn 2)) (swap12Sign (u_fn 3))) =
        true at hble_u
      rw [hble_u] at hsym_true
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsym_true
      let ρ1 : Equiv.Perm (Fin 4) := ρ_init * π
      let ε1 : Fin 4 → ZMod 5 := fun m ↦ f_fn (π m)
      have hε1 : ∀ m : Fin 4, ε1 m = 1 ∨ ε1 m = 4 := by
        intro m
        dsimp [ε1]
        generalize π m = z
        fin_cases z
        · exact Or.inl rfl
        · exact hf1
        · exact hf2
        · exact hf3
      let sc_fn : Fin 3 → ZMod 5 := ![sc0, sc1, sc2]
      have hsc_nz : ∀ b : Fin 3, sc_fn b ≠ 0 := by
        intro b; fin_cases b
        · exact sign_ne_zero_z5 hsc0
        · exact inv_ne_zero hi₀_t1
        · exact inv_ne_zero hi₀_t2
      have hexc := isExcS1B_false_of_good R hcol_wt hcol_nonprop hgood_t ρ1
        ε1 (fun m ↦ sign_ne_zero_z5 (hε1 m)) sc_fn hsc_nz
      have hu0_eq : ((ε1 0 * (sc0 * R (ρ1 0) σ₀)).val, (ε1 0 * (sc1 * R (ρ1 0) τ₁)).val,
          (ε1 0 * (sc2 * R (ρ1 0) τ₂)).val) = (a0, 1, 1) := by
        have hρ1_0 : ρ1 0 = i₀ := by
          change ρ_init (π 0) = i₀; rw [hπ0, hρ_init_0]
        have hε1_0 : ε1 0 = 1 := by
          change f_fn (π 0) = 1; rw [hπ0]; rfl
        rw [hρ1_0, hε1_0, one_mul, one_mul, one_mul]
        dsimp [a0, sc1, sc2]
        rw [inv_mul_cancel₀ hi₀_t1, inv_mul_cancel₀ hi₀_t2]
        rfl
      dsimp [sc_fn] at hexc
      rw [hu0_eq] at hexc
      change isExcS1B (a0, 1, 1) (u_fn (π 1)) (u_fn (π 2)) (u_fn (π 3)) = false at hexc
      rw [hexc, Bool.or_false] at hsym_true
      refine ⟨τ₁, τ₂, sc0, sc1, sc2, ρ1, ε1,
        hgood_t.1, hgood_t.2.1, hgood_t.2.2.1, hsc0, inv_ne_zero hi₀_t1, inv_ne_zero hi₀_t2,
        hε1, ?_⟩
      rw [hu0_eq]; exact hsym_true
    · -- Case B: every row vanishes on `σ₁` or `σ₂`:
      have hdisj : ∀ i : Fin 4, R i σ₁ = 0 ∨ R i σ₂ = 0 := by
        intro i
        by_cases h1 : R i σ₁ = 0
        · exact Or.inl h1
        · exact Or.inr (Classical.not_not.mp fun h2 ↦ hcaseA ⟨i, h1, h2⟩)
      let S1 := (Finset.univ : Finset (Fin 4)).filter (fun i ↦ R i σ₁ ≠ 0)
      have hS1_gt1 : 1 < S1.card := by
        have hge2 : 2 ≤ S1.card := hcol_wt σ₁
        omega
      have hS1_pos : 0 < S1.card := lt_trans Nat.zero_lt_one hS1_gt1
      rcases Finset.card_pos.mp hS1_pos with ⟨i₀, hi₀_mem⟩
      rcases Finset.exists_mem_ne hS1_gt1 i₀ with ⟨i₁, hi₁_mem, hd10⟩
      have hd01 : i₀ ≠ i₁ := hd10.symm
      have hi₀_1 : R i₀ σ₁ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hi₁_1 : R i₁ σ₁ ≠ 0 := (Finset.mem_filter.mp hi₁_mem).2
      have hi₀_2 : R i₀ σ₂ = 0 := (hdisj i₀).resolve_left hi₀_1
      have hi₁_2 : R i₁ σ₂ = 0 := (hdisj i₁).resolve_left hi₁_1
      rcases exists_other_two_fin4 hd01 with ⟨i₂, i₃, hd02, hd03, hd12, hd13, hd23⟩
      let ρ1 : Equiv.Perm (Fin 4) := mkPerm4 i₀ i₁ i₂ i₃ hd01 hd02 hd03 hd12 hd13 hd23
      have hi₂_2 : R i₂ σ₂ ≠ 0 := fun z ↦
        wt4_ge2_no_three_zeros (hcol_wt σ₂) hd01 hd02 hd12 ⟨hi₀_2, hi₁_2, z⟩
      have hi₃_2 : R i₃ σ₂ ≠ 0 := fun z ↦
        wt4_ge2_no_three_zeros (hcol_wt σ₂) hd01 hd03 hd13 ⟨hi₀_2, hi₁_2, z⟩
      have hi₂_1 : R i₂ σ₁ = 0 := (hdisj i₂).resolve_right hi₂_2
      have hi₃_1 : R i₃ σ₁ = 0 := (hdisj i₃).resolve_right hi₃_2
      rcases sign012_exists (R i₀ σ₀) with ⟨sc0, hsc0, ha0_012⟩
      let sc1 : ZMod 5 := (R i₀ σ₁)⁻¹
      let sc2 : ZMod 5 := (R i₂ σ₂)⁻¹
      have hr1_nz : ¬ (sc0 * R i₁ σ₀ = 0 ∧ sc1 * R i₁ σ₁ = 0 ∧ sc2 * R i₁ σ₂ = 0) :=
        fun ⟨_, z1, _⟩ ↦ mul_ne_zero (inv_ne_zero hi₀_1) hi₁_1 z1
      have hr3_nz : ¬ (sc0 * R i₃ σ₀ = 0 ∧ sc1 * R i₃ σ₁ = 0 ∧ sc2 * R i₃ σ₂ = 0) :=
        fun ⟨_, _, z2⟩ ↦ mul_ne_zero (inv_ne_zero hi₂_2) hi₃_2 z2
      rcases sign_norm_vec3_exists _ _ _ hr1_nz with ⟨e1, he1, hm1⟩
      rcases sign_norm_vec3_exists _ _ _ hr3_nz with ⟨e3, he3, hm3⟩
      let r1N : Vec3Nat :=
        ((e1 * (sc0 * R i₁ σ₀)).val, (e1 * (sc1 * R i₁ σ₁)).val, (e1 * (sc2 * R i₁ σ₂)).val)
      let r3N : Vec3Nat :=
        ((e3 * (sc0 * R i₃ σ₀)).val, (e3 * (sc1 * R i₃ σ₁)).val, (e3 * (sc2 * R i₃ σ₂)).val)
      have hm1_c1 : r1N ∈ signC1OnlyNat := by
        unfold signC1OnlyNat
        rw [List.mem_filter]
        refine ⟨hm1, ?_⟩
        dsimp [r1N]
        rw [hi₁_2, mul_zero, mul_zero]
        have hnz : (e1 * (sc1 * R i₁ σ₁)).val ≠ 0 := by
          rw [ne_eq, ZMod.val_eq_zero]
          exact mul_ne_zero (sign_ne_zero_z5 he1) (mul_ne_zero (inv_ne_zero hi₀_1) hi₁_1)
        have hbf : Nat.beq (e1 * (sc1 * R i₁ σ₁)).val 0 = false :=
          Bool.eq_false_iff.mpr fun hb ↦ hnz (Nat.eq_of_beq_eq_true hb)
        rw [hbf]; rfl
      have hm3_c2 : r3N ∈ signC2OnlyNat := by
        unfold signC2OnlyNat
        rw [List.mem_filter]
        refine ⟨hm3, ?_⟩
        dsimp [r3N]
        rw [hi₃_1, mul_zero, mul_zero]
        have hnz : (e3 * (sc2 * R i₃ σ₂)).val ≠ 0 := by
          rw [ne_eq, ZMod.val_eq_zero]
          exact mul_ne_zero (sign_ne_zero_z5 he3) (mul_ne_zero (inv_ne_zero hi₂_2) hi₃_2)
        have hbf : Nat.beq (e3 * (sc2 * R i₃ σ₂)).val 0 = false :=
          Bool.eq_false_iff.mpr fun hb ↦ hnz (Nat.eq_of_beq_eq_true hb)
        rw [hbf]; rfl
      let a0 : ℕ := (sc0 * R i₀ σ₀).val
      have ha0_mem : a0 ∈ ([0, 1, 2] : List ℕ) := by
        dsimp [a0]; rcases ha0_012 with h | h | h <;> simp [h]
      let a2 : ℕ := (sc0 * R i₂ σ₀).val
      have hall_B := f5_s1_codim5_caseB_ok
      rw [List.all_eq_true] at hall_B; have hb1 := hall_B a0 ha0_mem
      rw [List.all_eq_true] at hb1; have hb2 := hb1 r1N hm1_c1
      rw [List.all_eq_true] at hb2; have hb3 := hb2 a2 (mem_list5_val (sc0 * R i₂ σ₀))
      rw [List.all_eq_true] at hb3; have hb4 := hb3 r3N hm3_c2
      let ε1 : Fin 4 → ZMod 5 := ![1, e1, 1, e3]
      have hε1 : ∀ m : Fin 4, ε1 m = 1 ∨ ε1 m = 4 := by
        intro m; fin_cases m
        · exact Or.inl rfl
        · exact he1
        · exact Or.inl rfl
        · exact he3
      let sc_fn : Fin 3 → ZMod 5 := ![sc0, sc1, sc2]
      have hsc_nz : ∀ b : Fin 3, sc_fn b ≠ 0 := by
        intro b; fin_cases b
        · exact sign_ne_zero_z5 hsc0
        · exact inv_ne_zero hi₀_1
        · exact inv_ne_zero hi₂_2
      have hexc := isExcS1B_false_of_good R hcol_wt hcol_nonprop hgood ρ1
        ε1 (fun m ↦ sign_ne_zero_z5 (hε1 m)) sc_fn hsc_nz
      have hv0 : ((ε1 0 * (sc0 * R (ρ1 0) σ₀)).val, (ε1 0 * (sc1 * R (ρ1 0) σ₁)).val,
          (ε1 0 * (sc2 * R (ρ1 0) σ₂)).val) = (a0, 1, 0) := by
        change ((1 * (sc0 * R i₀ σ₀)).val, (1 * (sc1 * R i₀ σ₁)).val,
          (1 * (sc2 * R i₀ σ₂)).val) = (a0, 1, 0)
        rw [one_mul, one_mul, one_mul, hi₀_2, mul_zero]
        dsimp [a0, sc1]; rw [inv_mul_cancel₀ hi₀_1]; rfl
      have hv2 : ((ε1 2 * (sc0 * R (ρ1 2) σ₀)).val, (ε1 2 * (sc1 * R (ρ1 2) σ₁)).val,
          (ε1 2 * (sc2 * R (ρ1 2) σ₂)).val) = (a2, 0, 1) := by
        change ((1 * (sc0 * R i₂ σ₀)).val, (1 * (sc1 * R i₂ σ₁)).val,
          (1 * (sc2 * R i₂ σ₂)).val) = (a2, 0, 1)
        rw [one_mul, one_mul, one_mul, hi₂_1, mul_zero]
        dsimp [a2, sc2]; rw [inv_mul_cancel₀ hi₂_2]; rfl
      dsimp [sc_fn] at hexc
      rw [hv0, hv2] at hexc
      change isExcS1B (a0, 1, 0) r1N (a2, 0, 1) r3N = false at hexc
      rw [hexc, Bool.or_false] at hb4
      refine ⟨σ₁, σ₂, sc0, sc1, sc2, ρ1, ε1,
        hgood.1, hgood.2.1, hgood.2.2.1, hsc0, inv_ne_zero hi₀_1, inv_ne_zero hi₂_2, hε1, ?_⟩
      rw [hv0, hv2]; exact hb4
  rcases hex_any with
    ⟨τ₁, τ₂, sc0, sc1, sc2, ρ1, ε1, h01_t, h02_t, h12_t, hsc0, hsc1_nz, hsc2_nz, hε1, hany⟩
  unfold checkS1Any4B at hany
  simp only [Bool.or_eq_true] at hany
  have hex_first : ∃ (ρ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ZMod 5),
      (∀ m : Fin 4, ε m = 1 ∨ ε m = 4) ∧
      checkS1First4B
        ((ε 0 * (sc0 * R (ρ 0) σ₀)).val, (ε 0 * (sc1 * R (ρ 0) τ₁)).val,
          (ε 0 * (sc2 * R (ρ 0) τ₂)).val)
        ((ε 1 * (sc0 * R (ρ 1) σ₀)).val, (ε 1 * (sc1 * R (ρ 1) τ₁)).val,
          (ε 1 * (sc2 * R (ρ 1) τ₂)).val)
        ((ε 2 * (sc0 * R (ρ 2) σ₀)).val, (ε 2 * (sc1 * R (ρ 2) τ₁)).val,
          (ε 2 * (sc2 * R (ρ 2) τ₂)).val)
        ((ε 3 * (sc0 * R (ρ 3) σ₀)).val, (ε 3 * (sc1 * R (ρ 3) τ₁)).val,
          (ε 3 * (sc2 * R (ρ 3) τ₂)).val) = true := by
    rcases hany with ((hc0_ok | hc1_ok) | hc2_ok) | hc3_ok
    · exact ⟨ρ1, ε1, hε1, hc0_ok⟩
    · let τ := mkPerm4 1 0 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      exact ⟨ρ1 * τ, fun m ↦ ε1 (τ m), fun m ↦ hε1 (τ m), hc1_ok⟩
    · let τ := mkPerm4 2 0 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      exact ⟨ρ1 * τ, fun m ↦ ε1 (τ m), fun m ↦ hε1 (τ m), hc2_ok⟩
    · let τ := mkPerm4 3 0 1 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      exact ⟨ρ1 * τ, fun m ↦ ε1 (τ m), fun m ↦ hε1 (τ m), hc3_ok⟩
  rcases hex_first with ⟨ρ, ε, hε, hfirst⟩
  rcases exists_c_one_to_five_distInt_le_sixth (5 * β (ρ 0)) with ⟨c, hc1, hc5, hc_le⟩
  have hc_le' : distInt (5 * ((c : ℝ) * β (ρ 0))) ≤ 1 / 6 := by
    have : 5 * ((c : ℝ) * β (ρ 0)) = (c : ℝ) * (5 * β (ρ 0)) := by ring
    rwa [this]
  rcases exists_badMod5_of_distInt_five_mul_le_sixth ((c : ℝ) * β (ρ 0)) hc_le' with
    ⟨bad0, hbad0⟩
  let tailSet : Finset (Fin k) :=
    (((Finset.univ : Finset (Fin k)).erase σ₀).erase τ₁).erase τ₂
  let q0_b : ZMod 5 := qMod5 ((c : ℝ) * ψ σ₀)
  let off0 : ZMod 5 := if sc0 = 1 then -q0_b else 4 - q0_b
  let δ : Fin 4 → ZMod 5 := fun i ↦ R i σ₀ * off0 + ∑ a ∈ tailSet, R i a
  let t0 : ZMod 5 := ε 0 * (bad0 - δ (ρ 0))
  let q_row (m : Fin 4) : ZMod 5 :=
    if ε m = 1 then δ (ρ m) + qMod5 ((c : ℝ) * β (ρ m))
    else 4 - (δ (ρ m) + qMod5 ((c : ℝ) * β (ρ m)))
  let sc_fn : Fin 3 → ZMod 5 := ![sc0, sc1, sc2]
  let σ_fn : Fin 3 → Fin k := ![σ₀, τ₁, τ₂]
  let v : Fin 4 → Fin 3 → ZMod 5 := fun m b ↦
    ε m * (sc_fn b * R (ρ m) (σ_fn b))
  rcases lift_checkS1First4B v hfirst t0 (q_row 1) (q_row 2) (q_row 3) with
    ⟨u0, x1_raw, x2_raw, hu0, hx1_nz, hx2_nz, hp0_ne, hg1, hg2, hg3⟩
  let v0 : ZMod 5 := sc0 * (u0 : ZMod 5) + off0
  let v1 : ZMod 5 := sc1 * x1_raw
  let v2 : ZMod 5 := sc2 * x2_raw
  refine ⟨c, pick3Vec σ₀ τ₁ τ₂ v0 v1 v2, hc1, hc5, ?_, ?_⟩
  · intro a
    by_cases ha0 : a = σ₀
    · rw [ha0, pick3Vec_0]; exact basis_sign_good hsc0 hu0 ((c : ℝ) * ψ σ₀)
    · rw [hψ_zero a ha0, mul_zero, zero_add]
      by_cases ha1 : a = τ₁
      · rw [ha1, pick3Vec_1 h01_t]; exact sixth_le_distInt_zmod5_div5 (mul_ne_zero hsc1_nz hx1_nz)
      · by_cases ha2 : a = τ₂
        · rw [ha2, pick3Vec_2 h02_t h12_t]
          exact sixth_le_distInt_zmod5_div5 (mul_ne_zero hsc2_nz hx2_nz)
        · rw [pick3Vec_other ha0 ha1 ha2]
          exact sixth_le_distInt_zmod5_div5 one_ne_zero_z5
  · intro i
    have hsum_y : (∑ a : Fin k, R i a * pick3Vec σ₀ τ₁ τ₂ v0 v1 v2 a) =
        R i σ₀ * (sc0 * (u0 : ZMod 5)) + R i τ₁ * (sc1 * x1_raw) +
          R i τ₂ * (sc2 * x2_raw) + δ i := by
      rw [sum_mul_pick3Vec h01_t h02_t h12_t (R i) v0 v1 v2]
      dsimp [v0, v1, v2, δ, tailSet]; ring
    have hρm : ρ (ρ.symm i) = i := ρ.apply_symm_apply i
    have hgood_row : ∀ (m' : Fin 4),
        isGood123 (v m' 0 * (u0 : ZMod 5) + v m' 1 * x1_raw + v m' 2 * x2_raw + q_row m') =
          true →
        ρ m' = i →
        (1 : ℝ) / 6 ≤
          distInt ((c : ℝ) * β i + ((∑ a : Fin k, R i a * pick3Vec σ₀ τ₁ τ₂ v0 v1 v2 a).val : ℝ) / 5) := by
      intro m' hg hm'_eq
      apply sixth_le_distInt_of_isGood123 ((c : ℝ) * β i)
      rw [hsum_y]
      dsimp [v, sc_fn, σ_fn, q_row] at hg
      rw [hm'_eq] at hg
      rcases hε m' with hm1 | hm4
      · simp only [hm1, ↓reduceIte, one_mul] at hg
        convert hg using 2; ring
      · simp only [hm4, four_ne_one_z5, ↓reduceIte] at hg
        rw [← isGood123_four_sub]
        convert hg using 2
        repeat rw [neg_eq_four_mul_z5]
        ring
    rcases fin4_eq_cases (ρ.symm i) with hm | hm | hm | hm
    · have hi0 : ρ 0 = i := by rw [← hm, hρm]
      rw [← hi0]
      apply hbad0
      intro hS_eq
      apply hp0_ne
      dsimp [v, sc_fn, σ_fn, t0]
      rw [hi0] at hS_eq ⊢
      have hsub : R i σ₀ * (sc0 * (u0 : ZMod 5)) + R i τ₁ * (sc1 * x1_raw) +
          R i τ₂ * (sc2 * x2_raw) = bad0 - δ i := by
        linear_combination -hsum_y + hS_eq
      calc ε 0 * (sc0 * R i σ₀) * (u0 : ZMod 5) + ε 0 * (sc1 * R i τ₁) * x1_raw +
            ε 0 * (sc2 * R i τ₂) * x2_raw
          = ε 0 * (R i σ₀ * (sc0 * (u0 : ZMod 5)) + R i τ₁ * (sc1 * x1_raw) +
              R i τ₂ * (sc2 * x2_raw)) := by ring
        _ = ε 0 * (bad0 - δ i) := by rw [hsub]
    · exact hgood_row 1 hg1 (by rw [← hm, hρm])
    · exact hgood_row 2 hg2 (by rw [← hm, hρm])
    · exact hgood_row 3 hg3 (by rw [← hm, hρm])

end TruthMines.LonelyRunnerCodimensionFive
