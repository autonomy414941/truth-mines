import TruthMines.LonelyRunnerCodimensionFour.FourRunners
import TruthMines.LonelyRunnerCodimensionFour.F5KernelAndG2

set_option autoImplicit false

/-!
# Self-Contained Five-Runner Theorem (`LRC(5)`) and Codimension-`≤ 4` Subtorus Loneliness Bound

Self-contained kernel-checked proof of the Bohman–Holzman–Kleitman (2001) / Renault (2004)
six-runner Lonely Runner Theorem (`LRC(5)`, i.e. five moving runners plus one stationary runner)
in the repeated/signed-speed form required by higher-dimensional subtorus coalescing, together
with the resulting codimension-`≤ 4` subtorus loneliness bound and global extremality of the
`G₂` root subtorus:

1. **`lonely_runner_five_nat`**: for any five positive integers `v : Fin 5 → ℕ`, there exists
   `t : ℝ` such that `1 / 6 ≤ distInt (t * v i)` for all `i : Fin 5`
   (following Jérôme Renault, *Discrete Mathematics* 287 (2004), 93–101).
2. **`lonely_runner_le_five_distinct_abs`**: for every `m : ℕ` and every tuple `v : Fin m → ℤ`
   of nonzero integers taking at most `5` distinct absolute values, there exists `t : ℝ` such
   that `1 / 6 ≤ distInt (t * v i)` for all `i : Fin m`.
3. **`codim_le_four_loneliness_ge_sixth`**: for every `k ≤ n` with `0 < n ≤ k + 4` and every
   proper `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n`, `1 / 6 ≤ subtorusMaxLoneliness U` and
   `subtorusCenterDist U ≤ 1 / 3`.
4. **`g2_globally_extremal_codim_four`**: `g2Subtorus ⊆ (ℝ/ℤ)^6` attains the exact global minimum
   `1 / 6` of `subtorusMaxLoneliness` over all proper subtori of codimension `≤ 4`.
-/

namespace TruthMines.LonelyRunnerCodimensionFive

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open TruthMines.LonelyRunnerCodimensionFour

/-! ### Section 1: Elementary `distInt` Arithmetic Helpers -/

lemma distInt_ge_iff (x r : ℝ) :
    r ≤ distInt x ↔ r ≤ Int.fract x ∧ Int.fract x ≤ 1 - r := by
  unfold distInt
  constructor
  · intro h
    exact ⟨le_trans h (min_le_left _ _), by linarith [le_trans h (min_le_right _ _)]⟩
  · intro ⟨h1, h2⟩
    exact le_min h1 (by linarith)

lemma distInt_gt_iff (x r : ℝ) :
    r < distInt x ↔ r < Int.fract x ∧ Int.fract x < 1 - r := by
  unfold distInt
  constructor
  · intro h
    exact ⟨lt_of_lt_of_le h (min_le_left _ _), by linarith [lt_of_lt_of_le h (min_le_right _ _)]⟩
  · intro ⟨h1, h2⟩
    exact lt_min h1 (by linarith)

lemma distInt_lt_iff (x r : ℝ) :
    distInt x < r ↔ Int.fract x < r ∨ 1 - r < Int.fract x := by
  unfold distInt
  rw [min_lt_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

lemma distInt_le_of_abs_sub_int (x : ℝ) (k : ℤ) {r : ℝ} (h : |x - (k : ℝ)| ≤ r) :
    distInt x ≤ r := by
  have h1 : distInt x = distInt (x - (k : ℝ)) := by
    have hsub : x = (x - (k : ℝ)) + (k : ℝ) := by ring
    conv_lhs => rw [hsub]
    exact distInt_add_int _ k
  rw [h1]
  have habs := abs_le.mp h
  by_cases h0 : 0 ≤ x - (k : ℝ)
  · by_cases hlt : x - (k : ℝ) < 1
    · have hfl : ⌊x - (k : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using hlt⟩
      unfold distInt
      rw [Int.fract, hfl]
      simp only [Int.cast_zero, sub_zero]
      exact le_trans (min_le_left _ _) habs.2
    · exact le_trans (distInt_le_half _) (by linarith)
  · push Not at h0
    by_cases hgt : -1 ≤ x - (k : ℝ)
    · have hfl : ⌊x - (k : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by simpa using hgt, by simpa using h0⟩
      unfold distInt
      rw [Int.fract, hfl]
      simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (distInt_le_half _) (by linarith)

lemma distInt_lt_of_abs_sub_int (x : ℝ) (k : ℤ) {r : ℝ} (h : |x - (k : ℝ)| < r) :
    distInt x < r := by
  have h1 : distInt x = distInt (x - (k : ℝ)) := by
    have hsub : x = (x - (k : ℝ)) + (k : ℝ) := by ring
    conv_lhs => rw [hsub]
    exact distInt_add_int _ k
  rw [h1]
  have habs := abs_lt.mp h
  by_cases h0 : 0 ≤ x - (k : ℝ)
  · by_cases hlt : x - (k : ℝ) < 1
    · have hfl : ⌊x - (k : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using hlt⟩
      unfold distInt
      rw [Int.fract, hfl]
      simp only [Int.cast_zero, sub_zero]
      exact lt_of_le_of_lt (min_le_left _ _) habs.2
    · exact lt_of_le_of_lt (distInt_le_half _) (by linarith)
  · push Not at h0
    by_cases hgt : -1 ≤ x - (k : ℝ)
    · have hfl : ⌊x - (k : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by simpa using hgt, by simpa using h0⟩
      unfold distInt
      rw [Int.fract, hfl]
      simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (distInt_le_half _) (by linarith)

lemma distInt_ge_of_mem_Icc_shift (x : ℝ) (k : ℤ) {r : ℝ}
    (h1 : (k : ℝ) + r ≤ x) (h2 : x ≤ (k : ℝ) + 1 - r) (hr : 0 < r) :
    r ≤ distInt x := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [distInt_ge_iff, Int.fract, hfl]
  exact ⟨by linarith, by linarith⟩

lemma distInt_gt_of_mem_Ioo_shift (x : ℝ) (k : ℤ) {r : ℝ}
    (h1 : (k : ℝ) + r < x) (h2 : x < (k : ℝ) + 1 - r) (hr : 0 ≤ r) :
    r < distInt x := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [distInt_gt_iff, Int.fract, hfl]
  exact ⟨by linarith, by linarith⟩

lemma distInt_eq_abs_sub_nearest (x : ℝ) :
    ∃ k : ℤ, distInt x = |x - (k : ℝ)| := by
  unfold distInt
  by_cases h : Int.fract x ≤ 1 - Int.fract x
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h, Int.fract, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right (le_of_not_ge h), Int.fract]
    push_cast
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
    ring

lemma distInt_sub_le_abs (x y : ℝ) : distInt x - distInt y ≤ |x - y| := by
  rcases distInt_eq_abs_sub_nearest y with ⟨k, hk⟩
  have hx : distInt x ≤ |x - (k : ℝ)| := distInt_le_of_abs_sub_int x k le_rfl
  have htri : |x - (k : ℝ)| ≤ |x - y| + |y - (k : ℝ)| := by
    have : x - (k : ℝ) = (x - y) + (y - (k : ℝ)) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

lemma abs_distInt_sub_le (x y : ℝ) : |distInt x - distInt y| ≤ |x - y| := by
  rw [abs_le]
  exact ⟨by linarith [distInt_sub_le_abs y x, abs_sub_comm x y], distInt_sub_le_abs x y⟩

lemma distInt_add_rat_int_mul (x : ℝ) {d : ℕ} (hd : d ≠ 0) {v : ℕ} (hdiv : d ∣ v) (m : ℤ) :
    distInt ((x + (m : ℝ) / (d : ℝ)) * (v : ℝ)) = distInt (x * (v : ℝ)) := by
  rcases hdiv with ⟨q, rfl⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have heq : (x + (m : ℝ) / (d : ℝ)) * ((d * q : ℕ) : ℝ) =
      x * ((d * q : ℕ) : ℝ) + ((m * (q : ℤ) : ℤ) : ℝ) := by
    push_cast; field_simp [hdR]
  rw [heq, distInt_add_int]

lemma distInt_mul_nat_eq_mul_fract (x : ℝ) (c : ℕ) :
    distInt ((c : ℝ) * x) = distInt ((c : ℝ) * Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
  conv_lhs => rw [hx]
  have heq : (c : ℝ) * (Int.fract x + (⌊x⌋ : ℝ)) =
      (c : ℝ) * Int.fract x + (((c : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
    push_cast; ring
  rw [heq, distInt_add_int]

lemma distInt_eq_zero_iff_fract (x : ℝ) : distInt x = 0 ↔ Int.fract x = 0 := by
  unfold distInt
  constructor
  · intro h
    rcases min_choice (Int.fract x) (1 - Int.fract x) with hmin | hmin
    · linarith
    · linarith [Int.fract_lt_one x]
  · intro h
    rw [h]; norm_num

lemma distInt_pos_iff_fract (x : ℝ) : 0 < distInt x ↔ Int.fract x ≠ 0 := by
  constructor
  · intro h h0
    have := (distInt_eq_zero_iff_fract x).mpr h0
    linarith
  · intro h
    have hnn := distInt_nonneg x
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exact absurd ((distInt_eq_zero_iff_fract x).mp heq.symm) h

lemma distInt_div_nat_ge {l : ℕ} (hl : 0 < l) {v : ℕ} (hndiv : ¬ l ∣ v) :
    (1 : ℝ) / (l : ℝ) ≤ distInt ((1 : ℝ) / (l : ℝ) * (v : ℝ)) := by
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hmod_pos : 0 < v % l := Nat.pos_of_ne_zero (fun h ↦ hndiv (Nat.dvd_of_mod_eq_zero h))
  have hmod_lt : v % l < l := Nat.mod_lt v hl
  have hdiv : v = l * (v / l) + v % l := (Nat.div_add_mod v l).symm
  have heq : (1 : ℝ) / (l : ℝ) * (v : ℝ) =
      ((v % l : ℕ) : ℝ) / (l : ℝ) + (((v / l : ℕ) : ℤ) : ℝ) := by
    have hcast : (v : ℝ) = (l : ℝ) * ((v / l : ℕ) : ℝ) + ((v % l : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [hcast, Int.cast_natCast]
    field_simp [ne_of_gt hlR]
    ring
  rw [heq, distInt_add_int]
  have hlo : (1 : ℝ) / (l : ℝ) ≤ ((v % l : ℕ) : ℝ) / (l : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hlR)
    exact_mod_cast hmod_pos
  have hhi : ((v % l : ℕ) : ℝ) / (l : ℝ) ≤ 1 - (1 : ℝ) / (l : ℝ) := by
    have hle : (v % l : ℕ) + 1 ≤ l := hmod_lt
    have hleR : ((v % l : ℕ) : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hle
    rw [le_sub_iff_add_le, ← add_div, div_le_one hlR]
    exact hleR
  exact distInt_ge_of_mem_Icc_shift _ 0 (by simpa using hlo) (by simpa using hhi)
    (by positivity)

/-! ### Section 2: Renault (2004) Preliminaries — Lemmas 2.1, 2.2, 2.3 and Claim 2.4 -/

def Safe6 (v : Fin 5 → ℕ) (t : ℝ) : Prop :=
  ∀ i : Fin 5, (1 : ℝ) / 6 ≤ distInt (t * (v i : ℝ))

/-- **Renault Claim 2.4**: Every `x : ℝ` with `1 / 6 < distInt x` has a multiplier
`m ∈ {2, 3, 4, 5}` such that `distInt (m * x) < 1 / 6`. -/
lemma renault_claim_2_4 (x : ℝ) (hx : (1 : ℝ) / 6 < distInt x) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ 5 ∧ distInt ((m : ℝ) * x) < (1 : ℝ) / 6 := by
  have hfr := (distInt_gt_iff x (1 / 6)).mp hx
  set y := Int.fract x
  have hmul : ∀ m : ℕ, distInt ((m : ℝ) * x) = distInt ((m : ℝ) * y) :=
    fun m ↦ distInt_mul_nat_eq_mul_fract x m
  by_cases h1 : y ≤ 5 / 24
  · refine ⟨5, by omega, by omega, ?_⟩
    rw [hmul 5]; exact distInt_lt_of_abs_sub_int _ 1 (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · by_cases h2 : y < 7 / 24
    · refine ⟨4, by omega, by omega, ?_⟩
      rw [hmul 4]; exact distInt_lt_of_abs_sub_int _ 1 (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · by_cases h3 : y < 7 / 18
      · refine ⟨3, by omega, by omega, ?_⟩
        rw [hmul 3]; exact distInt_lt_of_abs_sub_int _ 1 (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · by_cases h4 : y ≤ 5 / 12
        · refine ⟨5, by omega, by omega, ?_⟩
          rw [hmul 5]; exact distInt_lt_of_abs_sub_int _ 2 (abs_lt.mpr ⟨by linarith, by linarith⟩)
        · by_cases h5 : y < 7 / 12
          · refine ⟨2, by omega, by omega, ?_⟩
            rw [hmul 2]; exact distInt_lt_of_abs_sub_int _ 1 (abs_lt.mpr ⟨by linarith, by linarith⟩)
          · by_cases h6 : y ≤ 11 / 18
            · refine ⟨5, by omega, by omega, ?_⟩
              rw [hmul 5]; exact distInt_lt_of_abs_sub_int _ 3 (abs_lt.mpr ⟨by linarith, by linarith⟩)
            · by_cases h7 : y ≤ 17 / 24
              · refine ⟨3, by omega, by omega, ?_⟩
                rw [hmul 3]; exact distInt_lt_of_abs_sub_int _ 2 (abs_lt.mpr ⟨by linarith, by linarith⟩)
              · by_cases h8 : y < 19 / 24
                · refine ⟨4, by omega, by omega, ?_⟩
                  rw [hmul 4]; exact distInt_lt_of_abs_sub_int _ 3 (abs_lt.mpr ⟨by linarith, by linarith⟩)
                · refine ⟨5, by omega, by omega, ?_⟩
                  rw [hmul 5]; exact distInt_lt_of_abs_sub_int _ 4 (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- For any `x : ℝ` and `l ∈ {2, 3, 4, 5, 6}` with `Nat.Coprime v l`, there exists `k ∈ Fin l`
such that `1 / 6 ≤ distInt (x + k * v / l)`. -/
lemma exists_shift_div_ge_sixth (x : ℝ) {l v : ℕ}
    (hl2 : 2 ≤ l) (hl6 : l ≤ 6) (hcop : Nat.Coprime v l) :
    ∃ k : ℕ, k < l ∧ (1 : ℝ) / 6 ≤ distInt (x + ((k : ℝ) / (l : ℝ)) * (v : ℝ)) := by
  have hl0 : 0 < l := by omega
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl0
  -- First pick `r < l` such that `1 / 6 ≤ distInt (x + r / l)`.
  have hex_r : ∃ r : ℕ, r < l ∧ (1 : ℝ) / 6 ≤ distInt (x + (r : ℝ) / (l : ℝ)) := by
    set y := Int.fract x
    have hy0 : 0 ≤ y := Int.fract_nonneg x
    have hy1 : y < 1 := Int.fract_lt_one x
    have hsh : ∀ r : ℕ, distInt (x + (r : ℝ) / (l : ℝ)) = distInt (y + (r : ℝ) / (l : ℝ)) := by
      intro r
      have hx : x = y + (⌊x⌋ : ℝ) := by dsimp [y]; linarith [Int.floor_add_fract x]
      conv_lhs => rw [hx]
      have : y + (⌊x⌋ : ℝ) + (r : ℝ) / (l : ℝ) = (y + (r : ℝ) / (l : ℝ)) + (⌊x⌋ : ℝ) := by ring
      rw [this, distInt_add_int]
    -- Since `[1/6, 5/6]` has length `2/3 ≥ 1/2 ≥ 1/l`, some `r ∈ {0, ..., l - 1}` lands in `[1/6, 5/6]` mod 1.
    by_cases h0 : 1 / 6 ≤ y ∧ y ≤ 5 / 6
    · refine ⟨0, hl0, ?_⟩
      rw [hsh 0]; simp only [Nat.cast_zero, zero_div, add_zero]
      exact distInt_ge_of_mem_Icc_shift y 0 (by linarith) (by linarith) (by norm_num)
    · -- Otherwise `y < 1/6` or `5/6 < y`. Pick `r` so `y + r/l` is in `[1/6, 5/6]` (or `[7/6, 11/6]`).
      have hl_ge2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
      have hinv_le : (1 : ℝ) / (l : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hlR (by norm_num : (0 : ℝ) < 2)]; linarith
      -- Actually, `⌊l / 2⌋` or `1` works! Check:
      -- If `y < 1/6`: `r = ⌈l / 6⌉ = 1` gives `y + 1/l ∈ [1/l, 1/6 + 1/l] ⊆ [1/6, 2/3] ⊆ [1/6, 5/6]`!
      -- If `y > 5/6`: `r = 1` gives `y + 1/l ∈ (5/6 + 1/l, 1 + 1/l)`, wait if `l=6`, `5/6 + 1/6 = 1`!
      -- So for `y > 5/6`, take `r = 2` if `l ≥ 3`, or `r = 1` if `l = 2`!
      by_cases hlt : y < 1 / 6
      · refine ⟨1, by omega, ?_⟩
        rw [hsh 1]
        have h1l : (1 : ℝ) / 6 ≤ 1 / (l : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) hlR]
          have : (l : ℝ) ≤ 6 := by exact_mod_cast hl6
          linarith
        exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith)
          (by norm_num)
      · push Not at hlt
        have hgt : 5 / 6 < y := by
          by_contra hle; push Not at hle; exact h0 ⟨hlt, hle⟩
        by_cases hl_eq2 : l = 2
        · subst hl_eq2
          refine ⟨1, by omega, ?_⟩
          rw [hsh 1]
          exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith)
            (by norm_num)
        · refine ⟨2, by omega, ?_⟩
          rw [hsh 2]
          have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 3 ≤ l by omega)
          have h2l_lo : (1 : ℝ) / 3 ≤ 2 / (l : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hlR]
            have : (l : ℝ) ≤ 6 := by exact_mod_cast hl6
            linarith
          have h2l_hi : (2 : ℝ) / (l : ℝ) ≤ 2 / 3 := by
            rw [div_le_div_iff₀ hlR (by norm_num : (0 : ℝ) < 3)]; linarith
          exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith)
            (by norm_num)
  rcases hex_r with ⟨r, hr_lt, hr_ok⟩
  -- Since `Nat.Coprime v l`, find `k < l` with `k * v ≡ r (mod l)`.
  have : NeZero l := ⟨by omega⟩
  have hu : IsUnit (v : ZMod l) := (ZMod.isUnit_iff_coprime v l).mpr hcop
  rcases hu with ⟨u, hu_eq⟩
  let kZ : ZMod l := (r : ZMod l) * (u⁻¹ : (ZMod l)ˣ).val
  refine ⟨kZ.val, ZMod.val_lt kZ, ?_⟩
  have hkv_mod : (kZ.val * v) % l = r := by
    have h1 : ((kZ.val * v : ℕ) : ZMod l) = (r : ZMod l) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ← hu_eq]
      dsimp [kZ]
      rw [mul_assoc, Units.inv_mul, mul_one]
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt] at h2
    exact h2
  have hdiv : kZ.val * v = l * ((kZ.val * v) / l) + r := by
    rw [← hkv_mod]; exact (Nat.div_add_mod _ _).symm
  have heq : x + ((kZ.val : ℝ) / (l : ℝ)) * (v : ℝ) =
      (x + (r : ℝ) / (l : ℝ)) + ((((kZ.val * v) / l : ℕ) : ℤ) : ℝ) := by
    have hcast : ((kZ.val * v : ℕ) : ℝ) = (l : ℝ) * (((kZ.val * v) / l : ℕ) : ℝ) + (r : ℝ) := by
      exact_mod_cast hdiv
    have hmul : ((kZ.val : ℝ) / (l : ℝ)) * (v : ℝ) = ((kZ.val * v : ℕ) : ℝ) / (l : ℝ) := by
      push_cast; ring
    rw [hmul, hcast, Int.cast_natCast]
    field_simp [ne_of_gt hlR]
    ring
  rw [heq, distInt_add_int]
  exact hr_ok

lemma lonely_runner_four_fin (w : Fin 4 → ℕ) (hw : ∀ j : Fin 4, 0 < w j) :
    ∃ t : ℝ, ∀ j : Fin 4, (1 : ℝ) / 5 ≤ distInt (t * (w j : ℝ)) := by
  rcases lonely_runner_four_nat (hw 0) (hw 1) (hw 2) (hw 3) with ⟨t, h0, h1, h2, h3⟩
  exact ⟨t, fun j ↦ by fin_cases j <;> assumption⟩

/-- **Renault Lemma 2.1**: Assuming `gcd(v) = 1` and no `t` makes all `5` runners `1/6`-safe,
for every `l ∈ {2, 3, 4, 5, 6}`, at least `1` and at most `3` of the `5` speeds are multiples of `l`. -/
lemma renault_lemma_2_1 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hgcd : Finset.univ.gcd v = 1) (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    {l : ℕ} (hl2 : 2 ≤ l) (hl6 : l ≤ 6) :
    1 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ l ∣ v i)).card ∧
    (Finset.univ.filter (fun i : Fin 5 ↦ l ∣ v i)).card ≤ 3 := by
  constructor
  · by_contra h0
    have hnone : ∀ i : Fin 5, ¬ l ∣ v i := by
      intro i hi
      have hmem : i ∈ Finset.univ.filter (fun i : Fin 5 ↦ l ∣ v i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hpos : 0 < (Finset.univ.filter (fun i : Fin 5 ↦ l ∣ v i)).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    apply hempty ((1 : ℝ) / (l : ℝ))
    intro i
    have h1 := distInt_div_nat_ge (by omega : 0 < l) (hnone i)
    have h2 : (1 : ℝ) / 6 ≤ (1 : ℝ) / (l : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (Nat.cast_pos.mpr (by omega : 0 < l))]
      have : (l : ℝ) ≤ 6 := by exact_mod_cast hl6
      linarith
    exact le_trans h2 h1
  · by_contra h4
    push Not at h4
    -- At least 4 speeds are multiples of `l`; if all 5, then `l ∣ gcd v = 1`, contradiction.
    have hex_not : ∃ i₀ : Fin 5, ¬ l ∣ v i₀ := by
      by_contra hall
      push Not at hall
      have hdiv_gcd : l ∣ Finset.univ.gcd v := Finset.dvd_gcd (fun i _ ↦ hall i)
      rw [hgcd] at hdiv_gcd
      exact absurd (Nat.le_of_dvd (by norm_num) hdiv_gcd) (by omega)
    rcases hex_not with ⟨i₀, hi₀⟩
    -- All other 4 speeds are multiples of `l`.
    have hother : ∀ i : Fin 5, i ≠ i₀ → l ∣ v i := by
      intro i hne
      by_contra hni
      have hsub : Finset.univ.filter (fun j : Fin 5 ↦ l ∣ v j) ⊆
          (Finset.univ.erase i₀).erase i := by
        intro j hj
        have hdj := (Finset.mem_filter.mp hj).2
        refine Finset.mem_erase.mpr ⟨fun hji ↦ hni (hji ▸ hdj), ?_⟩
        exact Finset.mem_erase.mpr ⟨fun hji0 ↦ hi₀ (hji0 ▸ hdj), Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin] at hcard
      omega
    -- Hence `Nat.Coprime (v i₀) l`: any common divisor divides all 5 speeds, hence `gcd v = 1`.
    have hcop : Nat.Coprime (v i₀) l := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd : Nat.gcd (v i₀) l ∣ Finset.univ.gcd v := by
        refine Finset.dvd_gcd fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; exact Nat.gcd_dvd_left _ _
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (hother i hi)
      rw [hgcd] at hdvd
      exact Nat.eq_one_of_dvd_one hdvd
    -- Apply `LRC(4)` to the 4 speeds `j ≠ i₀`.
    let w : Fin 4 → ℕ := fun j ↦ v (i₀.succAbove j)
    have hw : ∀ j : Fin 4, 0 < w j := fun j ↦ hv _
    rcases lonely_runner_four_fin w hw with ⟨t, ht⟩
    rcases exists_shift_div_ge_sixth (t * (v i₀ : ℝ)) hl2 hl6 hcop with ⟨k, _, hk_ok⟩
    apply hempty (t + (k : ℝ) / (l : ℝ))
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      have heq : (t + (k : ℝ) / (l : ℝ)) * (v i₀ : ℝ) =
          t * (v i₀ : ℝ) + ((k : ℝ) / (l : ℝ)) * (v i₀ : ℝ) := by ring
      rw [heq]; exact hk_ok
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
      have heq := distInt_add_rat_int_mul t (by omega : l ≠ 0) (hother _ hi) (k : ℤ)
      rw [Int.cast_natCast] at heq
      rw [heq]
      exact le_trans (by norm_num : (1 : ℝ) / 6 ≤ 1 / 5) (ht j)

/-- **Renault Lemma 2.2**: If some speed `v i₀` satisfies `5 * v j ≤ v i₀` for all `j ≠ i₀`,
then there exists a `1/6`-safe time `t`. -/
lemma renault_lemma_2_2 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    {i₀ : Fin 5} (hdom : ∀ j : Fin 5, j ≠ i₀ → 5 * v j ≤ v i₀) :
    ∃ t : ℝ, Safe6 v t := by
  let w : Fin 4 → ℕ := fun j ↦ v (i₀.succAbove j)
  rcases lonely_runner_four_fin w (fun j ↦ hv _) with ⟨t₀, ht₀⟩
  by_cases h0 : (1 : ℝ) / 6 ≤ distInt (t₀ * (v i₀ : ℝ))
  · refine ⟨t₀, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; exact h0
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
      exact le_trans (by norm_num : (1 : ℝ) / 6 ≤ 1 / 5) (ht₀ j)
  · push Not at h0
    -- Choose sign `t ∈ {t₀, -t₀}` so `Int.fract (t * v i₀) < 1 / 6`.
    have hex_t : ∃ t : ℝ, Int.fract (t * (v i₀ : ℝ)) < 1 / 6 ∧
        ∀ j : Fin 4, (1 : ℝ) / 5 ≤ distInt (t * (w j : ℝ)) := by
      rcases (distInt_lt_iff _ _).mp h0 with hlt | hgt
      · exact ⟨t₀, hlt, ht₀⟩
      · refine ⟨-t₀, ?_, fun j ↦ by
          have : (-t₀) * (w j : ℝ) = -(t₀ * (w j : ℝ)) := by ring
          rw [this, distInt_neg]; exact ht₀ j⟩
        have hpos : 0 < Int.fract (t₀ * (v i₀ : ℝ)) := by linarith
        have hneg_fr : Int.fract ((-t₀) * (v i₀ : ℝ)) = 1 - Int.fract (t₀ * (v i₀ : ℝ)) := by
          have : (-t₀) * (v i₀ : ℝ) = -(t₀ * (v i₀ : ℝ)) := by ring
          rw [this, Int.fract_neg (ne_of_gt hpos)]
        linarith
    rcases hex_t with ⟨t, hfr_lt, ht_ok⟩
    have hv0 : (0 : ℝ) < (v i₀ : ℝ) := Nat.cast_pos.mpr (hv i₀)
    set δ : ℝ := (1 / 6 - Int.fract (t * (v i₀ : ℝ))) / (v i₀ : ℝ)
    have hδ_pos : 0 < δ := div_pos (by linarith) hv0
    have hδ_le : δ ≤ (1 / 6) / (v i₀ : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hv0)
      linarith [Int.fract_nonneg (t * (v i₀ : ℝ))]
    refine ⟨t + δ, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · rw [hi]
      have hmul : (t + δ) * (v i₀ : ℝ) = (⌊t * (v i₀ : ℝ)⌋ : ℝ) + 1 / 6 := by
        have hfl : t * (v i₀ : ℝ) = (⌊t * (v i₀ : ℝ)⌋ : ℝ) + Int.fract (t * (v i₀ : ℝ)) := by
          linarith [Int.floor_add_fract (t * (v i₀ : ℝ))]
        have hδv : δ * (v i₀ : ℝ) = 1 / 6 - Int.fract (t * (v i₀ : ℝ)) :=
          div_mul_cancel₀ _ (ne_of_gt hv0)
        linarith
      rw [hmul, add_comm, distInt_add_int]
      exact distInt_ge_of_mem_Icc_shift (1 / 6) 0 (by norm_num) (by norm_num) (by norm_num)
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
      have hdomR : 5 * (w j : ℝ) ≤ (v i₀ : ℝ) := by exact_mod_cast hdom _ hi
      have hwj_pos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (hv _)
      have hstep : δ * (w j : ℝ) ≤ 1 / 30 := by
        calc δ * (w j : ℝ)
            ≤ ((1 / 6) / (v i₀ : ℝ)) * (w j : ℝ) :=
              mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg _)
          _ = (w j : ℝ) / (6 * (v i₀ : ℝ)) := by ring
          _ ≤ (w j : ℝ) / (6 * (5 * (w j : ℝ))) := by
              apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              linarith
          _ = 1 / 30 := by
              have hwj : (w j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hv _))
              field_simp [hwj]; norm_num
      have hdiff := distInt_sub_le_abs (t * (w j : ℝ)) ((t + δ) * (w j : ℝ))
      have habs : |t * (w j : ℝ) - (t + δ) * (w j : ℝ)| = δ * (w j : ℝ) := by
        have : t * (w j : ℝ) - (t + δ) * (w j : ℝ) = -(δ * (w j : ℝ)) := by ring
        rw [this, abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt hδ_pos) (Nat.cast_nonneg _))]
      rw [habs] at hdiff
      linarith [ht_ok j]

/-- Mod-`3` shift bound: for any `x : ℝ` and `v` not divisible by `3`, at most one `ℓ ∈ Fin 3`
has `distInt (x + (ℓ / 3) * v) < 1 / 6`. -/
lemma card_bad_mod3_le_one (x : ℝ) {v : ℕ} (hndiv : ¬ 3 ∣ v) :
    (Finset.univ.filter (fun ℓ : Fin 3 ↦
      distInt (x + ((ℓ.val : ℝ) / 3) * (v : ℝ)) < 1 / 6)).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  rcases distInt_eq_abs_sub_nearest (x + ((a.val : ℝ) / 3) * (v : ℝ)) with ⟨ka, hka⟩
  rcases distInt_eq_abs_sub_nearest (x + ((b.val : ℝ) / 3) * (v : ℝ)) with ⟨kb, hkb⟩
  set m : ℤ := ((a.val : ℤ) - (b.val : ℤ)) * (v : ℤ)
  have hdiff_lt : distInt ((m : ℝ) / 3) < 1 / 3 := by
    have htri : |(m : ℝ) / 3 - ((ka - kb : ℤ) : ℝ)| < 1 / 3 := by
      have heq : (m : ℝ) / 3 - ((ka - kb : ℤ) : ℝ) =
          ((x + ((a.val : ℝ) / 3) * (v : ℝ)) - (ka : ℝ)) -
          ((x + ((b.val : ℝ) / 3) * (v : ℝ)) - (kb : ℝ)) := by
        dsimp [m]; push_cast; ring
      rw [heq]
      calc |_ - _| ≤ |x + ((a.val : ℝ) / 3) * (v : ℝ) - (ka : ℝ)| +
              |x + ((b.val : ℝ) / 3) * (v : ℝ) - (kb : ℝ)| := abs_sub _ _
        _ < 1 / 6 + 1 / 6 := by linarith
        _ = 1 / 3 := by norm_num
    exact distInt_lt_of_abs_sub_int _ (ka - kb) htri
  have hndiv_ab : ¬ (3 : ℤ) ∣ m := by
    intro ⟨q, hq⟩
    have hmod_v : v % 3 = 1 ∨ v % 3 = 2 := by
      have : v % 3 ≠ 0 := fun h ↦ hndiv (Nat.dvd_of_mod_eq_zero h)
      omega
    dsimp [m] at hq
    fin_cases a <;> fin_cases b <;> simp_all <;> omega
  have hge : (1 : ℝ) / 3 ≤ distInt ((m : ℝ) / 3) := by
    have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
      have h0 : m % 3 ≠ 0 := fun h ↦ hndiv_ab (Int.dvd_of_emod_eq_zero h)
      omega
    have hdiv : (m : ℝ) / 3 = ((m % 3 : ℤ) : ℝ) / 3 + ((m / 3 : ℤ) : ℝ) := by
      have hZ : m = 3 * (m / 3) + m % 3 := by omega
      have hR : (m : ℝ) = 3 * ((m / 3 : ℤ) : ℝ) + ((m % 3 : ℤ) : ℝ) := by exact_mod_cast hZ
      linarith
    rw [hdiv, distInt_add_int]
    rcases hmod with hm | hm <;> rw [hm]
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Renault Lemma 2.3**: If at least three speeds are multiples of `3`, then `D v ≠ ∅`. -/
lemma renault_lemma_2_3 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hgcd : Finset.univ.gcd v = 1)
    (h3 : 3 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ v i)).card) :
    ∃ t : ℝ, Safe6 v t := by
  by_contra hempty
  push Not at hempty
  have hle3 := (renault_lemma_2_1 hv hgcd hempty (l := 3) (by norm_num) (by norm_num)).2
  have heq3 : (Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ v i)).card = 3 := by omega
  let S := Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ v i)
  let T := Finset.univ.filter (fun i : Fin 5 ↦ ¬ 3 ∣ v i)
  have hT_card : T.card = 2 := by
    have hsum : S.card + T.card = 5 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun i : Fin 5 ↦ 3 ∣ v i)
      simpa [S, T] using this
    have hS : S.card = 3 := heq3
    omega
  let e := S.equivFinOfCardEq heq3
  let w : Fin 4 → ℕ := fun j ↦ if h : j.val < 3 then v (e.symm ⟨j.val, h⟩).val else v (e.symm ⟨0, by omega⟩).val
  have hw : ∀ j : Fin 4, 0 < w j := by intro j; dsimp [w]; split_ifs <;> exact hv _
  rcases lonely_runner_four_fin w hw with ⟨t, ht⟩
  have htS : ∀ i ∈ S, (1 : ℝ) / 6 ≤ distInt (t * (v i : ℝ)) := by
    intro i hi
    let j : Fin 4 := ⟨(e ⟨i, hi⟩).val, by omega⟩
    have hj : w j = v i := by
      simp [w, j, (e ⟨i, hi⟩).isLt]
    have := ht j
    rw [hj] at this
    linarith
  have hbad_sum : (T.biUnion (fun i ↦ Finset.univ.filter (fun ℓ : Fin 3 ↦
      distInt (t * (v i : ℝ) + ((ℓ.val : ℝ) / 3) * (v i : ℝ)) < 1 / 6))).card ≤ 2 := by
    calc _ ≤ ∑ i ∈ T, (Finset.univ.filter (fun ℓ : Fin 3 ↦
              distInt (t * (v i : ℝ) + ((ℓ.val : ℝ) / 3) * (v i : ℝ)) < 1 / 6)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i hi ↦
            card_bad_mod3_le_one (t * (v i : ℝ)) (Finset.mem_filter.mp hi).2
      _ = T.card := by simp
      _ = 2 := hT_card
  have hex_good : ∃ ℓ : Fin 3, ∀ i ∈ T,
      (1 : ℝ) / 6 ≤ distInt (t * (v i : ℝ) + ((ℓ.val : ℝ) / 3) * (v i : ℝ)) := by
    by_contra hall
    push Not at hall
    have hfull : (Finset.univ : Finset (Fin 3)) ⊆ T.biUnion (fun i ↦ Finset.univ.filter (fun ℓ : Fin 3 ↦
        distInt (t * (v i : ℝ) + ((ℓ.val : ℝ) / 3) * (v i : ℝ)) < 1 / 6)) := by
      intro ℓ _
      rcases hall ℓ with ⟨i, hiT, hlt⟩
      exact Finset.mem_biUnion.mpr ⟨i, hiT, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt⟩⟩
    have hle := Finset.card_le_card hfull
    simp only [Finset.card_fin] at hle
    omega
  rcases hex_good with ⟨ℓ, hℓ⟩
  apply hempty (t + (ℓ.val : ℝ) / 3)
  intro i
  by_cases hi : 3 ∣ v i
  · have heq := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) hi (ℓ.val : ℤ)
    norm_num at heq
    rw [heq]
    exact htS i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · have heq : (t + (ℓ.val : ℝ) / 3) * (v i : ℝ) =
        t * (v i : ℝ) + ((ℓ.val : ℝ) / 3) * (v i : ℝ) := by ring
    rw [heq]
    exact hℓ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-! ### Section 3: Renault Proposition 3.1 (Two Multiples of `3`) -/

/-- Renault Argument 1 (for two multiples of `3`): if `v 0, v 1` are multiples of `3` and safe at
`t`, while `v 2, v 3, v 4` are not multiples of `3` and at least two of them are unsafe at `t`,
then some `t + ℓ / 3` (`ℓ ∈ Fin 3`) is `1/6`-safe for all `5` runners. -/
lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private lemma renault_arg1 {v : Fin 5 → ℕ}
    (h30 : 3 ∣ v 0) (h31 : 3 ∣ v 1)
    (hn2 : ¬ 3 ∣ v 2) (hn3 : ¬ 3 ∣ v 3) (hn4 : ¬ 3 ∣ v 4)
    {t : ℝ} (hs0 : 1 / 6 ≤ distInt (t * (v 0 : ℝ))) (hs1 : 1 / 6 ≤ distInt (t * (v 1 : ℝ)))
    {a b : Fin 5} (hab : a ≠ b)
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : b = 2 ∨ b = 3 ∨ b = 4)
    (hua : distInt (t * (v a : ℝ)) < 1 / 6) (hub : distInt (t * (v b : ℝ)) < 1 / 6) :
    ∃ t' : ℝ, Safe6 v t' := by
  have hnd : ∀ i : Fin 5, (i = 2 ∨ i = 3 ∨ i = 4) → ¬ 3 ∣ v i := by
    rintro i (rfl | rfl | rfl) <;> assumption
  -- Any runner unsafe at `ℓ = 0` is safe at `ℓ = 1` and `ℓ = 2`.
  have hsafe12 : ∀ i : Fin 5, ¬ 3 ∣ v i → distInt (t * (v i : ℝ)) < 1 / 6 →
      ∀ ℓ : Fin 3, ℓ ≠ 0 → 1 / 6 ≤ distInt (t * (v i : ℝ) + ((ℓ.val : ℝ) / 3) * (v i : ℝ)) := by
    intro i hni hui ℓ hℓ0
    by_contra hlt; push Not at hlt
    have hcard := card_bad_mod3_le_one (t * (v i : ℝ)) hni
    have h0mem : (0 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v i : ℝ) + ((m.val : ℝ) / 3) * (v i : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hui⟩
    have hℓmem : ℓ ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v i : ℝ) + ((m.val : ℝ) / 3) * (v i : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt⟩
    have h2 : 2 ≤ (Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v i : ℝ) + ((m.val : ℝ) / 3) * (v i : ℝ)) < 1 / 6)).card :=
      Finset.one_lt_card.mpr ⟨0, h0mem, ℓ, hℓmem, hℓ0.symm⟩
    omega
  -- Pick the third index `c ∈ {2, 3, 4} \ {a, b}`.
  have hex_c : ∃ c : Fin 5, (c = 2 ∨ c = 3 ∨ c = 4) ∧ c ≠ a ∧ c ≠ b ∧
      ∀ i : Fin 5, (i = 2 ∨ i = 3 ∨ i = 4) → i = a ∨ i = b ∨ i = c := by
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact ⟨4, Or.inr (Or.inr rfl), by decide, by decide, by rintro i (rfl | rfl | rfl) <;> simp⟩
    · exact ⟨3, Or.inr (Or.inl rfl), by decide, by decide, by rintro i (rfl | rfl | rfl) <;> simp⟩
    · exact ⟨4, Or.inr (Or.inr rfl), by decide, by decide, by rintro i (rfl | rfl | rfl) <;> simp⟩
    · exact absurd rfl hab
    · exact ⟨2, Or.inl rfl, by decide, by decide, by rintro i (rfl | rfl | rfl) <;> simp⟩
    · exact ⟨3, Or.inr (Or.inl rfl), by decide, by decide, by rintro i (rfl | rfl | rfl) <;> simp⟩
    · exact ⟨2, Or.inl rfl, by decide, by decide, by rintro i (rfl | rfl | rfl) <;> simp⟩
    · exact absurd rfl hab
  rcases hex_c with ⟨c, hc, _, _, hcov⟩
  -- At least one of `ℓ = 1, 2` is safe for `c`.
  have hex_ℓ : ∃ ℓ : Fin 3, ℓ ≠ 0 ∧
      1 / 6 ≤ distInt (t * (v c : ℝ) + ((ℓ.val : ℝ) / 3) * (v c : ℝ)) := by
    by_contra hall; push Not at hall
    have hcard := card_bad_mod3_le_one (t * (v c : ℝ)) (hnd c hc)
    have h1 : (1 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v c : ℝ) + ((m.val : ℝ) / 3) * (v c : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hall 1 (by decide)⟩
    have h2 : (2 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v c : ℝ) + ((m.val : ℝ) / 3) * (v c : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hall 2 (by decide)⟩
    have hge2 : 2 ≤ (Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v c : ℝ) + ((m.val : ℝ) / 3) * (v c : ℝ)) < 1 / 6)).card :=
      Finset.one_lt_card.mpr ⟨1, h1, 2, h2, by decide⟩
    omega
  rcases hex_ℓ with ⟨ℓ, hℓ0, hℓc⟩
  refine ⟨t + (ℓ.val : ℝ) / 3, fun i ↦ ?_⟩
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · have h := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) h30 (ℓ.val : ℤ)
    norm_num at h; rw [h]; exact hs0
  · have h := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) h31 (ℓ.val : ℤ)
    norm_num at h; rw [h]; exact hs1
  · have hmul : (t + (ℓ.val : ℝ) / 3) * (v 2 : ℝ) =
        t * (v 2 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 2 : ℝ) := by ring
    rw [hmul]
    rcases hcov 2 (Or.inl rfl) with h | h | h
    · rw [h]; exact hsafe12 a (hnd a ha) hua ℓ hℓ0
    · rw [h]; exact hsafe12 b (hnd b hb) hub ℓ hℓ0
    · rw [h]; exact hℓc
  · have hmul : (t + (ℓ.val : ℝ) / 3) * (v 3 : ℝ) =
        t * (v 3 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 3 : ℝ) := by ring
    rw [hmul]
    rcases hcov 3 (Or.inr (Or.inl rfl)) with h | h | h
    · rw [h]; exact hsafe12 a (hnd a ha) hua ℓ hℓ0
    · rw [h]; exact hsafe12 b (hnd b hb) hub ℓ hℓ0
    · rw [h]; exact hℓc
  · have hmul : (t + (ℓ.val : ℝ) / 3) * (v 4 : ℝ) =
        t * (v 4 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 4 : ℝ) := by ring
    rw [hmul]
    rcases hcov 4 (Or.inr (Or.inr rfl)) with h | h | h
    · rw [h]; exact hsafe12 a (hnd a ha) hua ℓ hℓ0
    · rw [h]; exact hsafe12 b (hnd b hb) hub ℓ hℓ0
    · rw [h]; exact hℓc

/-- Renault Argument 2 (for two multiples of `3`): if `v 0, v 1` are multiples of `3` and safe at
`t`, and `Int.fract (t * v 2) ∈ {1/6, 1/2, 5/6}`, then some `t + ℓ / 3` is `1/6`-safe for all `5`. -/
private lemma renault_arg2 {v : Fin 5 → ℕ}
    (h30 : 3 ∣ v 0) (h31 : 3 ∣ v 1)
    (hn3 : ¬ 3 ∣ v 3) (hn4 : ¬ 3 ∣ v 4)
    {t : ℝ} (hs0 : 1 / 6 ≤ distInt (t * (v 0 : ℝ))) (hs1 : 1 / 6 ≤ distInt (t * (v 1 : ℝ)))
    (hfr2 : Int.fract (t * (v 2 : ℝ)) = 1 / 6 ∨ Int.fract (t * (v 2 : ℝ)) = 1 / 2 ∨
            Int.fract (t * (v 2 : ℝ)) = 5 / 6) :
    ∃ t' : ℝ, Safe6 v t' := by
  have hbad_sum : ((Finset.univ.filter (fun ℓ : Fin 3 ↦
      distInt (t * (v 3 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 3 : ℝ)) < 1 / 6)) ∪
      (Finset.univ.filter (fun ℓ : Fin 3 ↦
      distInt (t * (v 4 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 4 : ℝ)) < 1 / 6))).card ≤ 2 := by
    calc _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (card_bad_mod3_le_one _ hn3) (card_bad_mod3_le_one _ hn4)
      _ = 2 := by norm_num
  have hex_ℓ : ∃ ℓ : Fin 3,
      1 / 6 ≤ distInt (t * (v 3 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 3 : ℝ)) ∧
      1 / 6 ≤ distInt (t * (v 4 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 4 : ℝ)) := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆
        (Finset.univ.filter (fun ℓ : Fin 3 ↦
          distInt (t * (v 3 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 3 : ℝ)) < 1 / 6)) ∪
        (Finset.univ.filter (fun ℓ : Fin 3 ↦
          distInt (t * (v 4 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 4 : ℝ)) < 1 / 6)) := by
      intro ℓ _
      by_cases h3 : 1 / 6 ≤ distInt (t * (v 3 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 3 : ℝ))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hall ℓ h3⟩)
      · push Not at h3
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h3⟩)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_fin] at hle
    omega
  rcases hex_ℓ with ⟨ℓ, hℓ3, hℓ4⟩
  refine ⟨t + (ℓ.val : ℝ) / 3, fun i ↦ ?_⟩
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · have h := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) h30 (ℓ.val : ℤ)
    norm_num at h; rw [h]; exact hs0
  · have h := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) h31 (ℓ.val : ℤ)
    norm_num at h; rw [h]; exact hs1
  · -- `t * v 2 + (ℓ * v 2) / 3` is in `{1/6, 1/2, 5/6}` mod `1`!
    set m : ℕ := (ℓ.val * v 2) % 3
    have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    have hdiv : ℓ.val * v 2 = 3 * ((ℓ.val * v 2) / 3) + m := (Nat.div_add_mod _ _).symm
    have hcast : ((ℓ.val * v 2 : ℕ) : ℝ) = 3 * (((ℓ.val * v 2) / 3 : ℕ) : ℝ) + (m : ℝ) := by
      exact_mod_cast hdiv
    have heq : (t + (ℓ.val : ℝ) / 3) * (v 2 : ℝ) =
        (Int.fract (t * (v 2 : ℝ)) + (m : ℝ) / 3) +
        ((⌊t * (v 2 : ℝ)⌋ + (((ℓ.val * v 2) / 3 : ℕ) : ℤ) : ℤ) : ℝ) := by
      have hfl := Int.floor_add_fract (t * (v 2 : ℝ))
      have hmul : (ℓ.val : ℝ) / 3 * (v 2 : ℝ) = ((ℓ.val * v 2 : ℕ) : ℝ) / 3 := by
        push_cast; ring
      rw [Int.cast_add, Int.cast_natCast]
      linarith
    rw [heq, distInt_add_int]
    rcases hfr2 with hf | hf | hf <;> rcases hm with hm | hm | hm <;> rw [hf, hm]
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 1 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 1 (by norm_num) (by norm_num) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 1 (by norm_num) (by norm_num) (by norm_num)
  · have hmul : (t + (ℓ.val : ℝ) / 3) * (v 3 : ℝ) =
        t * (v 3 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 3 : ℝ) := by ring
    rw [hmul]; exact hℓ3
  · have hmul : (t + (ℓ.val : ℝ) / 3) * (v 4 : ℝ) =
        t * (v 4 : ℝ) + ((ℓ.val : ℝ) / 3) * (v 4 : ℝ) := by ring
    rw [hmul]; exact hℓ4

/-- Helper for `renault_prop_3_1_dvd`: if `2 ∣ v 0, v 1, v 2` and `t₀` makes `2 * t₀` and `4 * t₀`
safe for `v 0, v 1, v 2`, then `4 * t₀ + 1 / 2` (or `2 * t₀` / `2 * t₀ + 1 / 2`) is safe for all `5`. -/
private lemma renault_prop_3_1_even_contra {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hgcd : Finset.univ.gcd v = 1) (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h20 : 2 ∣ v 0) (h21 : 2 ∣ v 1) (h22 : 2 ∣ v 2)
    {t₀ : ℝ}
    (h20_s : 1 / 6 ≤ distInt ((2 * t₀) * (v 0 : ℝ)))
    (h21_s : 1 / 6 ≤ distInt ((2 * t₀) * (v 1 : ℝ)))
    (h22_s : 1 / 6 ≤ distInt ((2 * t₀) * (v 2 : ℝ)))
    (h40_s : 1 / 6 ≤ distInt ((4 * t₀) * (v 0 : ℝ)))
    (h41_s : 1 / 6 ≤ distInt ((4 * t₀) * (v 1 : ℝ)))
    (h42_s : 1 / 6 ≤ distInt ((4 * t₀) * (v 2 : ℝ))) : False := by
  have h2_card := (renault_lemma_2_1 hv hgcd hempty (l := 2) (by norm_num) (by norm_num)).2
  have hodd3 : ¬ 2 ∣ v 3 := by
    intro h23
    have hsub : ({(0 : Fin 5), 1, 2, 3} : Finset (Fin 5)) ⊆
        Finset.univ.filter (fun i : Fin 5 ↦ 2 ∣ v i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    have hc : ({(0 : Fin 5), 1, 2, 3} : Finset (Fin 5)).card = 4 := by decide
    omega
  have hodd4 : ¬ 2 ∣ v 4 := by
    intro h24
    have hsub : ({(0 : Fin 5), 1, 2, 4} : Finset (Fin 5)) ⊆
        Finset.univ.filter (fun i : Fin 5 ↦ 2 ∣ v i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    have hc : ({(0 : Fin 5), 1, 2, 4} : Finset (Fin 5)).card = 4 := by decide
    omega
  have hodd_half : ∀ (t : ℝ) (u : ℕ), ¬ 2 ∣ u →
      distInt ((t + 1 / 2) * (u : ℝ)) = distInt (t * (u : ℝ) + 1 / 2) := by
    intro t u hnu
    have heq : (t + 1 / 2) * (u : ℝ) =
        (t * (u : ℝ) + 1 / 2) + (((u / 2 : ℕ) : ℤ) : ℝ) := by
      have hdiv : u = 2 * (u / 2) + 1 := by omega
      have hdivR : (u : ℝ) = 2 * ((u / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
      rw [Int.cast_natCast]; linarith
    rw [heq, distInt_add_int]
  have hshift_half_of_lt : ∀ x : ℝ, distInt x < 1 / 6 → 1 / 6 ≤ distInt (x + 1 / 2) := by
    intro x hx
    have hfl : x + 1 / 2 = (Int.fract x + 1 / 2) + (⌊x⌋ : ℝ) := by
      linarith [Int.floor_add_fract x]
    rw [hfl, distInt_add_int]
    rcases (distInt_lt_iff x (1 / 6)).mp hx with hlt | hgt
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith [Int.fract_nonneg x]) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith [Int.fract_lt_one x]) (by norm_num)
  have hu_at_2t : distInt ((2 * t₀) * (v 3 : ℝ)) < 1 / 6 ∨ distInt ((2 * t₀) * (v 4 : ℝ)) < 1 / 6 := by
    by_contra hboth; push Not at hboth
    apply hempty (2 * t₀); intro i
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact h20_s
    · exact h21_s
    · exact h22_s
    · exact hboth.1
    · exact hboth.2
  have hu_at_2th : distInt ((2 * t₀) * (v 3 : ℝ) + 1 / 2) < 1 / 6 ∨
      distInt ((2 * t₀) * (v 4 : ℝ) + 1 / 2) < 1 / 6 := by
    by_contra hboth; push Not at hboth
    apply hempty (2 * t₀ + 1 / 2); intro i
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · have h := distInt_add_rat_int_mul (2 * t₀) (by norm_num : (2 : ℕ) ≠ 0) h20 1
      norm_num at h; rw [h]; exact h20_s
    · have h := distInt_add_rat_int_mul (2 * t₀) (by norm_num : (2 : ℕ) ≠ 0) h21 1
      norm_num at h; rw [h]; exact h21_s
    · have h := distInt_add_rat_int_mul (2 * t₀) (by norm_num : (2 : ℕ) ≠ 0) h22 1
      norm_num at h; rw [h]; exact h22_s
    · rw [hodd_half _ _ hodd3]; exact hboth.1
    · rw [hodd_half _ _ hodd4]; exact hboth.2
  have h2x_half : ∀ x : ℝ, (distInt x < 1 / 6 ∨ distInt (x + 1 / 2) < 1 / 6) →
      1 / 6 ≤ distInt (2 * x + 1 / 2) := by
    intro x hx
    have hfl : 2 * x + 1 / 2 = (2 * Int.fract x + 1 / 2) + ((2 * ⌊x⌋ : ℤ) : ℝ) := by
      push_cast; linarith [Int.floor_add_fract x]
    rw [hfl, distInt_add_int]
    rcases hx with h1 | h2
    · rcases (distInt_lt_iff x (1 / 6)).mp h1 with hlt | hgt
      · exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith [Int.fract_nonneg x]) (by push_cast; linarith) (by norm_num)
      · exact distInt_ge_of_mem_Icc_shift _ 2 (by push_cast; linarith) (by push_cast; linarith [Int.fract_lt_one x]) (by norm_num)
    · have hfl2 : x + 1 / 2 = (Int.fract x + 1 / 2) + (⌊x⌋ : ℝ) := by
        linarith [Int.floor_add_fract x]
      rw [hfl2, distInt_add_int] at h2
      have hmid : 1 / 3 < Int.fract x ∧ Int.fract x < 2 / 3 := by
        constructor
        · by_contra hle; push Not at hle
          have := distInt_ge_of_mem_Icc_shift (Int.fract x + 1 / 2) 0 (r := 1 / 6)
            (by push_cast; linarith [Int.fract_nonneg x]) (by push_cast; linarith) (by norm_num)
          linarith
        · by_contra hge; push Not at hge
          have := distInt_ge_of_mem_Icc_shift (Int.fract x + 1 / 2) 1 (r := 1 / 6)
            (by push_cast; linarith) (by push_cast; linarith [Int.fract_lt_one x]) (by norm_num)
          linarith
      exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have hnot_both : ∀ x : ℝ, ¬ (distInt x < 1 / 6 ∧ distInt (x + 1 / 2) < 1 / 6) := by
    intro x ⟨h1, h2⟩; linarith [hshift_half_of_lt x h1]
  have h3_ok : 1 / 6 ≤ distInt ((4 * t₀) * (v 3 : ℝ) + 1 / 2) := by
    have h2x : (4 * t₀) * (v 3 : ℝ) + 1 / 2 = 2 * ((2 * t₀) * (v 3 : ℝ)) + 1 / 2 := by ring
    rw [h2x]; apply h2x_half
    rcases hu_at_2t with h | h
    · exact Or.inl h
    · rcases hu_at_2th with h' | h'
      · exact Or.inr h'
      · exact absurd ⟨h, h'⟩ (hnot_both _)
  have h4_ok : 1 / 6 ≤ distInt ((4 * t₀) * (v 4 : ℝ) + 1 / 2) := by
    have h2x : (4 * t₀) * (v 4 : ℝ) + 1 / 2 = 2 * ((2 * t₀) * (v 4 : ℝ)) + 1 / 2 := by ring
    rw [h2x]; apply h2x_half
    rcases hu_at_2t with h | h
    · rcases hu_at_2th with h' | h'
      · exact absurd ⟨h, h'⟩ (hnot_both _)
      · exact Or.inr h'
    · exact Or.inl h
  apply hempty (4 * t₀ + 1 / 2); intro i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · have h := distInt_add_rat_int_mul (4 * t₀) (by norm_num : (2 : ℕ) ≠ 0) h20 1
    norm_num at h; rw [h]; exact h40_s
  · have h := distInt_add_rat_int_mul (4 * t₀) (by norm_num : (2 : ℕ) ≠ 0) h21 1
    norm_num at h; rw [h]; exact h41_s
  · have h := distInt_add_rat_int_mul (4 * t₀) (by norm_num : (2 : ℕ) ≠ 0) h22 1
    norm_num at h; rw [h]; exact h42_s
  · rw [hodd_half _ _ hodd3]; exact h3_ok
  · rw [hodd_half _ _ hodd4]; exact h4_ok

private lemma distInt_mul_3_gt_of_lt_sixth {x : ℝ}
    (h0 : 0 < distInt x) (h6 : distInt x < 1 / 6) : distInt x < distInt (3 * x) := by
  have hmul : 3 * x = ((3 : ℕ) : ℝ) * x := by norm_num
  rw [hmul, distInt_mul_nat_eq_mul_fract]
  set y := Int.fract x
  have hdx : distInt x = min y (1 - y) := rfl
  rcases (distInt_lt_iff x (1 / 6)).mp h6 with hlt | hgt
  · change y < 1 / 6 at hlt
    have hy0 : 0 < y := by rw [hdx, min_eq_left (by linarith)] at h0; exact h0
    rw [hdx, min_eq_left (by linarith)]; norm_num
    have hfl : ⌊3 * y⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_zero, sub_zero]
    exact lt_min (by linarith) (by linarith)
  · change 1 - 1 / 6 < y at hgt
    have hy1 : y < 1 := by rw [hdx, min_eq_right (by linarith)] at h0; linarith
    rw [hdx, min_eq_right (by linarith)]; norm_num
    have hfl : ⌊3 * y⌋ = 2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_ofNat]
    exact lt_min (by linarith) (by linarith)

private lemma distInt_mul_5_gt_of_lt_sixth {x : ℝ}
    (h0 : 0 < distInt x) (h6 : distInt x < 1 / 6) : distInt x < distInt (5 * x) := by
  have hmul : 5 * x = ((5 : ℕ) : ℝ) * x := by norm_num
  rw [hmul, distInt_mul_nat_eq_mul_fract]
  set y := Int.fract x
  have hdx : distInt x = min y (1 - y) := rfl
  rcases (distInt_lt_iff x (1 / 6)).mp h6 with hlt | hgt
  · change y < 1 / 6 at hlt
    have hy0 : 0 < y := by rw [hdx, min_eq_left (by linarith)] at h0; exact h0
    rw [hdx, min_eq_left (by linarith)]; norm_num
    have hfl : ⌊5 * y⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_zero, sub_zero]
    exact lt_min (by linarith) (by linarith)
  · change 1 - 1 / 6 < y at hgt
    have hy1 : y < 1 := by rw [hdx, min_eq_right (by linarith)] at h0; linarith
    rw [hdx, min_eq_right (by linarith)]; norm_num
    have hfl : ⌊5 * y⌋ = 4 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_ofNat]
    exact lt_min (by linarith) (by linarith)

private lemma fract_band_of_3_5_lt_sixth {x : ℝ}
    (h3 : distInt (3 * x) < 1 / 6) (h5 : distInt (5 * x) < 1 / 6)
    (h3le : distInt (3 * x) ≤ distInt x) (h0 : 0 < distInt x) :
    (11 / 30 < Int.fract x ∧ Int.fract x < 7 / 18) ∨
    (11 / 18 < Int.fract x ∧ Int.fract x < 19 / 30) := by
  set yb := Int.fract x
  have hyb0 : 0 ≤ yb := Int.fract_nonneg _
  have hyb1 : yb < 1 := Int.fract_lt_one _
  have h3yb : distInt (3 * yb) < 1 / 6 := by
    have h := distInt_mul_nat_eq_mul_fract x 3
    norm_num at h; rwa [← h]
  have h5yb : distInt (5 * yb) < 1 / 6 := by
    have h := distInt_mul_nat_eq_mul_fract x 5
    norm_num at h; rwa [← h]
  have h3_not : ∀ k : ℤ, ¬ ((k : ℝ) + 1 / 6 ≤ 3 * yb ∧ 3 * yb ≤ (k : ℝ) + 5 / 6) := by
    intro k ⟨h1, h2⟩
    have := distInt_ge_of_mem_Icc_shift (3 * yb) k (r := 1 / 6) h1 (by linarith) (by norm_num)
    linarith
  have h5_not : ∀ k : ℤ, ¬ ((k : ℝ) + 1 / 6 ≤ 5 * yb ∧ 5 * yb ≤ (k : ℝ) + 5 / 6) := by
    intro k ⟨h1, h2⟩
    have := distInt_ge_of_mem_Icc_shift (5 * yb) k (r := 1 / 6) h1 (by linarith) (by norm_num)
    linarith
  have hnot_lo : ¬ yb < 1 / 30 := by
    intro hlt
    have hfl3 : ⌊3 * yb⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hd3 : distInt (3 * x) = 3 * yb := by
      have h := distInt_mul_nat_eq_mul_fract x 3
      norm_num at h; rw [h]; unfold distInt; rw [Int.fract, hfl3]
      simp only [Int.cast_zero, sub_zero]; exact min_eq_left (by linarith)
    have hdx : distInt x = yb := min_eq_left (by linarith)
    linarith
  have hnot_hi : ¬ 29 / 30 < yb := by
    intro hgt
    have hfl3 : ⌊3 * yb⌋ = 2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hd3 : distInt (3 * x) = 3 - 3 * yb := by
      have h := distInt_mul_nat_eq_mul_fract x 3
      norm_num at h; rw [h]; unfold distInt; rw [Int.fract, hfl3]
      have : min (3 * yb - 2) (1 - (3 * yb - 2)) = 3 - 3 * yb := by
        rw [min_eq_right (by linarith)]; ring
      simpa using this
    have hdx : distInt x = 1 - yb := min_eq_right (by linarith)
    linarith
  by_contra hnot; push Not at hnot
  by_cases c1 : yb ≤ 5 / 30
  · exact h5_not 0 ⟨by push_cast; linarith, by push_cast; linarith⟩
  · by_cases c2 : yb ≤ 5 / 18
    · exact h3_not 0 ⟨by push_cast; linarith, by push_cast; linarith⟩
    · by_cases c3 : yb ≤ 11 / 30
      · exact h5_not 1 ⟨by push_cast; linarith, by push_cast; linarith⟩
      · by_cases c4 : yb < 7 / 18
        · linarith [hnot.1 (by linarith)]
        · by_cases c5 : yb ≤ 11 / 18
          · exact h3_not 1 ⟨by push_cast; linarith, by push_cast; linarith⟩
          · by_cases c6 : yb < 19 / 30
            · linarith [hnot.2 (by linarith)]
            · by_cases c7 : yb ≤ 13 / 18
              · exact h5_not 3 ⟨by push_cast; linarith, by push_cast; linarith⟩
              · by_cases c8 : yb ≤ 25 / 30
                · exact h3_not 2 ⟨by push_cast; linarith, by push_cast; linarith⟩
                · exact h5_not 4 ⟨by push_cast; linarith, by push_cast; linarith⟩

lemma distInt_shift_half_of_lt {x : ℝ} (hx : distInt x < 1 / 6) :
    1 / 6 ≤ distInt (x + 1 / 2) := by
  have hfl : x + 1 / 2 = (Int.fract x + 1 / 2) + (⌊x⌋ : ℝ) := by
    linarith [Int.floor_add_fract x]
  rw [hfl, distInt_add_int]
  rcases (distInt_lt_iff x (1 / 6)).mp hx with hlt | hgt
  · exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith [Int.fract_nonneg x]) (by push_cast; linarith) (by norm_num)
  · exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith [Int.fract_lt_one x]) (by norm_num)

private lemma distInt_shift6_odd3 (t : ℝ) {u : ℕ} (h3u : 3 ∣ u) (hn6u : ¬ 6 ∣ u)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    distInt ((t + (s : ℝ) / 6) * (u : ℝ)) = distInt (t * (u : ℝ) + 1 / 2) := by
  rcases h3u with ⟨q, rfl⟩
  have hq_odd : q % 2 = 1 := by omega
  have heq : (t + (s : ℝ) / 6) * ((3 * q : ℕ) : ℝ) =
      (t * ((3 * q : ℕ) : ℝ) + 1 / 2) + (((s * (q : ℤ) - 1) / 2 : ℤ) : ℝ) := by
    have hdiv : s * (q : ℤ) - 1 = 2 * ((s * (q : ℤ) - 1) / 2) := by
      rcases hs with rfl | rfl <;> omega
    have hdivR : (s : ℝ) * (q : ℝ) - 1 = 2 * (((s * (q : ℤ) - 1) / 2 : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    push_cast; linarith
  rw [heq, distInt_add_int]

private lemma renault_prop_3_1_score_mod6 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hgcd : Finset.univ.gcd v = 1) (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (hn2 : ¬ 3 ∣ v 2)
    {k₀ : Fin (v 2)} {t₀ score₀ : ℝ}
    (ht₀_eq : t₀ * (v 2 : ℝ) = (k₀.val : ℝ) + 5 / 6)
    (hscore_lt : score₀ < 1 / 6)
    {a b : Fin 5} (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    (h3a : 3 ∣ v a) (h3b : 3 ∣ v b) (h6ab : 6 ∣ v a ∨ 6 ∣ v b)
    (hmax_ab : ∀ t : ℝ,
      (Int.fract (t * (v 2 : ℝ)) = 1 / 6 ∨ Int.fract (t * (v 2 : ℝ)) = 1 / 2 ∨
       Int.fract (t * (v 2 : ℝ)) = 5 / 6) →
      min (distInt (t * (v a : ℝ))) (distInt (t * (v b : ℝ))) ≤ score₀)
    (ha_lt : distInt (t₀ * (v a : ℝ)) < 1 / 6)
    (h3b_lt : distInt ((3 * t₀) * (v b : ℝ)) < 1 / 6)
    (h1b_safe : 1 / 6 ≤ distInt (t₀ * (v b : ℝ)))
    (h2a_safe : 1 / 6 ≤ distInt ((2 * t₀) * (v a : ℝ)))
    (h2b_safe : 1 / 6 ≤ distInt ((2 * t₀) * (v b : ℝ)))
    (h22_safe : 1 / 6 ≤ distInt ((2 * t₀) * (v 2 : ℝ)))
    (h3a_safe : 1 / 6 ≤ distInt ((3 * t₀) * (v a : ℝ)))
    (h4a_safe : 1 / 6 ≤ distInt ((4 * t₀) * (v a : ℝ)))
    (h4b_safe : 1 / 6 ≤ distInt ((4 * t₀) * (v b : ℝ)))
    (h42_safe : 1 / 6 ≤ distInt ((4 * t₀) * (v 2 : ℝ)))
    (h2a_half : 1 / 6 ≤ distInt ((2 * t₀) * (v a : ℝ) + 1 / 2))
    (h2b_half : 1 / 6 ≤ distInt ((2 * t₀) * (v b : ℝ) + 1 / 2)) : False := by
  have hfl56 : ⌊(5 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl16 : ⌊(1 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmod_cases :
      (∃ (q : ℤ) (s : ℤ), (s = 1 ∨ s = -1) ∧ (v 2 : ℤ) = 6 * q + s) ∨
      (∃ (q : ℤ) (s : ℤ), (s = 1 ∨ s = -1) ∧ (v 2 : ℤ) = 6 * q + 2 * s) := by
    have hnd3 : v 2 % 3 ≠ 0 := fun h ↦ hn2 (Nat.dvd_of_mod_eq_zero h)
    have hm : v 2 % 6 = 1 ∨ v 2 % 6 = 2 ∨ v 2 % 6 = 4 ∨ v 2 % 6 = 5 := by omega
    rcases hm with h | h | h | h
    · left; exact ⟨(v 2 / 6 : ℕ), 1, Or.inl rfl, by omega⟩
    · right; exact ⟨(v 2 / 6 : ℕ), 1, Or.inl rfl, by omega⟩
    · right; exact ⟨(v 2 / 6 : ℕ) + 1, -1, Or.inr rfl, by omega⟩
    · left; exact ⟨(v 2 / 6 : ℕ) + 1, -1, Or.inr rfl, by omega⟩
  rcases hmod_cases with ⟨q, s, hs, hq⟩ | ⟨q, s, hs, hq⟩
  · have hqR : (v 2 : ℝ) = 6 * (q : ℝ) + (s : ℝ) := by exact_mod_cast hq
    have hfr' : Int.fract ((2 * t₀ + (s : ℝ) / 6) * (v 2 : ℝ)) = 5 / 6 := by
      have h2t : 2 * t₀ * (v 2 : ℝ) = 2 * (k₀.val : ℝ) + 5 / 3 := by linarith [ht₀_eq]
      have heq : (2 * t₀ + (s : ℝ) / 6) * (v 2 : ℝ) =
          5 / 6 + ((2 * (k₀.val : ℤ) + 1 + s * q : ℤ) : ℝ) := by
        rcases hs with rfl | rfl <;>
          (simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_neg, Int.cast_natCast] at hqR ⊢;
           linarith only [hqR, h2t])
      rw [heq, Int.fract_add_intCast, Int.fract, hfl56]; norm_num
    have hsa : 1 / 6 ≤ distInt ((2 * t₀ + (s : ℝ) / 6) * (v a : ℝ)) := by
      by_cases h6a : 6 ∣ v a
      · have h := distInt_add_rat_int_mul (2 * t₀) (by norm_num : (6 : ℕ) ≠ 0) h6a s
        simp only [Nat.cast_ofNat] at h; rw [h]; exact h2a_safe
      · rw [distInt_shift6_odd3 (2 * t₀) h3a h6a hs]; exact h2a_half
    have hsb : 1 / 6 ≤ distInt ((2 * t₀ + (s : ℝ) / 6) * (v b : ℝ)) := by
      by_cases h6b : 6 ∣ v b
      · have h := distInt_add_rat_int_mul (2 * t₀) (by norm_num : (6 : ℕ) ≠ 0) h6b s
        simp only [Nat.cast_ofNat] at h; rw [h]; exact h2b_safe
      · rw [distInt_shift6_odd3 (2 * t₀) h3b h6b hs]; exact h2b_half
    have hle := hmax_ab (2 * t₀ + (s : ℝ) / 6) (Or.inr (Or.inr hfr'))
    linarith [le_min hsa hsb]
  · have hqR : (v 2 : ℝ) = 6 * (q : ℝ) + 2 * (s : ℝ) := by exact_mod_cast hq
    by_cases h6a : 6 ∣ v a
    · by_cases h6b : 6 ∣ v b
      · have h2a : 2 ∣ v a := dvd_trans (by norm_num) h6a
        have h2b : 2 ∣ v b := dvd_trans (by norm_num) h6b
        have h22 : 2 ∣ v 2 := by
          have : (2 : ℤ) ∣ (v 2 : ℤ) := ⟨3 * q + s, by linarith⟩
          exact Int.natCast_dvd_natCast.mp (by simpa using this)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact renault_prop_3_1_even_contra hv hgcd hempty h2a h2b h22
            h2a_safe h2b_safe h22_safe h4a_safe h4b_safe h42_safe
        · exact renault_prop_3_1_even_contra hv hgcd hempty h2b h2a h22
            h2b_safe h2a_safe h22_safe h4b_safe h4a_safe h42_safe
      · have hfr' : Int.fract ((3 * t₀ + (s : ℝ) / 6) * (v 2 : ℝ)) = 5 / 6 := by
          have h3t : 3 * t₀ * (v 2 : ℝ) = 3 * (k₀.val : ℝ) + 5 / 2 := by linarith [ht₀_eq]
          have heq : (3 * t₀ + (s : ℝ) / 6) * (v 2 : ℝ) =
              5 / 6 + ((3 * (k₀.val : ℤ) + 2 + s * q : ℤ) : ℝ) := by
            rcases hs with rfl | rfl <;>
              (simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] at hqR ⊢;
               linarith only [hqR, h3t])
          rw [heq, Int.fract_add_intCast, Int.fract, hfl56]; norm_num
        have hsa : 1 / 6 ≤ distInt ((3 * t₀ + (s : ℝ) / 6) * (v a : ℝ)) := by
          have h := distInt_add_rat_int_mul (3 * t₀) (by norm_num : (6 : ℕ) ≠ 0) h6a s
          simp only [Nat.cast_ofNat] at h; rw [h]; exact h3a_safe
        have hsb : 1 / 6 ≤ distInt ((3 * t₀ + (s : ℝ) / 6) * (v b : ℝ)) := by
          rw [distInt_shift6_odd3 (3 * t₀) h3b h6b hs]; exact distInt_shift_half_of_lt h3b_lt
        have hle := hmax_ab (3 * t₀ + (s : ℝ) / 6) (Or.inr (Or.inr hfr'))
        linarith [le_min hsa hsb]
    · have h6b : 6 ∣ v b := h6ab.resolve_left h6a
      have hfr' : Int.fract ((t₀ + (s : ℝ) / 6) * (v 2 : ℝ)) = 1 / 6 := by
        have heq : (t₀ + (s : ℝ) / 6) * (v 2 : ℝ) =
            1 / 6 + (((k₀.val : ℤ) + 1 + s * q : ℤ) : ℝ) := by
          rcases hs with rfl | rfl <;>
            (simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_neg, Int.cast_natCast] at hqR ⊢;
             linarith only [hqR, ht₀_eq])
        rw [heq, Int.fract_add_intCast, Int.fract, hfl16]; norm_num
      have hsa : 1 / 6 ≤ distInt ((t₀ + (s : ℝ) / 6) * (v a : ℝ)) := by
        rw [distInt_shift6_odd3 t₀ h3a h6a hs]; exact distInt_shift_half_of_lt ha_lt
      have hsb : 1 / 6 ≤ distInt ((t₀ + (s : ℝ) / 6) * (v b : ℝ)) := by
        have h := distInt_add_rat_int_mul t₀ (by norm_num : (6 : ℕ) ≠ 0) h6b s
        simp only [Nat.cast_ofNat] at h; rw [h]; exact h1b_safe
      have hle := hmax_ab (t₀ + (s : ℝ) / 6) (Or.inl hfr')
      linarith [le_min hsa hsb]

/-- Helper for `renault_prop_3_1_dvd`: shows the maximal score `score₀` cannot be strictly positive. -/
private lemma renault_prop_3_1_score_contra {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hgcd : Finset.univ.gcd v = 1) (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h30 : 3 ∣ v 0) (h31 : 3 ∣ v 1) (hn2 : ¬ 3 ∣ v 2)
    (h601 : 6 ∣ v 0 ∨ 6 ∣ v 1)
    {k₀ : Fin (v 2)} {t₀ score₀ : ℝ}
    (ht₀_eq : t₀ * (v 2 : ℝ) = (k₀.val : ℝ) + 5 / 6)
    (hscore_pos : 0 < score₀) (hscore_lt : score₀ < 1 / 6)
    (hmax_3 : ∀ t : ℝ,
      (Int.fract (t * (v 2 : ℝ)) = 1 / 6 ∨ Int.fract (t * (v 2 : ℝ)) = 1 / 2 ∨
       Int.fract (t * (v 2 : ℝ)) = 5 / 6) →
      min (distInt (t * (v 0 : ℝ))) (distInt (t * (v 1 : ℝ))) ≤ score₀)
    {a b : Fin 5} (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    (ha_eq : distInt (t₀ * (v a : ℝ)) = score₀)
    (hb_ge : score₀ ≤ distInt (t₀ * (v b : ℝ))) : False := by
  have hv2R : (0 : ℝ) < (v 2 : ℝ) := Nat.cast_pos.mpr (hv 2)
  have h3a : 3 ∣ v a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have h3b : 3 ∣ v b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have h6ab : 6 ∣ v a ∨ 6 ∣ v b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h601
    · exact h601.symm
  have hmax_ab : ∀ t : ℝ,
      (Int.fract (t * (v 2 : ℝ)) = 1 / 6 ∨ Int.fract (t * (v 2 : ℝ)) = 1 / 2 ∨
       Int.fract (t * (v 2 : ℝ)) = 5 / 6) →
      min (distInt (t * (v a : ℝ))) (distInt (t * (v b : ℝ))) ≤ score₀ := by
    intro t ht
    have h := hmax_3 t ht
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · rw [min_comm]; exact h
  have h3t_fr2 : Int.fract ((3 * t₀) * (v 2 : ℝ)) = 1 / 2 := by
    have hmul : (3 * t₀) * (v 2 : ℝ) = 1 / 2 + ((3 * (k₀.val : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast; linarith [ht₀_eq]
    rw [hmul, Int.fract_add_intCast]
    have : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [Int.fract, this]; norm_num
  have h5t_fr2 : Int.fract ((5 * t₀) * (v 2 : ℝ)) = 1 / 6 := by
    have hmul : (5 * t₀) * (v 2 : ℝ) = 1 / 6 + ((5 * (k₀.val : ℤ) + 4 : ℤ) : ℝ) := by
      push_cast; linarith [ht₀_eq]
    rw [hmul, Int.fract_add_intCast]
    have : ⌊(1 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [Int.fract, this]; norm_num
  have h3a_gt : score₀ < distInt ((3 * t₀) * (v a : ℝ)) := by
    have h := distInt_mul_3_gt_of_lt_sixth (x := t₀ * (v a : ℝ)) (by rw [ha_eq]; exact hscore_pos) (by rw [ha_eq]; exact hscore_lt)
    rw [ha_eq] at h; rwa [mul_assoc]
  have h5a_gt : score₀ < distInt ((5 * t₀) * (v a : ℝ)) := by
    have h := distInt_mul_5_gt_of_lt_sixth (x := t₀ * (v a : ℝ)) (by rw [ha_eq]; exact hscore_pos) (by rw [ha_eq]; exact hscore_lt)
    rw [ha_eq] at h; rwa [mul_assoc]
  have h3b_le : distInt ((3 * t₀) * (v b : ℝ)) ≤ score₀ := by
    have h := hmax_ab (3 * t₀) (Or.inr (Or.inl h3t_fr2))
    rcases min_choice (distInt ((3 * t₀) * (v a : ℝ))) (distInt ((3 * t₀) * (v b : ℝ))) with hm | hm <;> linarith
  have h5b_le : distInt ((5 * t₀) * (v b : ℝ)) ≤ score₀ := by
    have h := hmax_ab (5 * t₀) (Or.inl h5t_fr2)
    rcases min_choice (distInt ((5 * t₀) * (v a : ℝ))) (distInt ((5 * t₀) * (v b : ℝ))) with hm | hm <;> linarith
  set yb := Int.fract (t₀ * (v b : ℝ))
  have hyb_band : (11 / 30 < yb ∧ yb < 7 / 18) ∨ (11 / 18 < yb ∧ yb < 19 / 30) :=
    fract_band_of_3_5_lt_sixth (x := t₀ * (v b : ℝ))
      (by rw [← mul_assoc]; exact lt_of_le_of_lt h3b_le hscore_lt)
      (by rw [← mul_assoc]; exact lt_of_le_of_lt h5b_le hscore_lt)
      (by rw [← mul_assoc]; exact le_trans h3b_le hb_ge)
      (lt_of_lt_of_le hscore_pos hb_ge)
  have hscore_gt10 : 1 / 10 < score₀ := by
    have h3b_gt : 1 / 10 < distInt ((3 * t₀) * (v b : ℝ)) := by
      have h := distInt_mul_nat_eq_mul_fract (t₀ * (v b : ℝ)) 3
      norm_num at h; rw [mul_assoc, h]
      rcases hyb_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact distInt_gt_of_mem_Ioo_shift (3 * yb) 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
      · exact distInt_gt_of_mem_Ioo_shift (3 * yb) 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    linarith
  have h2b_safe : 1 / 6 ≤ distInt ((2 * t₀) * (v b : ℝ)) := by
    have h := distInt_mul_nat_eq_mul_fract (t₀ * (v b : ℝ)) 2
    norm_num at h; rw [mul_assoc, h]
    rcases hyb_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift (2 * yb) 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift (2 * yb) 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have h4b_safe : 1 / 6 ≤ distInt ((4 * t₀) * (v b : ℝ)) := by
    have h := distInt_mul_nat_eq_mul_fract (t₀ * (v b : ℝ)) 4
    norm_num at h; rw [mul_assoc, h]
    rcases hyb_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift (4 * yb) 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift (4 * yb) 2 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  set ya := Int.fract (t₀ * (v a : ℝ))
  have hya_band : (1 / 10 < ya ∧ ya < 1 / 6) ∨ (5 / 6 < ya ∧ ya < 9 / 10) := by
    have hda : distInt (t₀ * (v a : ℝ)) = min ya (1 - ya) := rfl
    rw [ha_eq] at hda
    rcases (distInt_lt_iff (t₀ * (v a : ℝ)) (1 / 6)).mp (by linarith) with hlt | hgt
    · change ya < 1 / 6 at hlt; left; exact ⟨by linarith [min_le_left ya (1 - ya)], hlt⟩
    · change 1 - 1 / 6 < ya at hgt; right; exact ⟨by linarith, by linarith [min_le_right ya (1 - ya)]⟩
  have h2a_safe : 1 / 6 ≤ distInt ((2 * t₀) * (v a : ℝ)) := by
    have h := distInt_mul_nat_eq_mul_fract (t₀ * (v a : ℝ)) 2
    norm_num at h; rw [mul_assoc, h]
    rcases hya_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift (2 * ya) 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift (2 * ya) 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have h4a_safe : 1 / 6 ≤ distInt ((4 * t₀) * (v a : ℝ)) := by
    have h := distInt_mul_nat_eq_mul_fract (t₀ * (v a : ℝ)) 4
    norm_num at h; rw [mul_assoc, h]
    rcases hya_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift (4 * ya) 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift (4 * ya) 3 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have h2a_half : 1 / 6 ≤ distInt ((2 * t₀) * (v a : ℝ) + 1 / 2) := by
    have hmul : (2 * t₀) * (v a : ℝ) + 1 / 2 =
        (2 * ya + 1 / 2) + ((2 * ⌊t₀ * (v a : ℝ)⌋ : ℤ) : ℝ) := by
      have hfl := Int.floor_add_fract (t₀ * (v a : ℝ))
      change (⌊t₀ * (v a : ℝ)⌋ : ℝ) + ya = t₀ * (v a : ℝ) at hfl
      push_cast; linarith
    rw [hmul, distInt_add_int]
    rcases hya_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 2 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have h2b_half : 1 / 6 ≤ distInt ((2 * t₀) * (v b : ℝ) + 1 / 2) := by
    have hmul : (2 * t₀) * (v b : ℝ) + 1 / 2 =
        (2 * yb + 1 / 2) + ((2 * ⌊t₀ * (v b : ℝ)⌋ : ℤ) : ℝ) := by
      have hfl := Int.floor_add_fract (t₀ * (v b : ℝ))
      change (⌊t₀ * (v b : ℝ)⌋ : ℝ) + yb = t₀ * (v b : ℝ) at hfl
      push_cast; linarith
    rw [hmul, distInt_add_int]
    rcases hyb_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have h22_safe : 1 / 6 ≤ distInt ((2 * t₀) * (v 2 : ℝ)) := by
    have h2t : (2 * t₀) * (v 2 : ℝ) = 2 / 3 + ((2 * (k₀.val : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; linarith [ht₀_eq]
    rw [h2t, distInt_add_int]
    exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
  have h42_safe : 1 / 6 ≤ distInt ((4 * t₀) * (v 2 : ℝ)) := by
    have h4t : (4 * t₀) * (v 2 : ℝ) = 1 / 3 + ((4 * (k₀.val : ℤ) + 3 : ℤ) : ℝ) := by
      push_cast; linarith [ht₀_eq]
    rw [h4t, distInt_add_int]
    exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
  have h3a_safe : 1 / 6 ≤ distInt ((3 * t₀) * (v a : ℝ)) := by
    have h := distInt_mul_nat_eq_mul_fract (t₀ * (v a : ℝ)) 3
    norm_num at h; rw [mul_assoc, h]
    rcases hya_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift (3 * ya) 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift (3 * ya) 2 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  have h1b_safe : 1 / 6 ≤ distInt (t₀ * (v b : ℝ)) := by
    have hfl : t₀ * (v b : ℝ) = yb + (⌊t₀ * (v b : ℝ)⌋ : ℝ) := by
      linarith [Int.floor_add_fract (t₀ * (v b : ℝ))]
    rw [hfl, distInt_add_int]
    rcases hyb_band with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact distInt_ge_of_mem_Icc_shift yb 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    · exact distInt_ge_of_mem_Icc_shift yb 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  exact renault_prop_3_1_score_mod6 hv hgcd hempty hn2 ht₀_eq hscore_lt hab h3a h3b h6ab hmax_ab
    (by linarith) (lt_of_le_of_lt h3b_le hscore_lt)
    h1b_safe h2a_safe h2b_safe h22_safe h3a_safe h4a_safe h4b_safe h42_safe h2a_half h2b_half

/-- Core divisibility step of Renault Proposition 3.1: under `3 ∣ v 0, v 1`, `¬ 3 ∣ v 2, v 3, v 4`,
`6 ∣ v 0 ∨ 6 ∣ v 1`, and `∀ t, ¬ Safe6 v t`, we have `6 * v 2 ∣ v 0 ∨ 6 * v 2 ∣ v 1`. -/
private lemma renault_prop_3_1_dvd {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hgcd : Finset.univ.gcd v = 1) (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h30 : 3 ∣ v 0) (h31 : 3 ∣ v 1)
    (hn2 : ¬ 3 ∣ v 2) (hn3 : ¬ 3 ∣ v 3) (hn4 : ¬ 3 ∣ v 4)
    (h601 : 6 ∣ v 0 ∨ 6 ∣ v 1) :
    6 * v 2 ∣ v 0 ∨ 6 * v 2 ∣ v 1 := by
  have hv2_pos : 0 < v 2 := hv 2
  have hv2R : (0 : ℝ) < (v 2 : ℝ) := Nat.cast_pos.mpr hv2_pos
  let tOf : Fin (v 2) → ℝ := fun k ↦ ((k.val : ℝ) + 5 / 6) / (v 2 : ℝ)
  let score : Fin (v 2) → ℝ := fun k ↦ min (distInt (tOf k * (v 0 : ℝ))) (distInt (tOf k * (v 1 : ℝ)))
  have hne : (Finset.univ : Finset (Fin (v 2))).Nonempty := ⟨⟨0, hv2_pos⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ score hne with ⟨k₀, _, hk₀_max⟩
  set t₀ : ℝ := tOf k₀
  have hmax_all : ∀ t : ℝ, Int.fract (t * (v 2 : ℝ)) = 5 / 6 →
      min (distInt (t * (v 0 : ℝ))) (distInt (t * (v 1 : ℝ))) ≤ score k₀ := by
    intro t ht
    have hfl : t * (v 2 : ℝ) = (⌊t * (v 2 : ℝ)⌋ : ℝ) + 5 / 6 := by
      linarith [Int.floor_add_fract (t * (v 2 : ℝ))]
    let rZ : ℤ := ⌊t * (v 2 : ℝ)⌋ % (v 2 : ℤ)
    have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg _ (by exact_mod_cast ne_of_gt hv2_pos)
    have hrZ_lt : rZ < (v 2 : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hv2_pos)
    let k : Fin (v 2) := ⟨rZ.toNat, (Int.toNat_lt hrZ_nn).mpr hrZ_lt⟩
    have hq : ∃ q : ℤ, t = tOf k + (q : ℝ) := by
      refine ⟨⌊t * (v 2 : ℝ)⌋ / (v 2 : ℤ), ?_⟩
      have hdiv : ⌊t * (v 2 : ℝ)⌋ = (v 2 : ℤ) * (⌊t * (v 2 : ℝ)⌋ / (v 2 : ℤ)) + rZ := (Int.mul_ediv_add_emod _ _).symm
      have hrk : (k.val : ℝ) = (rZ : ℝ) := by
        dsimp [k]; exact_mod_cast Int.toNat_of_nonneg hrZ_nn
      have hdivR : (⌊t * (v 2 : ℝ)⌋ : ℝ) = (v 2 : ℝ) * ((⌊t * (v 2 : ℝ)⌋ / (v 2 : ℤ) : ℤ) : ℝ) + (rZ : ℝ) := by
        exact_mod_cast hdiv
      dsimp [tOf]; rw [hrk]; field_simp [ne_of_gt hv2R]; linarith
    rcases hq with ⟨q, hq⟩
    have h0 : distInt (t * (v 0 : ℝ)) = distInt (tOf k * (v 0 : ℝ)) := by
      rw [hq, add_mul]
      have : (q : ℝ) * (v 0 : ℝ) = ((q * (v 0 : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [this, distInt_add_int]
    have h1 : distInt (t * (v 1 : ℝ)) = distInt (tOf k * (v 1 : ℝ)) := by
      rw [hq, add_mul]
      have : (q : ℝ) * (v 1 : ℝ) = ((q * (v 1 : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [this, distInt_add_int]
    rw [h0, h1]
    exact hk₀_max k (Finset.mem_univ k)
  have hmax_3 : ∀ t : ℝ,
      (Int.fract (t * (v 2 : ℝ)) = 1 / 6 ∨ Int.fract (t * (v 2 : ℝ)) = 1 / 2 ∨
       Int.fract (t * (v 2 : ℝ)) = 5 / 6) →
      min (distInt (t * (v 0 : ℝ))) (distInt (t * (v 1 : ℝ))) ≤ score k₀ := by
    intro t ht
    rcases ht with h16 | h12 | h56
    · have hneg : Int.fract ((-t) * (v 2 : ℝ)) = 5 / 6 := by
        have : (-t) * (v 2 : ℝ) = -(t * (v 2 : ℝ)) := by ring
        rw [this, Int.fract_neg (by rw [h16]; norm_num), h16]; norm_num
      have hle := hmax_all (-t) hneg
      have h0 : distInt ((-t) * (v 0 : ℝ)) = distInt (t * (v 0 : ℝ)) := by
        have : (-t) * (v 0 : ℝ) = -(t * (v 0 : ℝ)) := by ring
        rw [this, distInt_neg]
      have h1 : distInt ((-t) * (v 1 : ℝ)) = distInt (t * (v 1 : ℝ)) := by
        have : (-t) * (v 1 : ℝ) = -(t * (v 1 : ℝ)) := by ring
        rw [this, distInt_neg]
      rwa [h0, h1] at hle
    · have hmod : v 2 % 3 = 1 ∨ v 2 % 3 = 2 := by
        have : v 2 % 3 ≠ 0 := fun h ↦ hn2 (Nat.dvd_of_mod_eq_zero h)
        omega
      let s : ℤ := if v 2 % 3 = 1 then 1 else 2
      have hfr_sh : Int.fract ((t + (s : ℝ) / 3) * (v 2 : ℝ)) = 5 / 6 := by
        have hfl : t * (v 2 : ℝ) = (⌊t * (v 2 : ℝ)⌋ : ℝ) + 1 / 2 := by
          linarith [Int.floor_add_fract (t * (v 2 : ℝ))]
        have hdiv : (s * (v 2 : ℤ)) % 3 = 1 := by
          dsimp [s]; rcases hmod with h | h <;> simp [h] <;> omega
        have hq : s * (v 2 : ℤ) = 3 * ((s * (v 2 : ℤ)) / 3) + 1 := by omega
        have hqR : (s : ℝ) * (v 2 : ℝ) = 3 * (((s * (v 2 : ℤ)) / 3 : ℤ) : ℝ) + 1 := by
          exact_mod_cast hq
        have heq : (t + (s : ℝ) / 3) * (v 2 : ℝ) =
            5 / 6 + ((⌊t * (v 2 : ℝ)⌋ + (s * (v 2 : ℤ)) / 3 : ℤ) : ℝ) := by
          rw [Int.cast_add]; linarith
        rw [heq, Int.fract_add_intCast]
        have hfl56 : ⌊(5 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [Int.fract, hfl56]; norm_num
      have hle := hmax_all (t + (s : ℝ) / 3) hfr_sh
      have h0 := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) h30 s
      have h1 := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) h31 s
      norm_num at h0 h1
      rwa [h0, h1] at hle
    · exact hmax_all t h56
  have ht₀_fr2 : Int.fract (t₀ * (v 2 : ℝ)) = 5 / 6 := by
    have hmul : t₀ * (v 2 : ℝ) = 5 / 6 + ((k₀.val : ℤ) : ℝ) := by
      dsimp [t₀, tOf]; field_simp [ne_of_gt hv2R]; push_cast; ring
    rw [hmul, Int.fract_add_intCast]
    have hfl56 : ⌊(5 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [Int.fract, hfl56]; norm_num
  have hscore_lt : score k₀ < 1 / 6 := by
    by_contra hge; push Not at hge
    have hs0 : 1 / 6 ≤ distInt (t₀ * (v 0 : ℝ)) := le_trans hge (min_le_left _ _)
    have hs1 : 1 / 6 ≤ distInt (t₀ * (v 1 : ℝ)) := le_trans hge (min_le_right _ _)
    rcases renault_arg2 h30 h31 hn3 hn4 hs0 hs1 (Or.inr (Or.inr ht₀_fr2)) with ⟨t', ht'⟩
    exact hempty t' ht'
  have hscore_zero : score k₀ = 0 := by
    by_contra hne0
    have hscore_pos : 0 < score k₀ := lt_of_le_of_ne
      (le_min (distInt_nonneg _) (distInt_nonneg _)) (Ne.symm hne0)
    have ht₀_eq : t₀ * (v 2 : ℝ) = (k₀.val : ℝ) + 5 / 6 := by
      dsimp [t₀, tOf]; field_simp [ne_of_gt hv2R]
    rcases min_choice (distInt (t₀ * (v 0 : ℝ))) (distInt (t₀ * (v 1 : ℝ))) with hm | hm
    · exact renault_prop_3_1_score_contra hv hgcd hempty h30 h31 hn2 h601 ht₀_eq hscore_pos hscore_lt
        hmax_3 (Or.inl ⟨rfl, rfl⟩) hm.symm (min_le_right _ _)
    · exact renault_prop_3_1_score_contra hv hgcd hempty h30 h31 hn2 h601 ht₀_eq hscore_pos hscore_lt
        hmax_3 (Or.inr ⟨rfl, rfl⟩) hm.symm (min_le_left _ _)
  have hfr_neg : Int.fract ((-1 / (6 * (v 2 : ℝ))) * (v 2 : ℝ)) = 5 / 6 := by
    have heq : (-1 / (6 * (v 2 : ℝ))) * (v 2 : ℝ) = -1 / 6 := by
      field_simp [ne_of_gt hv2R]
    rw [heq]
    have hfl : ⌊(-1 : ℝ) / 6⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [Int.fract, hfl]; norm_num
  have hle_zero := hmax_all (-1 / (6 * (v 2 : ℝ))) hfr_neg
  rw [hscore_zero] at hle_zero
  have hdvd_of_zero : ∀ u : ℕ, distInt ((-1 / (6 * (v 2 : ℝ))) * (u : ℝ)) = 0 → 6 * v 2 ∣ u := by
    intro u hu
    have hfr0 := (distInt_eq_zero_iff_fract _).mp hu
    have hint : ∃ m : ℤ, (-1 / (6 * (v 2 : ℝ))) * (u : ℝ) = (m : ℝ) := by
      refine ⟨⌊(-1 / (6 * (v 2 : ℝ))) * (u : ℝ)⌋, ?_⟩
      linarith [Int.floor_add_fract ((-1 / (6 * (v 2 : ℝ))) * (u : ℝ))]
    rcases hint with ⟨m, hm⟩
    have hZ : -(u : ℤ) = m * (6 * (v 2 : ℤ)) := by
      have hR : -(u : ℝ) = (m : ℝ) * (6 * (v 2 : ℝ)) := by
        have h := congrArg (fun z ↦ z * (6 * (v 2 : ℝ))) hm
        field_simp [ne_of_gt hv2R] at h
        linarith
      exact_mod_cast hR
    have hdZ : (6 * (v 2 : ℤ)) ∣ (u : ℤ) := ⟨-m, by linarith⟩
    exact Int.natCast_dvd_natCast.mp (by simpa using hdZ)
  rcases min_choice (distInt ((-1 / (6 * (v 2 : ℝ))) * (v 0 : ℝ)))
      (distInt ((-1 / (6 * (v 2 : ℝ))) * (v 1 : ℝ))) with hm | hm
  · left; exact hdvd_of_zero (v 0) (le_antisymm (by linarith) (distInt_nonneg _))
  · right; exact hdvd_of_zero (v 1) (le_antisymm (by linarith) (distInt_nonneg _))

/-- **Renault Proposition 3.1**: If at least two speeds are multiples of `3`, then `D v ≠ ∅`. -/
lemma renault_prop_3_1 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hgcd : Finset.univ.gcd v = 1)
    (h2 : 2 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ v i)).card) :
    ∃ t : ℝ, Safe6 v t := by
  by_cases h3 : 3 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ v i)).card
  · exact renault_lemma_2_3 hv hgcd h3
  · push Not at h3
    by_contra hempty; push Not at hempty
    have heq2 : (Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ v i)).card = 2 := by omega
    let S := Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ v i)
    let T := Finset.univ.filter (fun i : Fin 5 ↦ ¬ 3 ∣ v i)
    have hT_card : T.card = 3 := by
      have hsum : S.card + T.card = 5 := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
          (p := fun i : Fin 5 ↦ 3 ∣ v i)
        simpa [S, T] using this
      have hS : S.card = 2 := heq2
      omega
    let eS := S.equivFinOfCardEq heq2
    let eT := T.equivFinOfCardEq hT_card
    let σ : Fin 5 → Fin 5 := fun j ↦
      if h : j.val < 2 then (eS.symm ⟨j.val, h⟩).val else (eT.symm ⟨j.val - 2, by omega⟩).val
    have hσ_inj : Function.Injective σ := by
      intro a b hab
      dsimp [σ] at hab
      split_ifs at hab with ha hb hb
      · have h1 : eS.symm ⟨a.val, ha⟩ = eS.symm ⟨b.val, hb⟩ := Subtype.ext hab
        exact Fin.ext (congrArg (fun x : Fin 2 ↦ x.val) (eS.symm.injective h1))
      · have h1 := (Finset.mem_filter.mp (show (eS.symm ⟨a.val, ha⟩).val ∈ S from (eS.symm ⟨a.val, ha⟩).2)).2
        have h2 := (Finset.mem_filter.mp (show (eT.symm ⟨b.val - 2, by omega⟩).val ∈ T from (eT.symm ⟨b.val - 2, by omega⟩).2)).2
        rw [hab] at h1; exact absurd h1 h2
      · have h1 := (Finset.mem_filter.mp (show (eT.symm ⟨a.val - 2, by omega⟩).val ∈ T from (eT.symm ⟨a.val - 2, by omega⟩).2)).2
        have h2 := (Finset.mem_filter.mp (show (eS.symm ⟨b.val, hb⟩).val ∈ S from (eS.symm ⟨b.val, hb⟩).2)).2
        rw [hab] at h1; exact absurd h2 h1
      · have h1 : eT.symm ⟨a.val - 2, by omega⟩ = eT.symm ⟨b.val - 2, by omega⟩ := Subtype.ext hab
        have h3 := congrArg Fin.val (eT.symm.injective h1)
        dsimp at h3; exact Fin.ext (by omega)
    let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    let w : Fin 5 → ℕ := v ∘ e
    have hw : ∀ i, 0 < w i := fun i ↦ hv (e i)
    have hw_gcd : Finset.univ.gcd w = 1 := by
      apply Nat.dvd_one.mp
      rw [← hgcd]
      refine Finset.dvd_gcd fun i _ ↦ ?_
      simpa [w] using Finset.gcd_dvd (f := w) (Finset.mem_univ (e.symm i))
    have hw_empty : ∀ t : ℝ, ¬ Safe6 w t := fun t ht ↦ hempty t (fun i ↦ by simpa [w] using ht (e.symm i))
    have h30 : 3 ∣ w 0 := (Finset.mem_filter.mp (eS.symm ⟨0, by omega⟩).2).2
    have h31 : 3 ∣ w 1 := (Finset.mem_filter.mp (eS.symm ⟨1, by omega⟩).2).2
    have hn2 : ¬ 3 ∣ w 2 := (Finset.mem_filter.mp (eT.symm ⟨0, by omega⟩).2).2
    have hn3 : ¬ 3 ∣ w 3 := (Finset.mem_filter.mp (eT.symm ⟨1, by omega⟩).2).2
    have hn4 : ¬ 3 ∣ w 4 := (Finset.mem_filter.mp (eT.symm ⟨2, by omega⟩).2).2
    have h601 : 6 ∣ w 0 ∨ 6 ∣ w 1 := by
      have h6_pos := (renault_lemma_2_1 hw hw_gcd hw_empty (l := 6) (by norm_num) (by norm_num)).1
      rcases Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h6_pos) with ⟨i, hi⟩
      have h6i : 6 ∣ w i := (Finset.mem_filter.mp hi).2
      have h3i : 3 ∣ w i := dvd_trans (by norm_num) h6i
      fin_cases i
      · exact Or.inl h6i
      · exact Or.inr h6i
      · exact absurd h3i hn2
      · exact absurd h3i hn3
      · exact absurd h3i hn4
    have hd2 : 6 * w 2 ∣ w 0 ∨ 6 * w 2 ∣ w 1 :=
      renault_prop_3_1_dvd hw hw_gcd hw_empty h30 h31 hn2 hn3 hn4 h601
    have hd3 : 6 * w 3 ∣ w 0 ∨ 6 * w 3 ∣ w 1 := by
      let p := Equiv.swap (2 : Fin 5) (3 : Fin 5)
      let w' : Fin 5 → ℕ := w ∘ p
      have hw' : ∀ i, 0 < w' i := fun i ↦ hw (p i)
      have hw'_gcd : Finset.univ.gcd w' = 1 := by
        apply Nat.dvd_one.mp; rw [← hw_gcd]
        refine Finset.dvd_gcd fun i _ ↦ ?_
        simpa [w'] using Finset.gcd_dvd (f := w') (Finset.mem_univ (p.symm i))
      have hw'_empty : ∀ t : ℝ, ¬ Safe6 w' t := fun t ht ↦ hw_empty t (fun i ↦ by simpa [w'] using ht (p.symm i))
      have h0 : w' 0 = w 0 := by simp [w', p, Equiv.swap_apply_of_ne_of_ne]
      have h1 : w' 1 = w 1 := by simp [w', p, Equiv.swap_apply_of_ne_of_ne]
      have h2' : w' 2 = w 3 := by simp [w', p]
      have h3' : w' 3 = w 2 := by simp [w', p]
      have h4' : w' 4 = w 4 := by simp [w', p, Equiv.swap_apply_of_ne_of_ne]
      have res := renault_prop_3_1_dvd hw' hw'_gcd hw'_empty
        (by rw [h0]; exact h30) (by rw [h1]; exact h31)
        (by rw [h2']; exact hn3) (by rw [h3']; exact hn2) (by rw [h4']; exact hn4)
        (by rw [h0, h1]; exact h601)
      rwa [h0, h1, h2'] at res
    have hd4 : 6 * w 4 ∣ w 0 ∨ 6 * w 4 ∣ w 1 := by
      let p := Equiv.swap (2 : Fin 5) (4 : Fin 5)
      let w' : Fin 5 → ℕ := w ∘ p
      have hw' : ∀ i, 0 < w' i := fun i ↦ hw (p i)
      have hw'_gcd : Finset.univ.gcd w' = 1 := by
        apply Nat.dvd_one.mp; rw [← hw_gcd]
        refine Finset.dvd_gcd fun i _ ↦ ?_
        simpa [w'] using Finset.gcd_dvd (f := w') (Finset.mem_univ (p.symm i))
      have hw'_empty : ∀ t : ℝ, ¬ Safe6 w' t := fun t ht ↦ hw_empty t (fun i ↦ by simpa [w'] using ht (p.symm i))
      have h0 : w' 0 = w 0 := by simp [w', p, Equiv.swap_apply_of_ne_of_ne]
      have h1 : w' 1 = w 1 := by simp [w', p, Equiv.swap_apply_of_ne_of_ne]
      have h2' : w' 2 = w 4 := by simp [w', p]
      have h3' : w' 3 = w 3 := by simp [w', p, Equiv.swap_apply_of_ne_of_ne]
      have h4' : w' 4 = w 2 := by simp [w', p]
      have res := renault_prop_3_1_dvd hw' hw'_gcd hw'_empty
        (by rw [h0]; exact h30) (by rw [h1]; exact h31)
        (by rw [h2']; exact hn4) (by rw [h3']; exact hn3) (by rw [h4']; exact hn2)
        (by rw [h0, h1]; exact h601)
      rwa [h0, h1, h2'] at res
    have hfinish : ∀ (a b x y : Fin 5), (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) →
        x ≠ y → (x = 2 ∨ x = 3 ∨ x = 4) → (y = 2 ∨ y = 3 ∨ y = 4) →
        6 * w x ≤ w a → 6 * w y ≤ w a →
        (6 * w 2 ≤ w a ∨ 6 * w 2 ≤ w b) →
        (6 * w 3 ≤ w a ∨ 6 * w 3 ≤ w b) →
        (6 * w 4 ≤ w a ∨ 6 * w 4 ≤ w b) → False := by
      intro a b x y hab hxy hx hy hxa hya h2ab h3ab h4ab
      have hwa_lt : w a < 5 * w b := by
        by_contra hge; push Not at hge
        have hdom : ∀ j : Fin 5, j ≠ a → 5 * w j ≤ w a := by
          intro j hja
          by_cases hjb : j = b
          · rw [hjb]; exact hge
          · have hj234 : j = 2 ∨ j = 3 ∨ j = 4 := by
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp_all
            have hjab : 6 * w j ≤ w a ∨ 6 * w j ≤ w b := by
              rcases hj234 with rfl | rfl | rfl <;> assumption
            rcases hjab with h | h <;> omega
        rcases renault_lemma_2_2 hw hdom with ⟨t, ht⟩
        exact hw_empty t ht
      have hwb_lt : w b < 5 * w a := by
        by_contra hge; push Not at hge
        have hdom : ∀ j : Fin 5, j ≠ b → 5 * w j ≤ w b := by
          intro j hjb
          by_cases hja : j = a
          · rw [hja]; exact hge
          · have hj234 : j = 2 ∨ j = 3 ∨ j = 4 := by
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp_all
            have hjab : 6 * w j ≤ w a ∨ 6 * w j ≤ w b := by
              rcases hj234 with rfl | rfl | rfl <;> assumption
            rcases hjab with h | h <;> omega
        rcases renault_lemma_2_2 hw hdom with ⟨t, ht⟩
        exact hw_empty t ht
      have hwaR : (0 : ℝ) < (w a : ℝ) := Nat.cast_pos.mpr (hw a)
      have hwbR : (0 : ℝ) < (w b : ℝ) := Nat.cast_pos.mpr (hw b)
      have hwxR : (0 : ℝ) < (w x : ℝ) := Nat.cast_pos.mpr (hw x)
      have hwyR : (0 : ℝ) < (w y : ℝ) := Nat.cast_pos.mpr (hw y)
      set t1 : ℝ := 1 / (6 * (w a : ℝ))
      have ht1_a : 1 / 6 ≤ distInt (t1 * (w a : ℝ)) := by
        have : t1 * (w a : ℝ) = 1 / 6 := by dsimp [t1]; field_simp [ne_of_gt hwaR]
        rw [this]; exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
      have ht1_x : distInt (t1 * (w x : ℝ)) < 1 / 6 := by
        have hpos : 0 < t1 * (w x : ℝ) := by dsimp [t1]; positivity
        have hle : t1 * (w x : ℝ) ≤ 1 / 36 := by
          dsimp [t1]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 36)]
          have : 6 * (w x : ℝ) ≤ (w a : ℝ) := by exact_mod_cast hxa
          linarith
        exact distInt_lt_of_abs_sub_int _ 0 (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have ht1_y : distInt (t1 * (w y : ℝ)) < 1 / 6 := by
        have hpos : 0 < t1 * (w y : ℝ) := by dsimp [t1]; positivity
        have hle : t1 * (w y : ℝ) ≤ 1 / 36 := by
          dsimp [t1]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 36)]
          have : 6 * (w y : ℝ) ≤ (w a : ℝ) := by exact_mod_cast hya
          linarith
        exact distInt_lt_of_abs_sub_int _ 0 (abs_lt.mpr ⟨by linarith, by linarith⟩)
      by_cases hsb : 1 / 6 ≤ distInt (t1 * (w b : ℝ))
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases renault_arg1 h30 h31 hn2 hn3 hn4 ht1_a hsb hxy hx hy ht1_x ht1_y with ⟨t', ht'⟩
          exact hw_empty t' ht'
        · rcases renault_arg1 h30 h31 hn2 hn3 hn4 hsb ht1_a hxy hx hy ht1_x ht1_y with ⟨t', ht'⟩
          exact hw_empty t' ht'
      · push Not at hsb
        have ht1_b_pos : 0 < t1 * (w b : ℝ) := by dsimp [t1]; positivity
        have ht1_b_lt56 : t1 * (w b : ℝ) < 5 / 6 := by
          dsimp [t1]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
          have : (w b : ℝ) < 5 * (w a : ℝ) := by exact_mod_cast hwb_lt
          linarith
        have ht1_b_lt16 : t1 * (w b : ℝ) < 1 / 6 := by
          by_contra hge; push Not at hge
          have := distInt_ge_of_mem_Icc_shift (t1 * (w b : ℝ)) 0 (r := 1 / 6) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
          linarith
        have ht1_b_gt30 : 1 / 30 < t1 * (w b : ℝ) := by
          dsimp [t1]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 30) (by positivity)]
          have : (w a : ℝ) < 5 * (w b : ℝ) := by exact_mod_cast hwa_lt
          linarith
        have h5_a : 1 / 6 ≤ distInt ((5 * t1) * (w a : ℝ)) := by
          have : (5 * t1) * (w a : ℝ) = 5 / 6 := by dsimp [t1]; field_simp [ne_of_gt hwaR]
          rw [this]; exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        have h5_b : 1 / 6 ≤ distInt ((5 * t1) * (w b : ℝ)) := by
          have heq : (5 * t1) * (w b : ℝ) = 5 * (t1 * (w b : ℝ)) := by ring
          rw [heq]; exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
        have h5_x : distInt ((5 * t1) * (w x : ℝ)) < 1 / 6 := by
          have hpos : 0 < (5 * t1) * (w x : ℝ) := by dsimp [t1]; positivity
          have hle : (5 * t1) * (w x : ℝ) ≤ 5 / 36 := by
            have : (5 * t1) * (w x : ℝ) = 5 * (t1 * (w x : ℝ)) := by ring
            have h1 : t1 * (w x : ℝ) ≤ 1 / 36 := by
              dsimp [t1]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 36)]
              have : 6 * (w x : ℝ) ≤ (w a : ℝ) := by exact_mod_cast hxa
              linarith
            linarith
          exact distInt_lt_of_abs_sub_int _ 0 (abs_lt.mpr ⟨by linarith, by linarith⟩)
        have h5_y : distInt ((5 * t1) * (w y : ℝ)) < 1 / 6 := by
          have hpos : 0 < (5 * t1) * (w y : ℝ) := by dsimp [t1]; positivity
          have hle : (5 * t1) * (w y : ℝ) ≤ 5 / 36 := by
            have : (5 * t1) * (w y : ℝ) = 5 * (t1 * (w y : ℝ)) := by ring
            have h1 : t1 * (w y : ℝ) ≤ 1 / 36 := by
              dsimp [t1]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 36)]
              have : 6 * (w y : ℝ) ≤ (w a : ℝ) := by exact_mod_cast hya
              linarith
            linarith
          exact distInt_lt_of_abs_sub_int _ 0 (abs_lt.mpr ⟨by linarith, by linarith⟩)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases renault_arg1 h30 h31 hn2 hn3 hn4 h5_a h5_b hxy hx hy h5_x h5_y with ⟨t', ht'⟩
          exact hw_empty t' ht'
        · rcases renault_arg1 h30 h31 hn2 hn3 hn4 h5_b h5_a hxy hx hy h5_x h5_y with ⟨t', ht'⟩
          exact hw_empty t' ht'
    have h2le : 6 * w 2 ≤ w 0 ∨ 6 * w 2 ≤ w 1 :=
      hd2.imp (Nat.le_of_dvd (hw 0)) (Nat.le_of_dvd (hw 1))
    have h3le : 6 * w 3 ≤ w 0 ∨ 6 * w 3 ≤ w 1 :=
      hd3.imp (Nat.le_of_dvd (hw 0)) (Nat.le_of_dvd (hw 1))
    have h4le : 6 * w 4 ≤ w 0 ∨ 6 * w 4 ≤ w 1 :=
      hd4.imp (Nat.le_of_dvd (hw 0)) (Nat.le_of_dvd (hw 1))
    rcases h2le with h20 | h21
    · rcases h3le with h30' | h31'
      · exact hfinish 0 1 2 3 (Or.inl ⟨rfl, rfl⟩) (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl))
          h20 h30' (Or.inl h20) (Or.inl h30') h4le
      · rcases h4le with h40' | h41'
        · exact hfinish 0 1 2 4 (Or.inl ⟨rfl, rfl⟩) (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl))
            h20 h40' (Or.inl h20) (Or.inr h31') (Or.inl h40')
        · exact hfinish 1 0 3 4 (Or.inr ⟨rfl, rfl⟩) (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            h31' h41' (Or.inr h20) (Or.inl h31') (Or.inl h41')
    · rcases h3le with h30' | h31'
      · rcases h4le with h40' | h41'
        · exact hfinish 0 1 3 4 (Or.inl ⟨rfl, rfl⟩) (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            h30' h40' (Or.inr h21) (Or.inl h30') (Or.inl h40')
        · exact hfinish 1 0 2 4 (Or.inr ⟨rfl, rfl⟩) (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl))
            h21 h41' (Or.inl h21) (Or.inr h30') (Or.inl h41')
      · exact hfinish 1 0 2 3 (Or.inr ⟨rfl, rfl⟩) (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl))
          h21 h31' (Or.inl h21) (Or.inl h31') h4le.symm

end TruthMines.LonelyRunnerCodimensionFive
