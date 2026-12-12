import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Core Definitions and Sharpness Witness for the Lonely Runner Problem

This module defines the fractional circle distance `fracDist`, loneliness predicates
`IsLonelyAt`, `HasLonelyGap`, `LonelyRunnerConjectureAt`, and `AlmostLonelyAt`,
establishes basic properties of `fracDist` (nonnegativity, `≤ 1/2`, integer-shift
invariance, negation symmetry, and exact equivalence with lattice distance
`∀ m : ℤ, δ ≤ |x - m|`), and proves via Dirichlet's pigeonhole principle that the
canonical speed vector `v i = i + 1` (`i : Fin k`) has maximum loneliness gap at most
`1 / (k + 1)` (`dirichlet_sharpness_witness`).
-/

namespace TruthMines.LonelyRunnerOpenRegime

/-- Distance from a real number `x` to the nearest integer, measured on `ℝ / ℤ`. -/
noncomputable def fracDist (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

lemma fracDist_nonneg (x : ℝ) : 0 ≤ fracDist x := by
  unfold fracDist
  exact le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)

lemma fracDist_le_half (x : ℝ) : fracDist x ≤ 1 / 2 := by
  unfold fracDist
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma fracDist_add_int (x : ℝ) (m : ℤ) : fracDist (x + (m : ℝ)) = fracDist x := by
  unfold fracDist
  rw [Int.fract_add_intCast]

lemma fracDist_sub_int (x : ℝ) (m : ℤ) : fracDist (x - (m : ℝ)) = fracDist x := by
  simpa [sub_eq_add_neg, Int.cast_neg] using fracDist_add_int x (-m)

lemma fracDist_neg (x : ℝ) : fracDist (-x) = fracDist x := by
  unfold fracDist
  by_cases h : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := Int.fract_neg_eq_zero.mpr h
    rw [h, hneg]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

lemma fracDist_le_abs_sub_int (x : ℝ) (m : ℤ) : fracDist x ≤ |x - (m : ℝ)| := by
  unfold fracDist
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  rcases le_or_gt m ⌊x⌋ with hm | hm
  · have hm' : (m : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hm
    have h1 : Int.fract x ≤ x - (m : ℝ) := by linarith
    exact le_trans (min_le_left _ _) (le_trans h1 (le_abs_self _))
  · have hm1 : ⌊x⌋ + 1 ≤ m := hm
    have hm' : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
    have h1 : 1 - Int.fract x ≤ (m : ℝ) - x := by linarith
    exact le_trans (min_le_right _ _) (le_trans h1 (by rw [abs_sub_comm]; exact le_abs_self _))

lemma exists_int_abs_sub_eq_fracDist (x : ℝ) : ∃ m : ℤ, |x - (m : ℝ)| = fracDist x := by
  unfold fracDist
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  by_cases h : Int.fract x ≤ 1 - Int.fract x
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h]
    have h0 : 0 ≤ x - (⌊x⌋ : ℝ) := by linarith [Int.fract_nonneg x]
    rw [abs_of_nonneg h0]
    linarith
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right (le_of_not_ge h)]
    push_cast
    have h0 : x - ((⌊x⌋ : ℝ) + 1) ≤ 0 := by linarith [Int.fract_lt_one x]
    rw [abs_of_nonpos h0]
    linarith

lemma le_fracDist_iff_forall_int (δ x : ℝ) :
    δ ≤ fracDist x ↔ ∀ m : ℤ, δ ≤ |x - (m : ℝ)| := by
  constructor
  · intro h m
    exact le_trans h (fracDist_le_abs_sub_int x m)
  · intro h
    obtain ⟨m, hm⟩ := exists_int_abs_sub_eq_fracDist x
    rw [← hm]
    exact h m

lemma fracDist_lt_iff_exists_int (δ x : ℝ) :
    fracDist x < δ ↔ ∃ m : ℤ, |x - (m : ℝ)| < δ := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_int_abs_sub_eq_fracDist x
    exact ⟨m, hm ▸ h⟩
  · rintro ⟨m, hm⟩
    exact lt_of_le_of_lt (fracDist_le_abs_sub_int x m) hm

/-- Time `t` separates all `k` moving runners with speeds `v` from the stationary runner `0`
by at least `δ` on `ℝ / ℤ`. -/
def IsLonelyAt {k : ℕ} (v : Fin k → ℝ) (δ t : ℝ) : Prop :=
  ∀ i : Fin k, δ ≤ fracDist (v i * t)

/-- There exists a time `t` at which all `k` moving runners are at distance `≥ δ` from `0`. -/
def HasLonelyGap {k : ℕ} (v : Fin k → ℝ) (δ : ℝ) : Prop :=
  ∃ t : ℝ, IsLonelyAt v δ t

/-- The Lonely Runner Conjecture for `k` moving runners (`n = k + 1` total runners):
for any `k` distinct nonzero real speeds, there is a time where every moving runner is at
fractional distance at least `1 / (k + 1)` from `0`. -/
def LonelyRunnerConjectureAt (k : ℕ) : Prop :=
  ∀ v : Fin k → ℝ, Function.Injective v → (∀ i, v i ≠ 0) →
    HasLonelyGap v (1 / ((k + 1 : ℕ) : ℝ))

/-- Almost-loneliness: at time `t`, at most one moving runner is within `< δ` of `0`. -/
def AlmostLonelyAt {k : ℕ} (v : Fin k → ℝ) (δ t : ℝ) : Prop :=
  ∀ i j : Fin k, fracDist (v i * t) < δ → fracDist (v j * t) < δ → i = j

/-- **Dirichlet Sharpness Witness**: for any `k ≥ 1` and any time `t : ℝ`, at least one
speed in `{1, 2, ..., k}` lies at fractional distance `≤ 1 / (k + 1)` from `0`. -/
theorem dirichlet_sharpness_witness {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ∃ i : Fin k, fracDist (((i : ℕ) + 1 : ℝ) * t) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  by_cases h_end : ∃ i : Fin k,
      Int.fract (((i : ℕ) + 1 : ℝ) * t) ≤ 1 / ((k + 1 : ℕ) : ℝ) ∨
      1 - 1 / ((k + 1 : ℕ) : ℝ) ≤ Int.fract (((i : ℕ) + 1 : ℝ) * t)
  · obtain ⟨i, hi | hi⟩ := h_end
    · exact ⟨i, le_trans (min_le_left _ _) hi⟩
    · exact ⟨i, le_trans (min_le_right _ _) (by linarith)⟩
  · push Not at h_end
    by_cases hk1 : k = 1
    · subst hk1
      have h0 := h_end ⟨0, by omega⟩
      norm_num at h0
      linarith
    · have hk2 : 2 ≤ k := by omega
      let bucket : Fin k → Fin (k - 1) := fun i =>
        let y := ((k + 1 : ℕ) : ℝ) * Int.fract (((i : ℕ) + 1 : ℝ) * t)
        have hlo : (1 : ℝ) < y := by
          have := (h_end i).1
          rw [div_lt_iff₀ hk_pos] at this
          linarith
        have hhi : y < (k : ℝ) := by
          have := (h_end i).2
          have : Int.fract (((i : ℕ) + 1 : ℝ) * t) < ((k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            linarith [show 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) by
              field_simp; push_cast; ring]
          rw [lt_div_iff₀ hk_pos] at this
          linarith
        have hfl_ge : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hlo.le)
        have hfl_lt : ⌊y⌋₊ < k := Nat.floor_lt' (by omega) |>.mpr hhi
        ⟨⌊y⌋₊ - 1, by omega⟩
      have hcard : Fintype.card (Fin (k - 1)) < Fintype.card (Fin k) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨a₀, b₀, hab₀, hbeq₀⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
      have h_ordered : ∀ a b : Fin k, (a : ℕ) < (b : ℕ) → bucket a = bucket b →
          ∃ i : Fin k, fracDist (((i : ℕ) + 1 : ℝ) * t) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        intro a b hlt hbeq
        have hfl_eq : ⌊((k + 1 : ℕ) : ℝ) * Int.fract (((a : ℕ) + 1 : ℝ) * t)⌋₊ =
            ⌊((k + 1 : ℕ) : ℝ) * Int.fract (((b : ℕ) + 1 : ℝ) * t)⌋₊ := by
          have h1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) * Int.fract (((a : ℕ) + 1 : ℝ) * t) := by
            have := (h_end a).1
            rw [div_lt_iff₀ hk_pos] at this
            linarith
          have h2 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) * Int.fract (((b : ℕ) + 1 : ℝ) * t) := by
            have := (h_end b).1
            rw [div_lt_iff₀ hk_pos] at this
            linarith
          have ha1 : 1 ≤ ⌊((k + 1 : ℕ) : ℝ) * Int.fract (((a : ℕ) + 1 : ℝ) * t)⌋₊ :=
            Nat.le_floor (by simpa using h1.le)
          have hb1 : 1 ≤ ⌊((k + 1 : ℕ) : ℝ) * Int.fract (((b : ℕ) + 1 : ℝ) * t)⌋₊ :=
            Nat.le_floor (by simpa using h2.le)
          have hv := congrArg Fin.val hbeq
          dsimp [bucket] at hv
          omega
        let q : ℕ := (b : ℕ) - (a : ℕ)
        have hq1 : 1 ≤ q := by omega
        have hqk : q - 1 < k := by omega
        refine ⟨⟨q - 1, hqk⟩, ?_⟩
        have hq_cast : (((⟨q - 1, hqk⟩ : Fin k) : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) - ((a : ℕ) + 1 : ℝ) := by
          dsimp
          have hq_eq : q - 1 + 1 = (b : ℕ) - (a : ℕ) := by omega
          have hsub : ((q - 1 : ℕ) : ℝ) + 1 = ((q - 1 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub, hq_eq]
          have hab_le : (a : ℕ) ≤ (b : ℕ) := hlt.le
          push_cast [hab_le]
          ring
        rw [hq_cast]
        have hdiff_eq : (((b : ℕ) + 1 : ℝ) - ((a : ℕ) + 1 : ℝ)) * t =
            (Int.fract (((b : ℕ) + 1 : ℝ) * t) - Int.fract (((a : ℕ) + 1 : ℝ) * t)) +
              ((⌊((b : ℕ) + 1 : ℝ) * t⌋ - ⌊((a : ℕ) + 1 : ℝ) * t⌋ : ℤ) : ℝ) := by
          have ha_eq := Int.floor_add_fract (((a : ℕ) + 1 : ℝ) * t)
          have hb_eq := Int.floor_add_fract (((b : ℕ) + 1 : ℝ) * t)
          push_cast
          linarith
        rw [hdiff_eq, fracDist_add_int]
        have hfa_lo : (⌊((k + 1 : ℕ) : ℝ) * Int.fract (((a : ℕ) + 1 : ℝ) * t)⌋₊ : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) * Int.fract (((a : ℕ) + 1 : ℝ) * t) :=
          Nat.floor_le (by positivity)
        have hfa_hi : ((k + 1 : ℕ) : ℝ) * Int.fract (((a : ℕ) + 1 : ℝ) * t) <
            (⌊((k + 1 : ℕ) : ℝ) * Int.fract (((a : ℕ) + 1 : ℝ) * t)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hfb_lo : (⌊((k + 1 : ℕ) : ℝ) * Int.fract (((b : ℕ) + 1 : ℝ) * t)⌋₊ : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) * Int.fract (((b : ℕ) + 1 : ℝ) * t) :=
          Nat.floor_le (by positivity)
        have hfb_hi : ((k + 1 : ℕ) : ℝ) * Int.fract (((b : ℕ) + 1 : ℝ) * t) <
            (⌊((k + 1 : ℕ) : ℝ) * Int.fract (((b : ℕ) + 1 : ℝ) * t)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [← hfl_eq] at hfb_lo hfb_hi
        have habs_mul : |((k + 1 : ℕ) : ℝ) *
            (Int.fract (((b : ℕ) + 1 : ℝ) * t) - Int.fract (((a : ℕ) + 1 : ℝ) * t))| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        rw [abs_mul, abs_of_pos hk_pos] at habs_mul
        have habs : |Int.fract (((b : ℕ) + 1 : ℝ) * t) - Int.fract (((a : ℕ) + 1 : ℝ) * t)| ≤
            1 / ((k + 1 : ℕ) : ℝ) :=
          (le_div_iff₀' hk_pos).mpr habs_mul
        exact le_trans (fracDist_le_abs_sub_int _ 0) (by simpa using habs)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab₀) with hlt | hgt
      · exact h_ordered a₀ b₀ hlt hbeq₀
      · exact h_ordered b₀ a₀ hgt hbeq₀.symm

/-- Consequently, `v i = i + 1` has no lonely gap strictly exceeding `1 / (k + 1)`. -/
theorem canonical_speeds_gap_le {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 1 / ((k + 1 : ℕ) : ℝ) < δ) :
    ¬ HasLonelyGap (fun i : Fin k => ((i : ℕ) + 1 : ℝ)) δ := by
  rintro ⟨t, ht⟩
  obtain ⟨i, hi⟩ := dirichlet_sharpness_witness hk t
  linarith [ht i]

end TruthMines.LonelyRunnerOpenRegime
