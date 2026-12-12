import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Basic
import TruthMines.LonelyRunnerOpenRegime.Defs

set_option autoImplicit false

/-!
# Barrier Theorems and View-Obstruction Equivalence for `n ≥ 8`

This module formalizes structural equivalences and obstruction theorems explaining why
elementary local or first-moment methods cannot settle the `n ≥ 8` (`k ≥ 7` moving runners)
open regime of the Lonely Runner Conjecture:

* `view_obstruction_iff_hasLonelyGap`: Cusick's exact geometric equivalence between
  `HasLonelyGap v δ` (`0 < δ ≤ 1/2`) and the ray `{t * v : t > 0}` intersecting the
  closed `ℓ^∞`-ball of radius `1/2 - δ` around `ℤ^k + (1/2, ..., 1/2)`.
* `first_moment_threshold_collapse`: the union-bound budget `1 - 2 * k * δ` vanishes or
  turns negative for all `δ ≥ 1 / (2 * k)`, and `k` intervals of length `1 / k ≤ 2 * δ`
  exhaust `[0, 1)`, showing that any proof of `1 / (k + 1)` for `k ≥ 2` must exploit
  arithmetic overlap between bad sets.
* `bounded_modulus_sieve_obstruction`: for any modulus `M ≥ 1` and any `k ≥ 1`, there
  exists a strictly increasing primitive (`gcd = 1`) speed vector `w : Fin k → ℕ` whose
  components are all coprime to `M`, proving that finite-prime divisibility sieves alone
  cannot rule out counterexamples without a global product/height bound.
-/

namespace TruthMines.LonelyRunnerOpenRegime

/-- Cusick's shifted-lattice view-obstruction predicate: there exists `t > 0` and an
integer lattice point `m : Fin k → ℤ` such that `t * v` lies in the closed `ℓ^∞`-ball
of radius `α` centered at `m + (1/2, ..., 1/2)`. -/
def ViewObstructionHit {k : ℕ} (v : Fin k → ℝ) (α : ℝ) : Prop :=
  ∃ (t : ℝ) (m : Fin k → ℤ), 0 < t ∧ ∀ i : Fin k, |v i * t - ((m i : ℝ) + 1 / 2)| ≤ α

/-- **Cusick View-Obstruction Equivalence**: for `0 < δ ≤ 1/2`, `HasLonelyGap v δ` holds
if and only if `ViewObstructionHit v (1 / 2 - δ)` holds. -/
theorem view_obstruction_iff_hasLonelyGap {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2) :
    HasLonelyGap v δ ↔ ViewObstructionHit v (1 / 2 - δ) := by
  constructor
  · rintro ⟨t, ht⟩
    have ht_ne : t ≠ 0 := by
      rintro rfl
      have h0 := ht ⟨0, hk⟩
      simp only [mul_zero] at h0
      have : fracDist 0 = 0 := by unfold fracDist; simp
      linarith
    have hex_pos : ∃ t' : ℝ, 0 < t' ∧ IsLonelyAt v δ t' := by
      rcases lt_or_gt_of_ne ht_ne with hneg | hpos
      · refine ⟨-t, neg_pos.mpr hneg, fun i => ?_⟩
        simpa [mul_neg, fracDist_neg] using ht i
      · exact ⟨t, hpos, ht⟩
    obtain ⟨t', ht'_pos, ht'⟩ := hex_pos
    refine ⟨t', fun i => ⌊v i * t'⌋, ht'_pos, fun i => ?_⟩
    have hi := ht' i
    unfold fracDist at hi
    have hfr_lo : δ ≤ Int.fract (v i * t') := le_trans hi (min_le_left _ _)
    have hfr_hi : Int.fract (v i * t') ≤ 1 - δ := by
      have := le_trans hi (min_le_right _ _)
      linarith
    have h_eq : v i * t' - ((⌊v i * t'⌋ : ℝ) + 1 / 2) = Int.fract (v i * t') - 1 / 2 := by
      have := Int.floor_add_fract (v i * t')
      linarith
    rw [h_eq, abs_le]
    constructor <;> linarith
  · rintro ⟨t, m, _, hm⟩
    refine ⟨t, fun i => ?_⟩
    have hi := (abs_le.mp (hm i))
    have h_lo : (m i : ℝ) + δ ≤ v i * t := by linarith
    have h_hi : v i * t ≤ (m i : ℝ) + (1 - δ) := by linarith
    have hshift : v i * t - (m i : ℝ) ∈ Set.Icc δ (1 - δ) :=
      ⟨by linarith, by linarith⟩
    have hlt1 : v i * t - (m i : ℝ) < 1 := by linarith [hshift.2]
    have hge0 : 0 ≤ v i * t - (m i : ℝ) := by linarith [hshift.1]
    have hfr : Int.fract (v i * t - (m i : ℝ)) = v i * t - (m i : ℝ) :=
      Int.fract_eq_self.mpr ⟨hge0, hlt1⟩
    rw [← fracDist_sub_int (v i * t) (m i)]
    unfold fracDist
    rw [hfr]
    exact le_min hshift.1 (by linarith [hshift.2])

/-- **First-Moment Union-Bound Collapse**:
1. The union-bound margin `1 - 2 * k * δ` is nonpositive whenever `1 / (2 * k) ≤ δ`.
2. Any `k ≥ 1` intervals of width `1 / k ≤ 2 * δ` can cover `[0, 1)` completely,
   demonstrating that first-moment measure bounds alone cannot establish any gap
   `δ ≥ 1 / (2 * k)` (and in particular `1 / (k + 1)` for `k ≥ 2`). -/
theorem first_moment_threshold_collapse {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 1 / (2 * (k : ℝ)) ≤ δ) :
    1 - 2 * (k : ℝ) * δ ≤ 0 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ i : Fin k,
        t ∈ Set.Ico ((i : ℝ) / (k : ℝ)) (((i : ℕ) + 1 : ℝ) / (k : ℝ)) ∧
        (((i : ℕ) + 1 : ℝ) / (k : ℝ) - (i : ℝ) / (k : ℝ) ≤ 2 * δ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : 1 ≤ 2 * (k : ℝ) * δ := by
    rw [div_le_iff₀ (by positivity)] at hδ
    linarith
  refine ⟨by linarith, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t < 1 := ht.2
  let idx : ℕ := Nat.floor ((k : ℝ) * t)
  have hidx_lt : idx < k := by
    dsimp [idx]
    exact Nat.floor_lt (by positivity) |>.mpr (by nlinarith)
  refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hk_pos]
      simpa [idx, mul_comm] using Nat.floor_le (by positivity : 0 ≤ (k : ℝ) * t)
    · rw [lt_div_iff₀ hk_pos]
      have := Nat.lt_floor_add_one ((k : ℝ) * t)
      dsimp [idx]
      linarith
  · have h_width : (((⟨idx, hidx_lt⟩ : Fin k) : ℕ) + 1 : ℝ) / (k : ℝ) -
        ((⟨idx, hidx_lt⟩ : Fin k) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
      dsimp
      field_simp [hk_pos.ne']
      ring
    rw [h_width]
    have h2 : 1 / (k : ℝ) ≤ 2 * δ := by
      rw [div_le_iff₀ hk_pos]
      linarith
    exact h2

/-- **Bounded-Modulus / Finite-Prime Sieve Obstruction**: for any modulus `M ≥ 1` and any
`k ≥ 1`, the strictly increasing progression `w i = 1 + i * M` satisfies `w 0 = 1`
(hence primitive `gcd = 1`) and `Nat.Coprime (w i) M` for every `i : Fin k`.
Thus local congruences modulo `M` cannot alone rule out a speed configuration without a
global product or height bound. -/
theorem bounded_modulus_sieve_obstruction {k M : ℕ} (hk : 1 ≤ k) (_hM : 1 ≤ M) :
    ∃ w : Fin k → ℕ, StrictMono w ∧ (∀ i, 0 < w i) ∧ w ⟨0, hk⟩ = 1 ∧
      (∀ i, Nat.Coprime (w i) M) := by
  let w : Fin k → ℕ := fun i => 1 + (i : ℕ) * M
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [w]
    have hlt : (i : ℕ) < (j : ℕ) := hij
    nlinarith
  · intro i; dsimp [w]; omega
  · simp [w]
  · intro i
    dsimp [w]
    rw [add_comm, mul_comm]
    exact ((Nat.coprime_mul_left_add_right M 1 (i : ℕ)).mpr (Nat.coprime_one_right M)).symm

end TruthMines.LonelyRunnerOpenRegime
