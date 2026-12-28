module

public import TruthMines.Results.LonelyRunnerSpectralGap.Defs

set_option autoImplicit false

/-!
# Two-Step Phase-Separation Engine for Shifted Lonely Runner Gaps

Core interval-obstruction, two-interval phase-separation, and infinite recursive nested-interval
machinery used to prove the shifted superincreasing and `2`-lacunary loneliness bounds in
`SuperincreasingAndTwoLacunary.lean`.

Whenever a candidate interval `[A, B]` of scaled length `L = B - A ≥ T + 2 δ` fails to contain a
`δ`-good subinterval of target length `T ≤ 1 - 2 δ` for `distInt`, there is a unique integer
`m ∈ (B - T - δ, A + T + δ)` piercing `[A, B]`. Deleting `(m - δ, m + δ)` splits `[A, B]` into two
disjoint `δ`-good subintervals `[A, m - δ]` and `[m + δ, B]` whose lengths exceed `L - T - 2 δ`,
whose sum of lengths equals `L - 2 δ` independently of `m` and of the shift, and whose midpoint
separation equals `(L + 2 δ) / 2` independently of `m` and of the shift. Rescaling both pieces to
the next runner forces at least one piece to contain a good subinterval of the next target length
whenever the scaled midpoint separation has sufficient torus distance from `ℤ`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerShiftedLacunary

open Set TruthMines.LonelyRunnerSpectralGap

/-! ### Nested closed intervals and `distInt` periodicity -/

/-- Cantor nested-interval intersection on `ℝ` via `sSup (Set.range a)`. -/
lemma nested_closed_intervals_nonempty {a b : ℕ → ℝ}
    (hab : ∀ n : ℕ, a n ≤ b n)
    (ha : ∀ n : ℕ, a n ≤ a (n + 1))
    (hb : ∀ n : ℕ, b (n + 1) ≤ b n) :
    ∃ t : ℝ, ∀ n : ℕ, t ∈ Set.Icc (a n) (b n) := by
  have ha_mono : Monotone a := monotone_nat_of_le_succ ha
  have hb_anti : Antitone b := antitone_nat_of_succ_le hb
  have hcross : ∀ m n : ℕ, a m ≤ b n := fun m n ↦
    calc
      a m ≤ a (max m n) := ha_mono (le_max_left m n)
      _ ≤ b (max m n) := hab (max m n)
      _ ≤ b n := hb_anti (le_max_right m n)
  have hne : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨m, rfl⟩; exact hcross m 0⟩
  refine ⟨sSup (Set.range a), fun n ↦ ⟨le_csSup hbdd ⟨n, rfl⟩, ?_⟩⟩
  exact csSup_le hne (by rintro _ ⟨m, rfl⟩; exact hcross m n)

/-- Every point in `[m + δ, m + 1 - δ]` has distance at least `δ` from `ℤ`. -/
lemma distInt_ge_of_mem_Icc_int {m : ℤ} {δ u : ℝ}
    (h1 : (m : ℝ) + δ ≤ u) (h2 : u ≤ (m : ℝ) + 1 - δ) :
    δ ≤ distInt u := by
  rw [le_distInt_iff_forall_int]
  intro z
  by_cases hzm : z ≤ m
  · have hzr : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzm
    exact le_trans (by linarith) (le_abs_self (u - (z : ℝ)))
  · have hmz : m + 1 ≤ z := by omega
    have hzr : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hmz
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self ((z : ℝ) - u))

/-- Characterization of `δ ≤ distInt u` by the floor interval `[⌊u⌋ + δ, ⌊u⌋ + 1 - δ]`. -/
lemma le_distInt_iff_exists_int_Icc {δ u : ℝ} :
    δ ≤ distInt u ↔ ∃ m : ℤ, (m : ℝ) + δ ≤ u ∧ u ≤ (m : ℝ) + 1 - δ := by
  constructor
  · intro h
    unfold distInt at h
    have hf : (⌊u⌋ : ℝ) + Int.fract u = u := Int.floor_add_fract u
    refine ⟨⌊u⌋, ?_, ?_⟩
    · linarith [le_trans h (min_le_left _ _)]
    · linarith [le_trans h (min_le_right _ _)]
  · rintro ⟨m, h1, h2⟩
    exact distInt_ge_of_mem_Icc_int h1 h2

/-- Integer-translation invariance of `distInt`. -/
lemma distInt_sub_int (x : ℝ) (z : ℤ) : distInt (x - (z : ℝ)) = distInt x := by
  apply le_antisymm
  · rcases exists_abs_sub_int_eq_distInt x with ⟨k, hk⟩
    have hle := distInt_le_abs_sub_int (x - (z : ℝ)) (k - z)
    have heq : x - (z : ℝ) - ((k - z : ℤ) : ℝ) = x - (k : ℝ) := by
      push_cast
      ring
    rw [heq, hk] at hle
    exact hle
  · rcases exists_abs_sub_int_eq_distInt (x - (z : ℝ)) with ⟨k, hk⟩
    have hle := distInt_le_abs_sub_int x (k + z)
    have heq : x - ((k + z : ℤ) : ℝ) = x - (z : ℝ) - (k : ℝ) := by
      push_cast
      ring
    rw [heq, hk] at hle
    exact hle

/-- Replacing `t : ℝ` by `Int.fract t ∈ [0, 1)` preserves `distInt ((v : ℝ) * t + s)` for every
integer speed `v : ℤ` and arbitrary real shift `s : ℝ`. -/
lemma distInt_int_mul_fract_add (v : ℤ) (t s : ℝ) :
    distInt ((v : ℝ) * Int.fract t + s) = distInt ((v : ℝ) * t + s) := by
  have hdecomp : (v : ℝ) * Int.fract t + s = (v : ℝ) * t + s - ((v * ⌊t⌋ : ℤ) : ℝ) := by
    have hf : Int.fract t = t - (⌊t⌋ : ℝ) := by linarith [Int.floor_add_fract t]
    rw [hf, Int.cast_mul]
    ring
  rw [hdecomp, distInt_sub_int]

/-- Exact evaluation of `distInt x` on `[0, 1)`. -/
lemma distInt_of_mem_Ico_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    distInt x = min x (1 - x) := by
  unfold distInt
  rw [Int.fract_eq_iff.mpr ⟨hx0, hx1, 0, by ring⟩]

/-- Exact evaluation of `distInt x` on `[1, 2)`. -/
lemma distInt_of_mem_Ico_one_two {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x < 2) :
    distInt x = min (x - 1) (2 - x) := by
  unfold distInt
  have hf : Int.fract x = x - 1 :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 1, by push_cast; ring⟩
  rw [hf]
  congr 1
  ring

/-! ### Single-interval obstruction and two-interval phase separation -/

/-- `[A, B]` contains a closed subinterval `[X, Y] ⊆ [A, B]` of exact length `T` on which
`distInt u ≥ δ` holds everywhere. -/
def IsGoodSubinterval (δ A B T : ℝ) : Prop :=
  ∃ X Y : ℝ, A ≤ X ∧ Y ≤ B ∧ Y - X = T ∧ ∀ u ∈ Set.Icc X Y, δ ≤ distInt u

/-- **Single-Interval Dichotomy**: if `T ≤ min (1 - 2 δ) (B - A)`, then `[A, B]` either contains
a `δ`-good subinterval of length `T`, or contains an integer `m` strictly inside
`(B - T - δ, A + T + δ)`. -/
lemma good_subinterval_or_obstruction {δ A B T : ℝ}
    (hT1 : T ≤ 1 - 2 * δ) (hTL : T ≤ B - A) :
    IsGoodSubinterval δ A B T ∨ ∃ m : ℤ, B - T - δ < (m : ℝ) ∧ (m : ℝ) < A + T + δ := by
  set m : ℤ := ⌈A + T + δ⌉ - 1
  have hm_lt : (m : ℝ) < A + T + δ := by
    have hceil : ((⌈A + T + δ⌉ : ℤ) : ℝ) < A + T + δ + 1 := Int.ceil_lt_add_one (A + T + δ)
    have hm_cast : (m : ℝ) = ((⌈A + T + δ⌉ : ℤ) : ℝ) - 1 := by simp [m]
    linarith
  have hm_ge : A + T + δ ≤ (m : ℝ) + 1 := by
    have hceil : A + T + δ ≤ ((⌈A + T + δ⌉ : ℤ) : ℝ) := Int.le_ceil (A + T + δ)
    have hm_cast : (m : ℝ) = ((⌈A + T + δ⌉ : ℤ) : ℝ) - 1 := by simp [m]
    linarith
  by_cases hleft : (m : ℝ) + δ ≤ A
  · left
    refine ⟨A, A + T, le_rfl, by linarith, by ring, fun u hu ↦ ?_⟩
    exact distInt_ge_of_mem_Icc_int (by linarith [hu.1]) (by linarith [hu.2])
  · by_cases hright : (m : ℝ) + δ + T ≤ B
    · left
      refine ⟨(m : ℝ) + δ, (m : ℝ) + δ + T, by linarith, hright, by ring, fun u hu ↦ ?_⟩
      exact distInt_ge_of_mem_Icc_int hu.1 (by linarith [hu.2])
    · right
      exact ⟨m, by linarith, hm_lt⟩

/-- **One-Step Sufficiency**: any interval `[A, B]` of length `B - A ≥ 2 T + 2 δ` (`0 ≤ δ`,
`0 ≤ T ≤ 1 - 2 δ`) contains a `δ`-good subinterval of length `T`. -/
lemma good_subinterval_of_two_mul_le {δ A B T : ℝ}
    (hδ0 : 0 ≤ δ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1 - 2 * δ) (hlen : 2 * T + 2 * δ ≤ B - A) :
    IsGoodSubinterval δ A B T := by
  have hTL : T ≤ B - A := by linarith
  rcases good_subinterval_or_obstruction hT1 hTL with hgood | ⟨m, hm1, hm2⟩
  · exact hgood
  · exfalso
    linarith

/-- **Obstructed-Interval Splitting**: whenever `m ∈ (B - T - δ, A + T + δ)` with `T ≤ 1 - 2 δ` and
`T + 2 δ ≤ B - A`, both `[A, m - δ]` and `[m + δ, B]` are `δ`-good subintervals of `[A, B]` of
lengths strictly exceeding `(B - A) - T - 2 δ`. -/
lemma two_good_pieces_of_obstruction {δ A B T : ℝ} {m : ℤ}
    (hT1 : T ≤ 1 - 2 * δ) (hTL : T + 2 * δ ≤ B - A)
    (hm_low : B - T - δ < (m : ℝ)) (hm_high : (m : ℝ) < A + T + δ) :
    A < (m : ℝ) - δ ∧
      (m : ℝ) + δ < B ∧
      B - A - T - 2 * δ < ((m : ℝ) - δ) - A ∧
      B - A - T - 2 * δ < B - ((m : ℝ) + δ) ∧
      (∀ u ∈ Set.Icc A ((m : ℝ) - δ), δ ≤ distInt u) ∧
      (∀ u ∈ Set.Icc ((m : ℝ) + δ) B, δ ≤ distInt u) := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro u hu
    have hlow : ((m - 1 : ℤ) : ℝ) + δ ≤ u := by
      rw [Int.cast_sub, Int.cast_one]
      linarith [hu.1]
    have hhigh : u ≤ ((m - 1 : ℤ) : ℝ) + 1 - δ := by
      rw [Int.cast_sub, Int.cast_one]
      linarith [hu.2]
    exact distInt_ge_of_mem_Icc_int hlow hhigh
  · intro u hu
    exact distInt_ge_of_mem_Icc_int hu.1 (by linarith [hu.2])

/-- **Two-Interval Phase-Separation Lemma**: if `[A₁, B₁]` and `[A₂, B₂]` both have length at least
`T` (`T ≤ 1 - 2 δ`) and their midpoint difference `M = (A₂ + B₂)/2 - (A₁ + B₁)/2` satisfies
`2 T + 2 δ - ((B₁ - A₁) + (B₂ - A₂)) / 2 ≤ distInt M`, then at least one of `[A₁, B₁]` or
`[A₂, B₂]` contains a `δ`-good subinterval of length `T`. -/
lemma good_subinterval_of_pair_phase_sep {δ A₁ B₁ A₂ B₂ T : ℝ}
    (hT1 : T ≤ 1 - 2 * δ)
    (hL1 : T ≤ B₁ - A₁) (hL2 : T ≤ B₂ - A₂)
    (hsep : 2 * T + 2 * δ - ((B₁ - A₁) + (B₂ - A₂)) / 2 ≤
      distInt ((A₂ + B₂) / 2 - (A₁ + B₁) / 2)) :
    IsGoodSubinterval δ A₁ B₁ T ∨ IsGoodSubinterval δ A₂ B₂ T := by
  rcases good_subinterval_or_obstruction hT1 hL1 with h1 | ⟨m₁, hm1_low, hm1_high⟩
  · exact Or.inl h1
  · rcases good_subinterval_or_obstruction hT1 hL2 with h2 | ⟨m₂, hm2_low, hm2_high⟩
    · exact Or.inr h2
    · exfalso
      have hdist :
          distInt ((A₂ + B₂) / 2 - (A₁ + B₁) / 2) ≤
            |((A₂ + B₂) / 2 - (A₁ + B₁) / 2) - ((m₂ - m₁ : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int _ (m₂ - m₁)
      rw [Int.cast_sub] at hdist
      have habs_lt :
          |((A₂ + B₂) / 2 - (A₁ + B₁) / 2) - ((m₂ : ℝ) - (m₁ : ℝ))| <
            2 * T + 2 * δ - ((B₁ - A₁) + (B₂ - A₂)) / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      linarith

/-! ### Recursive 1-or-2-step advancement for infinite real speed sequences -/

/-- `[a, b]` is a closed interval of exact length `w` on which runners `0, 1, …, k` all achieve
shifted torus distance at least `δ`. -/
def IsValidGoodInterval (v s : ℕ → ℝ) (δ : ℝ) (k : ℕ) (w a b : ℝ) : Prop :=
  b - a = w ∧ ∀ j ≤ k, ∀ t ∈ Set.Icc a b, δ ≤ distInt (v j * t + s j)

private lemma pullback_good_subinterval {v' s' δ a b T : ℝ} (hv' : 0 < v')
    (hg : IsGoodSubinterval δ (v' * a + s') (v' * b + s') T) :
    ∃ a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧ b' - a' = T / v' ∧
      ∀ t ∈ Set.Icc a' b', δ ≤ distInt (v' * t + s') := by
  rcases hg with ⟨X, Y, hAX, hYB, hYX, hgood⟩
  refine ⟨(X - s') / v', (Y - s') / v', ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hv']
    linarith
  · rw [div_le_iff₀ hv']
    linarith
  · have hv_ne : v' ≠ 0 := ne_of_gt hv'
    field_simp [hv_ne]
    linarith
  · intro t ht
    have hXt : X ≤ v' * t + s' := by
      have h1 : (X - s') / v' ≤ t := ht.1
      rw [div_le_iff₀ hv'] at h1
      linarith
    have htY : v' * t + s' ≤ Y := by
      have h2 : t ≤ (Y - s') / v' := ht.2
      rw [le_div_iff₀ hv'] at h2
      linarith
    exact hgood (v' * t + s') ⟨hXt, htY⟩

/-- **Master 1-or-2-Step Advancement Lemma**: given `[a, b]` valid up to runner `k` of length
`w k`, let `L = v (k + 1) * w k`, `T₁ = v (k + 1) * w (k + 1)`, `T₂ = v (k + 2) * w (k + 2)`, and
`r₂ = v (k + 2) / v (k + 1)`. If `T₁ + 2 δ ≤ L`, `T₂ ≤ r₂ (L - T₁ - 2 δ)`, and
`2 T₂ + 2 δ - r₂ (L - 2 δ) / 2 ≤ distInt (r₂ (L + 2 δ) / 2)`, then `[a, b]` contains a valid
good subinterval either at index `k + 1` (length `w (k + 1)`) or at index `k + 2` (length
`w (k + 2)`). -/
lemma one_or_two_step_advance {v s w : ℕ → ℝ} {δ : ℝ} {k : ℕ} {a b : ℝ}
    (hv1 : 0 < v (k + 1)) (hv2 : 0 < v (k + 2))
    (hδ0 : 0 ≤ δ)
    (hT1_ub : v (k + 1) * w (k + 1) ≤ 1 - 2 * δ)
    (hT2_ub : v (k + 2) * w (k + 2) ≤ 1 - 2 * δ)
    (hL_ge : v (k + 1) * w (k + 1) + 2 * δ ≤ v (k + 1) * w k)
    (hpiece_ge : v (k + 2) * w (k + 2) ≤
      (v (k + 2) / v (k + 1)) * (v (k + 1) * w k - v (k + 1) * w (k + 1) - 2 * δ))
    (hsep : 2 * (v (k + 2) * w (k + 2)) + 2 * δ -
        (v (k + 2) / v (k + 1)) * (v (k + 1) * w k - 2 * δ) / 2 ≤
      distInt ((v (k + 2) / v (k + 1)) * (v (k + 1) * w k + 2 * δ) / 2))
    (hcur : IsValidGoodInterval v s δ k (w k) a b) :
    ∃ k' : ℕ, k < k' ∧ ∃ a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
      IsValidGoodInterval v s δ k' (w k') a' b' := by
  set A := v (k + 1) * a + s (k + 1)
  set B := v (k + 1) * b + s (k + 1)
  set T₁ := v (k + 1) * w (k + 1)
  set T₂ := v (k + 2) * w (k + 2)
  have hBA : B - A = v (k + 1) * w k := by
    dsimp [A, B]
    linear_combination v (k + 1) * hcur.1
  have hTL : T₁ ≤ B - A := by linarith
  rcases good_subinterval_or_obstruction hT1_ub hTL with hgood1 | ⟨m, hm_low, hm_high⟩
  · rcases pullback_good_subinterval hv1 hgood1 with ⟨a', b', ha', hb', hlen', hdist1⟩
    refine ⟨k + 1, Nat.lt_succ_self k, a', b', ha', hb', ?_, ?_⟩
    · have hv1_ne : v (k + 1) ≠ 0 := ne_of_gt hv1
      rw [hlen']
      dsimp [T₁]
      field_simp [hv1_ne]
    · intro j hj t ht
      have hmem : t ∈ Set.Icc a b := ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact hcur.2 j hjk t hmem
      · exact hdist1 t ht
  · have hpieces :=
      two_good_pieces_of_obstruction hT1_ub (by rw [hBA]; exact hL_ge) hm_low hm_high
    rcases hpieces with ⟨hAm, hmB, hlen1, hlen2, hgood_left, hgood_right⟩
    set b₁ := ((m : ℝ) - δ - s (k + 1)) / v (k + 1)
    set a₂ := ((m : ℝ) + δ - s (k + 1)) / v (k + 1)
    have hv1_ne : v (k + 1) ≠ 0 := ne_of_gt hv1
    have hv2_ne : v (k + 2) ≠ 0 := ne_of_gt hv2
    have hb1_le_b : b₁ ≤ b := by
      dsimp [b₁]
      rw [div_le_iff₀ hv1]
      dsimp [B] at hmB
      linarith
    have ha_le_a2 : a ≤ a₂ := by
      dsimp [a₂]
      rw [le_div_iff₀ hv1]
      dsimp [A] at hAm
      linarith
    set A₁' := v (k + 2) * a + s (k + 2)
    set B₁' := v (k + 2) * b₁ + s (k + 2)
    set A₂' := v (k + 2) * a₂ + s (k + 2)
    set B₂' := v (k + 2) * b + s (k + 2)
    set r₂ := v (k + 2) / v (k + 1)
    have hr2_pos : 0 < r₂ := div_pos hv2 hv1
    have hL1' : B₁' - A₁' = r₂ * (((m : ℝ) - δ) - A) := by
      dsimp [A₁', B₁', b₁, r₂, A]
      field_simp [hv1_ne]
      ring
    have hL2' : B₂' - A₂' = r₂ * (B - ((m : ℝ) + δ)) := by
      dsimp [A₂', B₂', a₂, r₂, B]
      field_simp [hv1_ne]
      ring
    have hT2_le_L1' : T₂ ≤ B₁' - A₁' := by
      rw [hL1']
      have hmul :
          r₂ * (B - A - T₁ - 2 * δ) < r₂ * (((m : ℝ) - δ) - A) :=
        mul_lt_mul_of_pos_left hlen1 hr2_pos
      rw [hBA] at hmul
      exact le_of_lt (lt_of_le_of_lt hpiece_ge hmul)
    have hT2_le_L2' : T₂ ≤ B₂' - A₂' := by
      rw [hL2']
      have hmul :
          r₂ * (B - A - T₁ - 2 * δ) < r₂ * (B - ((m : ℝ) + δ)) :=
        mul_lt_mul_of_pos_left hlen2 hr2_pos
      rw [hBA] at hmul
      exact le_of_lt (lt_of_le_of_lt hpiece_ge hmul)
    have hsum_L : (B₁' - A₁') + (B₂' - A₂') = r₂ * (v (k + 1) * w k - 2 * δ) := by
      rw [hL1', hL2']
      linear_combination r₂ * hBA
    have hmid_diff :
        (A₂' + B₂') / 2 - (A₁' + B₁') / 2 = r₂ * (v (k + 1) * w k + 2 * δ) / 2 := by
      dsimp [A₁', B₁', A₂', B₂', b₁, a₂, r₂]
      field_simp [hv1_ne]
      linear_combination v (k + 2) * v (k + 1) * hcur.1
    have hsep' :
        2 * T₂ + 2 * δ - ((B₁' - A₁') + (B₂' - A₂')) / 2 ≤
          distInt ((A₂' + B₂') / 2 - (A₁' + B₁') / 2) := by
      rw [hsum_L, hmid_diff]
      exact hsep
    rcases good_subinterval_of_pair_phase_sep hT2_ub hT2_le_L1' hT2_le_L2' hsep' with
      hg1 | hg2
    · rcases pullback_good_subinterval hv2 hg1 with ⟨a', b', ha', hb', hlen', hdist2⟩
      refine ⟨k + 2, by omega, a', b', ha', le_trans hb' hb1_le_b, ?_, ?_⟩
      · rw [hlen']
        dsimp [T₂]
        field_simp [hv2_ne]
      · intro j hj t ht
        have hmem_ab1 : t ∈ Set.Icc a b₁ := ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩
        have hmem_ab : t ∈ Set.Icc a b := ⟨hmem_ab1.1, le_trans hmem_ab1.2 hb1_le_b⟩
        rcases Nat.of_le_succ hj with hj1 | rfl
        · rcases Nat.of_le_succ hj1 with hjk | rfl
          · exact hcur.2 j hjk t hmem_ab
          · apply hgood_left (v (k + 1) * t + s (k + 1))
            refine ⟨by dsimp [A]; nlinarith [hmem_ab1.1], ?_⟩
            have htb1 : t ≤ ((m : ℝ) - δ - s (k + 1)) / v (k + 1) := hmem_ab1.2
            rw [le_div_iff₀ hv1] at htb1
            linarith
        · exact hdist2 t ht
    · rcases pullback_good_subinterval hv2 hg2 with ⟨a', b', ha', hb', hlen', hdist2⟩
      refine ⟨k + 2, by omega, a', b', le_trans ha_le_a2 ha', hb', ?_, ?_⟩
      · rw [hlen']
        dsimp [T₂]
        field_simp [hv2_ne]
      · intro j hj t ht
        have hmem_a2b : t ∈ Set.Icc a₂ b := ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩
        have hmem_ab : t ∈ Set.Icc a b := ⟨le_trans ha_le_a2 hmem_a2b.1, hmem_a2b.2⟩
        rcases Nat.of_le_succ hj with hj1 | rfl
        · rcases Nat.of_le_succ hj1 with hjk | rfl
          · exact hcur.2 j hjk t hmem_ab
          · apply hgood_right (v (k + 1) * t + s (k + 1))
            refine ⟨?_, by dsimp [B]; nlinarith [hmem_a2b.2]⟩
            have ha2t : ((m : ℝ) + δ - s (k + 1)) / v (k + 1) ≤ t := hmem_a2b.1
            rw [div_le_iff₀ hv1] at ha2t
            linarith
        · exact hdist2 t ht

private structure RecIntervalState (v s w : ℕ → ℝ) (δ : ℝ) where
  idx : ℕ
  left : ℝ
  right : ℝ
  valid : IsValidGoodInterval v s δ idx (w idx) left right

/-- **Infinite Shifted Lonely-Time Builder**: if a valid initial interval exists at index `0` and
every valid interval at index `k` advances strictly (`k < k'`) to a nested valid subinterval at
index `k'` (with `0 ≤ w k` for all `k`), then there exists `t : ℝ` simultaneously satisfying
`δ ≤ distInt (v k * t + s k)` for all `k : ℕ`. -/
theorem exists_shifted_lonely_time_of_advancement {v s w : ℕ → ℝ} {δ : ℝ}
    (hw_nonneg : ∀ k : ℕ, 0 ≤ w k)
    (hbase : ∃ a₀ b₀ : ℝ, IsValidGoodInterval v s δ 0 (w 0) a₀ b₀)
    (hstep : ∀ (k : ℕ) (a b : ℝ), IsValidGoodInterval v s δ k (w k) a b →
      ∃ k' : ℕ, k < k' ∧ ∃ a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
        IsValidGoodInterval v s δ k' (w k') a' b') :
    ∃ t : ℝ, ∀ k : ℕ, δ ≤ distInt (v k * t + s k) := by
  classical
  let a₀ := Classical.choose hbase
  let b₀ := Classical.choose (Classical.choose_spec hbase)
  have hvalid₀ : IsValidGoodInterval v s δ 0 (w 0) a₀ b₀ :=
    Classical.choose_spec (Classical.choose_spec hbase)
  let nextState : RecIntervalState v s w δ → RecIntervalState v s w δ := fun st ↦
    let hex := hstep st.idx st.left st.right st.valid
    let k' := Classical.choose hex
    let hk' := Classical.choose_spec hex
    let a' := Classical.choose hk'.2
    let hb_ex := Classical.choose_spec hk'.2
    let b' := Classical.choose hb_ex
    let hspec := Classical.choose_spec hb_ex
    ⟨k', a', b', hspec.2.2⟩
  let seq : ℕ → RecIntervalState v s w δ := fun n ↦ Nat.rec ⟨0, a₀, b₀, hvalid₀⟩ (fun _ st ↦ nextState st) n
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = nextState (seq n) := fun _ ↦ rfl
  have hidx_lt : ∀ n : ℕ, (seq n).idx < (seq (n + 1)).idx := by
    intro n
    rw [hseq_succ]
    exact (Classical.choose_spec (hstep (seq n).idx (seq n).left (seq n).right (seq n).valid)).1
  have hidx_ge : ∀ n : ℕ, n ≤ (seq n).idx := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hlt := hidx_lt n
        omega
  have hleft_mono : ∀ n : ℕ, (seq n).left ≤ (seq (n + 1)).left := by
    intro n
    rw [hseq_succ]
    let hex := hstep (seq n).idx (seq n).left (seq n).right (seq n).valid
    let hk' := Classical.choose_spec hex
    let hb_ex := Classical.choose_spec hk'.2
    exact (Classical.choose_spec hb_ex).1
  have hright_anti : ∀ n : ℕ, (seq (n + 1)).right ≤ (seq n).right := by
    intro n
    rw [hseq_succ]
    let hex := hstep (seq n).idx (seq n).left (seq n).right (seq n).valid
    let hk' := Classical.choose_spec hex
    let hb_ex := Classical.choose_spec hk'.2
    exact (Classical.choose_spec hb_ex).2.1
  have hlr : ∀ n : ℕ, (seq n).left ≤ (seq n).right := by
    intro n
    have hlen := (seq n).valid.1
    have hw := hw_nonneg (seq n).idx
    linarith
  rcases nested_closed_intervals_nonempty hlr hleft_mono hright_anti with ⟨t, ht⟩
  refine ⟨t, fun k ↦ ?_⟩
  exact (seq k).valid.2 k (hidx_ge k) t (ht k)

end TruthMines.LonelyRunnerShiftedLacunary
