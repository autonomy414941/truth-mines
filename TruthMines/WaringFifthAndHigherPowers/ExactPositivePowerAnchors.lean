import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.WaringFifthAndHigherPowers.Defs

/-!
# Exact Positive-Power Anchors and New Upper Bounds on `G(1, k)` (`7 ≤ k ≤ 15`)

Brennan Benfield and Oliver Lippard (*"Integers that are not the Sum of Positive Powers"*,
`arXiv:2404.08193v2`, March 31, 2025, Table 1 & Section 12) bounded Zenkin's exact positive
`k`-th power constant `G(1, k)` via `G(1, k) ≤ G(k) + d`, where an anchor `n*` admits exact
representations of every length `d, d + 1, ..., d + G(k) - 1`. Because they searched directly
for a single small integer supporting all `G(k)` consecutive lengths, their Table 1 stopped at
`k ≤ 9` (`G(1, 7) ≤ 40`, `G(1, 8) ≤ 51`, `G(1, 9) ≤ 64`), noting that *"computing small values
of `d` for large values of `k` becomes unattainable"* and posing lower `d`, improved `G(k)`
substitutions, and higher-`k` bounds as open directions in Section 12.

This module resolves that bottleneck and establishes new explicit upper bounds across `7 ≤ k ≤ 15`:

1. **Homogeneous Short-Window Anchor Reduction (`exactPositiveWaringAsymptoticBound_of_short_window`)**:
   Whenever `c^k` splits into `r ≥ 2` positive `k`-th powers, `nBase` only needs to cover a
   short window `[d, d + r - 2]` of width `r - 1` (independent of `G(k)`): multiplying by `c^k`
   automatically stretches the contiguous length interval to `[d, d * r + r - 2]`, proving
   `G(1, k) ≤ s + d` for every `G(k) ≤ s ≤ (d + 1) * (r - 1)`.
2. **Minkowski Binary-Interval Doubling (`isSumOfPositivePowers_interval_add_pair`)**:
   Adding a `{p, q}` collision (`q - p ≤ b - a + 1`) to `[a, b]` yields the contiguous interval
   `[a + p, b + q]`, building width-`(r - 1)` windows algebraically from `4`–`7` equal-power collisions.
3. **New Primitive `(6, 3, 4)` Sixth-Power Identity (`sixth_power_primitive_three_four_collision`)**:
   `11^6 + 88^6 + 90^6 = 21^6 + 74^6 + 78^6 + 92^6` (`995846858345`, coprime bases).
4. **Improved `G(1, k)` Bounds for `k = 7, 8, 9` and First Explicit `G(1, k)` Bounds for `10 ≤ k ≤ 15`**:
   - `k = 7`: `d = 7`, `G(1, 7) ≤ G(7) + 7` (`≤ 38` under Brüdern–Wooley `G(7) ≤ 31`, vs. `40` in Table 1).
   - `k = 8`: `d = 9`, `G(1, 8) ≤ G(8) + 9` (`≤ 48` under `G(8) ≤ 39`, vs. `51` in Table 1; plus algebraic `d = 10`).
   - `k = 9`: algebraic `d = 15`, `G(1, 9) ≤ G(9) + 15` (`≤ 62` under `G(9) ≤ 47`, vs. `64` in Table 1).
   - `k = 10`: `d = 18`, `G(1, 10) ≤ G(10) + 18` (`≤ 73` under `G(10) ≤ 55`; first explicit bound).
   - `k = 11`: `d = 21`, `G(1, 11) ≤ G(11) + 21` (`≤ 84` under `G(11) ≤ 63`; first explicit bound).
   - `k = 12`: `d = 42`, `G(1, 12) ≤ G(12) + 42` (`≤ 114` under `G(12) ≤ 72`; first explicit bound).
   - `k = 13`: `d = 52`, `G(1, 13) ≤ G(13) + 52` (`≤ 133` under `G(13) ≤ 81`; first explicit bound).
   - `k = 14`: `d = 46`, `G(1, 14) ≤ G(14) + 46` (`≤ 136` under `G(14) ≤ 90`; first explicit bound).
   - `k = 15`: `d = 46`, `G(1, 15) ≤ G(15) + 46` (`≤ 145` under `G(15) ≤ 99`; first explicit bound).
-/

set_option autoImplicit false

namespace TruthMines.WaringFifthAndHigherPowers

/-- Pure-kernel certificate wrapper converting decidable list checks into `IsSumOfPositivePowers`. -/
theorem isSumOfPositivePowers_of_cert {k s n : ℕ} (L : List ℕ)
    (hlen : L.length = s) (hpos : L.all (fun x => decide (0 < x)) = true)
    (hsum : (L.map (fun x => x ^ k)).sum = n) :
    IsSumOfPositivePowers k s n := by
  refine ⟨L, hlen, ?_, hsum⟩
  intro x hx
  have hall := List.all_eq_true.mp hpos x hx
  exact of_decide_eq_true hall

/-- Minkowski interval-doubling lemma: if `n₁` admits every length in `[a, b]` (`a ≤ b`) and `n₂`
admits lengths `p` and `q` with `p ≤ q` and `q - p ≤ b - a + 1`, then `n₁ + n₂` admits every
length in `[a + p, b + q]`. -/
theorem isSumOfPositivePowers_interval_add_pair {k a b p q n₁ n₂ : ℕ}
    (hab : a ≤ b) (hpq : p ≤ q) (hgap : q - p ≤ b - a + 1)
    (h₁ : ∀ u : ℕ, a ≤ u → u ≤ b → IsSumOfPositivePowers k u n₁)
    (hp : IsSumOfPositivePowers k p n₂) (hq : IsSumOfPositivePowers k q n₂) :
    ∀ u : ℕ, a + p ≤ u → u ≤ b + q → IsSumOfPositivePowers k u (n₁ + n₂) := by
  intro u hlo hhi
  by_cases hmid : u ≤ b + p
  · have hc := isSumOfPositivePowers_add (h₁ (u - p) (by omega) (by omega)) hp
    have heq : u - p + p = u := by omega
    rwa [heq] at hc
  · have hc := isSumOfPositivePowers_add (h₁ (u - q) (by omega) (by omega)) hq
    have heq : u - q + q = u := by omega
    rwa [heq] at hc

/-- Repeated Minkowski sum of `m ≥ 1` copies of a `{p, p + 1}` collision covers `[m * p, m * (p + 1)]`. -/
theorem isSumOfPositivePowers_rep_unit_pair {k p n₀ : ℕ}
    (hp : IsSumOfPositivePowers k p n₀) (hp1 : IsSumOfPositivePowers k (p + 1) n₀) :
    ∀ m : ℕ, 1 ≤ m → ∀ u : ℕ, m * p ≤ u → u ≤ m * (p + 1) →
      IsSumOfPositivePowers k u (m * n₀) := by
  intro m hm
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  induction t with
  | zero =>
    intro u hlo hhi
    simp only [Nat.zero_add, one_mul] at hlo hhi ⊢
    rcases (by omega : u = p ∨ u = p + 1) with rfl | rfl
    · exact hp
    · exact hp1
  | succ t ih =>
    intro u hlo hhi
    have ih' := ih (by omega)
    have hstep := isSumOfPositivePowers_interval_add_pair
      (a := (t + 1) * p) (b := (t + 1) * (p + 1)) (p := p) (q := p + 1)
      (by nlinarith) (by omega) (by omega) ih' hp hp1
    have hval : (t + 1) * n₀ + n₀ = (t + 1 + 1) * n₀ := by ring
    rw [← hval]
    exact hstep u (by linarith) (by linarith)

/-- **Homogeneous Short-Window Amplification**:
if `c^k` splits into `r ≥ 2` positive `k`-th powers (`1 ≤ c`) and `nBase` covers the short
length window `[d, d + r - 2]` of width `r - 1`, then `c^k * nBase` covers the entire interval
`[d, d * r + r - 2]`. -/
theorem isSumOfPositivePowers_window_amplify {k r c d nBase : ℕ}
    (hc : 1 ≤ c) (hr : 2 ≤ r)
    (hsplit : IsSumOfPositivePowers k r (c ^ k))
    (hwin : ∀ w : ℕ, d ≤ w → w ≤ d + r - 2 → IsSumOfPositivePowers k w nBase) :
    ∀ u : ℕ, d ≤ u → u ≤ d * r + r - 2 → IsSumOfPositivePowers k u (c ^ k * nBase) := by
  intro u hlo hhi
  let delta := r - 1
  have hdelta_pos : 0 < delta := by omega
  let t := (u - d) / delta
  let w := d + (u - d) % delta
  have hmod_lt : (u - d) % delta < delta := Nat.mod_lt (u - d) hdelta_pos
  have hw_lo : d ≤ w := Nat.le_add_right d _
  have hw_hi : w ≤ d + r - 2 := by dsimp [w, delta] at *; omega
  have ht_le_d : t ≤ d := by
    have hub : u - d < (d + 1) * delta := by
      have hr1 : r = delta + 1 := by omega
      have hmax : d * r + r = d + (d + 1) * delta + 1 := by
        rw [hr1]; ring
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hdelta_pos).mpr hub)
  have ht_le_w : t ≤ w := le_trans ht_le_d hw_lo
  have hamp := isSumOfPositivePowers_homog_split (by omega : 0 < c) (by omega : 1 ≤ r)
    hsplit (hwin w hw_lo hw_hi) ht_le_w
  have hdiv_mod : delta * t + (u - d) % delta = u - d := Nat.div_add_mod (u - d) delta
  have hlen_eq : w + t * (r - 1) = u := by
    change d + (u - d) % delta + t * delta = u
    have hcomm : t * delta = delta * t := Nat.mul_comm t delta
    omega
  rwa [hlen_eq] at hamp

/-- **Master Short-Window `G(1, k)` Transfer Theorem**:
under a `(1, r)` homogeneous power split (`r ≥ 2`), an anchor of width `r - 1` covering
`[d, d + r - 2]` suffices to prove `G(1, k) ≤ s + d` for every `G(k) ≤ s ≤ (d + 1) * (r - 1)`. -/
theorem exactPositiveWaringAsymptoticBound_of_short_window {k r c d s nBase : ℕ}
    (hc : 1 ≤ c) (hr : 2 ≤ r) (hs : 1 ≤ s) (hcap : s ≤ (d + 1) * (r - 1))
    (hG : WaringAsymptoticBound k s)
    (hsplit : IsSumOfPositivePowers k r (c ^ k))
    (hwin : ∀ w : ℕ, d ≤ w → w ≤ d + r - 2 → IsSumOfPositivePowers k w nBase) :
    ExactPositiveWaringAsymptoticBound k (s + d) := by
  refine exactPositiveWaringAsymptoticBound_of_anchor (nStar := c ^ k * nBase) hs hG ?_
  intro u hlo hhi
  have hr1 : r = (r - 1) + 1 := by omega
  have htop : d + s - 1 ≤ d * r + r - 2 := by
    have hmul : d * r + r = d + (d + 1) * (r - 1) + 1 := by
      conv_lhs => rw [hr1]
      ring
    omega
  exact isSumOfPositivePowers_window_amplify hc hr hsplit hwin u hlo (le_trans hhi htop)

/-! ## Primitive `(6, 3, 4)` Collision and Improved `G(1, k)` Bounds for `k = 7, 8, 9` -/

/-- New primitive `(6, 3, 4)` sixth-power identity `11^6 + 88^6 + 90^6 = 21^6 + 74^6 + 78^6 + 92^6`
(`995846858345`), with global base GCD equal to `1`. -/
theorem sixth_power_primitive_three_four_collision :
    IsSumOfPositivePowers 6 3 995846858345 ∧
    IsSumOfPositivePowers 6 4 995846858345 ∧
    ([11, 88, 90, 21, 74, 78, 92] : List ℕ).foldl Nat.gcd 0 = 1 := by
  refine ⟨isSumOfPositivePowers_of_cert [11, 88, 90] rfl (by decide) (by decide),
    isSumOfPositivePowers_of_cert [21, 74, 78, 92] rfl (by decide) (by decide),
    by decide⟩

/-- Short-window `[7, 12]` seventh-power anchor on `822480142011`, together with Dodrill's
`(7, 1, 7)` split of `568^7`. -/
theorem seventh_power_short_window_anchor :
    IsSumOfPositivePowers 7 7 (568 ^ 7) ∧
    (∀ u : ℕ, 7 ≤ u → u ≤ 12 → IsSumOfPositivePowers 7 u 822480142011) := by
  refine ⟨isSumOfPositivePowers_of_cert [525, 439, 430, 413, 266, 258, 127]
      rfl (by decide) (by decide), ?_⟩
  intro u hlo hhi
  rcases (by omega : u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSumOfPositivePowers_of_cert [44, 43, 38, 35, 5, 14, 34] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [48, 40, 33, 31, 10, 16, 16, 19] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [48, 42, 24, 15, 14, 5, 5, 9, 9] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [48, 39, 36, 29, 22, 13, 3, 5, 9, 9] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [46, 44, 33, 29, 24, 21, 18, 2, 7, 14, 17] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [46, 43, 35, 31, 30, 18, 17, 13, 1, 2, 7, 12] rfl (by decide) (by decide)

/-- Parametric `G(1, 7) ≤ s + 7` transfer for any `1 ≤ s ≤ 48` with `G(7) ≤ s`. -/
theorem seventh_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 48)
    (hG : WaringAsymptoticBound 7 s) :
    ExactPositiveWaringAsymptoticBound 7 (s + 7) := by
  obtain ⟨hsplit, hwin⟩ := seventh_power_short_window_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 568) (r := 7) (d := 7) (by decide) (by decide) hs (by omega) hG hsplit hwin

/-- Improved `G(1, 7) ≤ 38` bound (lowering Benfield–Lippard Table 1's `40` via Brüdern–Wooley `G(7) ≤ 31`). -/
theorem seventh_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 7 31) :
    ExactPositiveWaringAsymptoticBound 7 38 :=
  seventh_power_exact_waring_bound (by decide) (by decide) hBW

/-- Short-window `[9, 15]` eighth-power anchor on `17373783550950`, together with Chase's
`(8, 1, 8)` split of `1409^8`. -/
theorem eighth_power_short_window_anchor :
    IsSumOfPositivePowers 8 8 (1409 ^ 8) ∧
    (∀ u : ℕ, 9 ≤ u → u ≤ 15 → IsSumOfPositivePowers 8 u 17373783550950) := by
  refine ⟨isSumOfPositivePowers_of_cert [1324, 1190, 1088, 748, 524, 478, 223, 90]
      rfl (by decide) (by decide), ?_⟩
  intro u hlo hhi
  rcases (by omega : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSumOfPositivePowers_of_cert [39, 39, 39, 30, 30, 3, 12, 15, 15] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [44, 34, 31, 30, 20, 15, 5, 7, 9, 15] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [44, 35, 31, 26, 18, 12, 11, 6, 9, 9, 11] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [45, 29, 21, 18, 17, 13, 13, 12, 4, 6, 10, 12] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [45, 28, 23, 20, 20, 19, 19, 18, 16, 6, 12, 13, 13] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [45, 26, 24, 24, 24, 17, 16, 16, 15, 14, 1, 2, 5, 5] rfl (by decide) (by decide)
  · exact isSumOfPositivePowers_of_cert [44, 36, 28, 23, 21, 16, 16, 14, 12, 8, 6, 1, 1, 3, 3] rfl (by decide) (by decide)

/-- Parametric `G(1, 8) ≤ s + 9` transfer for any `1 ≤ s ≤ 70` with `G(8) ≤ s`. -/
theorem eighth_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 70)
    (hG : WaringAsymptoticBound 8 s) :
    ExactPositiveWaringAsymptoticBound 8 (s + 9) := by
  obtain ⟨hsplit, hwin⟩ := eighth_power_short_window_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 1409) (r := 8) (d := 9) (by decide) (by decide) hs (by omega) hG hsplit hwin

/-- Improved `G(1, 8) ≤ 48` bound (lowering Benfield–Lippard Table 1's `51` via Brüdern–Wooley `G(8) ≤ 39`). -/
theorem eighth_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 8 39) :
    ExactPositiveWaringAsymptoticBound 8 48 :=
  eighth_power_exact_waring_bound (by decide) (by decide) hBW

/-- Purely algebraic `3`-collision window `[10, 16]` for eighth powers (`{4, 5} + {3, 5} + {3, 6}`). -/
theorem eighth_power_algebraic_window_anchor :
    ∃ nBase : ℕ, ∀ u : ℕ, 10 ≤ u → u ≤ 16 → IsSumOfPositivePowers 8 u nBase := by
  let nA := 15808840025042861058
  let nB := 765381793634649192581218
  let nC := 64575355050453480267521
  have hA4 : IsSumOfPositivePowers 8 4 nA :=
    isSumOfPositivePowers_of_cert [231, 218, 200, 119] rfl (by decide) (by decide)
  have hA5 : IsSumOfPositivePowers 8 5 nA :=
    isSumOfPositivePowers_of_cert [242, 201, 185, 92, 90] rfl (by decide) (by decide)
  have hB3 : IsSumOfPositivePowers 8 3 nB :=
    isSumOfPositivePowers_of_cert [966, 539, 81] rfl (by decide) (by decide)
  have hB5 : IsSumOfPositivePowers 8 5 nB :=
    isSumOfPositivePowers_of_cert [954, 725, 481, 310, 158] rfl (by decide) (by decide)
  have hC3 : IsSumOfPositivePowers 8 3 nC :=
    isSumOfPositivePowers_of_cert [710, 80, 63] rfl (by decide) (by decide)
  have hC6 : IsSumOfPositivePowers 8 6 nC :=
    isSumOfPositivePowers_of_cert [671, 578, 568, 338, 258, 46] rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA4 hA5 1 (by decide)
  simp only [one_mul] at h1
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB3 hB5
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC3 hC6
  exact ⟨nA + nB + nC, h3⟩

/-- Purely algebraic `4`-collision window `[15, 27]` for ninth powers (`{5, 6} + {4, 6} + {4, 7} + {2, 8}`),
together with Wroblewski's `(9, 1, 10)` split of `917^9`. -/
theorem ninth_power_algebraic_window_anchor :
    IsSumOfPositivePowers 9 10 (917 ^ 9) ∧
    ∃ nBase : ℕ, ∀ u : ℕ, 15 ≤ u → u ≤ 27 → IsSumOfPositivePowers 9 u nBase := by
  refine ⟨isSumOfPositivePowers_of_cert [851, 822, 668, 625, 574, 542, 475, 179, 99, 42]
      rfl (by decide) (by decide), ?_⟩
  let nA := 3082930281262350226
  let nB := 2543178428550078732
  let nC := 574764657529014272
  let nD := 1359068359047310066204717568
  have hA5 : IsSumOfPositivePowers 9 5 nA :=
    isSumOfPositivePowers_of_cert [112, 85, 74, 61, 14] rfl (by decide) (by decide)
  have hA6 : IsSumOfPositivePowers 9 6 nA :=
    isSumOfPositivePowers_of_cert [113, 73, 64, 49, 39, 38] rfl (by decide) (by decide)
  have hB4 : IsSumOfPositivePowers 9 4 nB :=
    isSumOfPositivePowers_of_cert [108, 93, 66, 15] rfl (by decide) (by decide)
  have hB6 : IsSumOfPositivePowers 9 6 nB :=
    isSumOfPositivePowers_of_cert [104, 100, 79, 29, 20, 10] rfl (by decide) (by decide)
  have hC4 : IsSumOfPositivePowers 9 4 nC :=
    isSumOfPositivePowers_of_cert [94, 48, 42, 28] rfl (by decide) (by decide)
  have hC7 : IsSumOfPositivePowers 9 7 nC :=
    isSumOfPositivePowers_of_cert [90, 81, 69, 49, 38, 25, 10] rfl (by decide) (by decide)
  have hD2 : IsSumOfPositivePowers 9 2 nD :=
    isSumOfPositivePowers_of_cert [1020, 818] rfl (by decide) (by decide)
  have hD8 : IsSumOfPositivePowers 9 8 nD :=
    isSumOfPositivePowers_of_cert [956, 892, 831, 754, 671, 669, 614, 261] rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA5 hA6 1 (by decide)
  simp only [one_mul] at h1
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB4 hB6
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC4 hC7
  have h4 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h3 hD2 hD8
  exact ⟨nA + nB + nC + nD, h4⟩

/-- Parametric `G(1, 9) ≤ s + 15` transfer for any `1 ≤ s ≤ 144` with `G(9) ≤ s`. -/
theorem ninth_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 144)
    (hG : WaringAsymptoticBound 9 s) :
    ExactPositiveWaringAsymptoticBound 9 (s + 15) := by
  obtain ⟨hsplit, ⟨nBase, hwin⟩⟩ := ninth_power_algebraic_window_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 917) (r := 10) (d := 15) (by decide) (by decide) hs (by omega) hG hsplit
    (fun w hlo hhi => hwin w hlo (by omega))

/-- Improved `G(1, 9) ≤ 62` bound (lowering Benfield–Lippard Table 1's `64` via Brüdern–Wooley `G(9) ≤ 47`). -/
theorem ninth_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 9 47) :
    ExactPositiveWaringAsymptoticBound 9 62 :=
  ninth_power_exact_waring_bound (by decide) (by decide) hBW

/-! ## First Explicit Upper Bounds on `G(1, k)` for `10 ≤ k ≤ 15` -/

/-- Unconditional `[18, 226]` tenth-power anchor (`d = 18`, covering `209` consecutive lengths)
constructed from `{5, 6} + {5, 7} + {5, 9} + {3, 11}` amplified by `1772^10`. -/
theorem tenth_power_universal_anchor :
    IsSumOfPositivePowers 10 12 (1772 ^ 10) ∧
    (∃ nBase : ℕ, ∀ u : ℕ, 18 ≤ u → u ≤ 33 → IsSumOfPositivePowers 10 u nBase) ∧
    (∃ nStar : ℕ, ∀ u : ℕ, 18 ≤ u → u ≤ 226 → IsSumOfPositivePowers 10 u nStar) := by
  have hsplit : IsSumOfPositivePowers 10 12 (1772 ^ 10) :=
    isSumOfPositivePowers_of_cert
      [1684, 1603, 1234, 1011, 927, 689, 533, 295, 245, 172, 115, 62] rfl (by decide) (by decide)
  let nA := (([1351, 948, 897, 864, 526] : List ℕ).map (fun x => x ^ 10)).sum
  let nB := (([223, 112, 54, 32, 29] : List ℕ).map (fun x => x ^ 10)).sum
  let nC := (([139, 127, 124, 87, 67] : List ℕ).map (fun x => x ^ 10)).sum
  let nD := (([385, 209, 88] : List ℕ).map (fun x => x ^ 10)).sum
  have hA5 : IsSumOfPositivePowers 10 5 nA :=
    isSumOfPositivePowers_of_cert [1351, 948, 897, 864, 526] rfl (by decide) rfl
  have hA6 : IsSumOfPositivePowers 10 6 nA :=
    isSumOfPositivePowers_of_cert [1358, 779, 440, 234, 226, 43] rfl (by decide) (by decide)
  have hB5 : IsSumOfPositivePowers 10 5 nB :=
    isSumOfPositivePowers_of_cert [223, 112, 54, 32, 29] rfl (by decide) rfl
  have hB7 : IsSumOfPositivePowers 10 7 nB :=
    isSumOfPositivePowers_of_cert [214, 192, 168, 165, 130, 121, 52] rfl (by decide) (by decide)
  have hC5 : IsSumOfPositivePowers 10 5 nC :=
    isSumOfPositivePowers_of_cert [139, 127, 124, 87, 67] rfl (by decide) rfl
  have hC9 : IsSumOfPositivePowers 10 9 nC :=
    isSumOfPositivePowers_of_cert [137, 137, 72, 71, 66, 66, 66, 33, 8] rfl (by decide) (by decide)
  have hD3 : IsSumOfPositivePowers 10 3 nD :=
    isSumOfPositivePowers_of_cert [385, 209, 88] rfl (by decide) rfl
  have hD11 : IsSumOfPositivePowers 10 11 nD :=
    isSumOfPositivePowers_of_cert
      [368, 318, 304, 293, 285, 228, 216, 184, 76, 64, 12] rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA5 hA6 1 (by decide)
  simp only [one_mul] at h1
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB5 hB7
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC5 hC9
  have h4 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h3 hD3 hD11
  refine ⟨hsplit, ⟨nA + nB + nC + nD, h4⟩, ⟨1772 ^ 10 * (nA + nB + nC + nD), ?_⟩⟩
  intro u hlo hhi
  exact isSumOfPositivePowers_window_amplify (c := 1772) (r := 12) (d := 18)
    (by decide) (by decide) hsplit (fun w hw1 hw2 => h4 w hw1 (by omega)) u hlo (by omega)

/-- First explicit `G(1, 10) ≤ s + 18` bound for any `1 ≤ s ≤ 209` with `G(10) ≤ s`. -/
theorem tenth_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 209)
    (hG : WaringAsymptoticBound 10 s) :
    ExactPositiveWaringAsymptoticBound 10 (s + 18) := by
  obtain ⟨hsplit, ⟨nBase, hwin⟩, _⟩ := tenth_power_universal_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 1772) (r := 12) (d := 18) (by decide) (by decide) hs (by omega) hG hsplit
    (fun w hw1 hw2 => hwin w hw1 (by omega))

/-- First explicit `G(1, 10) ≤ 73` bound (via Brüdern–Wooley `G(10) ≤ 55`). -/
theorem tenth_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 10 55) :
    ExactPositiveWaringAsymptoticBound 10 73 :=
  tenth_power_exact_waring_bound (by decide) (by decide) hBW

/-- Unconditional `[21, 328]` eleventh-power anchor (`d = 21`) constructed from
`{7, 8} + {6, 8} + {5, 9} + {3, 11}` amplified by `249^11`. -/
theorem eleventh_power_universal_anchor :
    IsSumOfPositivePowers 11 15 (249 ^ 11) ∧
    (∃ nBase : ℕ, ∀ u : ℕ, 21 ≤ u → u ≤ 36 → IsSumOfPositivePowers 11 u nBase) ∧
    (∃ nStar : ℕ, ∀ u : ℕ, 21 ≤ u → u ≤ 328 → IsSumOfPositivePowers 11 u nStar) := by
  have hsplit : IsSumOfPositivePowers 11 15 (249 ^ 11) :=
    isSumOfPositivePowers_of_cert
      [237, 215, 210, 182, 173, 170, 135, 125, 68, 68, 42, 42, 39, 32, 29]
      rfl (by decide) (by decide)
  let nA := (([99, 61, 28, 11, 10, 9, 4] : List ℕ).map (fun x => x ^ 11)).sum
  let nB := (([182, 145, 132, 114, 56, 43] : List ℕ).map (fun x => x ^ 11)).sum
  let nC := (([196, 173, 127, 104, 11] : List ℕ).map (fun x => x ^ 11)).sum
  let nD := (([625, 213, 76] : List ℕ).map (fun x => x ^ 11)).sum
  have hA7 : IsSumOfPositivePowers 11 7 nA :=
    isSumOfPositivePowers_of_cert [99, 61, 28, 11, 10, 9, 4] rfl (by decide) rfl
  have hA8 : IsSumOfPositivePowers 11 8 nA :=
    isSumOfPositivePowers_of_cert [95, 89, 74, 69, 41, 30, 17, 5] rfl (by decide) (by decide)
  have hB6 : IsSumOfPositivePowers 11 6 nB :=
    isSumOfPositivePowers_of_cert [182, 145, 132, 114, 56, 43] rfl (by decide) rfl
  have hB8 : IsSumOfPositivePowers 11 8 nB :=
    isSumOfPositivePowers_of_cert [175, 160, 158, 112, 110, 109, 102, 76] rfl (by decide) (by decide)
  have hC5 : IsSumOfPositivePowers 11 5 nC :=
    isSumOfPositivePowers_of_cert [196, 173, 127, 104, 11] rfl (by decide) rfl
  have hC9 : IsSumOfPositivePowers 11 9 nC :=
    isSumOfPositivePowers_of_cert [199, 153, 128, 121, 100, 98, 59, 14, 3] rfl (by decide) (by decide)
  have hD3 : IsSumOfPositivePowers 11 3 nD :=
    isSumOfPositivePowers_of_cert [625, 213, 76] rfl (by decide) rfl
  have hD11 : IsSumOfPositivePowers 11 11 nD :=
    isSumOfPositivePowers_of_cert
      [577, 559, 532, 515, 368, 216, 158, 138, 102, 48, 11] rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA7 hA8 1 (by decide)
  simp only [one_mul] at h1
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB6 hB8
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC5 hC9
  have h4 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h3 hD3 hD11
  refine ⟨hsplit, ⟨nA + nB + nC + nD, h4⟩, ⟨249 ^ 11 * (nA + nB + nC + nD), ?_⟩⟩
  intro u hlo hhi
  exact isSumOfPositivePowers_window_amplify (c := 249) (r := 15) (d := 21)
    (by decide) (by decide) hsplit (fun w hw1 hw2 => h4 w hw1 (by omega)) u hlo (by omega)

/-- First explicit `G(1, 11) ≤ s + 21` bound for any `1 ≤ s ≤ 308` with `G(11) ≤ s`. -/
theorem eleventh_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 308)
    (hG : WaringAsymptoticBound 11 s) :
    ExactPositiveWaringAsymptoticBound 11 (s + 21) := by
  obtain ⟨hsplit, ⟨nBase, hwin⟩, _⟩ := eleventh_power_universal_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 249) (r := 15) (d := 21) (by decide) (by decide) hs (by omega) hG hsplit
    (fun w hw1 hw2 => hwin w hw1 (by omega))

/-- First explicit `G(1, 11) ≤ 84` bound (via Brüdern–Wooley `G(11) ≤ 63`). -/
theorem eleventh_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 11 63) :
    ExactPositiveWaringAsymptoticBound 11 84 :=
  eleventh_power_exact_waring_bound (by decide) (by decide) hBW

/-- Unconditional `[42, 815]` twelfth-power anchor (`d = 42`) constructed from
`4 * {8, 9} + {6, 11} + {4, 14}` amplified by `1051^12`. -/
theorem twelfth_power_universal_anchor :
    IsSumOfPositivePowers 12 19 (1051 ^ 12) ∧
    (∃ nBase : ℕ, ∀ u : ℕ, 42 ≤ u → u ≤ 61 → IsSumOfPositivePowers 12 u nBase) ∧
    (∃ nStar : ℕ, ∀ u : ℕ, 42 ≤ u → u ≤ 815 → IsSumOfPositivePowers 12 u nStar) := by
  have hsplit : IsSumOfPositivePowers 12 19 (1051 ^ 12) :=
    isSumOfPositivePowers_of_cert
      [942, 936, 932, 910, 806, 758, 646, 636, 588, 572, 504, 436, 426, 250, 208, 120, 62, 42, 27]
      rfl (by decide) (by decide)
  let nA := (([61, 41, 37, 34, 34, 33, 32, 12] : List ℕ).map (fun x => x ^ 12)).sum
  let nB := (([674, 627, 535, 350, 251, 35] : List ℕ).map (fun x => x ^ 12)).sum
  let nC := (([247, 169, 117, 7] : List ℕ).map (fun x => x ^ 12)).sum
  have hA8 : IsSumOfPositivePowers 12 8 nA :=
    isSumOfPositivePowers_of_cert [61, 41, 37, 34, 34, 33, 32, 12] rfl (by decide) rfl
  have hA9 : IsSumOfPositivePowers 12 9 nA :=
    isSumOfPositivePowers_of_cert [58, 56, 47, 45, 44, 44, 27, 26, 9] rfl (by decide) (by decide)
  have hB6 : IsSumOfPositivePowers 12 6 nB :=
    isSumOfPositivePowers_of_cert [674, 627, 535, 350, 251, 35] rfl (by decide) rfl
  have hB11 : IsSumOfPositivePowers 12 11 nB :=
    isSumOfPositivePowers_of_cert
      [678, 611, 552, 454, 390, 325, 278, 260, 156, 81, 69] rfl (by decide) (by decide)
  have hC4 : IsSumOfPositivePowers 12 4 nC :=
    isSumOfPositivePowers_of_cert [247, 169, 117, 7] rfl (by decide) rfl
  have hC14 : IsSumOfPositivePowers 12 14 nC :=
    isSumOfPositivePowers_of_cert
      [242, 210, 194, 172, 170, 158, 140, 128, 105, 86, 53, 49, 17, 10] rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA8 hA9 4 (by decide)
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB6 hB11
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC4 hC14
  refine ⟨hsplit, ⟨4 * nA + nB + nC, h3⟩, ⟨1051 ^ 12 * (4 * nA + nB + nC), ?_⟩⟩
  intro u hlo hhi
  exact isSumOfPositivePowers_window_amplify (c := 1051) (r := 19) (d := 42)
    (by decide) (by decide) hsplit (fun w hw1 hw2 => h3 w hw1 (by omega)) u hlo (by omega)

/-- First explicit `G(1, 12) ≤ s + 42` bound for any `1 ≤ s ≤ 774` with `G(12) ≤ s`. -/
theorem twelfth_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 774)
    (hG : WaringAsymptoticBound 12 s) :
    ExactPositiveWaringAsymptoticBound 12 (s + 42) := by
  obtain ⟨hsplit, ⟨nBase, hwin⟩, _⟩ := twelfth_power_universal_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 1051) (r := 19) (d := 42) (by decide) (by decide) hs (by omega) hG hsplit
    (fun w hw1 hw2 => hwin w hw1 (by omega))

/-- First explicit `G(1, 12) ≤ 114` bound (via Brüdern–Wooley `G(12) ≤ 72`). -/
theorem twelfth_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 12 72) :
    ExactPositiveWaringAsymptoticBound 12 114 :=
  twelfth_power_exact_waring_bound (by decide) (by decide) hBW

/-- Unconditional `[52, 1111]` thirteenth-power anchor (`d = 52`) constructed from
`5 * {8, 9} + {7, 13} + {5, 15}` amplified by `274^13`. -/
theorem thirteenth_power_universal_anchor :
    IsSumOfPositivePowers 13 21 (274 ^ 13) ∧
    (∃ nBase : ℕ, ∀ u : ℕ, 52 ≤ u → u ≤ 73 → IsSumOfPositivePowers 13 u nBase) ∧
    (∃ nStar : ℕ, ∀ u : ℕ, 52 ≤ u → u ≤ 1111 → IsSumOfPositivePowers 13 u nStar) := by
  have hsplit : IsSumOfPositivePowers 13 21 (274 ^ 13) :=
    isSumOfPositivePowers_of_cert
      [259, 247, 235, 210, 210, 208, 205, 180, 175, 162, 157, 150, 149, 106, 100, 80, 58, 45, 26, 26, 16]
      rfl (by decide) (by decide)
  let nA := (([72, 64, 64, 58, 45, 40, 24, 18] : List ℕ).map (fun x => x ^ 13)).sum
  let nB := (([63, 57, 55, 32, 20, 10, 4] : List ℕ).map (fun x => x ^ 13)).sum
  let nC := (([566, 345, 325, 269, 210] : List ℕ).map (fun x => x ^ 13)).sum
  have hA8 : IsSumOfPositivePowers 13 8 nA :=
    isSumOfPositivePowers_of_cert [72, 64, 64, 58, 45, 40, 24, 18] rfl (by decide) rfl
  have hA9 : IsSumOfPositivePowers 13 9 nA :=
    isSumOfPositivePowers_of_cert [73, 65, 53, 52, 43, 32, 29, 23, 15] rfl (by decide) (by decide)
  have hB7 : IsSumOfPositivePowers 13 7 nB :=
    isSumOfPositivePowers_of_cert [63, 57, 55, 32, 20, 10, 4] rfl (by decide) rfl
  have hB13 : IsSumOfPositivePowers 13 13 nB :=
    isSumOfPositivePowers_of_cert [64, 56, 28, 22, 22, 19, 8, 8, 3, 3, 3, 3, 2] rfl (by decide) (by decide)
  have hC5 : IsSumOfPositivePowers 13 5 nC :=
    isSumOfPositivePowers_of_cert [566, 345, 325, 269, 210] rfl (by decide) rfl
  have hC15 : IsSumOfPositivePowers 13 15 nC :=
    isSumOfPositivePowers_of_cert
      [522, 512, 498, 497, 383, 330, 315, 270, 218, 197, 185, 180, 160, 119, 59] rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA8 hA9 5 (by decide)
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB7 hB13
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC5 hC15
  refine ⟨hsplit, ⟨5 * nA + nB + nC, h3⟩, ⟨274 ^ 13 * (5 * nA + nB + nC), ?_⟩⟩
  intro u hlo hhi
  exact isSumOfPositivePowers_window_amplify (c := 274) (r := 21) (d := 52)
    (by decide) (by decide) hsplit (fun w hw1 hw2 => h3 w hw1 (by omega)) u hlo (by omega)

/-- First explicit `G(1, 13) ≤ s + 52` bound for any `1 ≤ s ≤ 1060` with `G(13) ≤ s`. -/
theorem thirteenth_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 1060)
    (hG : WaringAsymptoticBound 13 s) :
    ExactPositiveWaringAsymptoticBound 13 (s + 52) := by
  obtain ⟨hsplit, ⟨nBase, hwin⟩, _⟩ := thirteenth_power_universal_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 274) (r := 21) (d := 52) (by decide) (by decide) hs (by omega) hG hsplit
    (fun w hw1 hw2 => hwin w hw1 (by omega))

/-- First explicit `G(1, 13) ≤ 133` bound (via Brüdern–Wooley `G(13) ≤ 81`). -/
theorem thirteenth_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 13 81) :
    ExactPositiveWaringAsymptoticBound 13 133 :=
  thirteenth_power_exact_waring_bound (by decide) (by decide) hBW

/-- Unconditional `[46, 1173]` fourteenth-power anchor (`d = 46`) constructed from
`3 * {9, 10} + {8, 12} + {7, 13} + {4, 18}` amplified by `112^14`. -/
theorem fourteenth_power_universal_anchor :
    IsSumOfPositivePowers 14 25 (112 ^ 14) ∧
    (∃ nBase : ℕ, ∀ u : ℕ, 46 ≤ u → u ≤ 73 → IsSumOfPositivePowers 14 u nBase) ∧
    (∃ nStar : ℕ, ∀ u : ℕ, 46 ≤ u → u ≤ 1173 → IsSumOfPositivePowers 14 u nStar) := by
  have hsplit : IsSumOfPositivePowers 14 25 (112 ^ 14) :=
    isSumOfPositivePowers_of_cert
      [100, 98, 98, 98, 96, 94, 89, 88, 88, 80, 80, 71, 70, 70, 62, 53, 49, 48, 48, 47, 37, 33, 27, 14, 6]
      rfl (by decide) (by decide)
  let nA := (([54, 43, 43, 36, 35, 34, 33, 26, 20] : List ℕ).map (fun x => x ^ 14)).sum
  let nB := (([118, 108, 96, 83, 69, 57, 49, 12] : List ℕ).map (fun x => x ^ 14)).sum
  let nC := (([88, 83, 83, 49, 40, 17, 3] : List ℕ).map (fun x => x ^ 14)).sum
  let nD := (([179, 155, 129, 56] : List ℕ).map (fun x => x ^ 14)).sum
  have hA9 : IsSumOfPositivePowers 14 9 nA :=
    isSumOfPositivePowers_of_cert [54, 43, 43, 36, 35, 34, 33, 26, 20] rfl (by decide) rfl
  have hA10 : IsSumOfPositivePowers 14 10 nA :=
    isSumOfPositivePowers_of_cert [51, 49, 48, 48, 30, 29, 22, 16, 14, 13] rfl (by decide) (by decide)
  have hB8 : IsSumOfPositivePowers 14 8 nB :=
    isSumOfPositivePowers_of_cert [118, 108, 96, 83, 69, 57, 49, 12] rfl (by decide) rfl
  have hB12 : IsSumOfPositivePowers 14 12 nB :=
    isSumOfPositivePowers_of_cert [120, 97, 90, 70, 60, 56, 50, 42, 35, 35, 33, 30] rfl (by decide) (by decide)
  have hC7 : IsSumOfPositivePowers 14 7 nC :=
    isSumOfPositivePowers_of_cert [88, 83, 83, 49, 40, 17, 3] rfl (by decide) rfl
  have hC13 : IsSumOfPositivePowers 14 13 nC :=
    isSumOfPositivePowers_of_cert [92, 65, 56, 55, 52, 52, 27, 22, 10, 10, 10, 5, 5] rfl (by decide) (by decide)
  have hD4 : IsSumOfPositivePowers 14 4 nD :=
    isSumOfPositivePowers_of_cert [179, 155, 129, 56] rfl (by decide) rfl
  have hD18 : IsSumOfPositivePowers 14 18 nD :=
    isSumOfPositivePowers_of_cert
      [178, 157, 140, 133, 126, 116, 109, 105, 103, 90, 90, 73, 71, 61, 42, 33, 29, 7] rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA9 hA10 3 (by decide)
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB8 hB12
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC7 hC13
  have h4 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h3 hD4 hD18
  refine ⟨hsplit, ⟨3 * nA + nB + nC + nD, h4⟩, ⟨112 ^ 14 * (3 * nA + nB + nC + nD), ?_⟩⟩
  intro u hlo hhi
  exact isSumOfPositivePowers_window_amplify (c := 112) (r := 25) (d := 46)
    (by decide) (by decide) hsplit (fun w hw1 hw2 => h4 w hw1 (by omega)) u hlo (by omega)

/-- First explicit `G(1, 14) ≤ s + 46` bound for any `1 ≤ s ≤ 1128` with `G(14) ≤ s`. -/
theorem fourteenth_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 1128)
    (hG : WaringAsymptoticBound 14 s) :
    ExactPositiveWaringAsymptoticBound 14 (s + 46) := by
  obtain ⟨hsplit, ⟨nBase, hwin⟩, _⟩ := fourteenth_power_universal_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 112) (r := 25) (d := 46) (by decide) (by decide) hs (by omega) hG hsplit
    (fun w hw1 hw2 => hwin w hw1 (by omega))

/-- First explicit `G(1, 14) ≤ 136` bound (via Brüdern–Wooley `G(14) ≤ 90`). -/
theorem fourteenth_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 14 90) :
    ExactPositiveWaringAsymptoticBound 14 136 :=
  fourteenth_power_exact_waring_bound (by decide) (by decide) hBW

/-- Unconditional `[46, 1314]` fifteenth-power anchor (`d = 46`) constructed from
`2 * {10, 11} + {10, 13} + {8, 14} + {6, 16} + {2, 24}` amplified by `197^15`. -/
theorem fifteenth_power_universal_anchor :
    IsSumOfPositivePowers 15 28 (197 ^ 15) ∧
    (∃ nBase : ℕ, ∀ u : ℕ, 46 ≤ u → u ≤ 89 → IsSumOfPositivePowers 15 u nBase) ∧
    (∃ nStar : ℕ, ∀ u : ℕ, 46 ≤ u → u ≤ 1314 → IsSumOfPositivePowers 15 u nStar) := by
  have hsplit : IsSumOfPositivePowers 15 28 (197 ^ 15) :=
    isSumOfPositivePowers_of_cert
      [185, 178, 170, 169, 166, 165, 155, 135, 127, 125, 122, 120, 120, 105, 99, 95, 95, 87, 76, 75, 68, 64, 41, 38, 36, 22, 19, 10]
      rfl (by decide) (by decide)
  let nA := (([142, 135, 131, 123, 108, 99, 77, 72, 39, 38] : List ℕ).map (fun x => x ^ 15)).sum
  let nB := (([67, 67, 64, 52, 41, 30, 27, 24, 20, 11] : List ℕ).map (fun x => x ^ 15)).sum
  let nC := (([112, 104, 84, 60, 56, 37, 8, 2] : List ℕ).map (fun x => x ^ 15)).sum
  let nD := (([140, 115, 115, 101, 69, 19] : List ℕ).map (fun x => x ^ 15)).sum
  let nE := (([121, 77] : List ℕ).map (fun x => x ^ 15)).sum
  have hA10 : IsSumOfPositivePowers 15 10 nA :=
    isSumOfPositivePowers_of_cert [142, 135, 131, 123, 108, 99, 77, 72, 39, 38] rfl (by decide) rfl
  have hA11 : IsSumOfPositivePowers 15 11 nA :=
    isSumOfPositivePowers_of_cert [141, 140, 124, 114, 110, 98, 95, 79, 32, 25, 6] rfl (by decide) (by decide)
  have hB10 : IsSumOfPositivePowers 15 10 nB :=
    isSumOfPositivePowers_of_cert [67, 67, 64, 52, 41, 30, 27, 24, 20, 11] rfl (by decide) rfl
  have hB13 : IsSumOfPositivePowers 15 13 nB :=
    isSumOfPositivePowers_of_cert [70, 62, 60, 57, 47, 32, 26, 15, 13, 7, 7, 4, 3] rfl (by decide) (by decide)
  have hC8 : IsSumOfPositivePowers 15 8 nC :=
    isSumOfPositivePowers_of_cert [112, 104, 84, 60, 56, 37, 8, 2] rfl (by decide) rfl
  have hC14 : IsSumOfPositivePowers 15 14 nC :=
    isSumOfPositivePowers_of_cert
      [106, 102, 101, 99, 97, 95, 91, 86, 83, 80, 78, 77, 63, 43] rfl (by decide) (by decide)
  have hD6 : IsSumOfPositivePowers 15 6 nD :=
    isSumOfPositivePowers_of_cert [140, 115, 115, 101, 69, 19] rfl (by decide) rfl
  have hD16 : IsSumOfPositivePowers 15 16 nD :=
    isSumOfPositivePowers_of_cert
      [136, 133, 90, 75, 65, 57, 51, 48, 47, 47, 44, 39, 34, 33, 10, 10] rfl (by decide) (by decide)
  have hE2 : IsSumOfPositivePowers 15 2 nE :=
    isSumOfPositivePowers_of_cert [121, 77] rfl (by decide) rfl
  have hE24 : IsSumOfPositivePowers 15 24 nE :=
    isSumOfPositivePowers_of_cert
      [115, 111, 107, 99, 98, 88, 79, 72, 71, 56, 56, 55, 55, 54, 45, 44, 41, 34, 27, 22, 18, 18, 17, 16]
      rfl (by decide) (by decide)
  have h1 := isSumOfPositivePowers_rep_unit_pair hA10 hA11 2 (by decide)
  have h2 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h1 hB10 hB13
  have h3 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h2 hC8 hC14
  have h4 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h3 hD6 hD16
  have h5 := isSumOfPositivePowers_interval_add_pair (by decide) (by decide) (by decide) h4 hE2 hE24
  refine ⟨hsplit, ⟨2 * nA + nB + nC + nD + nE, h5⟩, ⟨197 ^ 15 * (2 * nA + nB + nC + nD + nE), ?_⟩⟩
  intro u hlo hhi
  exact isSumOfPositivePowers_window_amplify (c := 197) (r := 28) (d := 46)
    (by decide) (by decide) hsplit (fun w hw1 hw2 => h5 w hw1 (by omega)) u hlo (by omega)

/-- First explicit `G(1, 15) ≤ s + 46` bound for any `1 ≤ s ≤ 1269` with `G(15) ≤ s`. -/
theorem fifteenth_power_exact_waring_bound {s : ℕ} (hs : 1 ≤ s) (hcap : s ≤ 1269)
    (hG : WaringAsymptoticBound 15 s) :
    ExactPositiveWaringAsymptoticBound 15 (s + 46) := by
  obtain ⟨hsplit, ⟨nBase, hwin⟩, _⟩ := fifteenth_power_universal_anchor
  exact exactPositiveWaringAsymptoticBound_of_short_window
    (c := 197) (r := 28) (d := 46) (by decide) (by decide) hs (by omega) hG hsplit
    (fun w hw1 hw2 => hwin w hw1 (by omega))

/-- First explicit `G(1, 15) ≤ 145` bound (via Brüdern–Wooley `G(15) ≤ 99`). -/
theorem fifteenth_power_exact_waring_bound_bruedern_wooley
    (hBW : WaringAsymptoticBound 15 99) :
    ExactPositiveWaringAsymptoticBound 15 145 :=
  fifteenth_power_exact_waring_bound (by decide) (by decide) hBW

end TruthMines.WaringFifthAndHigherPowers
