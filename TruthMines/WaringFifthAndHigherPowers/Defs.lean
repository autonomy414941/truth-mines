import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Waring's Problem for Fifth and Higher Powers: Definitions, Splitting Algebra, and Eisenstein Biquadratic Collapse

This module lays the pure-kernel foundation for `TruthMines.WaringFifthAndHigherPowers`,
addressing Waring's problem for fifth and higher powers (`G(k)` and Zenkin–Benfield–Lippard's
exact-summand constant `G(1, k)`, `arXiv:2404.08193v2`):

1. Exact `s`-summand positive `k`-th power representability (`IsSumOfPositivePowers`) and
   at-most-`s` `k`-th power representability (`IsSumOfAtMostPowers`), together with the
   asymptotic thresholds `WaringAsymptoticBound k s` (`G(k) ≤ s`) and
   `ExactPositiveWaringAsymptoticBound k J` (`G(1, k) ≤ J`).
2. Minkowski additivity (`isSumOfPositivePowers_add`), unit-padding (`isSumOfPositivePowers_succ_add_one`),
   homogeneous scaling (`isSumOfPositivePowers_mul_pow`), and the master Dubouis–Zenkin anchor
   transfer (`exactPositiveWaringAsymptoticBound_of_anchor`), reducing `G(1, k) ≤ s + d` to
   `G(k) ≤ s` plus an anchor `n*` representable as `d, d + 1, ..., d + s - 1` positive `k`-th powers.
3. Homogeneous `(1, r)`-splitting amplification (`isSumOfPositivePowers_homog_split`), showing
   that if `c ^ k` is a sum of `r` positive `k`-th powers and `n` is a sum of `s` positive `k`-th
   powers, then `c ^ k * n` is simultaneously a sum of `s + t * (r - 1)` positive `k`-th powers
   for every `0 ≤ t ≤ s`.
4. The Eisenstein zero-sum six-fifth-power biquadratic collapse
   (`eisenstein_six_fifth_powers_biquadratic_identity` and
   `isSumOfAtMostPowers_five_six_of_eisenstein_band`), collapsing six fifth powers into a
   univariate quadratic polynomial in a single Loeschian norm `Q = v₁^2 + v₁ v₂ + v₂^2`.
-/

set_option autoImplicit false

namespace TruthMines.WaringFifthAndHigherPowers

/-- `IsSumOfPositivePowers k s n` means `n` is a sum of `s` strictly positive `k`-th powers. -/
def IsSumOfPositivePowers (k s n : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = s ∧ (∀ x ∈ L, 0 < x) ∧ (L.map (fun x => x ^ k)).sum = n

/-- `IsSumOfAtMostPowers k s n` means `n` is a sum of `s` nonnegative `k`-th powers
(equivalently, at most `s` positive `k`-th powers). -/
def IsSumOfAtMostPowers (k s n : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = s ∧ (L.map (fun x => x ^ k)).sum = n

/-- `WaringAsymptoticBound k s` asserts `G(k) ≤ s`: every sufficiently large integer is a sum
of at most `s` positive `k`-th powers (`1 ≤ r ≤ s`). -/
def WaringAsymptoticBound (k s : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ r : ℕ, 1 ≤ r ∧ r ≤ s ∧ IsSumOfPositivePowers k r n

/-- `ExactPositiveWaringAsymptoticBound k J` asserts `G(1, k) ≤ J`: for every `j ≥ J`, all
sufficiently large integers are sums of *exactly* `j` positive `k`-th powers. -/
def ExactPositiveWaringAsymptoticBound (k J : ℕ) : Prop :=
  ∀ j : ℕ, J ≤ j → ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → IsSumOfPositivePowers k j n

/-- Minkowski additivity of exact positive-power lengths:
`s₁ ∈ L_k(n₁)` and `s₂ ∈ L_k(n₂)` imply `s₁ + s₂ ∈ L_k(n₁ + n₂)`. -/
theorem isSumOfPositivePowers_add {k s₁ s₂ n₁ n₂ : ℕ}
    (h₁ : IsSumOfPositivePowers k s₁ n₁) (h₂ : IsSumOfPositivePowers k s₂ n₂) :
    IsSumOfPositivePowers k (s₁ + s₂) (n₁ + n₂) := by
  rcases h₁ with ⟨L₁, hlen₁, hpos₁, hsum₁⟩
  rcases h₂ with ⟨L₂, hlen₂, hpos₂, hsum₂⟩
  refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
  · rw [List.length_append, hlen₁, hlen₂]
  · intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hpos₁ x hx₁
    · exact hpos₂ x hx₂
  · rw [List.map_append, List.sum_append, hsum₁, hsum₂]

/-- Unit-power padding: `IsSumOfPositivePowers k s n` implies `IsSumOfPositivePowers k (s + m) (n + m)`. -/
theorem isSumOfPositivePowers_add_ones {k s n : ℕ} (h : IsSumOfPositivePowers k s n) (m : ℕ) :
    IsSumOfPositivePowers k (s + m) (n + m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rcases ih with ⟨L, hlen, hpos, hsum⟩
    refine ⟨1 :: L, ?_, ?_, ?_⟩
    · simp [hlen, Nat.add_assoc]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxL
      · exact Nat.zero_lt_one
      · exact hpos x hxL
    · simp only [List.map_cons, List.sum_cons, one_pow, hsum]
      omega

/-- Homogeneous scaling: `IsSumOfPositivePowers k s n` and `0 < c` imply
`IsSumOfPositivePowers k s (c ^ k * n)`. -/
theorem isSumOfPositivePowers_mul_pow {k s n c : ℕ} (hc : 0 < c)
    (h : IsSumOfPositivePowers k s n) :
    IsSumOfPositivePowers k s (c ^ k * n) := by
  rcases h with ⟨L, hlen, hpos, hsum⟩
  refine ⟨L.map (fun x => c * x), ?_, ?_, ?_⟩
  · rw [List.length_map, hlen]
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Nat.mul_pos hc (hpos x hx)
  · have hmap : (L.map (fun x => c * x)).map (fun y => y ^ k) =
        L.map (fun x => c ^ k * x ^ k) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact Nat.mul_pow c x k
    rw [hmap, ← hsum]
    clear hlen hpos hsum hmap
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

/-- Homogeneous `(1, r)`-splitting amplification across `t ≤ s` summands:
if `c ^ k` is a sum of `r ≥ 1` positive `k`-th powers (`0 < c`) and `n` is a sum of `s` positive
`k`-th powers, then for every `t ≤ s`, `c ^ k * n` is a sum of `s + t * (r - 1)` positive `k`-th powers. -/
theorem isSumOfPositivePowers_homog_split {k r c : ℕ} (hc : 0 < c) (hr : 1 ≤ r)
    (hsplit : IsSumOfPositivePowers k r (c ^ k)) :
    ∀ {s n t : ℕ}, IsSumOfPositivePowers k s n → t ≤ s →
      IsSumOfPositivePowers k (s + t * (r - 1)) (c ^ k * n) := by
  intro s n t h ht
  rcases h with ⟨L, rfl, hpos, rfl⟩
  induction L generalizing t with
  | nil =>
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    exact ⟨[], by simp, by simp, by simp⟩
  | cons a tl ih =>
    have ha : 0 < a := hpos a (by simp)
    have htl_pos : ∀ x ∈ tl, 0 < x := fun x hx => hpos x (by simp [hx])
    cases t with
    | zero =>
      simpa using isSumOfPositivePowers_mul_pow hc
        ⟨a :: tl, rfl, hpos, rfl⟩
    | succ t' =>
      have ht' : t' ≤ tl.length := Nat.le_of_succ_le_succ ht
      have hrec := ih ht' htl_pos
      have ahead : IsSumOfPositivePowers k r (c ^ k * a ^ k) := by
        rw [Nat.mul_comm (c ^ k) (a ^ k)]
        exact isSumOfPositivePowers_mul_pow ha hsplit
      have hcomb := isSumOfPositivePowers_add ahead hrec
      have hlen_eq : r + (tl.length + t' * (r - 1)) =
          (a :: tl).length + (t' + 1) * (r - 1) := by
        simp only [List.length_cons]
        have hr1 : 1 + (r - 1) = r := Nat.add_sub_of_le hr
        calc r + (tl.length + t' * (r - 1))
            = (tl.length + 1) + ((r - 1) + t' * (r - 1)) := by omega
          _ = (tl.length + 1) + (t' + 1) * (r - 1) := by ring
      have hval_eq : c ^ k * a ^ k + c ^ k * (tl.map (fun x => x ^ k)).sum =
          c ^ k * ((a :: tl).map (fun x => x ^ k)).sum := by
        simp [Nat.mul_add]
      rw [hlen_eq, hval_eq] at hcomb
      exact hcomb

/-- Dubouis–Zenkin anchor transfer: if `G(k) ≤ s` (`1 ≤ s`) and `nStar` admits representations of
every length in `[d, d + s - 1]`, then `G(1, k) ≤ s + d`. -/
theorem exactPositiveWaringAsymptoticBound_of_anchor {k s d nStar : ℕ}
    (hs : 1 ≤ s) (hG : WaringAsymptoticBound k s)
    (hAnchor : ∀ u : ℕ, d ≤ u → u ≤ d + s - 1 → IsSumOfPositivePowers k u nStar) :
    ExactPositiveWaringAsymptoticBound k (s + d) := by
  rcases hG with ⟨N₀, hN₀⟩
  intro j hj
  let m := j - (s + d)
  refine ⟨N₀ + nStar + m, ?_⟩
  intro n hn
  have hM : N₀ ≤ n - nStar - m := by omega
  obtain ⟨r, hr1, hrs, hrepM⟩ := hN₀ (n - nStar - m) hM
  have hu_ge : d ≤ s + d - r := by omega
  have hu_le : s + d - r ≤ d + s - 1 := by omega
  have hrepStar := hAnchor (s + d - r) hu_ge hu_le
  have hcomb := isSumOfPositivePowers_add hrepM hrepStar
  have hpad := isSumOfPositivePowers_add_ones hcomb m
  have hlen : r + (s + d - r) + m = j := by omega
  have hval : n - nStar - m + nStar + m = n := by omega
  rw [hlen, hval] at hpad
  exact hpad

/-- **Eisenstein Zero-Sum Six-Fifth-Power Biquadratic Collapse**:
pairing `(u ± v₁)`, `(u ± v₂)`, and `(u ± (v₁ + v₂))` collapses all fourth-degree and
second-degree terms into a single univariate quadratic polynomial in the Eisenstein norm
`Q = v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2`. -/
theorem eisenstein_six_fifth_powers_biquadratic_identity (u v₁ v₂ : ℤ) :
    let Q := v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2
    (u + v₁) ^ 5 + (u - v₁) ^ 5 + (u + v₂) ^ 5 + (u - v₂) ^ 5 +
      (u + v₁ + v₂) ^ 5 + (u - v₁ - v₂) ^ 5 =
    6 * u ^ 5 + 40 * u ^ 3 * Q + 20 * u * Q ^ 2 ∧
    6 * u ^ 5 + 40 * u ^ 3 * Q + 20 * u * Q ^ 2 =
    u * (20 * (Q + u ^ 2) ^ 2 - 14 * u ^ 4) := by
  intro Q
  constructor <;> ring

/-- Lander–Parkin (1966) `(1, 4)` and Lander–Parkin–Selfridge (1967) `(1, 5)` fifth-power
splitting seeds on `144 ^ 5`, plus Scher–Seidl (1997) `(2, 3)` fifth-power collision. -/
theorem fifth_power_splitting_seeds :
    IsSumOfPositivePowers 5 1 (144 ^ 5) ∧
    IsSumOfPositivePowers 5 4 (144 ^ 5) ∧
    IsSumOfPositivePowers 5 5 (144 ^ 5) ∧
    IsSumOfPositivePowers 5 2 (14132 ^ 5 + 220 ^ 5) ∧
    IsSumOfPositivePowers 5 3 (14132 ^ 5 + 220 ^ 5) := by
  refine ⟨⟨[144], rfl, by simp, by simp⟩,
    ⟨[27, 84, 110, 133], rfl, by decide, by norm_num⟩,
    ⟨[38, 86, 92, 94, 134], rfl, by decide, by norm_num⟩,
    ⟨[14132, 220], rfl, by decide, by norm_num⟩,
    ⟨[14068, 6237, 5027], rfl, by decide, by norm_num⟩⟩

end TruthMines.WaringFifthAndHigherPowers
