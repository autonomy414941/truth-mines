/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TruthMines.Results.MixedInhomogeneousLittlewood.ParityContinuedFractions

open TruthMines.Core.Geometry.UnitCircleDistance

attribute [local simp] distInt_nonneg distInt_int_cast distInt_neg

/-!
# Negative Resolution and Sharp `1/4` Supremum for the Mixed Inhomogeneous Littlewood Conjecture

Resolves **Conjecture 3.1** of Sam Chow and Owen Jones, *A note on the `p`-adic inhomogeneous
Littlewood conjecture* (`arXiv:2610.15809v1`, October 11, 2026, Section 3.2) in the negative and
determines the **exact optimal supremum `1 / 4`** for the mixed inhomogeneous Littlewood quantity:

1. **Parity-Dividing Continued-Fraction Construction (`qPair`, `dividingPQ`, `dividingSeq`,
   `shiftedPQ`, `shiftedTheta`)**:
   For any monotone parameter sequence `β : ℕ → ℕ` (`∀ m, 1 ≤ β m`) and multiplier sequence
   `c : ℕ → ℕ` (`∀ m, 1 ≤ c m`), constructs `[0; a₀, a₁, a₂, ...]` with `a₀ = 2 β₀ + 1`,
   `a_{2m+1} = 2 β_{m+1}`, `a_{2m+2} = 2 β_{m+1} c_m q_{2m+1}`, and dividing sequence
   `d_ℓ = q_{2ℓ+1}` (`d_ℓ ∣ d_{ℓ+1}`), together with the closed-form level-shift partial quotients
   `b_ℓ` and exact alternating error law for `θ_{ℓ+1} = p_{2ℓ+1} - q_{2ℓ+1} α`.
2. **Disproof of Chow–Jones Conjecture 3.1 Across All Integer Shifts and Uncountably Many
   Non-Badly-Approximable Irrationals (`chow_jones_conjecture_3_1_false_all_shifts`,
   `chow_jones_conjecture_3_1_false_mathlib_primitives`,
   `chow_jones_conjecture_3_1_false_unit_dividing_primitives`,
   `uncountable_counterexamples_injective`)**:
   Disproves Conjecture 3.1 for **every** integer shift `n₀ ∈ ℤ` (via `γ = n₀ α + 1/2`), stated
   both in domain vocabulary and purely in Mathlib primitives (`Irrational`, `StrictMono`, `sInf`,
   `Filter.liminf`, `Filter.atTop`) under both `d₀ > 1` and `d₀ = 1` conventions, and embeds
   `ℕ → Bool` injectively into distinct non-badly-approximable counterexample irrationals.
3. **Exact `(2B - 1) / (8B)` Spectrum and Sharp `1 / 4` Supremum
   (`constant_param_exact_liminf`, `optimal_counterexample_exact_one_fourth`,
   `mixed_inhomogeneous_sharp_supremum_one_fourth`)**:
   Proves that constant-parameter families `β_m = B` (`c_m = 1`) attain exact liminf
   `(2B - 1) / (8B)`, while the growing-parameter family `β_m = m + 1` (`c_m = 1`) attains exact
   one-sided and two-sided liminf `1 / 4`, matching the universal Khintchine–Minkowski `1 / 4`
   upper bound proved in `Basic.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MixedInhomogeneousLittlewood

open Finset Filter

/-! ## Section 1: Filter `liminf` and Shift-Transfer Preliminaries -/

theorem liminf_atTop_le_of_forall_pos {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) {U : ℝ}
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n < U + ε) :
    Filter.liminf f Filter.atTop ≤ U := by
  rw [Filter.liminf_eq]
  have hne : { a : ℝ | ∀ᶠ n in Filter.atTop, a ≤ f n }.Nonempty :=
    ⟨0, Set.mem_ofPred.mpr (Filter.Eventually.of_forall hf0)⟩
  apply csSup_le hne
  intro a ha
  simp only [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
  rcases ha with ⟨N, hN⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hnN, hfn⟩ := hfreq ((a - U) / 2) (by linarith) N
  have han : a ≤ f n := hN n hnN
  linarith

theorem le_liminf_atTop_of_forall_pos {f : ℕ → ℝ} {B_up : ℝ}
    (hbdd_wit : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ≤ B_up) {L : ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → L - ε ≤ f n) :
    L ≤ Filter.liminf f Filter.atTop := by
  rw [Filter.liminf_eq]
  have hbdd : BddAbove { a : ℝ | ∀ᶠ n in Filter.atTop, a ≤ f n } := by
    refine ⟨B_up, ?_⟩
    intro a ha
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
    rcases ha with ⟨N, hN⟩
    obtain ⟨n, hnN, hfn⟩ := hbdd_wit N
    exact le_trans (hN n hnN) hfn
  by_contra hlt
  push Not at hlt
  let S := { a : ℝ | ∀ᶠ n in Filter.atTop, a ≤ f n }
  let ε : ℝ := (L - sSup S) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := hev ε hε
  have hmem : L - ε ∈ S := Set.mem_ofPred.mpr (Filter.eventually_atTop.mpr ⟨N, hN⟩)
  have hle : L - ε ≤ sSup S := le_csSup hbdd hmem
  dsimp [ε] at hle
  linarith

theorem liminf_intNatAbs_le_of_forall_pos {f : ℤ → ℝ} (hf0 : ∀ n, 0 ≤ f n) {U : ℝ}
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℤ, N ≤ n.natAbs ∧ f n < U + ε) :
    Filter.liminf f (Filter.comap Int.natAbs Filter.atTop) ≤ U := by
  rw [Filter.liminf_eq]
  have hne : { a : ℝ | ∀ᶠ n in Filter.comap Int.natAbs Filter.atTop, a ≤ f n }.Nonempty :=
    ⟨0, Set.mem_ofPred.mpr (Filter.Eventually.of_forall hf0)⟩
  apply csSup_le hne
  intro a ha
  simp only [Set.mem_ofPred_eq, Filter.eventually_comap, Filter.eventually_atTop] at ha
  rcases ha with ⟨N, hN⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hnN, hfn⟩ := hfreq ((a - U) / 2) (by linarith) N
  have han : a ≤ f n := hN n.natAbs hnN n rfl
  linarith

theorem le_liminf_intNatAbs_of_forall_pos {f : ℤ → ℝ} {B_up : ℝ}
    (hbdd_wit : ∀ N : ℕ, ∃ n : ℤ, N ≤ n.natAbs ∧ f n ≤ B_up) {L : ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → L - ε ≤ f n) :
    L ≤ Filter.liminf f (Filter.comap Int.natAbs Filter.atTop) := by
  rw [Filter.liminf_eq]
  let F : Filter ℤ := Filter.comap Int.natAbs Filter.atTop
  have hbdd : BddAbove { a : ℝ | ∀ᶠ n in F, a ≤ f n } := by
    refine ⟨B_up, ?_⟩
    intro a ha
    simp only [F, Set.mem_ofPred_eq, Filter.eventually_comap, Filter.eventually_atTop] at ha
    rcases ha with ⟨N, hN⟩
    obtain ⟨n, hnN, hfn⟩ := hbdd_wit N
    exact le_trans (hN n.natAbs hnN n rfl) hfn
  by_contra hlt
  push Not at hlt
  let S := { a : ℝ | ∀ᶠ n in F, a ≤ f n }
  let ε : ℝ := (L - sSup S) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := hev ε hε
  have hmem : L - ε ∈ S := by
    simp only [S, F, Set.mem_ofPred_eq, Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨N, ?_⟩
    intro k hk n rfl
    exact hN n hk
  have hle : L - ε ≤ sSup S := le_csSup hbdd hmem
  dsimp [ε] at hle
  linarith

/-- Transfer of homogeneous-centered product bounds `G(n - n₀)` to shifted product bounds `F(n)`
at target `γ = n₀ * α + 1 / 2`. -/
theorem shift_product_bounds (d : ℕ → ℕ) (α : ℝ) (n₀ n : ℤ) (hneq : n ≠ n₀) :
    let m : ℤ := n - n₀
    let G : ℝ := |(m : ℝ)| * pseudoAbs d m * distInt ((m : ℝ) * α - 1 / 2)
    let F : ℝ := |(n : ℝ)| * pseudoAbs d (n - n₀) *
      distInt ((n : ℝ) * α - ((n₀ : ℝ) * α + 1 / 2))
    (∀ L : ℝ, 0 ≤ L → L ≤ G → L - L * |(n₀ : ℝ)| / |(m : ℝ)| ≤ F) ∧
      (∀ U : ℝ, 0 ≤ U → G ≤ U → F ≤ U + U * |(n₀ : ℝ)| / |(m : ℝ)|) := by
  intro m G F
  have hm_ne : m ≠ 0 := sub_ne_zero.mpr hneq
  have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm_ne)
  have harg : (n : ℝ) * α - ((n₀ : ℝ) * α + 1 / 2) = (m : ℝ) * α - 1 / 2 := by
    dsimp [m]; push_cast; ring
  have hmul_eq : |(m : ℝ)| * F = |(n : ℝ)| * G := by
    dsimp only [F, G]
    rw [harg]
    change |(m : ℝ)| * (|(n : ℝ)| * pseudoAbs d m * distInt ((m : ℝ) * α - 1 / 2)) =
      |(n : ℝ)| * (|(m : ℝ)| * pseudoAbs d m * distInt ((m : ℝ) * α - 1 / 2))
    ring
  have hn_eq : (n : ℝ) = (m : ℝ) + (n₀ : ℝ) := by dsimp [m]; push_cast; ring
  have habs_upper : |(n : ℝ)| ≤ |(m : ℝ)| + |(n₀ : ℝ)| := by
    rw [hn_eq]; exact abs_add_le (m : ℝ) (n₀ : ℝ)
  have habs_lower : |(m : ℝ)| - |(n₀ : ℝ)| ≤ |(n : ℝ)| := by
    have : |(m : ℝ)| ≤ |(n : ℝ)| + |(n₀ : ℝ)| := by
      have hm_eq : (m : ℝ) = (n : ℝ) + (-(n₀ : ℝ)) := by linarith
      calc
        |(m : ℝ)| = |(n : ℝ) + (-(n₀ : ℝ))| := by rw [hm_eq]
        _ ≤ |(n : ℝ)| + |-(n₀ : ℝ)| := abs_add_le _ _
        _ = |(n : ℝ)| + |(n₀ : ℝ)| := by rw [abs_neg]
    linarith
  have hn_nn : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
  constructor
  · intro L hL0 hLG
    have h1 : |(m : ℝ)| * (L - L * |(n₀ : ℝ)| / |(m : ℝ)|) ≤ |(m : ℝ)| * F := by
      have hlhs : |(m : ℝ)| * (L - L * |(n₀ : ℝ)| / |(m : ℝ)|) =
          (|(m : ℝ)| - |(n₀ : ℝ)|) * L := by
        field_simp [ne_of_gt hm_pos]
      rw [hlhs, hmul_eq]
      calc
        (|(m : ℝ)| - |(n₀ : ℝ)|) * L ≤ |(n : ℝ)| * L :=
          mul_le_mul_of_nonneg_right habs_lower hL0
        _ ≤ |(n : ℝ)| * G := mul_le_mul_of_nonneg_left hLG hn_nn
    exact le_of_mul_le_mul_left h1 hm_pos
  · intro U hU0 hGU
    have h1 : |(m : ℝ)| * F ≤ |(m : ℝ)| * (U + U * |(n₀ : ℝ)| / |(m : ℝ)|) := by
      have hrhs : |(m : ℝ)| * (U + U * |(n₀ : ℝ)| / |(m : ℝ)|) =
          (|(m : ℝ)| + |(n₀ : ℝ)|) * U := by
        field_simp [ne_of_gt hm_pos]
      rw [hrhs, hmul_eq]
      calc
        |(n : ℝ)| * G ≤ |(n : ℝ)| * U := mul_le_mul_of_nonneg_left hGU hn_nn
        _ ≤ (|(m : ℝ)| + |(n₀ : ℝ)|) * U := mul_le_mul_of_nonneg_right habs_upper hU0
    exact le_of_mul_le_mul_left h1 hm_pos

/-! ## Section 2: Parity-Dividing Continued Fractions and Level-Shift Alternating Error Law -/

/-- Simultaneous pair `(q_{2m}, q_{2m+1})` of consecutive even- and odd-indexed convergent
denominators for the parity-dividing continued fraction parameterized by `β, c : ℕ → ℕ`. -/
def qPair (β c : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 2 * β 0 + 1)
  | m + 1 =>
    let p := qPair β c m
    let aOdd := 2 * β (m + 1)
    let qNextEven := aOdd * p.2 + p.1
    let aEven := 2 * β (m + 1) * c m * p.2
    let qNextOdd := aEven * qNextEven + p.2
    (qNextEven, qNextOdd)

/-- Partial quotients `a = [0; a₀, a₁, a₂, ...]` of the parity-dividing continued fraction:
`a₀ = 2 β₀ + 1`, `a_{2m+1} = 2 β_{m+1}`, and `a_{2m+2} = 2 β_{m+1} c_m q_{2m+1}`. -/
def dividingPQ (β c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2 * β 0 + 1
  | k + 1 =>
    if k % 2 = 0 then
      2 * β (k / 2 + 1)
    else
      2 * β (k / 2 + 1) * c (k / 2) * (qPair β c (k / 2)).2

/-- Associated dividing sequence `d_ℓ = q_{2ℓ+1}` of odd-indexed convergent denominators. -/
def dividingSeq (β c : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  (qPair β c ℓ).2

/-- Irrational value `α(β, c) = [0; a₀, a₁, a₂, ...]`. -/
noncomputable def dividingAlpha (β c : ℕ → ℕ) : ℝ :=
  cfVal (dividingPQ β c)

@[simp]
theorem dividingPQ_zero (β c : ℕ → ℕ) : dividingPQ β c 0 = 2 * β 0 + 1 := rfl

@[simp]
theorem dividingPQ_two_mul_add_one (β c : ℕ → ℕ) (m : ℕ) :
    dividingPQ β c (2 * m + 1) = 2 * β (m + 1) := by
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [dividingPQ, hmod, hdiv]

@[simp]
theorem dividingPQ_two_mul_add_two (β c : ℕ → ℕ) (m : ℕ) :
    dividingPQ β c (2 * m + 2) = 2 * β (m + 1) * c m * dividingSeq β c m := by
  change dividingPQ β c ((2 * m + 1) + 1) = _
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [dividingPQ, dividingSeq, hmod, hdiv]

theorem cfQ_dividingPQ_pair (β c : ℕ → ℕ) :
    ∀ m : ℕ,
      cfQ (dividingPQ β c) (2 * m) = ((qPair β c m).1 : ℤ) ∧
        cfQ (dividingPQ β c) (2 * m + 1) = ((qPair β c m).2 : ℤ)
  | 0 => by simp [cfQ, qPair, dividingPQ]
  | m + 1 => by
    obtain ⟨ihE, ihO⟩ := cfQ_dividingPQ_pair β c m
    have h1 : 2 * (m + 1) = (2 * m) + 2 := by ring
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    constructor
    · rw [h1]
      simp only [cfQ, dividingPQ_two_mul_add_one, ihO, ihE, qPair]
      push_cast
      ring
    · have hqNextE :
          cfQ (dividingPQ β c) (2 * m + 2) = ((qPair β c (m + 1)).1 : ℤ) := by
        simp only [cfQ, dividingPQ_two_mul_add_one, ihO, ihE, qPair]
        push_cast
        ring
      have hrec :
          cfQ (dividingPQ β c) (2 * (m + 1) + 1) =
            (dividingPQ β c (2 * m + 2) : ℤ) * cfQ (dividingPQ β c) (2 * m + 2) +
              cfQ (dividingPQ β c) (2 * m + 1) := by
        rw [h2]
        rfl
      rw [hrec, dividingPQ_two_mul_add_two, hqNextE, ihO]
      simp only [dividingSeq, qPair]
      push_cast
      ring

theorem cfQ_dividingPQ_odd (β c : ℕ → ℕ) (ℓ : ℕ) :
    cfQ (dividingPQ β c) (2 * ℓ + 1) = (dividingSeq β c ℓ : ℤ) :=
  (cfQ_dividingPQ_pair β c ℓ).2

theorem cfQ_dividingPQ_even (β c : ℕ → ℕ) (ℓ : ℕ) :
    cfQ (dividingPQ β c) (2 * ℓ) = ((qPair β c ℓ).1 : ℤ) :=
  (cfQ_dividingPQ_pair β c ℓ).1

theorem qPair_pos_and_bounds {β c : ℕ → ℕ} (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) :
    ∀ m : ℕ, 1 ≤ (qPair β c m).1 ∧ 3 ≤ (qPair β c m).2
  | 0 => by
    have h0 := hβ 0
    simp only [qPair]
    omega
  | m + 1 => by
    obtain ⟨hE, hO⟩ := qPair_pos_and_bounds hβ hc m
    have hbm := hβ (m + 1)
    simp only [qPair]
    have hNextE : 7 ≤ 2 * β (m + 1) * (qPair β c m).2 + (qPair β c m).1 := by nlinarith
    have hNextO :
        3 ≤ (2 * β (m + 1) * c m * (qPair β c m).2) *
          (2 * β (m + 1) * (qPair β c m).2 + (qPair β c m).1) + (qPair β c m).2 := by
      omega
    exact ⟨by omega, hNextO⟩

theorem three_le_dividingSeq {β c : ℕ → ℕ} (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) (ℓ : ℕ) :
    3 ≤ dividingSeq β c ℓ :=
  (qPair_pos_and_bounds hβ hc ℓ).2

theorem dividingSeq_succ_eq (β c : ℕ → ℕ) (ℓ : ℕ) :
    dividingSeq β c (ℓ + 1) =
      dividingSeq β c ℓ * (2 * β (ℓ + 1) * c ℓ * (qPair β c (ℓ + 1)).1 + 1) := by
  simp only [dividingSeq, qPair]
  ring

theorem isDividingSeq_dividingSeq {β c : ℕ → ℕ} (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) :
    IsDividingSeq (dividingSeq β c) := by
  refine ⟨fun ℓ => by have := three_le_dividingSeq hβ hc ℓ; omega, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun ℓ => ?_
    rw [dividingSeq_succ_eq]
    have hd_pos : 3 ≤ dividingSeq β c ℓ := three_le_dividingSeq hβ hc ℓ
    have hq_pos : 1 ≤ (qPair β c (ℓ + 1)).1 := (qPair_pos_and_bounds hβ hc (ℓ + 1)).1
    have hb1 : 1 ≤ β (ℓ + 1) := hβ (ℓ + 1)
    have hc1 : 1 ≤ c ℓ := hc ℓ
    have hprod1 : 1 ≤ β (ℓ + 1) * c ℓ := Nat.mul_pos hb1 hc1
    have hprod2 : 1 ≤ β (ℓ + 1) * c ℓ * (qPair β c (ℓ + 1)).1 := Nat.mul_pos hprod1 hq_pos
    have hfac : 2 ≤ 2 * β (ℓ + 1) * c ℓ * (qPair β c (ℓ + 1)).1 + 1 := by
      have : 2 * (β (ℓ + 1) * c ℓ * (qPair β c (ℓ + 1)).1) =
          2 * β (ℓ + 1) * c ℓ * (qPair β c (ℓ + 1)).1 := by ring
      omega
    nlinarith
  · intro ℓ
    rw [dividingSeq_succ_eq]
    exact dvd_mul_right _ _

theorem isOddEvenBounded_dividingPQ {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hmono : Monotone β) (hc : ∀ m, 1 ≤ c m) :
    IsOddEvenBounded (β 0) (dividingPQ β c) := by
  refine ⟨hβ 0, ⟨β 0, rfl⟩, le_rfl, ?_⟩
  intro r
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m + 1 = 2 * m + 1 := by ring
    rw [h2m, dividingPQ_two_mul_add_one]
    refine ⟨⟨β (m + 1), by ring⟩, ?_⟩
    have hm : β 0 ≤ β (m + 1) := hmono (Nat.zero_le _)
    omega
  · have h2m : 2 * m + 1 + 1 = 2 * m + 2 := by ring
    rw [h2m, dividingPQ_two_mul_add_two]
    refine ⟨⟨β (m + 1) * c m * dividingSeq β c m, by ring⟩, ?_⟩
    have hm : β 0 ≤ β (m + 1) := hmono (Nat.zero_le _)
    have hcm : 1 ≤ c m := hc m
    have hdm : 3 ≤ dividingSeq β c m := three_le_dividingSeq hβ hc m
    have hprod : 1 ≤ c m * dividingSeq β c m := Nat.mul_pos hcm (by omega)
    have hrew : 2 * β (m + 1) * c m * dividingSeq β c m =
        2 * β (m + 1) * (c m * dividingSeq β c m) := by ring
    rw [hrew]
    nlinarith

theorem dividingAlpha_irrational {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hmono : Monotone β) (hc : ∀ m, 1 ≤ c m) :
    Irrational (dividingAlpha β c) := by
  have hOE := isOddEvenBounded_dividingPQ hβ hmono hc
  have hAlt := hasAlternatingErrors_cfVal hOE.one_le
  exact hAlt.irrational hOE.one_le (hOE.two_le 0)

theorem dividingAlpha_not_badly_approximable {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hmono : Monotone β) (hc : ∀ m, 1 ≤ c m) :
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ q : ℕ,
      M ≤ q ∧ 1 ≤ q ∧ (q : ℝ) * distInt ((q : ℝ) * dividingAlpha β c) < ε := by
  have hOE := isOddEvenBounded_dividingPQ hβ hmono hc
  have hAlt := hasAlternatingErrors_cfVal hOE.one_le
  have hD := isDividingSeq_dividingSeq hβ hc
  apply hAlt.not_badly_approximable hOE.one_le (hOE.two_le 0)
  intro K N
  let m : ℕ := max N K
  refine ⟨2 * m + 1, by omega, ?_⟩
  have h2m : (2 * m + 1) + 1 = 2 * m + 2 := by ring
  rw [h2m, dividingPQ_two_mul_add_two]
  have hdm : m + 1 ≤ dividingSeq β c m := hD.add_one_le m
  have hbm : 1 ≤ β (m + 1) := hβ (m + 1)
  have hcm : 1 ≤ c m := hc m
  have hKm : K ≤ m := le_max_right N K
  have hprod : 1 ≤ 2 * β (m + 1) * c m := Nat.mul_pos (by omega) hcm
  nlinarith

/-- Shifted residual angle `θ_{ℓ+1} = p_{2ℓ+1} - q_{2ℓ+1} α = -cfErr a α (2ℓ+1) > 0` at level `ℓ`. -/
noncomputable def shiftedTheta (β c : ℕ → ℕ) (ℓ : ℕ) : ℝ :=
  -cfErr (dividingPQ β c) (dividingAlpha β c) (2 * ℓ + 1)

/-- Closed-form level-shift partial quotients `b_ℓ` for `shiftedTheta β c ℓ`:
`b_ℓ(0) = q_{2ℓ+2}`, `b_ℓ(2j+1) = 2 β_{ℓ+j+1} c_{ℓ+j} (d_{ℓ+j} / d_ℓ)`, and
`b_ℓ(2j+2) = d_ℓ * 2 β_{ℓ+j+2}`. -/
def shiftedPQ (β c : ℕ → ℕ) (ℓ : ℕ) : ℕ → ℕ
  | 0 => (qPair β c (ℓ + 1)).1
  | k + 1 =>
    if k % 2 = 0 then
      2 * β (ℓ + k / 2 + 1) * c (ℓ + k / 2) *
        (dividingSeq β c (ℓ + k / 2) / dividingSeq β c ℓ)
    else
      dividingSeq β c ℓ * (2 * β (ℓ + k / 2 + 2))

@[simp]
theorem shiftedPQ_zero (β c : ℕ → ℕ) (ℓ : ℕ) :
    shiftedPQ β c ℓ 0 = (qPair β c (ℓ + 1)).1 := rfl

@[simp]
theorem shiftedPQ_two_mul_add_one (β c : ℕ → ℕ) (ℓ j : ℕ) :
    shiftedPQ β c ℓ (2 * j + 1) =
      2 * β (ℓ + j + 1) * c (ℓ + j) * (dividingSeq β c (ℓ + j) / dividingSeq β c ℓ) := by
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simp [shiftedPQ, hmod, hdiv]

@[simp]
theorem shiftedPQ_two_mul_add_two (β c : ℕ → ℕ) (ℓ j : ℕ) :
    shiftedPQ β c ℓ (2 * j + 2) = dividingSeq β c ℓ * (2 * β (ℓ + j + 2)) := by
  change shiftedPQ β c ℓ ((2 * j + 1) + 1) = _
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [shiftedPQ, hmod, hdiv]

theorem shiftedPQ_odd_mul_dividingSeq {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) (ℓ j : ℕ) :
    shiftedPQ β c ℓ (2 * j + 1) * dividingSeq β c ℓ =
      dividingPQ β c (2 * (ℓ + j) + 2) := by
  have hD := isDividingSeq_dividingSeq hβ hc
  have hdvd : dividingSeq β c ℓ ∣ dividingSeq β c (ℓ + j) :=
    hD.dvd_of_le (Nat.le_add_right ℓ j)
  rw [shiftedPQ_two_mul_add_one, dividingPQ_two_mul_add_two, mul_assoc,
    Nat.div_mul_cancel hdvd]

/-- **Exact Closed-Form Level-Shift Error Identity**:
For every level `ℓ : ℕ` and step `j : ℕ`,
`cfErr (b_ℓ) θ_{ℓ+1} (2j) = -cfErr a α (2(ℓ+j)+1)` and
`cfErr (b_ℓ) θ_{ℓ+1} (2j+1) = -d_ℓ * cfErr a α (2(ℓ+j)+2)`. -/
theorem shifted_cfErr_even_and_odd {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) (ℓ : ℕ) :
    ∀ j : ℕ,
      cfErr (shiftedPQ β c ℓ) (shiftedTheta β c ℓ) (2 * j) =
        -cfErr (dividingPQ β c) (dividingAlpha β c) (2 * (ℓ + j) + 1) ∧
      cfErr (shiftedPQ β c ℓ) (shiftedTheta β c ℓ) (2 * j + 1) =
        -(dividingSeq β c ℓ : ℝ) *
          cfErr (dividingPQ β c) (dividingAlpha β c) (2 * (ℓ + j) + 2)
  | 0 => by
    refine ⟨by simp [cfErr, cfP, cfQ, shiftedTheta], ?_⟩
    have hlhs :
        cfErr (shiftedPQ β c ℓ) (shiftedTheta β c ℓ) 1 =
          ((qPair β c (ℓ + 1)).1 : ℝ) * shiftedTheta β c ℓ - 1 := by
      simp [cfErr, cfP, cfQ]
    rw [hlhs]
    simp only [Nat.add_zero]
    have hqE : ((qPair β c (ℓ + 1)).1 : ℝ) =
        (cfQ (dividingPQ β c) (2 * ℓ + 2) : ℝ) := by
      have := cfQ_dividingPQ_even β c (ℓ + 1)
      have hidx : 2 * (ℓ + 1) = 2 * ℓ + 2 := by ring
      rw [hidx] at this
      exact_mod_cast this.symm
    have hqO : (dividingSeq β c ℓ : ℝ) = (cfQ (dividingPQ β c) (2 * ℓ + 1) : ℝ) := by
      exact_mod_cast (cfQ_dividingPQ_odd β c ℓ).symm
    have hdet :
        (cfP (dividingPQ β c) (2 * ℓ + 2) : ℝ) * (cfQ (dividingPQ β c) (2 * ℓ + 1) : ℝ) -
          (cfP (dividingPQ β c) (2 * ℓ + 1) : ℝ) * (cfQ (dividingPQ β c) (2 * ℓ + 2) : ℝ) =
            -1 := by
      have hZ := cfP_succ_mul_cfQ_sub (dividingPQ β c) (2 * ℓ + 1)
      have hpow : (-1 : ℤ) ^ (2 * ℓ + 1) = -1 := by simp [pow_add, pow_mul]
      rw [hpow] at hZ
      exact_mod_cast hZ
    rw [hqE, hqO]
    unfold shiftedTheta cfErr
    linarith [show
      (cfQ (dividingPQ β c) (2 * ℓ + 2) : ℝ) *
          -((cfQ (dividingPQ β c) (2 * ℓ + 1) : ℝ) * dividingAlpha β c -
            (cfP (dividingPQ β c) (2 * ℓ + 1) : ℝ)) -
        (-(cfQ (dividingPQ β c) (2 * ℓ + 1) : ℝ) *
          ((cfQ (dividingPQ β c) (2 * ℓ + 2) : ℝ) * dividingAlpha β c -
            (cfP (dividingPQ β c) (2 * ℓ + 2) : ℝ))) =
        -((cfP (dividingPQ β c) (2 * ℓ + 2) : ℝ) * (cfQ (dividingPQ β c) (2 * ℓ + 1) : ℝ) -
          (cfP (dividingPQ β c) (2 * ℓ + 1) : ℝ) * (cfQ (dividingPQ β c) (2 * ℓ + 2) : ℝ))
      by ring]
  | j + 1 => by
    obtain ⟨ihE, ihO⟩ := shifted_cfErr_even_and_odd hβ hc ℓ j
    have heven :
        cfErr (shiftedPQ β c ℓ) (shiftedTheta β c ℓ) (2 * (j + 1)) =
          -cfErr (dividingPQ β c) (dividingAlpha β c) (2 * (ℓ + (j + 1)) + 1) := by
      have hidx : 2 * (j + 1) = 2 * j + 2 := by ring
      rw [hidx, cfErr_add_two, ihO, ihE]
      have hmul :
          (shiftedPQ β c ℓ (2 * j + 1) : ℝ) * (dividingSeq β c ℓ : ℝ) =
            (dividingPQ β c (2 * (ℓ + j) + 2) : ℝ) := by
        exact_mod_cast shiftedPQ_odd_mul_dividingSeq hβ hc ℓ j
      have hrec := cfErr_add_two (dividingPQ β c) (dividingAlpha β c) (2 * (ℓ + j) + 1)
      have hidx2 : 2 * (ℓ + (j + 1)) + 1 = (2 * (ℓ + j) + 1) + 2 := by ring
      have hidx3 : (2 * (ℓ + j) + 1) + 1 = 2 * (ℓ + j) + 2 := by ring
      rw [hidx2, hrec, hidx3, ← hmul]
      ring
    refine ⟨heven, ?_⟩
    have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
    have hidxB : (2 * j + 1) + 1 = 2 * j + 2 := by ring
    have hidxE : 2 * j + 2 = 2 * (j + 1) := by ring
    rw [hidx, cfErr_add_two, hidxB, hidxE, heven, ihO]
    rw [ ← hidxE, shiftedPQ_two_mul_add_two]
    have ha3 : 2 * β (ℓ + j + 2) = dividingPQ β c (2 * (ℓ + j + 1) + 1) := by
      simp [Nat.add_assoc]
    rw [ha3]
    push_cast
    have hrec := cfErr_add_two (dividingPQ β c) (dividingAlpha β c) (2 * (ℓ + j) + 2)
    have hidx4 : 2 * (ℓ + (j + 1)) + 2 = (2 * (ℓ + j) + 2) + 2 := by ring
    have hidx5 : (2 * (ℓ + j) + 2) + 1 = 2 * (ℓ + j + 1) + 1 := by ring
    have hidx6 : 2 * (ℓ + (j + 1)) + 1 = 2 * (ℓ + j + 1) + 1 := by ring
    rw [hidx4, hrec, hidx5, hidx6]
    ring

theorem hasAlternatingErrors_shifted {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hmono : Monotone β) (hc : ∀ m, 1 ≤ c m) (ℓ : ℕ) :
    HasAlternatingErrors (shiftedPQ β c ℓ) (shiftedTheta β c ℓ) := by
  have hOE := isOddEvenBounded_dividingPQ hβ hmono hc
  have hAlt : HasAlternatingErrors (dividingPQ β c) (dividingAlpha β c) :=
    hasAlternatingErrors_cfVal hOE.one_le
  have hd_pos : (0 : ℝ) < (dividingSeq β c ℓ : ℝ) := by
    have := three_le_dividingSeq hβ hc ℓ
    exact_mod_cast (show 0 < dividingSeq β c ℓ by omega)
  intro r
  rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2j : j + j = 2 * j := by ring
    rw [h2j, (shifted_cfErr_even_and_odd hβ hc ℓ j).1]
    have hpowE : (-1 : ℝ) ^ (2 * j) = 1 := by simp [pow_mul]
    have hpowO : (-1 : ℝ) ^ (2 * (ℓ + j) + 1) = -1 := by simp [pow_add, pow_mul]
    have hpos := hAlt (2 * (ℓ + j) + 1)
    rw [hpowO] at hpos
    rw [hpowE]
    linarith
  · rw [(shifted_cfErr_even_and_odd hβ hc ℓ j).2]
    have hpowO : (-1 : ℝ) ^ (2 * j + 1) = -1 := by simp [pow_add, pow_mul]
    have hpowE : (-1 : ℝ) ^ (2 * (ℓ + j) + 2) = 1 := by
      have : 2 * (ℓ + j) + 2 = 2 * (ℓ + j + 1) := by ring
      rw [this]; simp [pow_mul]
    have hpos := hAlt (2 * (ℓ + j) + 2)
    rw [hpowE, one_mul] at hpos
    rw [hpowO]
    have : (-1 : ℝ) * (-(dividingSeq β c ℓ : ℝ) *
        cfErr (dividingPQ β c) (dividingAlpha β c) (2 * (ℓ + j) + 2)) =
        (dividingSeq β c ℓ : ℝ) *
          cfErr (dividingPQ β c) (dividingAlpha β c) (2 * (ℓ + j) + 2) := by ring
    rw [this]
    exact mul_pos hd_pos hpos

theorem isOddEvenBounded_shiftedPQ {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hmono : Monotone β) (hc : ∀ m, 1 ≤ c m) (ℓ : ℕ) :
    IsOddEvenBounded (β (ℓ + 1)) (shiftedPQ β c ℓ) := by
  have hOE_base := isOddEvenBounded_dividingPQ hβ hmono hc
  have hD := isDividingSeq_dividingSeq hβ hc
  refine ⟨hβ (ℓ + 1), ?_, ?_, ?_⟩
  · -- Odd (b_ℓ 0), since b_ℓ 0 = q_{2(ℓ+1)} and cfQ a (2(ℓ+1)) is odd
    have hoddZ : Odd (cfQ (dividingPQ β c) (2 * (ℓ + 1))) := hOE_base.odd_cfQ (2 * (ℓ + 1))
    rw [cfQ_dividingPQ_even] at hoddZ
    rcases hoddZ with ⟨k, hk⟩
    have hk_nn : 0 ≤ k := by omega
    refine ⟨k.toNat, ?_⟩
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
    simp only [shiftedPQ_zero]
    omega
  · -- 2 * β (ℓ + 1) + 1 ≤ b_ℓ 0
    simp only [shiftedPQ_zero, qPair]
    have hE : 1 ≤ (qPair β c ℓ).1 := (qPair_pos_and_bounds hβ hc ℓ).1
    have hO : 3 ≤ (qPair β c ℓ).2 := (qPair_pos_and_bounds hβ hc ℓ).2
    nlinarith
  · intro r
    rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h2j : j + j + 1 = 2 * j + 1 := by ring
      rw [h2j, shiftedPQ_two_mul_add_one]
      let q := dividingSeq β c (ℓ + j) / dividingSeq β c ℓ
      have hdvd : dividingSeq β c ℓ ∣ dividingSeq β c (ℓ + j) :=
        hD.dvd_of_le (Nat.le_add_right ℓ j)
      have hq_pos : 1 ≤ q := by
        dsimp [q]
        have hpos1 : 0 < dividingSeq β c ℓ := hD.pos ℓ
        have hle_d : dividingSeq β c ℓ ≤ dividingSeq β c (ℓ + j) :=
          hD.strictMono.monotone (Nat.le_add_right ℓ j)
        exact (Nat.le_div_iff_mul_le hpos1).mpr (by omega)
      have hbm : β (ℓ + 1) ≤ β (ℓ + j + 1) := hmono (by omega)
      have hcm : 1 ≤ c (ℓ + j) := hc (ℓ + j)
      refine ⟨⟨β (ℓ + j + 1) * c (ℓ + j) * q, by dsimp [q]; ring⟩, ?_⟩
      have hprod : 1 ≤ c (ℓ + j) * q := Nat.mul_pos hcm hq_pos
      have hrew : 2 * β (ℓ + j + 1) * c (ℓ + j) * q = 2 * β (ℓ + j + 1) * (c (ℓ + j) * q) := by
        ring
      change 2 * β (ℓ + 1) ≤ 2 * β (ℓ + j + 1) * c (ℓ + j) * q
      rw [hrew]
      nlinarith
    · have h2j : 2 * j + 1 + 1 = 2 * j + 2 := by ring
      rw [h2j, shiftedPQ_two_mul_add_two]
      have hdm : 3 ≤ dividingSeq β c ℓ := three_le_dividingSeq hβ hc ℓ
      have hbm : β (ℓ + 1) ≤ β (ℓ + j + 2) := hmono (by omega)
      refine ⟨⟨dividingSeq β c ℓ * β (ℓ + j + 2), by ring⟩, ?_⟩
      nlinarith

/-! ## Section 3: Universal Nonzero Lower Bound, Disproof of Conjecture 3.1, and Uncountability -/

/-- Exact evaluation of `pseudoAbs d m` when `d ℓ ∣ m` and `d (ℓ + 1) ∤ m` (`m ≠ 0`). -/
theorem IsDividingSeq.pseudoAbs_eq_inv_of_dvd_not_dvd {d : ℕ → ℕ} (hd : IsDividingSeq d)
    {m : ℤ} (hm : m ≠ 0) {ℓ : ℕ} (hdvd : (d ℓ : ℤ) ∣ m) (hndvd : ¬ ((d (ℓ + 1) : ℤ) ∣ m)) :
    pseudoAbs d m = ((d ℓ : ℝ))⁻¹ := by
  rcases hd.maxDivisor_dichotomy hm with ⟨hnot0, _, _⟩ | ⟨k, hk_dvd, hk_ndvd, _, hp⟩
  · exfalso
    have h0_dvd_ℓ : (d 0 : ℤ) ∣ (d ℓ : ℤ) := by exact_mod_cast hd.dvd_of_le (Nat.zero_le ℓ)
    exact hnot0 (dvd_trans h0_dvd_ℓ hdvd)
  · have hkl : k = ℓ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : k + 1 ≤ ℓ := hlt
        have hstep : (d (k + 1) : ℤ) ∣ (d ℓ : ℤ) := by exact_mod_cast hd.dvd_of_le hle
        exact hk_ndvd (dvd_trans hstep hdvd)
      · have hle : ℓ + 1 ≤ k := hgt
        have hstep : (d (ℓ + 1) : ℤ) ∣ (d k : ℤ) := by exact_mod_cast hd.dvd_of_le hle
        exact hndvd (dvd_trans hstep hk_dvd)
    rw [hp, hkl]

theorem distInt_int_mul_sub_half_eq_natAbs (α : ℝ) (m : ℤ) :
    distInt ((m : ℝ) * α - 1 / 2) = distInt ((m.natAbs : ℝ) * α - 1 / 2) := by
  cases m with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc]
    have : (-((n + 1 : ℕ) : ℝ)) * α - 1 / 2 = -(((n + 1 : ℕ) : ℝ) * α) - 1 / 2 := by ring
    rw [this, distInt_neg_sub_half]

/-- Level-reduction identity: whenever `m ≠ 0` satisfies `d_ℓ ∣ m` and `d_{ℓ+1} ∤ m`, setting
`t = m.natAbs / d_ℓ ≥ 1` reduces `|m| * |m|_𝒟 * ‖m * α - 1/2‖` identically to
`t * ‖t * θ_{ℓ+1} - 1/2‖`. -/
theorem dividing_level_product_eq {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) {m : ℤ} (hm : m ≠ 0) {ℓ : ℕ}
    (hdvd : (dividingSeq β c ℓ : ℤ) ∣ m) (hndvd : ¬ ((dividingSeq β c (ℓ + 1) : ℤ) ∣ m)) :
    let t : ℕ := m.natAbs / dividingSeq β c ℓ
    1 ≤ t ∧ m.natAbs = t * dividingSeq β c ℓ ∧
      |(m : ℝ)| * pseudoAbs (dividingSeq β c) m * distInt ((m : ℝ) * dividingAlpha β c - 1 / 2) =
        (t : ℝ) * distInt ((t : ℝ) * shiftedTheta β c ℓ - 1 / 2) := by
  intro t
  have hD := isDividingSeq_dividingSeq hβ hc
  have hd_nat : dividingSeq β c ℓ ∣ m.natAbs := Int.natCast_dvd.mp hdvd
  have hm_eq : m.natAbs = t * dividingSeq β c ℓ := (Nat.div_mul_cancel hd_nat).symm
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hm_pos hd_nat) (hD.pos ℓ)
  refine ⟨ht1, hm_eq, ?_⟩
  have hp : pseudoAbs (dividingSeq β c) m = ((dividingSeq β c ℓ : ℝ))⁻¹ :=
    hD.pseudoAbs_eq_inv_of_dvd_not_dvd hm hdvd hndvd
  have hd_posR : (0 : ℝ) < (dividingSeq β c ℓ : ℝ) := by exact_mod_cast hD.pos ℓ
  have habs_m : |(m : ℝ)| = (t : ℝ) * (dividingSeq β c ℓ : ℝ) := by
    rw [abs_intCast_eq_natAbs, hm_eq]
    push_cast
    rfl
  have hdist :
      distInt ((m : ℝ) * dividingAlpha β c - 1 / 2) =
        distInt ((t : ℝ) * shiftedTheta β c ℓ - 1 / 2) := by
    rw [distInt_int_mul_sub_half_eq_natAbs, hm_eq]
    push_cast
    let P : ℤ := cfP (dividingPQ β c) (2 * ℓ + 1)
    have hθ_def :
        shiftedTheta β c ℓ = (P : ℝ) - (dividingSeq β c ℓ : ℝ) * dividingAlpha β c := by
      unfold shiftedTheta cfErr
      have hq : (cfQ (dividingPQ β c) (2 * ℓ + 1) : ℝ) = (dividingSeq β c ℓ : ℝ) := by
        exact_mod_cast cfQ_dividingPQ_odd β c ℓ
      rw [hq]
      dsimp [P]
      ring
    have hlin :
        (t : ℝ) * (dividingSeq β c ℓ : ℝ) * dividingAlpha β c - 1 / 2 =
          (-((t : ℝ) * shiftedTheta β c ℓ) - 1 / 2) + (((t : ℤ) * P : ℤ) : ℝ) := by
      rw [hθ_def]
      push_cast
      ring
    rw [hlin, distInt_add_int, distInt_neg_sub_half]
  rw [habs_m, hp, hdist]
  field_simp [ne_of_gt hd_posR]

/-- **Universal Nonzero Lower Bound**:
For every monotone sequence `β : ℕ → ℕ` (`∀ m, 1 ≤ β m`), every multiplier sequence `c : ℕ → ℕ`
(`∀ m, 1 ≤ c m`), and **every** nonzero integer `m ≠ 0`,
`(2 β₀ - 1) / (8 β₀) < |m| * |m|_𝒟 * ‖m * α - 1/2‖`. -/
theorem universal_nonzero_lower_bound {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hmono : Monotone β) (hc : ∀ m, 1 ≤ c m)
    {m : ℤ} (hm : m ≠ 0) :
    ((2 * (β 0 : ℝ) - 1) / (8 * (β 0 : ℝ))) <
      |(m : ℝ)| * pseudoAbs (dividingSeq β c) m *
        distInt ((m : ℝ) * dividingAlpha β c - 1 / 2) := by
  have hD := isDividingSeq_dividingSeq hβ hc
  rcases hD.maxDivisor_dichotomy hm with ⟨_, _, hp⟩ | ⟨ℓ, hdvd, hndvd, _, _⟩
  · -- Base case: d 0 ∤ m, so pseudoAbs d m = 1
    rw [hp, mul_one, abs_intCast_eq_natAbs, distInt_int_mul_sub_half_eq_natAbs]
    have ht1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
    have hOE := isOddEvenBounded_dividingPQ hβ hmono hc
    have hAlt := hasAlternatingErrors_cfVal hOE.one_le
    exact hOE.half_shift_mul_distInt_gt hAlt ht1
  · -- Dividing level ℓ: d_ℓ ∣ m and d_{ℓ+1} ∤ m
    obtain ⟨ht1, _, hprod⟩ := dividing_level_product_eq hβ hc hm hdvd hndvd
    rw [hprod]
    have hOE_ℓ := isOddEvenBounded_shiftedPQ hβ hmono hc ℓ
    have hAlt_ℓ := hasAlternatingErrors_shifted hβ hmono hc ℓ
    have hgt_ℓ := hOE_ℓ.half_shift_mul_distInt_gt hAlt_ℓ ht1
    have hle_B : (β 0 : ℝ) ≤ (β (ℓ + 1) : ℝ) := by exact_mod_cast hmono (Nat.zero_le _)
    have hB0_pos : (0 : ℝ) < (β 0 : ℝ) := Nat.cast_pos.mpr (hβ 0)
    have hBℓ_pos : (0 : ℝ) < (β (ℓ + 1) : ℝ) := Nat.cast_pos.mpr (hβ (ℓ + 1))
    have hmono_frac :
        (2 * (β 0 : ℝ) - 1) / (8 * (β 0 : ℝ)) ≤
          (2 * (β (ℓ + 1) : ℝ) - 1) / (8 * (β (ℓ + 1) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact lt_of_le_of_lt hmono_frac hgt_ℓ

/-- Boundedness witness at `m = d_ℓ`: for every `β, c` and every `ℓ : ℕ`,
`d_ℓ * |d_ℓ|_𝒟 * ‖d_ℓ * α - 1/2‖ ≤ 1 / 2`. -/
theorem dividingSeq_witness_le_half {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) (ℓ : ℕ) :
    let m : ℤ := (dividingSeq β c ℓ : ℤ)
    |(m : ℝ)| * pseudoAbs (dividingSeq β c) m *
      distInt ((m : ℝ) * dividingAlpha β c - 1 / 2) ≤ 1 / 2 := by
  intro m
  have hD := isDividingSeq_dividingSeq hβ hc
  have hd_pos : 0 < dividingSeq β c ℓ := hD.pos ℓ
  have hm_ne : m ≠ 0 := by dsimp [m]; omega
  have hdvd : (dividingSeq β c ℓ : ℤ) ∣ m := dvd_rfl
  have hndvd : ¬ ((dividingSeq β c (ℓ + 1) : ℤ) ∣ m) := by
    intro hdiv
    have hnat : dividingSeq β c (ℓ + 1) ∣ dividingSeq β c ℓ := Int.natCast_dvd.mp hdiv
    have hle : dividingSeq β c (ℓ + 1) ≤ dividingSeq β c ℓ := Nat.le_of_dvd hd_pos hnat
    have hlt : dividingSeq β c ℓ < dividingSeq β c (ℓ + 1) := hD.strictMono (Nat.lt_succ_self ℓ)
    omega
  have hp : pseudoAbs (dividingSeq β c) m = ((dividingSeq β c ℓ : ℝ))⁻¹ :=
    hD.pseudoAbs_eq_inv_of_dvd_not_dvd hm_ne hdvd hndvd
  have hd_posR : (0 : ℝ) < (dividingSeq β c ℓ : ℝ) := by exact_mod_cast hd_pos
  have habs : |(m : ℝ)| = (dividingSeq β c ℓ : ℝ) := by
    dsimp [m]; exact abs_of_pos (by exact_mod_cast hd_pos)
  rw [habs, hp, mul_inv_cancel₀ (ne_of_gt hd_posR), one_mul]
  exact distInt_le_half _

/-- **Disproof of Chow–Jones Conjecture 3.1 Across All Integer Shifts (`n₀ ∈ ℤ`)**:
For every `B ≥ 1` and every multiplier sequence `c : ℕ → ℕ` (`∀ m, 1 ≤ c m`), let
`α = dividingAlpha (fun _ => B) c` and `d = dividingSeq (fun _ => B) c`. Then `α` is irrational
and not badly approximable, `d` is a dividing sequence, and **for every integer shift `n₀ : ℤ`**,
setting `γ = (n₀ : ℝ) * α + 1 / 2` gives both one-sided (`n → +∞`) and two-sided (`|n| → ∞`)
liminfs `≥ (2B - 1) / (8B) ≥ 1 / 8 > 0`. -/
theorem chow_jones_conjecture_3_1_false_all_shifts {B : ℕ} (hB : 1 ≤ B)
    {c : ℕ → ℕ} (hc : ∀ m, 1 ≤ c m) :
    let β : ℕ → ℕ := fun _ => B
    let α : ℝ := dividingAlpha β c
    let d : ℕ → ℕ := dividingSeq β c
    Irrational α ∧ IsDividingSeq d ∧
      (∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧ 1 ≤ q ∧ (q : ℝ) * distInt ((q : ℝ) * α) < ε) ∧
      ∀ n₀ : ℤ,
        let γ : ℝ := (n₀ : ℝ) * α + 1 / 2
        ((2 * (B : ℝ) - 1) / (8 * (B : ℝ))) ≤
          Filter.liminf
            (fun n : ℕ => (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ))
            Filter.atTop ∧
        ((2 * (B : ℝ) - 1) / (8 * (B : ℝ))) ≤
          Filter.liminf
            (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
            (Filter.comap Int.natAbs Filter.atTop) := by
  intro β α d
  have hβ : ∀ m, 1 ≤ β m := fun _ => hB
  have hmono : Monotone β := monotone_const
  have hD : IsDividingSeq d := isDividingSeq_dividingSeq hβ hc
  refine ⟨dividingAlpha_irrational hβ hmono hc, hD,
    dividingAlpha_not_badly_approximable hβ hmono hc, ?_⟩
  intro n₀ γ
  let L : ℝ := (2 * (B : ℝ) - 1) / (8 * (B : ℝ))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hL_pos : 0 < L := by
    dsimp [L]
    apply div_pos <;> linarith
  -- Infinitely many positive integers n ≥ N with F(n) ≤ 1
  have hbdd_nat :
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) ≤ 1 := by
    intro N
    let ℓ : ℕ := N + n₀.natAbs + 1
    have hd_ge : ℓ + 1 ≤ d ℓ := hD.add_one_le ℓ
    let z : ℤ := (d ℓ : ℤ) + n₀
    have hz_ge_N : (N : ℤ) ≤ z := by
      rcases Int.natAbs_eq n₀ with hn0 | hn0
      · dsimp [z, ℓ] at *; omega
      · dsimp [z, ℓ] at *; omega
    have hz_nn : 0 ≤ z := by omega
    let n : ℕ := z.toNat
    have hn_eq : (n : ℤ) = z := Int.toNat_of_nonneg hz_nn
    have hnN : N ≤ n := by
      have : (N : ℤ) ≤ (n : ℤ) := by rw [hn_eq]; exact hz_ge_N
      exact_mod_cast this
    have hneq : (n : ℤ) ≠ n₀ := by
      intro heq
      have hpos : 0 < (d ℓ : ℤ) := by exact_mod_cast hD.pos ℓ
      have : (n : ℤ) = (d ℓ : ℤ) + n₀ := hn_eq
      linarith
    have hm_eq : (n : ℤ) - n₀ = (d ℓ : ℤ) := by rw [hn_eq]; dsimp [z]; ring
    have hw := dividingSeq_witness_le_half hβ hc ℓ
    have htr := (shift_product_bounds d α n₀ (n : ℤ) hneq).2 (1 / 2) (by norm_num)
      (by simpa [hm_eq, α, d] using hw)
    have hratio : |(n₀ : ℝ)| / |(((n : ℤ) - n₀ : ℤ) : ℝ)| ≤ 1 := by
      rw [hm_eq, abs_intCast_eq_natAbs, abs_intCast_eq_natAbs]
      simp only [Int.natAbs_natCast]
      have hpos : (0 : ℝ) < (d ℓ : ℝ) := by exact_mod_cast hD.pos ℓ
      rw [div_le_one hpos]
      have : n₀.natAbs ≤ d ℓ := by
        have h1 : N + n₀.natAbs + 1 + 1 ≤ d ℓ := hd_ge
        omega
      exact_mod_cast this
    have hn_abs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    refine ⟨n, hnN, ?_⟩
    have hF : (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) ≤
        1 / 2 + (1 / 2) * (|(n₀ : ℝ)| / |(((n : ℤ) - n₀ : ℤ) : ℝ)|) := by
      simpa [hn_abs, γ, mul_div_assoc] using htr
    linarith
  -- Eventual lower bound for all |n| sufficiently large
  have hev_int :
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℤ, M ≤ n.natAbs →
        L - ε ≤ |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ) := by
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((L * |(n₀ : ℝ)|) / ε + 1)
    refine ⟨n₀.natAbs + K + 1, ?_⟩
    intro n hnM
    have hneq : n ≠ n₀ := by
      intro heq; subst heq; omega
    let m : ℤ := n - n₀
    have hm_ge_K : (K : ℝ) ≤ |(m : ℝ)| := by
      have hn_ge : (n₀.natAbs : ℝ) + (K : ℝ) + 1 ≤ |(n : ℝ)| := by
        rw [abs_intCast_eq_natAbs]
        exact_mod_cast hnM
      have hn0_eq : |(n₀ : ℝ)| = (n₀.natAbs : ℝ) := abs_intCast_eq_natAbs n₀
      have htri : |(n : ℝ)| ≤ |(m : ℝ)| + |(n₀ : ℝ)| := by
        have : (n : ℝ) = (m : ℝ) + (n₀ : ℝ) := by dsimp [m]; push_cast; ring
        rw [this]; exact abs_add_le _ _
      linarith
    have hm_pos : (0 : ℝ) < |(m : ℝ)| := by
      have : (0 : ℝ) < (K : ℝ) := by
        have : (0 : ℝ) ≤ (L * |(n₀ : ℝ)|) / ε := by positivity
        linarith
      linarith
    have hG_gt : L ≤ |(m : ℝ)| * pseudoAbs d m * distInt ((m : ℝ) * α - 1 / 2) :=
      le_of_lt (universal_nonzero_lower_bound hβ hmono hc (sub_ne_zero.mpr hneq))
    have htr := (shift_product_bounds d α n₀ n hneq).1 L (le_of_lt hL_pos) hG_gt
    have herr_lt : L * |(n₀ : ℝ)| / |(m : ℝ)| < ε := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : L * |(n₀ : ℝ)| < ((K : ℝ) - 1) * ε := by
        have := (div_lt_iff₀ hε).mp (show (L * |(n₀ : ℝ)|) / ε < (K : ℝ) - 1 by linarith)
        linarith
      nlinarith
    dsimp [γ]
    linarith
  constructor
  · apply le_liminf_atTop_of_forall_pos hbdd_nat
    intro ε hε
    obtain ⟨M, hM⟩ := hev_int ε hε
    refine ⟨M, fun n hnM => ?_⟩
    simpa using hM (n : ℤ) (by simpa using hnM)
  · refine le_liminf_intNatAbs_of_forall_pos (B_up := 1) ?_ hev_int
    intro N
    obtain ⟨n, hnN, hfn⟩ := hbdd_nat N
    exact ⟨(n : ℤ), by simpa using hnN, by simpa using hfn⟩

/-- **Zero-Custom-Definition Refutation of Chow–Jones Conjecture 3.1**:
Stated purely in standard Mathlib primitives (`Irrational`, `StrictMono`, `sInf`, `Set.range`,
`Filter.liminf`, `Filter.atTop`) with zero custom `TruthMines` definitions in the statement. -/
theorem chow_jones_conjecture_3_1_false_mathlib_primitives :
    ¬ (∀ (α : ℝ), Irrational α →
        ∀ (d : ℕ → ℕ), (∀ ℓ : ℕ, 0 < d ℓ) → StrictMono d → (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1)) →
          ∀ (n₀ : ℤ) (γ : ℝ),
            Filter.liminf
              (fun n : ℕ =>
                (n : ℝ) *
                  sInf (insert (1 : ℝ)
                    { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - n₀)) ∧ x = (d ℓ : ℝ)⁻¹ }) *
                  sInf (Set.range fun m : ℤ => |(n : ℝ) * α - γ - (m : ℝ)|))
              Filter.atTop = 0) := by
  intro hconj
  have hdis := chow_jones_conjecture_3_1_false_all_shifts (B := 1) (le_refl 1)
    (c := fun _ => 1) (fun _ => le_refl 1)
  let α : ℝ := dividingAlpha (fun _ => 1) (fun _ => 1)
  let d : ℕ → ℕ := dividingSeq (fun _ => 1) (fun _ => 1)
  obtain ⟨hIrr, hD, _, hall⟩ := hdis
  have h0 := (hall 0).1
  have hspec := hconj α hIrr d hD.1 hD.2.1 hD.2.2 0 ((0 : ℤ) * α + 1 / 2)
  have hev_eq :
      (fun n : ℕ =>
        (n : ℝ) *
          sInf (insert (1 : ℝ)
            { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - 0)) ∧ x = (d ℓ : ℝ)⁻¹ }) *
          sInf (Set.range fun m : ℤ => |(n : ℝ) * α - ((0 : ℤ) * α + 1 / 2) - (m : ℝ)|))
        =ᶠ[Filter.atTop]
      (fun n : ℕ =>
        (n : ℝ) * pseudoAbs d ((n : ℤ) - 0) * distInt ((n : ℝ) * α - ((0 : ℤ) * α + 1 / 2))) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn1 => ?_⟩
    have hm_ne : ((n : ℤ) - 0) ≠ 0 := by omega
    rw [← hD.pseudoAbs_eq_csInf_insert hm_ne, ← distInt_eq_csInf]
  rw [Filter.liminf_congr hev_eq] at hspec
  rw [hspec] at h0
  norm_num at h0

/-- Unit-prefixed dividing sequence `d'_0 = 1`, `d'_{ℓ+1} = d_ℓ`, ensuring `d'_0 ∣ m` for every
integer `m : ℤ` so `|m|_{𝒟'} = min { (d'_ℓ)⁻¹ : d'_ℓ ∣ m }` requires no default `1` clause. -/
def unitDividingSeq (β c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => dividingSeq β c ℓ

theorem isDividingSeq_unitDividingSeq {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) :
    IsDividingSeq (unitDividingSeq β c) := by
  have hD := isDividingSeq_dividingSeq hβ hc
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ
    cases ℓ with
    | zero => exact Nat.zero_lt_one
    | succ k => exact hD.pos k
  · refine strictMono_nat_of_lt_succ fun ℓ => ?_
    cases ℓ with
    | zero =>
      simp only [unitDividingSeq]
      have := three_le_dividingSeq hβ hc 0
      omega
    | succ k =>
      simp only [unitDividingSeq]
      exact hD.strictMono (Nat.lt_succ_self k)
  · intro ℓ
    cases ℓ with
    | zero => simp [unitDividingSeq]
    | succ k =>
      simp only [unitDividingSeq]
      exact hD.dvd_succ k

theorem pseudoAbs_unitDividingSeq_eq {β c : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hc : ∀ m, 1 ≤ c m) (m : ℤ) :
    pseudoAbs (unitDividingSeq β c) m = pseudoAbs (dividingSeq β c) m := by
  by_cases hm : m = 0
  · simp [hm]
  · have hD := isDividingSeq_dividingSeq hβ hc
    have hU := isDividingSeq_unitDividingSeq hβ hc
    rcases hD.maxDivisor_dichotomy hm with ⟨hnot0, _, hp⟩ | ⟨ℓ, hdvd, hndvd, _, hp⟩
    · have hdvd0 : (unitDividingSeq β c 0 : ℤ) ∣ m := by simp [unitDividingSeq]
      have hndvd1 : ¬ ((unitDividingSeq β c 1 : ℤ) ∣ m) := by simpa [unitDividingSeq] using hnot0
      rw [hp, hU.pseudoAbs_eq_inv_of_dvd_not_dvd hm hdvd0 hndvd1]
      simp [unitDividingSeq]
    · have hdvd1 : (unitDividingSeq β c (ℓ + 1) : ℤ) ∣ m := by simpa [unitDividingSeq] using hdvd
      have hndvd2 : ¬ ((unitDividingSeq β c (ℓ + 2) : ℤ) ∣ m) := by
        simpa [unitDividingSeq] using hndvd
      rw [hp, hU.pseudoAbs_eq_inv_of_dvd_not_dvd hm hdvd1 hndvd2]
      simp [unitDividingSeq]

/-- **Zero-Custom-Definition Refutation of Chow–Jones Conjecture 3.1 (Pure `min {d_ℓ⁻¹ : d_ℓ ∣ m}`
Form)**:
Uses `sInf { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - n₀)) ∧ x = (d ℓ : ℝ)⁻¹ }` directly without
`insert 1`, refuted by a dividing sequence with `d 0 = 1`. -/
theorem chow_jones_conjecture_3_1_false_unit_dividing_primitives :
    ¬ (∀ (α : ℝ), Irrational α →
        ∀ (d : ℕ → ℕ), (∀ ℓ : ℕ, 0 < d ℓ) → StrictMono d → (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1)) →
          ∀ (n₀ : ℤ) (γ : ℝ),
            Filter.liminf
              (fun n : ℕ =>
                (n : ℝ) *
                  sInf { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - n₀)) ∧ x = (d ℓ : ℝ)⁻¹ } *
                  sInf (Set.range fun m : ℤ => |(n : ℝ) * α - γ - (m : ℝ)|))
              Filter.atTop = 0) := by
  intro hconj
  let β : ℕ → ℕ := fun _ => 1
  let c : ℕ → ℕ := fun _ => 1
  have hβ : ∀ m, 1 ≤ β m := fun _ => le_refl 1
  have hc : ∀ m, 1 ≤ c m := fun _ => le_refl 1
  let α : ℝ := dividingAlpha β c
  let d' : ℕ → ℕ := unitDividingSeq β c
  have hU : IsDividingSeq d' := isDividingSeq_unitDividingSeq hβ hc
  obtain ⟨hIrr, _, _, hall⟩ := chow_jones_conjecture_3_1_false_all_shifts (B := 1) (le_refl 1) hc
  have h0 := (hall 0).1
  have hspec := hconj α hIrr d' hU.1 hU.2.1 hU.2.2 0 ((0 : ℤ) * α + 1 / 2)
  have hev_eq :
      (fun n : ℕ =>
        (n : ℝ) *
          sInf { x : ℝ | ∃ ℓ : ℕ, ((d' ℓ : ℤ) ∣ ((n : ℤ) - 0)) ∧ x = (d' ℓ : ℝ)⁻¹ } *
          sInf (Set.range fun m : ℤ => |(n : ℝ) * α - ((0 : ℤ) * α + 1 / 2) - (m : ℝ)|))
        =ᶠ[Filter.atTop]
      (fun n : ℕ =>
        (n : ℝ) * pseudoAbs (dividingSeq β c) ((n : ℤ) - 0) *
          distInt ((n : ℝ) * α - ((0 : ℤ) * α + 1 / 2))) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn1 => ?_⟩
    have hm_ne : ((n : ℤ) - 0) ≠ 0 := by omega
    have hd0 : (d' 0 : ℤ) ∣ ((n : ℤ) - 0) := by simp [d', unitDividingSeq]
    rw [← hU.pseudoAbs_eq_csInf_of_dvd hm_ne hd0, pseudoAbs_unitDividingSeq_eq hβ hc,
      ← distInt_eq_csInf]
  rw [Filter.liminf_congr hev_eq] at hspec
  dsimp only [α, β] at hspec
  rw [hspec] at h0
  norm_num at h0

/-- Uncountable family encoding `f : ℕ → Bool` as multiplier sequence `c_f(m) = if f m then 2 else 1`
at fixed parameter `B ≥ 1`. -/
def boolMultiplier (f : ℕ → Bool) (m : ℕ) : ℕ :=
  if f m then 2 else 1

theorem one_le_boolMultiplier (f : ℕ → Bool) (m : ℕ) : 1 ≤ boolMultiplier f m := by
  unfold boolMultiplier
  split_ifs <;> omega

/-- **Uncountably Many Non-Badly-Approximable Counterexamples**:
For every `B ≥ 1`, `f ↦ dividingAlpha (fun _ => B) (boolMultiplier f)` is injective on `ℕ → Bool`,
and every image `α_f` is a non-badly-approximable irrational refuting Conjecture 3.1 across all
integer shifts `n₀ ∈ ℤ` with liminf `≥ (2B - 1) / (8B)`. -/
theorem uncountable_counterexamples_injective {B : ℕ} (hB : 1 ≤ B) :
    let β : ℕ → ℕ := fun _ => B
    let Φ : (ℕ → Bool) → ℝ := fun f => dividingAlpha β (boolMultiplier f)
    Function.Injective Φ ∧
      ∀ f : ℕ → Bool,
        Irrational (Φ f) ∧
        IsDividingSeq (dividingSeq β (boolMultiplier f)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ q : ℕ,
          M ≤ q ∧ 1 ≤ q ∧ (q : ℝ) * distInt ((q : ℝ) * Φ f) < ε) ∧
        ∀ n₀ : ℤ,
          ((2 * (B : ℝ) - 1) / (8 * (B : ℝ))) ≤
            Filter.liminf
              (fun n : ℕ =>
                (n : ℝ) * pseudoAbs (dividingSeq β (boolMultiplier f)) ((n : ℤ) - n₀) *
                  distInt ((n : ℝ) * Φ f - ((n₀ : ℝ) * Φ f + 1 / 2)))
              Filter.atTop := by
  intro β Φ
  have hβ : ∀ m, 1 ≤ β m := fun _ => hB
  have hmono : Monotone β := monotone_const
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ heq
    have hc₁ := one_le_boolMultiplier f₁
    have hc₂ := one_le_boolMultiplier f₂
    have hOE₁ := isOddEvenBounded_dividingPQ hβ hmono hc₁
    have hOE₂ := isOddEvenBounded_dividingPQ hβ hmono hc₂
    have ha_eq : dividingPQ β (boolMultiplier f₁) = dividingPQ β (boolMultiplier f₂) :=
      cfVal_injective hOE₁.two_le hOE₂.two_le heq
    have hstep :
        ∀ m : ℕ,
          qPair β (boolMultiplier f₁) m = qPair β (boolMultiplier f₂) m ∧
            (∀ k < m, f₁ k = f₂ k) := by
      intro m
      induction m with
      | zero =>
        exact ⟨rfl, fun k hk => by omega⟩
      | succ j ih =>
        obtain ⟨hqj, hfk⟩ := ih
        have ha_even := congrFun ha_eq (2 * j + 2)
        simp only [dividingPQ_two_mul_add_two, dividingSeq, hqj] at ha_even
        have hpos_right : 0 < (qPair β (boolMultiplier f₂) j).2 := by
          have := (qPair_pos_and_bounds hβ hc₂ j).2
          omega
        have hpos_left : 0 < 2 * β (j + 1) := by dsimp [β]; omega
        have hmul1 :
            2 * β (j + 1) * boolMultiplier f₁ j =
              2 * β (j + 1) * boolMultiplier f₂ j :=
          Nat.eq_of_mul_eq_mul_right hpos_right ha_even
        have hcm : boolMultiplier f₁ j = boolMultiplier f₂ j :=
          Nat.eq_of_mul_eq_mul_left hpos_left hmul1
        have hfj : f₁ j = f₂ j := by
          unfold boolMultiplier at hcm
          cases hf1 : f₁ j <;> cases hf2 : f₂ j <;> simp [hf1, hf2] at hcm ⊢
        have hqnext :
            qPair β (boolMultiplier f₁) (j + 1) = qPair β (boolMultiplier f₂) (j + 1) := by
          simp only [qPair, hqj, hcm]
        refine ⟨hqnext, fun k hk => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hfk k hlt
        · exact hfj
    funext m
    exact (hstep (m + 1)).2 m (Nat.lt_succ_self m)
  · intro f
    obtain ⟨hIrr, hD, hNBA, hall⟩ :=
      chow_jones_conjecture_3_1_false_all_shifts hB (one_le_boolMultiplier f)
    exact ⟨hIrr, hD, hNBA, fun n₀ => (hall n₀).1⟩

/-! ## Section 4: Exact `(2B - 1) / (8B)` Spectrum and Sharp `1 / 4` Supremum -/

/-- Unit multiplier sequence `c(m) = 1`. -/
def unitMult : ℕ → ℕ := fun _ => 1

theorem one_le_unitMult (m : ℕ) : 1 ≤ unitMult m := le_refl 1

/-- Growing parameter sequence `β*(m) = m + 1` attaining the universal `1 / 4` ceiling. -/
def optimalBeta (m : ℕ) : ℕ := m + 1

theorem one_le_optimalBeta (m : ℕ) : 1 ≤ optimalBeta m := by
  simp [optimalBeta]

theorem monotone_optimalBeta : Monotone optimalBeta := by
  intro i j hij
  dsimp [optimalBeta]
  omega

/-- Every target of the form `γ = n₀ * α + 1 / 2` with `Irrational α` is non-grid
(`γ ∉ ℤ α + ℤ`). -/
theorem half_shift_not_on_grid {α : ℝ} (hα : Irrational α) (n₀ : ℤ) :
    ∀ a b : ℤ, (n₀ : ℝ) * α + 1 / 2 ≠ (a : ℝ) * α + (b : ℝ) := by
  intro a b heq
  by_cases ha : a = n₀
  · subst ha
    have h2b : (2 * b : ℤ) = 1 := by
      have hR : ((2 * b : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    omega
  · apply hα
    let q : ℚ := ((1 - 2 * b : ℤ) : ℚ) / ((2 * (a - n₀) : ℤ) : ℚ)
    refine ⟨q, ?_⟩
    have hden_ne : (2 * ((a : ℝ) - (n₀ : ℝ))) ≠ 0 := by
      have hsub : a - n₀ ≠ 0 := sub_ne_zero.mpr ha
      have hsubR : ((a : ℝ) - (n₀ : ℝ)) ≠ 0 := by exact_mod_cast hsub
      exact mul_ne_zero two_ne_zero hsubR
    dsimp [q]
    push_cast
    rw [div_eq_iff hden_ne]
    linarith

/-- Level-`ℓ` semi-convergent upper witness for any monotone `β` with unit multipliers `c = 1`:
produces `k ≥ d_ℓ ≥ ℓ + 1` satisfying
`k * |k|_𝒟 * ‖k * α - 1/2‖ < (2 β_{ℓ+1} - 1) / (8 β_{ℓ+1}) + 2 / (ℓ + 1)`. -/
theorem level_semi_convergent_witness {β : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ β m) (hmono : Monotone β) (ℓ : ℕ) :
    ∃ k : ℕ,
      dividingSeq β unitMult ℓ ≤ k ∧
        (k : ℝ) * pseudoAbs (dividingSeq β unitMult) (k : ℤ) *
            distInt ((k : ℝ) * dividingAlpha β unitMult - 1 / 2) <
          (2 * (β (ℓ + 1) : ℝ) - 1) / (8 * (β (ℓ + 1) : ℝ)) + 2 / ((ℓ : ℝ) + 1) := by
  have hc := one_le_unitMult
  have hD := isDividingSeq_dividingSeq hβ hc
  have hOE_ℓ := isOddEvenBounded_shiftedPQ hβ hmono hc ℓ
  have hAlt_ℓ := hasAlternatingErrors_shifted hβ hmono hc ℓ
  have hb1 : shiftedPQ β unitMult ℓ 1 = 2 * β (ℓ + 1) := by
    have h1 : (1 : ℕ) = 2 * 0 + 1 := rfl
    rw [h1, shiftedPQ_two_mul_add_one]
    simp [unitMult, Nat.div_self (hD.pos ℓ)]
  have hwit := hOE_ℓ.semi_convergent_witness_upper_bound hb1 hAlt_ℓ
  set t : ℕ := ((2 * β (ℓ + 1) - 1) * shiftedPQ β unitMult ℓ 0 + 1) / 2
  obtain ⟨ht1, ht_lt, hprod_lt⟩ :
      1 ≤ t ∧ t < 2 * β (ℓ + 1) * shiftedPQ β unitMult ℓ 0 + 1 ∧
        (t : ℝ) * distInt ((t : ℝ) * shiftedTheta β unitMult ℓ - 1 / 2) <
          (2 * (β (ℓ + 1) : ℝ) - 1) / (8 * (β (ℓ + 1) : ℝ)) +
            1 / (8 * (β (ℓ + 1) : ℝ) * (shiftedPQ β unitMult ℓ 0 : ℝ)) +
            1 / (4 * (shiftedPQ β unitMult ℓ 2 : ℝ)) := hwit
  let k : ℕ := t * dividingSeq β unitMult ℓ
  have hd_pos : 0 < dividingSeq β unitMult ℓ := hD.pos ℓ
  have hk_ge_d : dividingSeq β unitMult ℓ ≤ k := by
    dsimp [k]; nlinarith
  have hk_pos : 0 < k := lt_of_lt_of_le hd_pos hk_ge_d
  have hk_lt_next : k < dividingSeq β unitMult (ℓ + 1) := by
    rw [dividingSeq_succ_eq]
    simp only [unitMult, mul_one]
    simp only [shiftedPQ_zero] at ht_lt
    dsimp [k]
    rw [mul_comm t (dividingSeq β unitMult ℓ)]
    exact Nat.mul_lt_mul_of_pos_left ht_lt hd_pos
  have hm_ne : (k : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hk_pos)
  have hdvd : (dividingSeq β unitMult ℓ : ℤ) ∣ (k : ℤ) :=
    ⟨(t : ℤ), by dsimp [k]; ring⟩
  have hndvd : ¬ ((dividingSeq β unitMult (ℓ + 1) : ℤ) ∣ (k : ℤ)) := by
    intro hdiv
    have hnat : dividingSeq β unitMult (ℓ + 1) ∣ k := Int.natCast_dvd.mp hdiv
    have hle := Nat.le_of_dvd hk_pos hnat
    omega
  obtain ⟨_, _, hred⟩ := dividing_level_product_eq hβ hc hm_ne hdvd hndvd
  have ht_rec : ((k : ℤ).natAbs / dividingSeq β unitMult ℓ) = t := by
    simp only [Int.natAbs_natCast, k, Nat.mul_div_cancel _ hd_pos]
  rw [ht_rec] at hred
  refine ⟨k, hk_ge_d, ?_⟩
  have hlhs_eq :
      (k : ℝ) * pseudoAbs (dividingSeq β unitMult) (k : ℤ) *
        distInt ((k : ℝ) * dividingAlpha β unitMult - 1 / 2) =
      (t : ℝ) * distInt ((t : ℝ) * shiftedTheta β unitMult ℓ - 1 / 2) := by
    simpa using hred
  rw [hlhs_eq]
  -- Bound the two decaying error terms by 1 / (ℓ + 1) each
  have hd_ge_ℓ : ℓ + 1 ≤ dividingSeq β unitMult ℓ := hD.add_one_le ℓ
  have hB_ge1 : (1 : ℝ) ≤ (β (ℓ + 1) : ℝ) := by exact_mod_cast hβ (ℓ + 1)
  have hb0_ge : ((ℓ : ℝ) + 1) ≤ (shiftedPQ β unitMult ℓ 0 : ℝ) := by
    simp only [shiftedPQ_zero, qPair]
    have h1 : 1 ≤ β (ℓ + 1) := hβ (ℓ + 1)
    have h2 : ℓ + 1 ≤ (qPair β unitMult ℓ).2 := hd_ge_ℓ
    have hnat : ℓ + 1 ≤ 2 * β (ℓ + 1) * (qPair β unitMult ℓ).2 + (qPair β unitMult ℓ).1 := by
      nlinarith
    exact_mod_cast hnat
  have hb2_ge : ((ℓ : ℝ) + 1) ≤ (shiftedPQ β unitMult ℓ 2 : ℝ) := by
    have h2eq : (2 : ℕ) = 2 * 0 + 2 := rfl
    rw [h2eq, shiftedPQ_two_mul_add_two]
    have h1 : 1 ≤ β (ℓ + 2) := hβ (ℓ + 2)
    have hnat : ℓ + 1 ≤ dividingSeq β unitMult ℓ * (2 * β (ℓ + 2)) := by nlinarith
    exact_mod_cast hnat
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have herr1_le :
      1 / (8 * (β (ℓ + 1) : ℝ) * (shiftedPQ β unitMult ℓ 0 : ℝ)) ≤ 1 / ((ℓ : ℝ) + 1) := by
    apply one_div_le_one_div_of_le hℓ_pos
    nlinarith
  have herr2_le :
      1 / (4 * (shiftedPQ β unitMult ℓ 2 : ℝ)) ≤ 1 / ((ℓ : ℝ) + 1) := by
    apply one_div_le_one_div_of_le hℓ_pos
    linarith
  have htwo_div : 1 / ((ℓ : ℝ) + 1) + 1 / ((ℓ : ℝ) + 1) = 2 / ((ℓ : ℝ) + 1) := by ring
  linarith

/-- **Exact `(2B - 1) / (8B)` Liminf for Constant-Parameter Counterexamples**:
For every `B ≥ 1` (`β_m = B`, `c_m = 1`) and every integer shift `n₀ : ℤ`, setting
`γ = (n₀ : ℝ) * α + 1 / 2` gives exact one-sided and two-sided liminf `(2B - 1) / (8B)`. -/
theorem constant_param_exact_liminf {B : ℕ} (hB : 1 ≤ B) (n₀ : ℤ) :
    let β : ℕ → ℕ := fun _ => B
    let α : ℝ := dividingAlpha β unitMult
    let d : ℕ → ℕ := dividingSeq β unitMult
    let γ : ℝ := (n₀ : ℝ) * α + 1 / 2
    Filter.liminf
        (fun n : ℕ => (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ))
        Filter.atTop =
      (2 * (B : ℝ) - 1) / (8 * (B : ℝ)) ∧
    Filter.liminf
        (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
        (Filter.comap Int.natAbs Filter.atTop) =
      (2 * (B : ℝ) - 1) / (8 * (B : ℝ)) := by
  intro β α d γ
  have hβ : ∀ m, 1 ≤ β m := fun _ => hB
  have hmono : Monotone β := monotone_const
  have hc := one_le_unitMult
  have hD : IsDividingSeq d := isDividingSeq_dividingSeq hβ hc
  obtain ⟨_, _, _, hall⟩ := chow_jones_conjecture_3_1_false_all_shifts hB hc
  obtain ⟨hlow_nat, hlow_int⟩ := hall n₀
  let L : ℝ := (2 * (B : ℝ) - 1) / (8 * (B : ℝ))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hL_nn : 0 ≤ L := by dsimp [L]; apply div_nonneg <;> linarith
  -- Infinitely many positive integers n ≥ N with F(n) < L + ε
  have hfreq_nat :
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) < L + ε := by
    intro ε hε N
    obtain ⟨K, hK⟩ := exists_nat_gt (max ((4 + 2 * |(n₀ : ℝ)|) / ε) ((N + n₀.natAbs + 1 : ℕ) : ℝ))
    obtain ⟨k, hk_ge_d, hk_lt⟩ := level_semi_convergent_witness hβ hmono K
    have hd_ge : K + 1 ≤ d K := hD.add_one_le K
    have hk_ge_K1 : K + 1 ≤ k := le_trans hd_ge hk_ge_d
    have hK_gt_N : N + n₀.natAbs + 1 ≤ K := by
      have : ((N + n₀.natAbs + 1 : ℕ) : ℝ) < (K : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hK
      exact le_of_lt (by exact_mod_cast this)
    let z : ℤ := (k : ℤ) + n₀
    have hz_ge_N : (N : ℤ) ≤ z := by
      rcases Int.natAbs_eq n₀ with hn0 | hn0 <;> (dsimp [z]; omega)
    have hz_nn : 0 ≤ z := by omega
    let n : ℕ := z.toNat
    have hn_eq : (n : ℤ) = z := Int.toNat_of_nonneg hz_nn
    have hnN : N ≤ n := by
      have : (N : ℤ) ≤ (n : ℤ) := by rw [hn_eq]; exact hz_ge_N
      exact_mod_cast this
    have hneq : (n : ℤ) ≠ n₀ := by
      intro heq
      have hpos : 0 < (k : ℤ) := by omega
      have : (n : ℤ) = (k : ℤ) + n₀ := hn_eq
      linarith
    have hm_eq : (n : ℤ) - n₀ = (k : ℤ) := by rw [hn_eq]; dsimp [z]; ring
    have hK1_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
      have : 1 ≤ K := by omega
      exact_mod_cast this
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hkR_ge : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge_K1
    let U : ℝ := L + 2 / ((K : ℝ) + 1)
    have hU_nn : 0 ≤ U := by dsimp [U]; positivity
    have hU_le2 : U ≤ 2 := by
      have hL_lt : L < 1 / 4 := by
        dsimp [L]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h2_le : 2 / ((K : ℝ) + 1) ≤ 1 := (div_le_one hK_pos).mpr (by linarith)
      dsimp [U]; linarith
    have hG_le :
        |(((n : ℤ) - n₀ : ℤ) : ℝ)| * pseudoAbs d ((n : ℤ) - n₀) *
          distInt ((((n : ℤ) - n₀ : ℤ) : ℝ) * α - 1 / 2) ≤ U := by
      rw [hm_eq]
      have hk_abs : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp
      rw [hk_abs]
      exact le_of_lt (by simpa [U, L, β, α, d] using hk_lt)
    have htr := (shift_product_bounds d α n₀ (n : ℤ) hneq).2 U hU_nn hG_le
    have habs_m : |(((n : ℤ) - n₀ : ℤ) : ℝ)| = (k : ℝ) := by rw [hm_eq]; simp
    rw [habs_m] at htr
    have htail_lt : 2 / ((K : ℝ) + 1) + U * |(n₀ : ℝ)| / (k : ℝ) < ε := by
      have h1 : U * |(n₀ : ℝ)| / (k : ℝ) ≤ (2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) := by
        calc
          U * |(n₀ : ℝ)| / (k : ℝ) ≤ (2 * |(n₀ : ℝ)|) / (k : ℝ) := by
            gcongr
          _ ≤ (2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) hK_pos hkR_ge
      have h2 : 2 / ((K : ℝ) + 1) + (2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) =
          (2 + 2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) := by ring
      have h3 : (4 + 2 * |(n₀ : ℝ)|) / ε < (K : ℝ) + 1 := by
        have := lt_of_le_of_lt (le_max_left _ _) hK
        linarith
      have h4 : (2 + 2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hK_pos]
        have := (div_lt_iff₀ hε).mp h3
        linarith
      linarith
    refine ⟨n, hnN, ?_⟩
    have hn_abs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    have hF_le : (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) ≤
        U + U * |(n₀ : ℝ)| / (k : ℝ) := by simpa [hn_abs, γ] using htr
    dsimp [U] at hF_le
    linarith
  have hf_nn_nat :
      ∀ n : ℕ, 0 ≤ (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) :=
    fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hD.pseudoAbs_nonneg _)) (distInt_nonneg _)
  have hf_nn_int :
      ∀ n : ℤ, 0 ≤ |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ) :=
    fun n => mul_nonneg (mul_nonneg (abs_nonneg _) (hD.pseudoAbs_nonneg _)) (distInt_nonneg _)
  constructor
  · exact le_antisymm (liminf_atTop_le_of_forall_pos hf_nn_nat hfreq_nat) hlow_nat
  · refine le_antisymm (liminf_intNatAbs_le_of_forall_pos hf_nn_int ?_) hlow_int
    intro ε hε N
    obtain ⟨n, hnN, hfn⟩ := hfreq_nat ε hε N
    exact ⟨(n : ℤ), by simpa using hnN, by simpa using hfn⟩

/-- Tail lower bound for the growing-parameter optimal family `optimalBeta`:
for every target parameter `B' ≥ 1`, there exists `M₀ : ℕ` such that every integer `m : ℤ` with
`M₀ ≤ m.natAbs` satisfies
`(2B' - 1) / (8B') < |m| * |m|_{𝒟*} * ‖m * α* - 1/2‖`. -/
theorem optimal_tail_lower_bound {B' : ℕ} (hB' : 1 ≤ B') :
    ∃ M₀ : ℕ, ∀ m : ℤ, M₀ ≤ m.natAbs →
      ((2 * (B' : ℝ) - 1) / (8 * (B' : ℝ))) <
        |(m : ℝ)| * pseudoAbs (dividingSeq optimalBeta unitMult) m *
          distInt ((m : ℝ) * dividingAlpha optimalBeta unitMult - 1 / 2) := by
  have hβ := one_le_optimalBeta
  have hmono := monotone_optimalBeta
  have hc := one_le_unitMult
  let a := dividingPQ optimalBeta unitMult
  let d := dividingSeq optimalBeta unitMult
  let α := dividingAlpha optimalBeta unitMult
  have hD : IsDividingSeq d := isDividingSeq_dividingSeq hβ hc
  let R : ℕ := 2 * B'
  have hR : 1 ≤ R := by dsimp [R]; omega
  let T_base : ℕ := (cfQ a R).toNat
  let T_low : ℕ :=
    (Finset.range B').sup (fun ℓ => (cfQ (shiftedPQ optimalBeta unitMult ℓ) R).toNat * d ℓ)
  refine ⟨max (max T_base T_low) 1 + 1, ?_⟩
  intro m hmM
  have hm_pos : 1 ≤ m.natAbs := by omega
  have hm_ne : m ≠ 0 := Int.natAbs_pos.mp hm_pos
  rcases hD.maxDivisor_dichotomy hm_ne with ⟨_, _, hp⟩ | ⟨ℓ, hdvd, hndvd, _, _⟩
  · -- Base level: d 0 ∤ m
    rw [hp, mul_one, abs_intCast_eq_natAbs, distInt_int_mul_sub_half_eq_natAbs]
    have hOE := isOddEvenBounded_dividingPQ hβ hmono hc
    have hAlt := hasAlternatingErrors_cfVal hOE.one_le
    have htail_a : ∀ k : ℕ, R ≤ k → 2 * B' ≤ a k := by
      intro k hkR
      cases k with
      | zero => omega
      | succ r =>
        rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have h2j : j + j + 1 = 2 * j + 1 := by ring
          rw [h2j]; dsimp [a]
          rw [dividingPQ_two_mul_add_one]
          dsimp [optimalBeta]; dsimp [R] at hkR; omega
        · have h2j : 2 * j + 1 + 1 = 2 * j + 2 := by ring
          rw [h2j]; dsimp [a]
          rw [dividingPQ_two_mul_add_two]
          have hdj : 3 ≤ d j := three_le_dividingSeq hβ hc j
          have hBj : B' ≤ optimalBeta (j + 1) := by
            dsimp [optimalBeta]; dsimp [R] at hkR; omega
          simp only [unitMult, mul_one]
          change 2 * B' ≤ 2 * optimalBeta (j + 1) * d j
          nlinarith
    have hgt_t : cfQ a R < 2 * (m.natAbs : ℤ) := by
      have hTB : T_base < m.natAbs := by
        have : T_base ≤ max (max T_base T_low) 1 :=
          le_trans (le_max_left T_base T_low) (le_max_left _ _)
        omega
      have hq_pos : 0 < cfQ a R := cfQ_pos hOE.one_le R
      have hTB_eq : (T_base : ℤ) = cfQ a R := Int.toNat_of_nonneg (le_of_lt hq_pos)
      omega
    exact hOE.tail_half_shift_mul_distInt_gt hAlt hB' hR htail_a hm_pos hgt_t
  · -- Dividing level ℓ
    obtain ⟨ht1, hm_eq, hprod⟩ := dividing_level_product_eq hβ hc hm_ne hdvd hndvd
    rw [hprod]
    set t : ℕ := m.natAbs / d ℓ
    have hOE_ℓ := isOddEvenBounded_shiftedPQ hβ hmono hc ℓ
    have hAlt_ℓ := hasAlternatingErrors_shifted hβ hmono hc ℓ
    by_cases hℓ : B' ≤ ℓ
    · -- High dividing level ℓ ≥ B': IsOddEvenBounded (ℓ + 2) already exceeds B'
      have hgt_ℓ := hOE_ℓ.half_shift_mul_distInt_gt hAlt_ℓ ht1
      have hle_B : (B' : ℝ) ≤ (optimalBeta (ℓ + 1) : ℝ) := by
        dsimp [optimalBeta]; exact_mod_cast (show B' ≤ ℓ + 2 by omega)
      have hB'_pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.mpr hB'
      have hBℓ_pos : (0 : ℝ) < (optimalBeta (ℓ + 1) : ℝ) := Nat.cast_pos.mpr (hβ (ℓ + 1))
      have hmono_frac :
          (2 * (B' : ℝ) - 1) / (8 * (B' : ℝ)) ≤
            (2 * (optimalBeta (ℓ + 1) : ℝ) - 1) / (8 * (optimalBeta (ℓ + 1) : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact lt_of_le_of_lt hmono_frac hgt_ℓ
    · -- Low dividing level ℓ < B': t is forced past cfQ (shiftedPQ _ _ ℓ) R
      have hmem : ℓ ∈ Finset.range B' := Finset.mem_range.mpr (by omega)
      have hsup_le :
          (cfQ (shiftedPQ optimalBeta unitMult ℓ) R).toNat * d ℓ ≤ T_low :=
        Finset.le_sup (f := fun i => (cfQ (shiftedPQ optimalBeta unitMult i) R).toNat * d i) hmem
      have hTL_lt : T_low < m.natAbs := by
        have : T_low ≤ max (max T_base T_low) 1 :=
          le_trans (le_max_right T_base T_low) (le_max_left _ _)
        omega
      have hmul_lt :
          (cfQ (shiftedPQ optimalBeta unitMult ℓ) R).toNat * d ℓ < t * d ℓ := by
        rw [← hm_eq]
        exact lt_of_le_of_lt hsup_le hTL_lt
      have ht_gt_toNat : (cfQ (shiftedPQ optimalBeta unitMult ℓ) R).toNat < t :=
        lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
      have hq_pos : 0 < cfQ (shiftedPQ optimalBeta unitMult ℓ) R := cfQ_pos hOE_ℓ.one_le R
      have hq_eq : ((cfQ (shiftedPQ optimalBeta unitMult ℓ) R).toNat : ℤ) =
          cfQ (shiftedPQ optimalBeta unitMult ℓ) R :=
        Int.toNat_of_nonneg (le_of_lt hq_pos)
      have hgt_t : cfQ (shiftedPQ optimalBeta unitMult ℓ) R < 2 * (t : ℤ) := by omega
      have htail_ℓ : ∀ k : ℕ, R ≤ k → 2 * B' ≤ shiftedPQ optimalBeta unitMult ℓ k := by
        intro k hkR
        cases k with
        | zero => omega
        | succ r =>
          rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have h2j : j + j + 1 = 2 * j + 1 := by ring
            rw [h2j, shiftedPQ_two_mul_add_one]
            let q := d (ℓ + j) / d ℓ
            have hq1 : 1 ≤ q := by
              dsimp [q]
              have hp1 : 0 < d ℓ := hD.pos ℓ
              have hle_d : d ℓ ≤ d (ℓ + j) := hD.strictMono.monotone (Nat.le_add_right ℓ j)
              exact (Nat.le_div_iff_mul_le hp1).mpr (by omega)
            have hBj : B' ≤ optimalBeta (ℓ + j + 1) := by
              dsimp [optimalBeta]; dsimp [R] at hkR; omega
            simp only [unitMult, mul_one]
            change 2 * B' ≤ 2 * optimalBeta (ℓ + j + 1) * q
            nlinarith
          · have h2j : 2 * j + 1 + 1 = 2 * j + 2 := by ring
            rw [h2j, shiftedPQ_two_mul_add_two]
            have hd_ge3 : 3 ≤ d ℓ := three_le_dividingSeq hβ hc ℓ
            have hBj : B' ≤ optimalBeta (ℓ + j + 2) := by
              dsimp [optimalBeta]; dsimp [R] at hkR; omega
            change 2 * B' ≤ d ℓ * (2 * optimalBeta (ℓ + j + 2))
            nlinarith
      exact hOE_ℓ.tail_half_shift_mul_distInt_gt hAlt_ℓ hB' hR htail_ℓ ht1 hgt_t

/-- **Exact `1 / 4` Attainment for the Optimal Growing-Parameter Counterexample**:
Let `α* = dividingAlpha optimalBeta unitMult` and `d* = dividingSeq optimalBeta unitMult`.
Then `α*` is irrational and not badly approximable, `d*` is a dividing sequence, and **for every
integer shift `n₀ : ℤ`**, setting `γ* = (n₀ : ℝ) * α* + 1 / 2` gives exact one-sided and two-sided
liminf **`1 / 4`**. -/
theorem optimal_counterexample_exact_one_fourth :
    let α : ℝ := dividingAlpha optimalBeta unitMult
    let d : ℕ → ℕ := dividingSeq optimalBeta unitMult
    Irrational α ∧ IsDividingSeq d ∧
      (∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧ 1 ≤ q ∧ (q : ℝ) * distInt ((q : ℝ) * α) < ε) ∧
      ∀ n₀ : ℤ,
        let γ : ℝ := (n₀ : ℝ) * α + 1 / 2
        (∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ)) ∧
        Filter.liminf
            (fun n : ℕ => (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ))
            Filter.atTop = 1 / 4 ∧
        Filter.liminf
            (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
            (Filter.comap Int.natAbs Filter.atTop) = 1 / 4 := by
  intro α d
  have hβ := one_le_optimalBeta
  have hmono := monotone_optimalBeta
  have hc := one_le_unitMult
  have hIrr : Irrational α := dividingAlpha_irrational hβ hmono hc
  have hD : IsDividingSeq d := isDividingSeq_dividingSeq hβ hc
  have hNBA := dividingAlpha_not_badly_approximable hβ hmono hc
  refine ⟨hIrr, hD, hNBA, ?_⟩
  intro n₀ γ
  have hγ_nongrid : ∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ) :=
    half_shift_not_on_grid hIrr n₀
  -- Upper bound ≤ 1/4 for n → +∞ (and hence also for |n| → ∞)
  have hfreq_nat :
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) < 1 / 4 + ε := by
    intro ε hε N
    obtain ⟨K, hK⟩ := exists_nat_gt (max ((4 + 2 * |(n₀ : ℝ)|) / ε) ((N + n₀.natAbs + 1 : ℕ) : ℝ))
    obtain ⟨k, hk_ge_d, hk_lt⟩ := level_semi_convergent_witness hβ hmono K
    have hd_ge : K + 1 ≤ d K := hD.add_one_le K
    have hk_ge_K1 : K + 1 ≤ k := le_trans hd_ge hk_ge_d
    have hK_gt_N : N + n₀.natAbs + 1 ≤ K := by
      have : ((N + n₀.natAbs + 1 : ℕ) : ℝ) < (K : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hK
      exact le_of_lt (by exact_mod_cast this)
    let z : ℤ := (k : ℤ) + n₀
    have hz_ge_N : (N : ℤ) ≤ z := by
      rcases Int.natAbs_eq n₀ with hn0 | hn0 <;> (dsimp [z]; omega)
    have hz_nn : 0 ≤ z := by omega
    let n : ℕ := z.toNat
    have hn_eq : (n : ℤ) = z := Int.toNat_of_nonneg hz_nn
    have hnN : N ≤ n := by
      have : (N : ℤ) ≤ (n : ℤ) := by rw [hn_eq]; exact hz_ge_N
      exact_mod_cast this
    have hneq : (n : ℤ) ≠ n₀ := by
      intro heq
      have hpos : 0 < (k : ℤ) := by omega
      have : (n : ℤ) = (k : ℤ) + n₀ := hn_eq
      linarith
    have hm_eq : (n : ℤ) - n₀ = (k : ℤ) := by rw [hn_eq]; dsimp [z]; ring
    have hK1_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
      have : 1 ≤ K := by omega
      exact_mod_cast this
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hkR_ge : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge_K1
    let U : ℝ := (1 / 4 : ℝ) + 2 / ((K : ℝ) + 1)
    have hU_nn : 0 ≤ U := by dsimp [U]; positivity
    have hU_le2 : U ≤ 2 := by
      have h2_le : 2 / ((K : ℝ) + 1) ≤ 1 := (div_le_one hK_pos).mpr (by linarith)
      dsimp [U]; linarith
    have hBK_pos : (0 : ℝ) < (optimalBeta (K + 1) : ℝ) := Nat.cast_pos.mpr (hβ (K + 1))
    have hfrac_lt_quarter :
        (2 * (optimalBeta (K + 1) : ℝ) - 1) / (8 * (optimalBeta (K + 1) : ℝ)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hG_le :
        |(((n : ℤ) - n₀ : ℤ) : ℝ)| * pseudoAbs d ((n : ℤ) - n₀) *
          distInt ((((n : ℤ) - n₀ : ℤ) : ℝ) * α - 1 / 2) ≤ U := by
      rw [hm_eq]
      have hk_abs : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp
      rw [hk_abs]
      have hk_lt' : (k : ℝ) * pseudoAbs d (k : ℤ) * distInt ((k : ℝ) * α - 1 / 2) < U := by
        dsimp [U]
        linarith
      exact le_of_lt hk_lt'
    have htr := (shift_product_bounds d α n₀ (n : ℤ) hneq).2 U hU_nn hG_le
    have habs_m : |(((n : ℤ) - n₀ : ℤ) : ℝ)| = (k : ℝ) := by rw [hm_eq]; simp
    rw [habs_m] at htr
    have htail_lt : 2 / ((K : ℝ) + 1) + U * |(n₀ : ℝ)| / (k : ℝ) < ε := by
      have h1 : U * |(n₀ : ℝ)| / (k : ℝ) ≤ (2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) := by
        calc
          U * |(n₀ : ℝ)| / (k : ℝ) ≤ (2 * |(n₀ : ℝ)|) / (k : ℝ) := by gcongr
          _ ≤ (2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) hK_pos hkR_ge
      have h3 : (4 + 2 * |(n₀ : ℝ)|) / ε < (K : ℝ) + 1 := by
        have := lt_of_le_of_lt (le_max_left _ _) hK
        linarith
      have h4 : (2 + 2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hK_pos]
        have := (div_lt_iff₀ hε).mp h3
        linarith
      have h2 : 2 / ((K : ℝ) + 1) + (2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) =
          (2 + 2 * |(n₀ : ℝ)|) / ((K : ℝ) + 1) := by ring
      linarith
    refine ⟨n, hnN, ?_⟩
    have hn_abs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    have hF_le : (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) ≤
        U + U * |(n₀ : ℝ)| / (k : ℝ) := by simpa [hn_abs, γ] using htr
    dsimp [U] at hF_le
    linarith
  -- Eventual lower bound ≥ 1/4 - ε for all |n| sufficiently large
  have hev_int :
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℤ, M ≤ n.natAbs →
        (1 / 4 : ℝ) - ε ≤ |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ) := by
    intro ε hε
    obtain ⟨B', hB'_gt⟩ := exists_nat_gt (max 1 (1 / (4 * ε)))
    have hB'1 : 1 ≤ B' := by
      have : (1 : ℝ) < (B' : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB'_gt
      exact le_of_lt (by exact_mod_cast this)
    have hB'_pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.mpr hB'1
    have h1_8B' : 1 / (8 * (B' : ℝ)) < ε / 2 := by
      have h1 : 1 / (4 * ε) < (B' : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB'_gt
      have h2 : 1 < (B' : ℝ) * (4 * ε) := (div_lt_iff₀ (by positivity)).mp h1
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    let L : ℝ := (2 * (B' : ℝ) - 1) / (8 * (B' : ℝ))
    have hL_eq : L = (1 / 4 : ℝ) - 1 / (8 * (B' : ℝ)) := by
      dsimp [L]; field_simp; ring
    have hL_pos : 0 < L := by
      dsimp [L]
      have : (1 : ℝ) ≤ (B' : ℝ) := by exact_mod_cast hB'1
      apply div_pos <;> linarith
    obtain ⟨M₀, hM₀⟩ := optimal_tail_lower_bound hB'1
    obtain ⟨K, hK⟩ := exists_nat_gt (max (M₀ : ℝ) ((2 * L * |(n₀ : ℝ)|) / ε + 1))
    have hK_ge_M0 : M₀ ≤ K := by
      have : (M₀ : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      exact le_of_lt (by exact_mod_cast this)
    refine ⟨n₀.natAbs + K + 1, ?_⟩
    intro n hnM
    have hneq : n ≠ n₀ := by intro heq; subst heq; omega
    let m : ℤ := n - n₀
    have hm_ge_K : (K : ℝ) ≤ |(m : ℝ)| := by
      have hn_ge : (n₀.natAbs : ℝ) + (K : ℝ) + 1 ≤ |(n : ℝ)| := by
        rw [abs_intCast_eq_natAbs]; exact_mod_cast hnM
      have hn0_eq : |(n₀ : ℝ)| = (n₀.natAbs : ℝ) := abs_intCast_eq_natAbs n₀
      have htri : |(n : ℝ)| ≤ |(m : ℝ)| + |(n₀ : ℝ)| := by
        have : (n : ℝ) = (m : ℝ) + (n₀ : ℝ) := by dsimp [m]; push_cast; ring
        rw [this]; exact abs_add_le _ _
      linarith
    have hm_natAbs_ge : M₀ ≤ m.natAbs := by
      have hKR : (M₀ : ℝ) ≤ |(m : ℝ)| :=
        le_trans (by exact_mod_cast hK_ge_M0) hm_ge_K
      rw [abs_intCast_eq_natAbs] at hKR
      exact_mod_cast hKR
    have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast (sub_ne_zero.mpr hneq))
    have hG_gt : L ≤ |(m : ℝ)| * pseudoAbs d m * distInt ((m : ℝ) * α - 1 / 2) :=
      le_of_lt (hM₀ m hm_natAbs_ge)
    have htr := (shift_product_bounds d α n₀ n hneq).1 L (le_of_lt hL_pos) hG_gt
    have herr_lt : L * |(n₀ : ℝ)| / |(m : ℝ)| < ε / 2 := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : (2 * L * |(n₀ : ℝ)|) / ε < (K : ℝ) - 1 := by
        have := lt_of_le_of_lt (le_max_right _ _) hK
        linarith
      have h2 : 2 * L * |(n₀ : ℝ)| < ((K : ℝ) - 1) * ε := (div_lt_iff₀ hε).mp h1
      nlinarith
    dsimp [γ]
    linarith
  have hbdd_nat :
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) ≤ 1 := by
    intro N
    obtain ⟨n, hnN, hfn⟩ := hfreq_nat (1 / 2) (by norm_num) N
    exact ⟨n, hnN, by linarith⟩
  have hf_nn_nat :
      ∀ n : ℕ, 0 ≤ (n : ℝ) * pseudoAbs d ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ) :=
    fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hD.pseudoAbs_nonneg _)) (distInt_nonneg _)
  refine ⟨hγ_nongrid, ?_, ?_⟩
  · apply le_antisymm (liminf_atTop_le_of_forall_pos hf_nn_nat hfreq_nat)
    apply le_liminf_atTop_of_forall_pos hbdd_nat
    intro ε hε
    obtain ⟨M, hM⟩ := hev_int ε hε
    refine ⟨M, fun n hnM => ?_⟩
    simpa using hM (n : ℤ) (by simpa using hnM)
  · apply le_antisymm
      (mixed_inhomogeneous_two_sided_liminf_le_one_fourth hIrr hD n₀ hγ_nongrid)
    refine le_liminf_intNatAbs_of_forall_pos (B_up := 1) ?_ hev_int
    intro N
    obtain ⟨n, hnN, hfn⟩ := hbdd_nat N
    exact ⟨(n : ℤ), by simpa using hnN, by simpa using hfn⟩

/-- **Sharp `1 / 4` Supremum for the Two-Sided Mixed Inhomogeneous Littlewood Constant**:
Over all irrationals `α : ℝ`, dividing sequences `d : ℕ → ℕ`, integer shifts `n₀ : ℤ`, and
non-grid inhomogeneous targets `γ ∉ ℤ α + ℤ`, the supremum (and attained maximum) of
`liminf_{|n| → ∞} |n| * |n - n₀|_𝒟 * ‖n * α - γ‖` equals **`1 / 4`**. -/
theorem mixed_inhomogeneous_sharp_supremum_one_fourth :
    sSup
      { c : ℝ |
        ∃ (α : ℝ) (d : ℕ → ℕ) (n₀ : ℤ) (γ : ℝ),
          Irrational α ∧ IsDividingSeq d ∧ (∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ)) ∧
          c = Filter.liminf
            (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
            (Filter.comap Int.natAbs Filter.atTop) } =
      (1 / 4 : ℝ) := by
  let S : Set ℝ :=
    { c : ℝ |
      ∃ (α : ℝ) (d : ℕ → ℕ) (n₀ : ℤ) (γ : ℝ),
        Irrational α ∧ IsDividingSeq d ∧ (∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ)) ∧
        c = Filter.liminf
          (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
          (Filter.comap Int.natAbs Filter.atTop) }
  obtain ⟨hIrr, hD, _, hall⟩ := optimal_counterexample_exact_one_fourth
  obtain ⟨hγ, _, heq⟩ := hall 0
  have hmem : (1 / 4 : ℝ) ∈ S :=
    ⟨dividingAlpha optimalBeta unitMult, dividingSeq optimalBeta unitMult, 0,
      (0 : ℤ) * dividingAlpha optimalBeta unitMult + 1 / 2, hIrr, hD, hγ, heq.symm⟩
  have hupper : ∀ c ∈ S, c ≤ (1 / 4 : ℝ) := by
    rintro c ⟨α, d, n₀, γ, hα, hd, hγ', rfl⟩
    exact mixed_inhomogeneous_two_sided_liminf_le_one_fourth hα hd n₀ hγ'
  exact le_antisymm (csSup_le ⟨1 / 4, hmem⟩ hupper) (le_csSup ⟨1 / 4, hupper⟩ hmem)

end TruthMines.Results.MixedInhomogeneousLittlewood
