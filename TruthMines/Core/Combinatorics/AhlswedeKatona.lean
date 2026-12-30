module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Ahlswede–Katona Cherry and Degree-Square Envelope Theorem

Self-contained extremal graph theory inequalities for degree-square sums (cherries) and
induced-cherry deficits on finite simple graphs:

* `ahlswedeKatonaBound n E`: the exact Ahlswede–Katona (1978) continuous envelope
  `max (E^(3/2)) (2 n E - n³ + (n² - E)^(3/2))` for `E = 2 |E(G)|`.
* `sum_degree_sq_le_ahlswedeKatona`: for every finite simple graph `G` on `n` vertices with `m`
  edges (`E = 2 m`), `∑ v, (d_G(v))² ≤ ahlswedeKatonaBound n E`, proved by finite 1-edge degree-
  majorization switching to graphs with an isolated or universal vertex and exact duality induction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.ExtremalGraphTheory

open Finset
open scoped Classical

section AnalyticEnvelope

/-- Auxiliary `3/2`-power decomposition `x^(3/2) = x * √x` for `0 ≤ x`. -/
lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have h32 : ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 := by norm_num
  rw [h32, Real.rpow_add_one' hx (by norm_num), Real.sqrt_eq_rpow, mul_comm]

/-- The second Ahlswede–Katona branch `g(n, E) = 2 n E - n³ + (n² - E)^(3/2)` (attained by the
complement of a clique, i.e., universal vertices joined to an independent set). -/
noncomputable def akComplBranch (n E : ℝ) : ℝ :=
  2 * n * E - n ^ 3 + (n ^ 2 - E) ^ ((3 : ℝ) / 2)

/-- The Ahlswede–Katona (1978) upper-bound envelope for `∑ v, d_G(v)²` on an `n`-vertex simple
graph with `E = 2 |E(G)| = ∑ v, d_G(v)`. -/
noncomputable def ahlswedeKatonaBound (n E : ℝ) : ℝ :=
  max (E ^ ((3 : ℝ) / 2)) (akComplBranch n E)

/-- Exact complementation duality `Φ(n, n² - X) = n³ - 2 n X + Φ(n, X)` for `0 ≤ X ≤ n²`. -/
lemma ahlswedeKatonaBound_sub_sq {n X : ℝ} :
    ahlswedeKatonaBound n (n ^ 2 - X) = n ^ 3 - 2 * n * X + ahlswedeKatonaBound n X := by
  unfold ahlswedeKatonaBound akComplBranch
  have hsub : n ^ 2 - (n ^ 2 - X) = X := by ring
  rw [hsub]
  rcases le_total (X ^ ((3 : ℝ) / 2)) (2 * n * X - n ^ 3 + (n ^ 2 - X) ^ ((3 : ℝ) / 2)) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- When `y ≥ 0` and `(1 / 2) * y² ≤ E ≤ y²`, the complement branch is dominated by `E^(3/2)`. -/
private lemma akComplBranch_le_rpow_of_half_sq_le {y E : ℝ}
    (_hy : 0 ≤ y) (hE_lo : y ^ 2 / 2 ≤ E) (hE_hi : E ≤ y ^ 2) :
    akComplBranch y E ≤ E ^ ((3 : ℝ) / 2) := by
  have hE_nn : 0 ≤ E := le_trans (by positivity) hE_lo
  have hdiff_nn : 0 ≤ y ^ 2 - E := sub_nonneg.mpr hE_hi
  unfold akComplBranch
  rw [rpow_three_halves_eq hE_nn, rpow_three_halves_eq hdiff_nn]
  set a : ℝ := Real.sqrt E
  set b : ℝ := Real.sqrt (y ^ 2 - E)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg E
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg (y ^ 2 - E)
  have ha_sq : a ^ 2 = E := Real.sq_sqrt hE_nn
  have hb_sq : b ^ 2 = y ^ 2 - E := Real.sq_sqrt hdiff_nn
  have hy_sq : y ^ 2 = a ^ 2 + b ^ 2 := by linarith
  have hab : b ≤ a := by
    by_contra hlt
    have hgt : a < b := lt_of_not_ge hlt
    have : a ^ 2 < b ^ 2 := by nlinarith
    linarith
  have hprod_le : y * (a + b) ≤ a ^ 2 + a * b + b ^ 2 := by
    have h_rhs_nn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
    by_contra hnot
    have hgt : a ^ 2 + a * b + b ^ 2 < y * (a + b) := lt_of_not_ge hnot
    have hsq_lt : (a ^ 2 + a * b + b ^ 2) ^ 2 < (y * (a + b)) ^ 2 := by nlinarith
    have hsq_eq : (y * (a + b)) ^ 2 - (a ^ 2 + a * b + b ^ 2) ^ 2 = -(a ^ 2 * b ^ 2) := by
      calc
        (y * (a + b)) ^ 2 - (a ^ 2 + a * b + b ^ 2) ^ 2
            = y ^ 2 * (a + b) ^ 2 - (a ^ 2 + a * b + b ^ 2) ^ 2 := by ring
        _ = (a ^ 2 + b ^ 2) * (a + b) ^ 2 - (a ^ 2 + a * b + b ^ 2) ^ 2 := by rw [hy_sq]
        _ = -(a ^ 2 * b ^ 2) := by ring
    have : 0 ≤ a ^ 2 * b ^ 2 := by positivity
    linarith
  have hfactor :
      E * a - (2 * y * E - y ^ 3 + (y ^ 2 - E) * b) =
        (a - b) * ((a ^ 2 + a * b + b ^ 2) - y * (a + b)) := by
    have hEa : E = a ^ 2 := ha_sq.symm
    have hdE : y ^ 2 - a ^ 2 = b ^ 2 := by linarith
    have hy3 : y ^ 3 = y * y ^ 2 := by ring
    rw [hEa, hdE, hy3, hy_sq]
    ring
  have hnonneg : 0 ≤ (a - b) * ((a ^ 2 + a * b + b ^ 2) - y * (a + b)) :=
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hprod_le)
  linarith

/-- Purely algebraic proof of `akComplBranch (n - 1) E ≤ akComplBranch n E` when `n ≥ 2` and
`0 ≤ E ≤ (n - 1)² / 2`, via `u₁ = √((n - 1)² - E)` and `u₂ = √(n² - E)`. -/
private lemma akComplBranch_step_le_of_le_half_sq {n E : ℝ}
    (hn : 2 ≤ n) (hE0 : 0 ≤ E) (hE_half : E ≤ (n - 1) ^ 2 / 2) :
    akComplBranch (n - 1) E ≤ akComplBranch n E := by
  have h1_nn : 0 ≤ (n - 1) ^ 2 - E := by linarith [sq_nonneg (n - 1)]
  have h2_nn : 0 ≤ n ^ 2 - E := by nlinarith
  unfold akComplBranch
  rw [rpow_three_halves_eq h1_nn, rpow_three_halves_eq h2_nn]
  set u₁ : ℝ := Real.sqrt ((n - 1) ^ 2 - E)
  set u₂ : ℝ := Real.sqrt (n ^ 2 - E)
  have hu₁_nn : 0 ≤ u₁ := Real.sqrt_nonneg _
  have hu₂_nn : 0 ≤ u₂ := Real.sqrt_nonneg _
  have hu₁_sq : u₁ ^ 2 = (n - 1) ^ 2 - E := Real.sq_sqrt h1_nn
  have hu₂_sq : u₂ ^ 2 = n ^ 2 - E := Real.sq_sqrt h2_nn
  -- Note `u₁ ≤ n - 1`, `u₂ ≤ n`, `u₁² ≥ (n - 1)² / 2`, and `u₂² - u₁² = 2 n - 1`:
  have hu₁_le : u₁ ≤ n - 1 := by
    by_contra hnot
    have hgt : n - 1 < u₁ := lt_of_not_ge hnot
    have : (n - 1) ^ 2 < u₁ ^ 2 := by nlinarith
    linarith
  have hu₂_le : u₂ ≤ n := by
    by_contra hnot
    have hgt : n < u₂ := lt_of_not_ge hnot
    have : n ^ 2 < u₂ ^ 2 := by nlinarith
    linarith
  have hdiff_sq : u₂ ^ 2 - u₁ ^ 2 = 2 * n - 1 := by linarith
  -- Since `u₁ + u₂ ≤ 2 n - 1 = u₂² - u₁² = (u₂ - u₁)(u₂ + u₁)` and `u₁ + u₂ > 0`, we have `1 ≤ u₂ - u₁`:
  have hsum_pos : 0 < u₁ + u₂ := by
    have : 0 < n ^ 2 - E := by nlinarith
    have : 0 < u₂ := Real.sqrt_pos.mpr this
    linarith
  have hdiff_ge_one : 1 ≤ u₂ - u₁ := by
    have hle : 1 * (u₁ + u₂) ≤ (u₂ - u₁) * (u₁ + u₂) := by
      have : (u₂ - u₁) * (u₁ + u₂) = 2 * n - 1 := by linear_combination hdiff_sq
      linarith
    exact le_of_mul_le_mul_right hle hsum_pos
  -- Rewrite `n = (u₂² - u₁² + 1) / 2` and `E = n² - u₂²` to use the exact polynomial factorization:
  have hn_eq : n = (u₂ ^ 2 - u₁ ^ 2 + 1) / 2 := by linarith
  have hE_eq : E = n ^ 2 - u₂ ^ 2 := by linarith
  have hpoly :
      (2 * n * E - n ^ 3 + (n ^ 2 - E) * u₂) -
        (2 * (n - 1) * E - (n - 1) ^ 3 + ((n - 1) ^ 2 - E) * u₁) =
      (u₂ - u₁ - 1) *
        (u₁ ^ 3 + u₁ ^ 2 * u₂ + 3 * u₁ ^ 2 - u₁ * u₂ ^ 2 + 2 * u₁ * u₂ + u₁ -
          u₂ ^ 3 + 3 * u₂ ^ 2 - u₂ - 1) / 4 := by
    rw [hE_eq, hn_eq]
    ring
  have hfac2_ident :
      u₁ ^ 3 + u₁ ^ 2 * u₂ + 3 * u₁ ^ 2 - u₁ * u₂ ^ 2 + 2 * u₁ * u₂ + u₁ -
        u₂ ^ 3 + 3 * u₂ ^ 2 - u₂ - 1 =
      6 * ((n - 1) ^ 2 / 2 - E) + 2 * (n - u₂) * (n - u₁) + (n ^ 2 - 1) + 2 * u₁ := by
    have hu₁_c : u₁ ^ 3 = u₁ * u₁ ^ 2 := by ring
    have hu₂_c : u₂ ^ 3 = u₂ * u₂ ^ 2 := by ring
    rw [hu₁_c, hu₂_c, hu₁_sq, hu₂_sq]
    ring
  have hfac2_nn :
      0 ≤ u₁ ^ 3 + u₁ ^ 2 * u₂ + 3 * u₁ ^ 2 - u₁ * u₂ ^ 2 + 2 * u₁ * u₂ + u₁ -
        u₂ ^ 3 + 3 * u₂ ^ 2 - u₂ - 1 := by
    rw [hfac2_ident]
    have h_a : 0 ≤ (n - 1) ^ 2 / 2 - E := by linarith
    have h_b : 0 ≤ (n - u₂) * (n - u₁) := mul_nonneg (by linarith) (by linarith)
    have h_c : 0 ≤ n ^ 2 - 1 := by nlinarith
    linarith
  rw [← sub_nonneg, hpoly]
  have h_d : 0 ≤ u₂ - u₁ - 1 := by linarith
  positivity

/-- Isolated-vertex inductive monotonicity: `Φ(n - 1, E) ≤ Φ(n, E)` for `n ≥ 2` and
`0 ≤ E ≤ (n - 1)²`. -/
lemma ahlswedeKatonaBound_step_iso {n E : ℝ}
    (hn : 2 ≤ n) (hE0 : 0 ≤ E) (hE_hi : E ≤ (n - 1) ^ 2) :
    ahlswedeKatonaBound (n - 1) E ≤ ahlswedeKatonaBound n E := by
  apply max_le
  · exact le_max_left _ _
  · rcases le_total E ((n - 1) ^ 2 / 2) with hhalf | hhalf
    · exact le_trans (akComplBranch_step_le_of_le_half_sq hn hE0 hhalf) (le_max_right _ _)
    · exact le_trans (akComplBranch_le_rpow_of_half_sq_le (by linarith) hhalf hE_hi)
        (le_max_left _ _)

/-- Increment bound `Φ(n, X) + 1 ≤ Φ(n, X + 1)` for `n ≥ 2` and `1 ≤ X ≤ n² - 1`. -/
private lemma ahlswedeKatonaBound_add_one_ge {n X : ℝ}
    (hn : 2 ≤ n) (hX1 : 1 ≤ X) (hX_hi : X ≤ n ^ 2 - 1) :
    ahlswedeKatonaBound n X + 1 ≤ ahlswedeKatonaBound n (X + 1) := by
  unfold ahlswedeKatonaBound
  have hmax_add : max (X ^ ((3 : ℝ) / 2)) (akComplBranch n X) + 1 =
      max (X ^ ((3 : ℝ) / 2) + 1) (akComplBranch n X + 1) := by
    rcases le_total (X ^ ((3 : ℝ) / 2)) (akComplBranch n X) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · rw [max_eq_left h, max_eq_left (by linarith)]
  rw [hmax_add]
  apply max_le_max
  · -- `X^(3/2) + 1 ≤ (X + 1)^(3/2)` for `X ≥ 1`:
    have hX0 : 0 ≤ X := by linarith
    have hXp1 : 0 ≤ X + 1 := by linarith
    rw [rpow_three_halves_eq hX0, rpow_three_halves_eq hXp1]
    have hs1 : Real.sqrt X ≤ Real.sqrt (X + 1) := Real.sqrt_le_sqrt (by linarith)
    have hs2 : 1 ≤ Real.sqrt (X + 1) := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [h1]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  · -- `akComplBranch n X + 1 ≤ akComplBranch n (X + 1)` for `n ≥ 2` and `X ≤ n² - 1`:
    unfold akComplBranch
    set A : ℝ := n ^ 2 - X - 1
    have hA0 : 0 ≤ A := by unfold A; linarith
    have hAp1 : 0 ≤ A + 1 := by linarith
    have h_sub1 : n ^ 2 - X = A + 1 := by unfold A; ring
    have h_sub2 : n ^ 2 - (X + 1) = A := by unfold A; ring
    rw [h_sub1, h_sub2, rpow_three_halves_eq hAp1, rpow_three_halves_eq hA0]
    set s0 : ℝ := Real.sqrt A
    set s1 : ℝ := Real.sqrt (A + 1)
    have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg A
    have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg (A + 1)
    have hs0_sq : s0 ^ 2 = A := Real.sq_sqrt hA0
    have hs1_sq : s1 ^ 2 = A + 1 := Real.sq_sqrt hAp1
    have hs1_le_n : s1 ≤ n := by
      have : A + 1 ≤ n ^ 2 := by unfold A; linarith
      by_contra hnot
      have hgt : n < s1 := lt_of_not_ge hnot
      have : n ^ 2 < s1 ^ 2 := by nlinarith
      linarith
    -- Show `(A + 1) * s1 - A * s0 ≤ (3 / 2) * s1`:
    have h_diff_A : (A + 1) * s1 - A * s0 ≤ (3 / 2) * s1 := by
      -- Multiply by `s1 + s0 > 0`:
      have hsum_pos : 0 < s1 + s0 := by
        have : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
        linarith
      have hmul : ((A + 1) * s1 - A * s0) * (s1 + s0) ≤ (3 / 2) * s1 * (s1 + s0) := by
        have h_ident :
            (3 / 2) * s1 * (s1 + s0) - ((A + 1) * s1 - A * s0) * (s1 + s0) =
              (s1 * s0 - (A - 1)) / 2 := by
          have : (s1 - s0) * (s1 + s0) = 1 := by nlinarith
          nlinarith [hs0_sq, hs1_sq]
        have h_ineq : A - 1 ≤ s1 * s0 := by
          rcases lt_or_ge A 1 with hAlt | hAge
          · have : 0 ≤ s1 * s0 := by positivity
            linarith
          · by_contra hnot
            have hlt : s1 * s0 < A - 1 := lt_of_not_ge hnot
            have hnn : 0 ≤ s1 * s0 := by positivity
            have hsq : (s1 * s0) ^ 2 < (A - 1) ^ 2 := by nlinarith
            have hprod_sq : (s1 * s0) ^ 2 = A * (A + 1) := by
              calc
                (s1 * s0) ^ 2 = s1 ^ 2 * s0 ^ 2 := by ring
                _ = (A + 1) * A := by rw [hs1_sq, hs0_sq]
                _ = A * (A + 1) := by ring
            linarith
        linarith
      exact le_of_mul_le_mul_right hmul hsum_pos
    linarith

/-- Universal-vertex inductive step via exact complementation duality:
for `n ≥ 2` and `0 ≤ E' ≤ (n - 1)(n - 2)`,
`n (n - 1) + 2 E' + Φ(n - 1, E') ≤ Φ(n, E' + 2 (n - 1))`. -/
lemma ahlswedeKatonaBound_step_univ {n E' : ℝ}
    (hn : 2 ≤ n) (hE'0 : 0 ≤ E') (hE'_hi : E' ≤ (n - 1) * (n - 2)) :
    n * (n - 1) + 2 * E' + ahlswedeKatonaBound (n - 1) E' ≤
      ahlswedeKatonaBound n (E' + 2 * (n - 1)) := by
  set X' : ℝ := (n - 1) ^ 2 - E'
  have hX'_lo : 1 ≤ X' := by
    unfold X'
    have : (n - 1) ^ 2 - (n - 1) * (n - 2) = n - 1 := by ring
    linarith
  have hX'_hi : X' ≤ (n - 1) ^ 2 := by unfold X'; linarith
  have hXp1_hi : X' ≤ n ^ 2 - 1 := by nlinarith
  have hE'_eq : E' = (n - 1) ^ 2 - X' := by unfold X'; ring
  have hE_eq : E' + 2 * (n - 1) = n ^ 2 - (X' + 1) := by unfold X'; ring
  rw [hE_eq, ahlswedeKatonaBound_sub_sq, hE'_eq, ahlswedeKatonaBound_sub_sq]
  have hstep1 : ahlswedeKatonaBound (n - 1) X' ≤ ahlswedeKatonaBound n X' :=
    ahlswedeKatonaBound_step_iso hn (by linarith) hX'_hi
  have hstep2 : ahlswedeKatonaBound n X' + 1 ≤ ahlswedeKatonaBound n (X' + 1) :=
    ahlswedeKatonaBound_add_one_ge hn hX'_lo hXp1_hi
  linarith

end AnalyticEnvelope

section GraphSwitchAndInduction

/-- One-edge switch replacing edge `{w, z}` with non-edge `{u, w}` (`u, w, z` pairwise distinct). -/
private def edgeSwitchGraph {V : Type*} (H : SimpleGraph V) (u w z : V)
    (huw_ne : u ≠ w) : SimpleGraph V where
  Adj x y :=
    (H.Adj x y ∧ ¬ ((x = w ∧ y = z) ∨ (x = z ∧ y = w))) ∨
      ((x = u ∧ y = w) ∨ (x = w ∧ y = u))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | h3
    · left
      exact ⟨H.adj_symm h1, by tauto⟩
    · right; tauto⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | h3
    · exact H.loopless.irrefl x h1
    · rcases h3 with ⟨rfl, hxw⟩ | ⟨rfl, hwu⟩
      · exact huw_ne hxw
      · exact huw_ne hwu.symm⟩

private lemma edgeSwitchGraph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {u w z : V}
    (huw_ne : u ≠ w) (huz_ne : u ≠ z) (hwz_adj : H.Adj w z) (huw_nadj : ¬ H.Adj u w) :
    let H' := edgeSwitchGraph H u w z huw_ne
    H'.degree u = H.degree u + 1 ∧
    H'.degree z = H.degree z - 1 ∧
    H'.degree w = H.degree w ∧
    (∀ x : V, x ≠ u → x ≠ z → x ≠ w → H'.degree x = H.degree x) := by
  have hwz_ne : w ≠ z := H.ne_of_adj hwz_adj
  let H' := edgeSwitchGraph H u w z huw_ne
  have hNu : H'.neighborFinset u = insert w (H.neighborFinset u) := by
    ext y
    rw [H'.mem_neighborFinset, Finset.mem_insert, H.mem_neighborFinset]
    dsimp [H', edgeSwitchGraph]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact Or.inr h1
      · exact Or.inl rfl
      · exact absurd h1 huw_ne
    · rintro (rfl | hadj)
      · right; left; exact ⟨rfl, rfl⟩
      · left
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact huw_ne h1
        · exact huz_ne h1
  have hNz : H'.neighborFinset z = (H.neighborFinset z).erase w := by
    ext y
    rw [H'.mem_neighborFinset, Finset.mem_erase, H.mem_neighborFinset]
    dsimp [H', edgeSwitchGraph]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩)
      · refine ⟨?_, h1⟩
        rintro rfl
        exact h2 (Or.inr ⟨rfl, rfl⟩)
      · exact absurd h1.symm huz_ne
      · exact absurd h1.symm hwz_ne
    · rintro ⟨hyw, hyH⟩
      left
      refine ⟨hyH, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
      · exact hwz_ne h1.symm
      · exact hyw rfl
  have hNw : H'.neighborFinset w = insert u ((H.neighborFinset w).erase z) := by
    ext y
    rw [H'.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, H.mem_neighborFinset]
    dsimp [H', edgeSwitchGraph]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩)
      · right
        refine ⟨?_, h1⟩
        rintro rfl
        exact h2 (Or.inl ⟨rfl, rfl⟩)
      · exact absurd h1.symm huw_ne
      · left; rfl
    · rintro (rfl | ⟨hyz, hyH⟩)
      · right; right; exact ⟨rfl, rfl⟩
      · left
        refine ⟨hyH, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hyz rfl
        · exact hwz_ne h1
  have hNx : ∀ x : V, x ≠ u → x ≠ z → x ≠ w → H'.neighborFinset x = H.neighborFinset x := by
    intro x hxu hxz hxw
    ext y
    rw [H'.mem_neighborFinset, H.mem_neighborFinset]
    dsimp [H', edgeSwitchGraph]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact h1
      · exact absurd h1 hxu
      · exact absurd h1 hxw
    · intro hyH
      left
      refine ⟨hyH, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hxw h1
      · exact hxz h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu,
      Finset.card_insert_of_notMem (by simpa [H.mem_neighborFinset] using huw_nadj),
      SimpleGraph.card_neighborFinset_eq_degree]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, hNz,
      Finset.card_erase_of_mem ((H.mem_neighborFinset z w).mpr (H.adj_symm hwz_adj)),
      SimpleGraph.card_neighborFinset_eq_degree]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, hNw,
      Finset.card_insert_of_notMem (by
        rw [Finset.mem_erase, H.mem_neighborFinset]
        rintro ⟨_, h⟩
        exact huw_nadj (H.adj_symm h)),
      Finset.card_erase_of_mem ((H.mem_neighborFinset w z).mpr hwz_adj),
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨z, (H.mem_neighborFinset w z).mpr hwz_adj⟩),
      SimpleGraph.card_neighborFinset_eq_degree]
  · intro x hxu hxz hxw
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNx x hxu hxz hxw,
      SimpleGraph.card_neighborFinset_eq_degree]

/-- Any simple graph on `n ≥ 2` vertices maximizing `∑ v, d(v)²` for a fixed edge count `m` must
contain either an isolated vertex (`d(v) = 0`) or a universal vertex (`d(v) = n - 1`). -/
private lemma exists_isolated_or_universal_of_max_deg_sq {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hmax : ∀ (H' : SimpleGraph V) [DecidableRel H'.Adj],
      H'.edgeFinset.card = H.edgeFinset.card →
        (∑ v : V, H'.degree v ^ 2) ≤ ∑ v : V, H.degree v ^ 2) :
    (∃ v₀ : V, H.degree v₀ = 0) ∨ (∃ v₀ : V, H.degree v₀ = Fintype.card V - 1) := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno_iso, hno_univ⟩
  have huniv_ne : (Finset.univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]
    omega
  rcases Finset.exists_max_image Finset.univ (fun v => H.degree v) huniv_ne with ⟨u, -, hu_max⟩
  have hdu_lt : H.degree u < Fintype.card V - 1 :=
    lt_of_le_of_ne (Nat.le_sub_one_of_lt (H.degree_lt_card_verts u)) (hno_univ u)
  -- Find `w ≠ u` not adjacent to `u`:
  have hNu_lt : (H.neighborFinset u).card < (Finset.univ.erase u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    exact hdu_lt
  rcases Finset.exists_mem_notMem_of_card_lt_card hNu_lt with ⟨w, hw_er, hw_nNu⟩
  have hwu_ne : w ≠ u := (Finset.mem_erase.mp hw_er).1
  have huw_ne : u ≠ w := hwu_ne.symm
  have huw_nadj : ¬ H.Adj u w := fun h => hw_nNu ((H.mem_neighborFinset u w).mpr h)
  -- Since `H.degree w ≠ 0`, pick `z` adjacent to `w`:
  have hdw_pos : 0 < H.degree w := Nat.pos_of_ne_zero (hno_iso w)
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdw_pos
  rcases Finset.card_pos.mp hdw_pos with ⟨z, hz_Nw⟩
  have hwz_adj : H.Adj w z := (H.mem_neighborFinset w z).mp hz_Nw
  have huz_ne : u ≠ z := by
    rintro rfl
    exact huw_nadj (H.adj_symm hwz_adj)
  let H' := edgeSwitchGraph H u w z huw_ne
  have ⟨hdu', hdz', hdw', hdx'⟩ := edgeSwitchGraph_degree_eq H huw_ne huz_ne hwz_adj huw_nadj
  have hdz_pos : 1 ≤ H.degree z := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset z w).mpr (H.adj_symm hwz_adj)⟩
  have hdz_le_du : H.degree z ≤ H.degree u := hu_max z (Finset.mem_univ z)
  -- Compare `∑ v, H'.degree v` and `∑ v, H'.degree v ^ 2` by isolating `{u, z}`:
  let R : Finset V := (Finset.univ.erase z).erase u
  have hu_mem_ez : u ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨huz_ne, Finset.mem_univ u⟩
  have hsum_split : ∀ f : V → ℕ, (∑ v : V, f v) = f z + (f u + ∑ v ∈ R, f v) := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ z),
      ← Finset.add_sum_erase (Finset.univ.erase z) f hu_mem_ez]
  have hR_deg : ∀ v ∈ R, H'.degree v = H.degree v := by
    intro v hv
    have hv_ne_u : v ≠ u := (Finset.mem_erase.mp hv).1
    have hv_ne_z : v ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    by_cases hvw : v = w
    · subst hvw; exact hdw'
    · exact hdx' v hv_ne_u hv_ne_z hvw
  have hR_sum1 : ∑ v ∈ R, H'.degree v = ∑ v ∈ R, H.degree v :=
    Finset.sum_congr rfl fun v hv => hR_deg v hv
  have hR_sum2 : ∑ v ∈ R, H'.degree v ^ 2 = ∑ v ∈ R, H.degree v ^ 2 :=
    Finset.sum_congr rfl fun v hv => by rw [hR_deg v hv]
  have hedge_eq : H'.edgeFinset.card = H.edgeFinset.card := by
    have h1 := H'.sum_degrees_eq_twice_card_edges
    have h2 := H.sum_degrees_eq_twice_card_edges
    rw [hsum_split (fun v => H'.degree v), hdu', hdz', hR_sum1] at h1
    rw [hsum_split (fun v => H.degree v)] at h2
    omega
  have hsq_le := hmax H' hedge_eq
  rw [hsum_split (fun v => H'.degree v ^ 2), hsum_split (fun v => H.degree v ^ 2),
    hdu', hdz', hR_sum2] at hsq_le
  have hstrict : H.degree z ^ 2 + H.degree u ^ 2 < (H.degree z - 1) ^ 2 + (H.degree u + 1) ^ 2 := by
    rcases Nat.exists_eq_add_of_le hdz_pos with ⟨dz0, hdz_eq⟩
    rw [hdz_eq] at hdz_le_du ⊢
    simp only [Nat.add_sub_cancel_left]
    nlinarith
  omega

/-- **Ahlswede–Katona Cherry / Degree-Square Theorem (1978)**:
For every finite simple graph `G` on `V`,
`∑ v : V, (G.degree v : ℝ)² ≤ ahlswedeKatonaBound |V| (2 |E(G)|)`. -/
theorem sum_degree_sq_le_ahlswedeKatona.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, ((G.degree v : ℝ) ^ 2)) ≤
      ahlswedeKatonaBound (Fintype.card V : ℝ) (2 * (G.edgeFinset.card : ℝ)) := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ (H : SimpleGraph W) [DecidableRel H.Adj],
        (∑ v : W, ((H.degree v : ℝ) ^ 2)) ≤
          ahlswedeKatonaBound (n : ℝ) (2 * (H.edgeFinset.card : ℝ)) by
    exact hmain (Fintype.card V) rfl G
  intro n
  induction n with
  | zero =>
    intro W _ _ hcard H _
    have hEmpty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    have hedge0 : H.edgeFinset.card = 0 := by
      have h := H.sum_degrees_eq_twice_card_edges
      have hsum0 : (∑ v : W, H.degree v) = 0 := Finset.sum_eq_zero fun v _ => (hEmpty.false v).elim
      omega
    simp [ahlswedeKatonaBound, akComplBranch, hedge0]
  | succ n' ih =>
    intro W _ _ hcard H _
    by_cases hn' : n' = 0
    · subst hn'
      -- `|W| = 1`: every vertex has degree `0`, `edgeFinset.card = 0`, `Φ(1, 0) = 0`:
      have hdeg0 : ∀ v : W, H.degree v = 0 := by
        intro v
        have hlt := H.degree_lt_card_verts v
        omega
      have hedge0 : H.edgeFinset.card = 0 := by
        have h := H.sum_degrees_eq_twice_card_edges
        have hsum0 : (∑ v : W, H.degree v) = 0 := Finset.sum_eq_zero fun v _ => hdeg0 v
        omega
      simp [hdeg0, hedge0, ahlswedeKatonaBound, akComplBranch]
    · have hn_ge2 : 2 ≤ n' + 1 := by omega
      let m : ℕ := H.edgeFinset.card
      -- Take the maximum of `∑ v, H₁.degree v ^ 2` among all simple graphs on `W` with `m` edges:
      let B_cap : ℕ := (n' + 1) * (n' + 1) ^ 2 + 1
      let vals : Finset ℕ :=
        (Finset.range B_cap).filter fun k =>
          ∃ (H₁ : SimpleGraph W), ∃ (_ : DecidableRel H₁.Adj),
            H₁.edgeFinset.card = m ∧ k = ∑ v : W, H₁.degree v ^ 2
      have hH_bound : (∑ v : W, H.degree v ^ 2) < B_cap := by
        have hle : (∑ v : W, H.degree v ^ 2) ≤ ∑ _v : W, (n' + 1) ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hlt := H.degree_lt_card_verts v
          rw [hcard] at hlt
          exact Nat.pow_le_pow_left (le_of_lt hlt) 2
        rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hle
        unfold B_cap
        omega
      have hvals_ne : vals.Nonempty := by
        refine ⟨∑ v : W, H.degree v ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hH_bound, ?_⟩⟩
        exact ⟨H, inferInstance, rfl, rfl⟩
      let k_max : ℕ := vals.max' hvals_ne
      have hk_mem : k_max ∈ vals := Finset.max'_mem vals hvals_ne
      rcases (Finset.mem_filter.mp hk_mem).2 with ⟨H_star, inst_star, hm_star, hk_eq⟩
      let _ : DecidableRel H_star.Adj := inst_star
      have hH_le_star : (∑ v : W, H.degree v ^ 2) ≤ ∑ v : W, H_star.degree v ^ 2 := by
        rw [← hk_eq]
        refine Finset.le_max' vals _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hH_bound, ?_⟩)
        exact ⟨H, inferInstance, rfl, rfl⟩
      have hstar_max : ∀ (H' : SimpleGraph W) [DecidableRel H'.Adj],
          H'.edgeFinset.card = H_star.edgeFinset.card →
            (∑ v : W, H'.degree v ^ 2) ≤ ∑ v : W, H_star.degree v ^ 2 := by
        intro H' inst' hm'
        rw [hm_star] at hm'
        have hb' : (∑ v : W, H'.degree v ^ 2) < B_cap := by
          have hle : (∑ v : W, H'.degree v ^ 2) ≤ ∑ _v : W, (n' + 1) ^ 2 := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hlt := H'.degree_lt_card_verts v
            rw [hcard] at hlt
            exact Nat.pow_le_pow_left (le_of_lt hlt) 2
          rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hle
          unfold B_cap; omega
        rw [← hk_eq]
        exact Finset.le_max' vals _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb', ⟨H', inst', hm', rfl⟩⟩)
      have hH_le_star_real :
          (∑ v : W, ((H.degree v : ℝ) ^ 2)) ≤ ∑ v : W, ((H_star.degree v : ℝ) ^ 2) := by
        exact_mod_cast hH_le_star
      have hm_star_eq : H.edgeFinset.card = H_star.edgeFinset.card := hm_star.symm
      rw [hm_star_eq]
      refine le_trans hH_le_star_real ?_
      have hcard_ge2 : 2 ≤ Fintype.card W := by omega
      rcases exists_isolated_or_universal_of_max_deg_sq hcard_ge2 H_star hstar_max with
        ⟨v₀, hiso⟩ | ⟨v₀, huniv⟩
      · -- Case 1: `v₀` is isolated in `H_star`. Restrict to `W' = {v : W // v ≠ v₀}`:
        let W' := {v : W // v ≠ v₀}
        let H₀ : SimpleGraph W' := H_star.comap Subtype.val
        have hW'_card : Fintype.card W' = n' := by
          simp [W', Fintype.card_subtype_compl, hcard]
        have hdeg_eq : ∀ v : W', H₀.degree v = H_star.degree v.1 := by
          intro v
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun u _ => u.1) (fun u hu => ?_) (fun a _ b _ h => Subtype.ext h)
            (fun y hy => ?_)
          · exact (H_star.mem_neighborFinset v.1 u.1).mpr ((H₀.mem_neighborFinset v u).mp hu)
          · have hadj : H_star.Adj v.1 y := (H_star.mem_neighborFinset v.1 y).mp hy
            have hy_ne : y ≠ v₀ := by
              rintro rfl
              have hv_in : v.1 ∈ H_star.neighborFinset y :=
                (H_star.mem_neighborFinset y v.1).mpr (H_star.adj_symm hadj)
              have h0 : (H_star.neighborFinset y).card = 0 := by
                rwa [SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.notMem_empty v.1 (Finset.card_eq_zero.mp h0 ▸ hv_in)
            exact ⟨⟨y, hy_ne⟩, (H₀.mem_neighborFinset v ⟨y, hy_ne⟩).mpr hadj, rfl⟩
        have hsum_deg_W' : (∑ v : W', H₀.degree v) = ∑ v : W, H_star.degree v := by
          rw [← Finset.add_sum_erase Finset.univ (fun v => H_star.degree v) (Finset.mem_univ v₀),
            hiso, zero_add]
          refine Finset.sum_bij (fun v _ => v.1) (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
            (fun v _ => hdeg_eq v)
        have hedge_W' : H₀.edgeFinset.card = H_star.edgeFinset.card := by
          have h1 := H₀.sum_degrees_eq_twice_card_edges
          have h2 := H_star.sum_degrees_eq_twice_card_edges
          omega
        have hsum_sq_W' :
            (∑ v : W, ((H_star.degree v : ℝ) ^ 2)) = ∑ v : W', ((H₀.degree v : ℝ) ^ 2) := by
          rw [← Finset.add_sum_erase Finset.univ (fun v => (H_star.degree v : ℝ) ^ 2)
            (Finset.mem_univ v₀), hiso]
          simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          refine (Finset.sum_bij (fun v _ => v.1)
            (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
            (fun v _ => by rw [hdeg_eq v])).symm
        have hE_hi : (2 * (H₀.edgeFinset.card : ℝ)) ≤ (n' : ℝ) ^ 2 := by
          have h1 : 2 * H₀.edgeFinset.card ≤ n' * n' := by
            rw [← H₀.sum_degrees_eq_twice_card_edges]
            calc
              (∑ v : W', H₀.degree v) ≤ ∑ _v : W', n' := by
                refine Finset.sum_le_sum fun v _ => ?_
                have := H₀.degree_lt_card_verts v
                omega
              _ = n' * n' := by simp [hW'_card]
          have h2 : ((2 * H₀.edgeFinset.card : ℕ) : ℝ) ≤ ((n' * n' : ℕ) : ℝ) :=
            Nat.cast_le.mpr h1
          push_cast at h2
          linarith [show (n' : ℝ) * (n' : ℝ) = (n' : ℝ) ^ 2 by ring]
        rw [hsum_sq_W', ← hedge_W']
        refine le_trans (ih hW'_card H₀) ?_
        have hn_sub : ((n' + 1 : ℕ) : ℝ) - 1 = (n' : ℝ) := by push_cast; ring
        rw [← hn_sub] at hE_hi ⊢
        exact ahlswedeKatonaBound_step_iso (by exact_mod_cast hn_ge2) (by positivity) hE_hi
      · -- Case 2: `v₀` is universal in `H_star` (`H_star.degree v₀ = n'`).
        rw [hcard, Nat.add_sub_cancel] at huniv
        let W' := {v : W // v ≠ v₀}
        let H₀ : SimpleGraph W' := H_star.comap Subtype.val
        have hW'_card : Fintype.card W' = n' := by
          simp [W', Fintype.card_subtype_compl, hcard]
        -- Since `H_star.neighborFinset v₀ ⊆ Finset.univ.erase v₀` and both have card `n'`, they are equal:
        have hNv₀_eq : H_star.neighborFinset v₀ = Finset.univ.erase v₀ := by
          apply Finset.eq_of_subset_of_card_le
          · intro y hy
            exact Finset.mem_erase.mpr
              ⟨(H_star.ne_of_adj ((H_star.mem_neighborFinset v₀ y).mp hy)).symm, Finset.mem_univ y⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard,
              Nat.add_sub_cancel, SimpleGraph.card_neighborFinset_eq_degree, huniv]
        have hadj_v₀ : ∀ v : W', H_star.Adj v.1 v₀ := by
          intro v
          have hmem : v.1 ∈ H_star.neighborFinset v₀ := by
            rw [hNv₀_eq]
            exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
          exact H_star.adj_symm ((H_star.mem_neighborFinset v₀ v.1).mp hmem)
        have hdeg_succ : ∀ v : W', H_star.degree v.1 = H₀.degree v + 1 := by
          intro v
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hv₀_in : v₀ ∈ H_star.neighborFinset v.1 :=
            (H_star.mem_neighborFinset v.1 v₀).mpr (hadj_v₀ v)
          rw [← Finset.card_erase_add_one hv₀_in]
          congr 1
          refine (Finset.card_bij (fun u _ => u.1) (fun u hu => ?_)
            (fun a _ b _ h => Subtype.ext h) (fun y hy => ?_)).symm
          · exact Finset.mem_erase.mpr
              ⟨u.2, (H_star.mem_neighborFinset v.1 u.1).mpr ((H₀.mem_neighborFinset v u).mp hu)⟩
          · rcases Finset.mem_erase.mp hy with ⟨hy_ne, hy_adj⟩
            exact ⟨⟨y, hy_ne⟩,
              (H₀.mem_neighborFinset v ⟨y, hy_ne⟩).mpr ((H_star.mem_neighborFinset v.1 y).mp hy_adj), rfl⟩
        have hsum_deg_star :
            2 * H_star.edgeFinset.card = 2 * H₀.edgeFinset.card + 2 * n' := by
          have h1 := H_star.sum_degrees_eq_twice_card_edges
          have h2 := H₀.sum_degrees_eq_twice_card_edges
          rw [← Finset.add_sum_erase Finset.univ (fun v => H_star.degree v) (Finset.mem_univ v₀),
            huniv] at h1
          have hbij : (∑ y ∈ Finset.univ.erase v₀, H_star.degree y) =
              ∑ v : W', (H₀.degree v + 1) := by
            refine (Finset.sum_bij (fun v _ => v.1)
              (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
              (fun v _ => (hdeg_succ v).symm)).symm
          rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hW'_card,
            smul_eq_mul, mul_one] at h1
          omega
        have hE_star_real :
            (2 * (H_star.edgeFinset.card : ℝ)) = 2 * (H₀.edgeFinset.card : ℝ) + 2 * (n' : ℝ) := by
          have hc : ((2 * H_star.edgeFinset.card : ℕ) : ℝ) =
              ((2 * H₀.edgeFinset.card + 2 * n' : ℕ) : ℝ) := by rw [hsum_deg_star]
          push_cast at hc
          exact hc
        have hsum_sq_star :
            (∑ v : W, ((H_star.degree v : ℝ) ^ 2)) =
              ((n' + 1 : ℕ) : ℝ) * (n' : ℝ) + 2 * (2 * (H₀.edgeFinset.card : ℝ)) +
                ∑ v : W', ((H₀.degree v : ℝ) ^ 2) := by
          rw [← Finset.add_sum_erase Finset.univ (fun v => (H_star.degree v : ℝ) ^ 2)
            (Finset.mem_univ v₀), huniv]
          have hbij : (∑ y ∈ Finset.univ.erase v₀, ((H_star.degree y : ℝ) ^ 2)) =
              ∑ v : W', (((H₀.degree v : ℝ) + 1) ^ 2) := by
            refine (Finset.sum_bij (fun v _ => v.1)
              (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
              (fun v _ => by
                have := hdeg_succ v
                have hc : (H_star.degree v.1 : ℝ) = (H₀.degree v : ℝ) + 1 := by exact_mod_cast this
                rw [hc])).symm
          rw [hbij]
          have hexp : (∑ v : W', (((H₀.degree v : ℝ) + 1) ^ 2)) =
              (∑ v : W', ((H₀.degree v : ℝ) ^ 2)) + 2 * (∑ v : W', (H₀.degree v : ℝ)) + (n' : ℝ) := by
            have : ∀ v : W', ((H₀.degree v : ℝ) + 1) ^ 2 =
                ((H₀.degree v : ℝ) ^ 2 + 2 * (H₀.degree v : ℝ)) + 1 := fun _ => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, hW'_card, nsmul_eq_mul, mul_one]
          have hdeg_cast : (∑ v : W', (H₀.degree v : ℝ)) = 2 * (H₀.edgeFinset.card : ℝ) := by
            have := H₀.sum_degrees_eq_twice_card_edges
            have hc : ((∑ v : W', H₀.degree v : ℕ) : ℝ) = ((2 * H₀.edgeFinset.card : ℕ) : ℝ) := by
              rw [this]
            push_cast at hc
            exact hc
          rw [hexp, hdeg_cast]
          push_cast
          ring
        have hE'_hi : (2 * (H₀.edgeFinset.card : ℝ)) ≤ (n' : ℝ) * ((n' : ℝ) - 1) := by
          have h1 : 2 * H₀.edgeFinset.card ≤ n' * (n' - 1) := by
            rw [← H₀.sum_degrees_eq_twice_card_edges]
            calc
              (∑ v : W', H₀.degree v) ≤ ∑ _v : W', (n' - 1) := by
                refine Finset.sum_le_sum fun v _ => ?_
                have := H₀.degree_lt_card_verts v
                omega
              _ = n' * (n' - 1) := by simp [hW'_card]
          have hn'_pos : 1 ≤ n' := Nat.pos_of_ne_zero hn'
          have h2 : ((2 * H₀.edgeFinset.card : ℕ) : ℝ) ≤ ((n' * (n' - 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr h1
          push_cast [Nat.cast_sub hn'_pos] at h2
          exact h2
        rw [hsum_sq_star, hE_star_real]
        have hih := ih hW'_card H₀
        have hn_sub : ((n' + 1 : ℕ) : ℝ) - 1 = (n' : ℝ) := by push_cast; ring
        have hn_sub2 : ((n' + 1 : ℕ) : ℝ) - 2 = (n' : ℝ) - 1 := by push_cast; ring
        have hE'0 : (0 : ℝ) ≤ 2 * (H₀.edgeFinset.card : ℝ) :=
          mul_nonneg (by norm_num) (Nat.cast_nonneg _)
        have hE'_hi' : (2 * (H₀.edgeFinset.card : ℝ)) ≤
            (((n' + 1 : ℕ) : ℝ) - 1) * (((n' + 1 : ℕ) : ℝ) - 2) := by
          rw [hn_sub, hn_sub2]
          exact hE'_hi
        have hstep := ahlswedeKatonaBound_step_univ (n := ((n' + 1 : ℕ) : ℝ))
          (E' := 2 * (H₀.edgeFinset.card : ℝ)) (by exact_mod_cast hn_ge2) hE'0 hE'_hi'
        rw [hn_sub] at hstep
        linarith

end GraphSwitchAndInduction


end TruthMines.Core.Combinatorics.ExtremalGraphTheory
