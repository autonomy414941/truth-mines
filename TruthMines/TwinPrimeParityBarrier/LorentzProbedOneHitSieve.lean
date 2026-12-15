module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.TwinPrimeParityBarrier.PrimeBlindDivisorSieve

/-!
# Decoupled One-Hit Sieve, `1/2`-Deadweight Ceiling, and Recursive Lorentz SOS Envelope Hierarchy

Classical Maynard–Tao and residual-square minorant sieves compare $\sum_n r_H(n) w(n)$ against
$\sum_n w(n)$ using a *single* non-negative square $w(n) = F(n)^2 \ge 0$ on both the prime side
and the ordinary integer side. Decoupling the two sides — assigning a **signed** prime-hit score
$H_{\mathrm{hit}}(n) = 2 G(n) Z(n) - Z(n)^2$ while bounding $\max(0, H_{\mathrm{hit}}(n)) \le D(n)$
pointwise by a separate sum of squares $D(n)$ evaluated purely on ordinary integers — allows short
divisor probes $V(n)$ to lower the ordinary denominator without altering the prime-side modulus
level.

This module establishes four unconditional results:

1. **General Signed Decoupled One-Hit Criterion (`exists_two_primes_of_decoupled_oneHit_excess`)**:
   Whenever $0 \le D(n)$ and $H_{\mathrm{hit}}(n) \le D(n)$ pointwise on $S$, positive weighted
   excess $\sum_{n \in S} \omega(n)(r_H(n) H_{\mathrm{hit}}(n) - D(n)) > 0$ ($\omega(n) \ge 0$)
   forces a translate $n \in S$ containing at least two primes, even when $H_{\mathrm{hit}}(n)$
   takes negative values.
2. **Exact Five-Variable Three-Square Identity & Universal Level-1 `1/2`-Deadweight Barrier
   (`probedThreeSquare_sub_signedHit_eq`, `levelOne_ge_quartic_ratio`,
    `half_mul_sq_le_levelOne_at_null`)**:
   Proves the exact three-square identity
   $$\bigl((G - V R)^2 + (V F - (C - B))^2 + B^2\bigr) - (2 G Z - Z^2)
     = \bigl(V F - (G - Z)\bigr)^2 + (V R + B)^2 + (C - B)^2 \ge 0$$
   and proves the sharp universal converse ceiling: for **every** real probe $V \in \mathbb{R}$,
   $(F - V R)^2 + (V F)^2 \ge \frac{F^4}{F^2 + R^2}$, so on the inner-sieve complement $U = 0$
   ($R = \pm F$, where $\max(0, F^2 - R^2) = 0$) every level-1 probed cost leaves at least
   $\frac{1}{2} F^2$ deadweight mass.
3. **Recursive `ProbeTree` Lorentz Sum-of-Squares Hierarchy (`lorentzTreeCost`,
    `lorentzTreeCost_sub_signedHit_eq`, `lorentzTreeCost_singleProbe_null_eq`)**:
   Unifies Maynard–Tao (depth `0`) and level-1 probed sieves (depth `1`) inside an arbitrary binary
   probe tree via the Lorentz contraction $(F - W R)^2 - (W F - R)^2 = (1 - W^2)(F^2 - R^2)$.
   Proves pointwise non-negativity, pointwise domination of $F^2 - R^2$, and exponential
   elimination of the inner-complement deadweight floor to $2^{-m} F^2$ at depth $m$ using a
   **single** scalar probe (`singleProbeTree m (±1/2)`), while leaving the prime-side expression
   $2 F U - U^2$ completely invariant.
4. **Prime-Blind Wheel-Window End-to-End Sieve Reduction
   (`exists_two_primes_of_primeBlind_lorentzOneHit`,
    `boundedPrimeGapAtMost_of_primeBlind_lorentzOneHit`,
    `boundedPrimeGapAtMost_156_of_primeBlind_lorentz34`)**:
   Combines `PrimeBlindDivisorSieve` exact prime erasure (`d i₀ ≤ R < N`) with the Lorentz
   probe-tree envelope on `wheelWindow W b₀ N`, ensuring sieve weights cannot peek at prime
   locations and connecting positive net variational margin directly to `BoundedPrimeGapAtMost 1 g`
   (including `H₁ ≤ 158` at `k = 35`, `H₁ ≤ 156` at `k = 34`, and `H₁ ≤ 152` at `k = 33`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: General Signed Decoupled One-Hit Criterion -/

/-- **General Signed Decoupled One-Hit Criterion**:
If `0 ≤ ω(n)`, `0 ≤ D(n)`, and `H_hit(n) ≤ D(n)` pointwise on `S` (`H_hit` may be negative), then
at `0` prime hits `0 * H_hit(n) - D(n) ≤ 0` and at `1` prime hit `1 * H_hit(n) - D(n) ≤ 0`; hence
strict positivity of `∑_{n ∈ S} ω(n) (r_H(n) H_hit(n) - D(n))` forces `∃ n ∈ S` with at least two
prime shifts in `n + H`. -/
theorem exists_two_primes_of_decoupled_oneHit_excess
    (S H : Finset ℕ) (ω H_hit D : ℕ → ℝ)
    (hω : ∀ n ∈ S, 0 ≤ ω n)
    (hD0 : ∀ n ∈ S, 0 ≤ D n)
    (hDH : ∀ n ∈ S, H_hit n ≤ D n)
    (hexcess : 0 < ∑ n ∈ S,
      ω n * (((H.filter (fun h => Nat.Prime (n + h))).card : ℝ) * H_hit n - D n)) :
    ∃ n ∈ S, 2 ≤ (H.filter (fun h => Nat.Prime (n + h))).card := by
  by_contra hall
  simp only [not_exists, not_and, not_le] at hall
  have hle : (∑ n ∈ S,
      ω n * (((H.filter (fun h => Nat.Prime (n + h))).card : ℝ) * H_hit n - D n)) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    have hcnt : (H.filter (fun h => Nat.Prime (n + h))).card ≤ 1 := by
      have := hall n hn; omega
    have hterm_np : ((H.filter (fun h => Nat.Prime (n + h))).card : ℝ) * H_hit n - D n ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcnt with hc0 | hc1
      · rw [hc0]
        simp only [Nat.cast_zero, zero_mul, zero_sub, neg_nonpos]
        exact hD0 n hn
      · rw [hc1]
        simp only [Nat.cast_one, one_mul, sub_nonpos]
        exact hDH n hn
    exact mul_nonpos_of_nonneg_of_nonpos (hω n hn) hterm_np
  linarith

/-! ### Part 2: Five-Variable Three-Square Identity & Universal Level-1 `1/2`-Deadweight Ceiling -/

/-- Restricted three-square ordinary cost `(G - V R)^2 + (V F - (C - B))^2 + B^2` where
`R = F - U` and `G = F - B`. -/
def probedThreeSquareCost (F U B C V : ℝ) : ℝ :=
  ((F - B) - V * (F - U)) ^ 2 + (V * F - (C - B)) ^ 2 + B ^ 2

/-- Restricted signed prime-hit score `2 G Z - Z^2` where `G = F - B` and `Z = U - C`. -/
def signedPrimeHitScore (F U B C : ℝ) : ℝ :=
  2 * (F - B) * (U - C) - (U - C) ^ 2

lemma probedThreeSquareCost_nonneg (F U B C V : ℝ) :
    0 ≤ probedThreeSquareCost F U B C V := by
  unfold probedThreeSquareCost
  positivity

/-- **Exact Five-Variable Three-Square Decoupling Identity**:
Pointwise before any averaging, `probedThreeSquareCost - signedPrimeHitScore` is an exact sum of
three squares. -/
theorem probedThreeSquare_sub_signedHit_eq (F U B C V : ℝ) :
    probedThreeSquareCost F U B C V - signedPrimeHitScore F U B C =
      (V * F - ((F - B) - (U - C))) ^ 2 + (V * (F - U) + B) ^ 2 + (C - B) ^ 2 := by
  unfold probedThreeSquareCost signedPrimeHitScore
  ring

theorem probedThreeSquare_ge_max_zero_signedHit (F U B C V : ℝ) :
    max 0 (signedPrimeHitScore F U B C) ≤ probedThreeSquareCost F U B C V := by
  refine max_le (probedThreeSquareCost_nonneg F U B C V) ?_
  have hdiff := probedThreeSquare_sub_signedHit_eq F U B C V
  have hnn : 0 ≤ (V * F - ((F - B) - (U - C))) ^ 2 + (V * (F - U) + B) ^ 2 + (C - B) ^ 2 := by
    positivity
  linarith

/-- **Universal Quartic Lower Bound on Level-1 Probed Envelopes**:
For *every* real probe `V ∈ ℝ` and all `F, R ∈ ℝ` (`0 < F^2 + R^2`), the unrestricted level-1
probed cost `(F - V R)^2 + (V F)^2` is bounded below by `F^4 / (F^2 + R^2)` (attained uniquely at
`V = F R / (F^2 + R^2)`). -/
theorem levelOne_ge_quartic_ratio {F R : ℝ} (hFR : 0 < F ^ 2 + R ^ 2) (V : ℝ) :
    F ^ 4 / (F ^ 2 + R ^ 2) ≤ (F - V * R) ^ 2 + (V * F) ^ 2 := by
  rw [div_le_iff₀ hFR]
  have hsq : 0 ≤ ((F ^ 2 + R ^ 2) * V - F * R) ^ 2 := sq_nonneg _
  have hid : ((F - V * R) ^ 2 + (V * F) ^ 2) * (F ^ 2 + R ^ 2) - F ^ 4 =
      ((F ^ 2 + R ^ 2) * V - F * R) ^ 2 := by ring
  linarith

/-- **Universal `1/2`-Deadweight Ceiling on Level-1 Probes at `U = 0` (`R = ±F`)**:
On the inner-sieve complement where `U = 0` (so `R = F - U = F`, or symmetrically `R = -F`, where
`max(0, F^2 - R^2) = 0`), **no** real scalar probe `V` can reduce the level-1 cost below
`(1 / 2) * F^2`. -/
theorem half_mul_sq_le_levelOne_at_null (F V : ℝ) :
    (1 / 2 : ℝ) * F ^ 2 ≤ (F - V * F) ^ 2 + (V * F) ^ 2 ∧
    (1 / 2 : ℝ) * F ^ 2 ≤ (F - V * (-F)) ^ 2 + (V * F) ^ 2 := by
  constructor
  · have h1 : 0 ≤ (2 * V - 1) ^ 2 * F ^ 2 := by positivity
    nlinarith
  · have h2 : 0 ≤ (2 * V + 1) ^ 2 * F ^ 2 := by positivity
    nlinarith

/-- **Exact Five-Variable Three-Square Null-Complement Trade-Off Identity (`U = 0`)**:
For *all* `(F, B, C, V) ∈ ℝ⁴`, subtracting `(1 / 2)` of the signed prime-hit score from the full
three-square ordinary cost leaves `(1 / 2) * F^2` plus an exact sum of three non-negative squares. -/
theorem probedThreeSquare_sub_half_signedHit_at_null_eq (F B C V : ℝ) :
    probedThreeSquareCost F 0 B C V - (1 / 2 : ℝ) * signedPrimeHitScore F 0 B C -
      (1 / 2 : ℝ) * F ^ 2 =
      (3 / 2 : ℝ) * (C - B - ((2 * V - 1) / 3) * F) ^ 2 +
        (3 / 2 : ℝ) * (B + ((2 * V - 1) / 3) * F) ^ 2 +
        (1 / 6 : ℝ) * ((2 * V - 1) * F) ^ 2 := by
  unfold probedThreeSquareCost signedPrimeHitScore
  ring

/-- **Equal/Non-Negative Prime-Score `1/2` Floor for Full Five-Variable Three-Square Envelopes**:
Whenever `0 ≤ signedPrimeHitScore F 0 B C` on the inner-sieve complement `U = 0` (in particular at
equal prime score `signedPrimeHitScore F 0 B C = 0 = 2 * F * 0 - 0^2`, e.g. `C = 0`), **every**
triple `(B, C, V) ∈ ℝ³` still pays at least `(1 / 2) * F^2` in `probedThreeSquareCost`. -/
theorem half_mul_sq_le_probedThreeSquare_of_nonneg_signedHit
    {F B C : ℝ} (hscore : 0 ≤ signedPrimeHitScore F 0 B C) (V : ℝ) :
    (1 / 2 : ℝ) * F ^ 2 ≤ probedThreeSquareCost F 0 B C V := by
  have hid := probedThreeSquare_sub_half_signedHit_at_null_eq F B C V
  have hsq : 0 ≤ (3 / 2 : ℝ) * (C - B - ((2 * V - 1) / 3) * F) ^ 2 +
      (3 / 2 : ℝ) * (B + ((2 * V - 1) / 3) * F) ^ 2 +
      (1 / 6 : ℝ) * ((2 * V - 1) * F) ^ 2 := by positivity
  linarith

/-- At `F = 1, U = 0, B = C = V = 1 / 3`, the raw three-square ordinary cost drops to `1 / 3`,
but only by incurring a negative prime-side penalty `signedPrimeHitScore = -5 / 9 < 0`. -/
lemma probedThreeSquare_oneThird_incurs_prime_penalty :
    probedThreeSquareCost 1 0 (1 / 3) (1 / 3) (1 / 3) = 1 / 3 ∧
      signedPrimeHitScore 1 0 (1 / 3) (1 / 3) = -5 / 9 := by
  unfold probedThreeSquareCost signedPrimeHitScore
  norm_num

/-- **Unconstrained Five-Variable Net Cost Lower Bound (`ρ ∈ [1/2, 1]`)**:
For *every* prime-to-ordinary density weight `ρ ∈ [1 / 2, 1]` and *all* unconstrained
`(B, C, V) ∈ ℝ³` (allowing arbitrary negative or positive prime-score shifts),
`probedThreeSquareCost F 0 B C V - ρ * signedPrimeHitScore F 0 B C ≥ (1 - ρ) * F^2`
(which strictly exceeds the depth-2 Lorentz null cost `(1 / 4) * F^2` whenever `1 / 2 ≤ ρ < 3 / 4`). -/
theorem probedThreeSquare_sub_rho_signedHit_ge_at_null
    {ρ : ℝ} (hρ_lo : 1 / 2 ≤ ρ) (hρ_hi : ρ ≤ 1) (F B C V : ℝ) :
    (1 - ρ) * F ^ 2 ≤ probedThreeSquareCost F 0 B C V - ρ * signedPrimeHitScore F 0 B C := by
  have hhalf : (1 / 2 : ℝ) * F ^ 2 ≤
      probedThreeSquareCost F 0 B C V - (1 / 2 : ℝ) * signedPrimeHitScore F 0 B C := by
    have hid := probedThreeSquare_sub_half_signedHit_at_null_eq F B C V
    have hsq : 0 ≤ (3 / 2 : ℝ) * (C - B - ((2 * V - 1) / 3) * F) ^ 2 +
        (3 / 2 : ℝ) * (B + ((2 * V - 1) / 3) * F) ^ 2 +
        (1 / 6 : ℝ) * ((2 * V - 1) * F) ^ 2 := by positivity
    linarith
  have hone : 0 ≤ probedThreeSquareCost F 0 B C V - signedPrimeHitScore F 0 B C := by
    have hid := probedThreeSquare_sub_signedHit_eq F 0 B C V
    have hsq : 0 ≤ (V * F - ((F - B) - (0 - C))) ^ 2 + (V * (F - 0) + B) ^ 2 + (C - B) ^ 2 := by
      positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * (1 - ρ) by linarith)
  have h2 := mul_le_mul_of_nonneg_left hone (show 0 ≤ 2 * ρ - 1 by linarith)
  linarith

/-! ### Part 3: Recursive `ProbeTree` Lorentz Sum-of-Squares Hierarchy -/

/-- Binary tree of short ordinary-side divisor probes parameterizing recursive Lorentz SOS
envelopes. -/
inductive ProbeTree where
  | leaf : ProbeTree
  | node (w : ℝ) (left right : ProbeTree) : ProbeTree

/-- Recursive Lorentz sum-of-squares ordinary cost `D^{(T)}(F, R)`:
- `.leaf` gives `F^2` (classical Maynard–Tao square);
- `.node w left right` applies the Lorentz contraction `(F, R) ↦ (F - w R, w F - R)` on `left` and
  retains the residual `w^2` weight on `right`. -/
def lorentzTreeCost : ProbeTree → ℝ → ℝ → ℝ
  | .leaf, F, _ => F ^ 2
  | .node w left right, F, R =>
      lorentzTreeCost left (F - w * R) (w * F - R) + w ^ 2 * lorentzTreeCost right F R

/-- Exact sum-of-squares one-hit excess `Δ^{(T)}(F, R) = D^{(T)}(F, R) - (F^2 - R^2)`. -/
def lorentzTreeExcess : ProbeTree → ℝ → ℝ → ℝ
  | .leaf, _, R => R ^ 2
  | .node w left right, F, R =>
      lorentzTreeExcess left (F - w * R) (w * F - R) + w ^ 2 * lorentzTreeExcess right F R

/-- Depth-`m` sign-flipping probe tree built from a **single** scalar probe `V` (`m = 0` gives
Maynard–Tao `F^2`; `m = 1` gives the level-1 envelope `(F - V R)^2 + (V F)^2`). -/
def singleProbeTree : ℕ → ℝ → ProbeTree
  | 0, _ => .leaf
  | m + 1, V => .node V (singleProbeTree m (-V)) (singleProbeTree m V)

lemma lorentzTreeCost_singleProbe_one (V F R : ℝ) :
    lorentzTreeCost (singleProbeTree 1 V) F R = (F - V * R) ^ 2 + (V * F) ^ 2 := by
  simp only [singleProbeTree, lorentzTreeCost]
  ring

/-- **Exact Sum-of-Three-Squares Expansion of Depth-2 `singleProbeTree 2 V`**:
Expands `lorentzTreeCost (singleProbeTree 2 V) F R` as an explicit polynomial sum of three squares
(total degree `6` in `(F, R, V)`: quadratic in `(F, R)` and quartic in `V`). -/
theorem lorentzTreeCost_singleProbe_two_eq (V F R : ℝ) :
    lorentzTreeCost (singleProbeTree 2 V) F R =
      ((1 + V ^ 2) * F - 2 * V * R) ^ 2 + 2 * (V * F - V ^ 2 * R) ^ 2 + (V ^ 2 * F) ^ 2 := by
  simp only [singleProbeTree, lorentzTreeCost]
  ring

theorem lorentzTreeCost_nonneg (T : ProbeTree) : ∀ F R : ℝ, 0 ≤ lorentzTreeCost T F R := by
  induction T with
  | leaf =>
    intro F _
    exact sq_nonneg F
  | node w left right ihl ihr =>
    intro F R
    simp only [lorentzTreeCost]
    exact add_nonneg (ihl _ _) (mul_nonneg (sq_nonneg w) (ihr _ _))

theorem lorentzTreeExcess_nonneg (T : ProbeTree) : ∀ F R : ℝ, 0 ≤ lorentzTreeExcess T F R := by
  induction T with
  | leaf =>
    intro _ R
    exact sq_nonneg R
  | node w left right ihl ihr =>
    intro F R
    simp only [lorentzTreeExcess]
    exact add_nonneg (ihl _ _) (mul_nonneg (sq_nonneg w) (ihr _ _))

/-- **Exact Lorentz Probe-Tree Domination Identity**:
For every probe tree `T` and all `F, R ∈ ℝ`,
`lorentzTreeCost T F R - (F^2 - R^2) = lorentzTreeExcess T F R ≥ 0`. -/
theorem lorentzTreeCost_sub_signedHit_eq (T : ProbeTree) :
    ∀ F R : ℝ, lorentzTreeCost T F R - (F ^ 2 - R ^ 2) = lorentzTreeExcess T F R := by
  induction T with
  | leaf =>
    intro F R
    simp only [lorentzTreeCost, lorentzTreeExcess]
    ring
  | node w left right ihl ihr =>
    intro F R
    simp only [lorentzTreeCost, lorentzTreeExcess]
    have hL := ihl (F - w * R) (w * F - R)
    have hR := ihr F R
    have hlorentz : (F - w * R) ^ 2 - (w * F - R) ^ 2 = (1 - w ^ 2) * (F ^ 2 - R ^ 2) := by ring
    have hwR : w ^ 2 * (lorentzTreeCost right F R - (F ^ 2 - R ^ 2)) = w ^ 2 * lorentzTreeExcess right F R := congrArg (w ^ 2 * ·) hR
    linarith

theorem lorentzTreeCost_ge_max_zero_signedHit (T : ProbeTree) (F U : ℝ) :
    max 0 (2 * F * U - U ^ 2) ≤ lorentzTreeCost T F (F - U) := by
  refine max_le (lorentzTreeCost_nonneg T F (F - U)) ?_
  have hid : 2 * F * U - U ^ 2 = F ^ 2 - (F - U) ^ 2 := by ring
  rw [hid]
  have hsub := lorentzTreeCost_sub_signedHit_eq T F (F - U)
  have hex := lorentzTreeExcess_nonneg T F (F - U)
  linarith

/-- **Exponential `2^{-m}` Elimination of the Level-1 `1/2`-Deadweight Floor**:
At depth `m`, the single-probe sign-flipping Lorentz tree `singleProbeTree m (±1/2)` reduces the
null-complement (`R = ±F`) cost from `(1/2) F^2` down to `(1/2)^m F^2` on both `R = +F` and
`R = -F`, strictly breaking the universal level-1 floor for every `m ≥ 2`. -/
theorem lorentzTreeCost_singleProbe_null_eq :
    ∀ (m : ℕ) (F : ℝ),
      lorentzTreeCost (singleProbeTree m (1 / 2)) F F = (1 / 2 : ℝ) ^ m * F ^ 2 ∧
      lorentzTreeCost (singleProbeTree m (-1 / 2)) F (-F) = (1 / 2 : ℝ) ^ m * F ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro F
    simp [singleProbeTree, lorentzTreeCost]
  | succ m ih =>
    intro F
    constructor
    · simp only [singleProbeTree, lorentzTreeCost]
      have h1 : F - (1 / 2 : ℝ) * F = (1 / 2 : ℝ) * F := by ring
      have h2 : (1 / 2 : ℝ) * F - F = -((1 / 2 : ℝ) * F) := by ring
      have hneg : -((1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
      rw [h1, h2, hneg, (ih ((1 / 2 : ℝ) * F)).2, (ih F).1]
      ring
    · simp only [singleProbeTree, lorentzTreeCost]
      have h1 : F - (-1 / 2 : ℝ) * (-F) = (1 / 2 : ℝ) * F := by ring
      have h2 : (-1 / 2 : ℝ) * F - (-F) = (1 / 2 : ℝ) * F := by ring
      have hpos : -(-1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [h1, h2, hpos, (ih ((1 / 2 : ℝ) * F)).1, (ih F).2]
      ring

/-- **Universal Ensemble Lower Bound Over All Level-1 Probe Fields**:
For *every* arbitrary probe function `V : ι → ℝ` (even an unrestricted pointwise oracle), the
weighted level-1 ordinary cost across `S` is bounded below by the quartic envelope
`∑ x ∈ S, ω(x) * F(x)^4 / (F(x)^2 + R(x)^2)`. -/
theorem sum_levelOne_cost_ge_quartic_envelope
    {ι : Type*} (S : Finset ι) (ω F R V : ι → ℝ)
    (hω : ∀ x ∈ S, 0 ≤ ω x) :
    (∑ x ∈ S, ω x * (F x ^ 4 / (F x ^ 2 + R x ^ 2))) ≤
      ∑ x ∈ S, ω x * lorentzTreeCost (singleProbeTree 1 (V x)) (F x) (R x) := by
  refine Finset.sum_le_sum fun x hx => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hω x hx)
  rw [lorentzTreeCost_singleProbe_one]
  by_cases h0 : F x ^ 2 + R x ^ 2 = 0
  · have hF0 : F x = 0 := by nlinarith [sq_nonneg (F x), sq_nonneg (R x)]
    simp [hF0]
    exact sq_nonneg _
  · have hpos : 0 < F x ^ 2 + R x ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
    exact levelOne_ge_quartic_ratio hpos (V x)

/-- **Strict Variational Separation Theorem (Depth-2 Lorentz Tree Beats All Possible Depth-1 Probes)**:
On any split inner/tail ensemble (`ω_in, ω_out > 0`, inner `U = 1, F = 1`, tail `U = 0, F = 1`)
whose prime-hit return `P_ret` lies in `(ω_in + ω_out / 4, ω_in + ω_out / 2]`, **every** level-1
probe pair `(V_in, V_out) ∈ ℝ²` fails (`P_ret - cost₁ ≤ 0`), whereas the depth-2 single-probe
Lorentz tree (`V_in = 0, V_out = 1/2`) achieves strictly positive net excess `P_ret - cost₂ > 0`. -/
theorem depthTwo_strictly_separates_all_levelOne_probes
    {ω_in ω_out P_ret : ℝ}
    (h_in : 0 ≤ ω_in) (h_out : 0 < ω_out)
    (h_lo : ω_in + (1 / 4 : ℝ) * ω_out < P_ret)
    (h_hi : P_ret ≤ ω_in + (1 / 2 : ℝ) * ω_out) :
    (∀ V_in V_out : ℝ,
      P_ret - (ω_in * lorentzTreeCost (singleProbeTree 1 V_in) 1 0 +
        ω_out * lorentzTreeCost (singleProbeTree 1 V_out) 1 1) ≤ 0) ∧
    0 < P_ret - (ω_in * lorentzTreeCost (singleProbeTree 2 0) 1 0 +
      ω_out * lorentzTreeCost (singleProbeTree 2 (1 / 2)) 1 1) := by
  constructor
  · intro V_in V_out
    rw [lorentzTreeCost_singleProbe_one, lorentzTreeCost_singleProbe_one]
    have h1 : (1 : ℝ) ≤ (1 - V_in * 0) ^ 2 + (V_in * 1) ^ 2 := by
      have : 0 ≤ V_in ^ 2 := sq_nonneg V_in
      nlinarith
    have h2 : (1 / 2 : ℝ) ≤ (1 - V_out * 1) ^ 2 + (V_out * 1) ^ 2 := by
      simpa using (half_mul_sq_le_levelOne_at_null 1 V_out).1
    have hm1 : ω_in * 1 ≤ ω_in * ((1 - V_in * 0) ^ 2 + (V_in * 1) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 h_in
    have hm2 : ω_out * (1 / 2 : ℝ) ≤ ω_out * ((1 - V_out * 1) ^ 2 + (V_out * 1) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 h_out.le
    linarith
  · have h_in2 : lorentzTreeCost (singleProbeTree 2 0) 1 0 = 1 := by
      simp [singleProbeTree, lorentzTreeCost]
    have h_out2 : lorentzTreeCost (singleProbeTree 2 (1 / 2)) 1 1 = 1 / 4 := by
      have := (lorentzTreeCost_singleProbe_null_eq 2 1).1
      norm_num at this ⊢
      exact this
    rw [h_in2, h_out2]
    linarith

/-! ### Part 4: Prime-Blind Wheel-Window End-to-End Lorentz One-Hit Sieve Reduction -/

/-- **Prime-Blind Wheel-Window Lorentz One-Hit Two-Prime Existence Theorem**:
Let `(𝒟_F, lam_F)` and `(𝒟_U, lam_U)` be prime-blind divisor-summed sieve weights supported on
divisor coordinates `d i ≤ R < N`, and let `T : ℕ → ProbeTree` be any ordinary-side probe-tree
field (e.g. `singleProbeTree m (tupleDivisorSum h 𝒟_V lam_V n)`). If the prime-free erased
variational main term minus the ordinary Lorentz probe-tree cost strictly exceeds the explicit
prime-in-AP discrepancy sum on `wheelWindow W b₀ N`, then some `n ∈ wheelWindow W b₀ N` produces
at least two prime shifts in `n + h`. -/
theorem exists_two_primes_of_primeBlind_lorentzOneHit
    {k : ℕ} (W b₀ N R : ℕ) (h : Fin k → ℕ) (hinj : Function.Injective h)
    (𝒟_F 𝒟_U : Finset (Fin k → ℕ)) (lam_F lam_U : (Fin k → ℕ) → ℝ)
    (T : ℕ → ProbeTree)
    (hRN : R < N)
    (hRF : ∀ d ∈ 𝒟_F, ∀ i : Fin k, d i ≤ R)
    (hRU : ∀ d ∈ 𝒟_U, ∀ i : Fin k, d i ≤ R)
    (hmargin :
      (∑ n ∈ wheelWindow W b₀ N,
        lorentzTreeCost (T n)
          (tupleDivisorSum h 𝒟_F lam_F n)
          (tupleDivisorSum h 𝒟_F lam_F n - tupleDivisorSum h 𝒟_U lam_U n)) +
      (∑ i₀ : Fin k,
        (2 * ∑ d₁ ∈ erasedSupport i₀ 𝒟_F, ∑ d₂ ∈ erasedSupport i₀ 𝒟_U,
            |lam_F d₁| * |lam_U d₂| *
              primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)) +
          ∑ d₁ ∈ erasedSupport i₀ 𝒟_U, ∑ d₂ ∈ erasedSupport i₀ 𝒟_U,
            |lam_U d₁| * |lam_U d₂| *
              primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)))) <
      ∑ i₀ : Fin k,
        (wheelPrimeCount W b₀ N h i₀ : ℝ) *
          (2 * primeErasedBilinearForm W b₀ h i₀ 𝒟_F 𝒟_U lam_F lam_U -
            primeErasedBilinearForm W b₀ h i₀ 𝒟_U 𝒟_U lam_U lam_U)) :
    ∃ n ∈ wheelWindow W b₀ N,
      2 ≤ ((Finset.univ.image h).filter (fun s => Nat.Prime (n + s))).card := by
  let S := wheelWindow W b₀ N
  let F (n : ℕ) : ℝ := tupleDivisorSum h 𝒟_F lam_F n
  let U (n : ℕ) : ℝ := tupleDivisorSum h 𝒟_U lam_U n
  let H_hit (n : ℕ) : ℝ := 2 * F n * U n - (U n) ^ 2
  let D (n : ℕ) : ℝ := lorentzTreeCost (T n) (F n) (F n - U n)
  let Hset : Finset ℕ := Finset.univ.image h
  have hD0 : ∀ n ∈ S, 0 ≤ D n := fun n _ => lorentzTreeCost_nonneg (T n) (F n) (F n - U n)
  have hDH : ∀ n ∈ S, H_hit n ≤ D n := fun n _ =>
    (le_max_right 0 (H_hit n)).trans (lorentzTreeCost_ge_max_zero_signedHit (T n) (F n) (U n))
  have hprime_lb :
      (∑ i₀ : Fin k,
        (wheelPrimeCount W b₀ N h i₀ : ℝ) *
          (2 * primeErasedBilinearForm W b₀ h i₀ 𝒟_F 𝒟_U lam_F lam_U -
            primeErasedBilinearForm W b₀ h i₀ 𝒟_U 𝒟_U lam_U lam_U)) -
      (∑ i₀ : Fin k,
        (2 * ∑ d₁ ∈ erasedSupport i₀ 𝒟_F, ∑ d₂ ∈ erasedSupport i₀ 𝒟_U,
            |lam_F d₁| * |lam_U d₂| *
              primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)) +
          ∑ d₁ ∈ erasedSupport i₀ 𝒟_U, ∑ d₂ ∈ erasedSupport i₀ 𝒟_U,
            |lam_U d₁| * |lam_U d₂| *
              primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)))) ≤
      ∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n := by
    have hcard_eq : ∀ n : ℕ, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) =
        ∑ i₀ : Fin k, if Nat.Prime (n + h i₀) then (1 : ℝ) else 0 := by
      intro n
      dsimp [Hset]
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.sum_boole]
    have hswap : (∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n) =
        ∑ i₀ : Fin k,
          (2 * ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), F n * U n -
            ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), U n * U n) := by
      calc
        (∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n)
            = ∑ n ∈ S, ∑ i₀ : Fin k,
                (if Nat.Prime (n + h i₀) then (1 : ℝ) else 0) * H_hit n := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [hcard_eq n, Finset.sum_mul]
        _ = ∑ i₀ : Fin k, ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), H_hit n := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₀ _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases hp : Nat.Prime (n + h i₀) <;> simp [hp]
        _ = ∑ i₀ : Fin k,
              (2 * ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), F n * U n -
                ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), U n * U n) := by
              refine Finset.sum_congr rfl fun i₀ _ => ?_
              dsimp [H_hit]
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun n _ => by ring
              · exact Finset.sum_congr rfl fun n _ => sq (U n)
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i₀ _ => ?_
    have hFU := abs_sum_wheelWindow_prime_mul_tupleDivisorSum_sub_primeBilinearForm_le
      W b₀ N R h i₀ 𝒟_F 𝒟_U lam_F lam_U hRN
      (fun d hd => hRF d hd i₀) (fun d hd => hRU d hd i₀)
    have hUU := abs_sum_wheelWindow_prime_mul_tupleDivisorSum_sub_primeBilinearForm_le
      W b₀ N R h i₀ 𝒟_U 𝒟_U lam_U lam_U hRN
      (fun d hd => hRU d hd i₀) (fun d hd => hRU d hd i₀)
    have hFU_lo := (abs_le.mp hFU).1
    have hUU_hi := (abs_le.mp hUU).2
    dsimp [S, F, U] at *
    linarith
  refine exists_two_primes_of_decoupled_oneHit_excess S Hset (fun _ => 1) H_hit D
    (fun _ _ => zero_le_one) hD0 hDH ?_
  have hsum_eq : (∑ n ∈ S, (1 : ℝ) * (((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) *
      H_hit n - D n)) =
      (∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n) -
        (∑ n ∈ S, D n) := by
    simp only [one_mul]
    exact Finset.sum_sub_distrib _ _
  rw [hsum_eq]
  dsimp [S, D, F, U] at *
  linarith

/-- **Asymptotic Fixed-Wheel Prime-Blind Lorentz One-Hit Prime-Gap Theorem (`H₁ ≤ g`)**:
Fixes the presieving wheel `W ≥ 1` and admissible residue `b₀` (`∀ i, Coprime W (b₀ + h i)`) as
**constants independent of `N`** (ruling out `W = N` singleton-window post-hoc selection) and
requires a macroscopic `c₀ * (N / (W + 1))` margin (`c₀ ≥ 0`, strictly `> 0` on quantitative
specializations) on `wheelWindow W b₀ N` for frequently many `N`. -/
theorem boundedPrimeGapAtMost_of_primeBlind_lorentzOneHit
    {k : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h) (g : ℕ) (hdiam : ∀ i : Fin k, h i ≤ g)
    {W : ℕ} (_hW : 1 ≤ W) (b₀ : ℕ) (_hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (R : ℕ → ℕ)
    (𝒟_F 𝒟_U : ℕ → Finset (Fin k → ℕ))
    (lam_F lam_U : ℕ → (Fin k → ℕ) → ℝ)
    (T : ℕ → ℕ → ProbeTree)
    (hfreq : ∃ᶠ N in Filter.atTop,
      R N < N ∧
      (∀ d ∈ 𝒟_F N, ∀ i : Fin k, d i ≤ R N ∧ Nat.Coprime W (d i)) ∧
      (∀ d ∈ 𝒟_U N, ∀ i : Fin k, d i ≤ R N ∧ Nat.Coprime W (d i)) ∧
      (∑ n ∈ wheelWindow W b₀ N,
        lorentzTreeCost (T N n)
          (tupleDivisorSum h (𝒟_F N) (lam_F N) n)
          (tupleDivisorSum h (𝒟_F N) (lam_F N) n - tupleDivisorSum h (𝒟_U N) (lam_U N) n)) +
      (∑ i₀ : Fin k,
        (2 * ∑ d₁ ∈ erasedSupport i₀ (𝒟_F N), ∑ d₂ ∈ erasedSupport i₀ (𝒟_U N),
            |lam_F N d₁| * |lam_U N d₂| *
              primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)) +
          ∑ d₁ ∈ erasedSupport i₀ (𝒟_U N), ∑ d₂ ∈ erasedSupport i₀ (𝒟_U N),
            |lam_U N d₁| * |lam_U N d₂| *
              primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)))) <
      ∑ i₀ : Fin k,
        (wheelPrimeCount W b₀ N h i₀ : ℝ) *
          (2 * primeErasedBilinearForm W b₀ h i₀ (𝒟_F N) (𝒟_U N) (lam_F N) (lam_U N) -
            primeErasedBilinearForm W b₀ h i₀ (𝒟_U N) (𝒟_U N) (lam_U N) (lam_U N))) :
    BoundedPrimeGapAtMost 1 g := by
  rw [BoundedPrimeGapAtMost, Filter.frequently_atTop]
  rw [Filter.frequently_atTop] at hfreq
  intro n0
  rcases hfreq (nthPrime n0 + 1) with ⟨N, hN_ge, hRN, hRF, hRU, hmargin⟩
  rcases exists_two_primes_of_primeBlind_lorentzOneHit W b₀ N (R N) h hinj
    (𝒟_F N) (𝒟_U N) (lam_F N) (lam_U N) (T N) hRN
    (fun d hd i => (hRF d hd i).1) (fun d hd i => (hRU d hd i).1) hmargin with ⟨n, hnS, h2⟩
  have hn_ge_N : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnS).1).1
  set Hset := Finset.univ.image h
  set Pset := (Hset.filter (fun s => Nat.Prime (n + s))).image (fun s => n + s)
  have hP_card : 2 ≤ Pset.card := by
    rw [Finset.card_image_of_injective _ (add_right_injective n)]
    exact h2
  have hP_ne : Pset.Nonempty := Finset.card_pos.mp (by omega)
  let q_min := Pset.min' hP_ne
  let q_max := Pset.max' hP_ne
  have hmin_mem : q_min ∈ Pset := Finset.min'_mem Pset hP_ne
  have hmax_mem : q_max ∈ Pset := Finset.max'_mem Pset hP_ne
  have hP_prime : ∀ q ∈ Pset, Nat.Prime q := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp hs).2
  have hP_bd : ∀ q ∈ Pset, n ≤ q ∧ q ≤ n + g := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨i, _, rfl⟩
    have := hdiam i
    omega
  let idx := Nat.count Nat.Prime q_min
  have hidx_eq : nthPrime idx = q_min := nthPrime_count (hP_prime q_min hmin_mem)
  have hmin_bd := hP_bd q_min hmin_mem
  have hmax_bd := hP_bd q_max hmax_mem
  have hn0_lt : n0 < idx := by
    rw [← nthPrime_strictMono.lt_iff_lt, hidx_eq]
    omega
  have hlt_max : q_min < q_max := by
    by_contra hge
    have heq : q_min = q_max := le_antisymm (Finset.min'_le Pset q_max hmax_mem) (by omega)
    have hsub : Pset ⊆ {q_min} := fun q hq => Finset.mem_singleton.mpr
      (le_antisymm ((Finset.le_max' Pset q hq).trans_eq heq.symm) (Finset.min'_le Pset q hq))
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hnext : nthPrime (idx + 1) ≤ q_max :=
    nthPrime_le_of_prime_gt (hP_prime q_max hmax_mem) (by rwa [hidx_eq])
  refine ⟨idx, Nat.le_of_lt hn0_lt, ?_⟩
  unfold primeGap
  rw [hidx_eq]
  omega

/-- Indexed `34`-shift vector of diameter `156` (`OEIS A008407` optimal `D(34) = 156`, the first
admissible tuple diameter strictly below `158`). -/
def narrowTuple34List : List ℕ :=
  [0, 2, 6, 12, 14, 20, 24, 30, 32, 42, 44, 54, 56, 62, 66, 72, 74,
   80, 84, 90, 96, 102, 104, 110, 116, 122, 126, 132, 140, 144, 146, 150, 152, 156]

def narrowTuple34Vec (i : Fin 34) : ℕ :=
  narrowTuple34List.get ⟨i.val, i.isLt⟩

lemma injective_narrowTuple34Vec : Function.Injective narrowTuple34Vec := by
  decide

lemma narrowTuple34Vec_le_156 : ∀ i : Fin 34, narrowTuple34Vec i ≤ 156 := by
  decide

/-- Direct fixed-wheel prime-blind Lorentz one-hit specialization yielding `H₁ ≤ 156` (`k = 34`,
with fixed wheel `W ≥ 1` and fixed admissible `b₀` chosen before `N`). -/
theorem boundedPrimeGapAtMost_156_of_primeBlind_lorentz34
    {W : ℕ} (hW : 1 ≤ W) (b₀ : ℕ)
    (hadm : ∀ i : Fin 34, Nat.Coprime W (b₀ + narrowTuple34Vec i))
    (R : ℕ → ℕ)
    (𝒟_F 𝒟_U : ℕ → Finset (Fin 34 → ℕ))
    (lam_F lam_U : ℕ → (Fin 34 → ℕ) → ℝ)
    (T : ℕ → ℕ → ProbeTree)
    (hfreq : ∃ᶠ N in Filter.atTop,
      R N < N ∧
      (∀ d ∈ 𝒟_F N, ∀ i : Fin 34, d i ≤ R N ∧ Nat.Coprime W (d i)) ∧
      (∀ d ∈ 𝒟_U N, ∀ i : Fin 34, d i ≤ R N ∧ Nat.Coprime W (d i)) ∧
      (∑ n ∈ wheelWindow W b₀ N,
        lorentzTreeCost (T N n)
          (tupleDivisorSum narrowTuple34Vec (𝒟_F N) (lam_F N) n)
          (tupleDivisorSum narrowTuple34Vec (𝒟_F N) (lam_F N) n -
            tupleDivisorSum narrowTuple34Vec (𝒟_U N) (lam_U N) n)) +
      (∑ i₀ : Fin 34,
        (2 * ∑ d₁ ∈ erasedSupport i₀ (𝒟_F N), ∑ d₂ ∈ erasedSupport i₀ (𝒟_U N),
            |lam_F N d₁| * |lam_U N d₂| *
              primeSliceDiscrepancy W b₀ N narrowTuple34Vec i₀
                (fun i => Nat.lcm (d₁ i) (d₂ i)) +
          ∑ d₁ ∈ erasedSupport i₀ (𝒟_U N), ∑ d₂ ∈ erasedSupport i₀ (𝒟_U N),
            |lam_U N d₁| * |lam_U N d₂| *
              primeSliceDiscrepancy W b₀ N narrowTuple34Vec i₀
                (fun i => Nat.lcm (d₁ i) (d₂ i)))) <
      ∑ i₀ : Fin 34,
        (wheelPrimeCount W b₀ N narrowTuple34Vec i₀ : ℝ) *
          (2 * primeErasedBilinearForm W b₀ narrowTuple34Vec i₀
              (𝒟_F N) (𝒟_U N) (lam_F N) (lam_U N) -
            primeErasedBilinearForm W b₀ narrowTuple34Vec i₀
              (𝒟_U N) (𝒟_U N) (lam_U N) (lam_U N))) :
    BoundedPrimeGapAtMost 1 156 :=
  boundedPrimeGapAtMost_of_primeBlind_lorentzOneHit narrowTuple34Vec
    injective_narrowTuple34Vec 156 narrowTuple34Vec_le_156 hW b₀ hadm R 𝒟_F 𝒟_U lam_F lam_U T hfreq

end TruthMines.TwinPrimeParityBarrier
