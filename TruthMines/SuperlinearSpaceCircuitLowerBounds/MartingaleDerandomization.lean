import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.SuperlinearSpaceCircuitLowerBounds.CrossingWireSlices

/-!
# Exact Natural-Number Multiplicative Doob Martingale Derandomization

This module resolves Open Question 2 (Part 1) of Ryan Williams (*A Simpler Superlinear Circuit
Lower Bound for Linear Space*, December 13, 2026) by giving an exact deterministic natural-number
pessimistic-estimator derandomization of the Azuma-Hoeffding balanced bucket permutation on
`g = k * b` grid rows/columns with `b = Θ(q² log k)`.

## Key Mathematical Ideas

1. **Contiguous Bucket Partition & Closed-Form Integer Numerators**:
   Partition `Fin (k * b)` into `k` contiguous buckets `B_s = {s * b + i | i < b}` (`s : Fin k`).
   At step `m ≤ k * b` with `u = k * b - m` remaining unused vertices `U : Finset (Fin (k * b))`,
   clearing the denominator `D(u) = max 1 u * max 1 (u - 1)` turns every conditional expectation
   `E[Y_{s,t}(π) | π(0), ..., π(m-1)]` into an exact natural number `pairExpNum`.

2. **Pointwise Additive Slot-Bound Decomposition**:
   On every step `m < k * b` and every pair of distinct slots `i ≠ j`, the one-step conditional
   expectation increment satisfies
   `|slotExp_{m+1}(r, i, j) - slotExp_m(i, j)| ≤ slotStepBound(i) + slotStepBound(j)`,
   where `slotStepBound(idx)` is `H` when `idx = m`, `H / u` when `m < idx`, and `0` when
   `idx < m`. Summing over `(i, j) ∈ B_s × B_t` yields `≤ 2 b H` on the `2 b` active steps and
   `≤ ((u_s + u_t) / u) b H` on passive steps, giving total variance proxy `≤ 11 b³ H²` across all
   `k * b` steps without round-robin re-indexing.

3. **Exact `ℕ`-Cleared Multiplicative Pessimistic Estimator**:
   With step size `η = 1 / (44 q b H)`, every multiplicative factor `1 + η Δ_{m+1}^{(s,t)}(r)` has
   a strictly positive step-only denominator `44 q b H D(u) D(u - 1)` and positive `ℕ` numerator
   `stepFactorNum`, whose conditional expectation over `r ∈ U` equals `1` identically. Greedy
   selection over `r ∈ U` in pure `ℕ` arithmetic maintains `Ψ_g(π*) ≤ Ψ_0 = k(k - 1)/2 < k²`;
   combining `exp(x - 2x²) ≤ 1 + x` (`x ≥ -1/2`) and `2 ≤ exp 1` proves every bucket pair
   `s < t` satisfies `Y_{s,t}(π*) < b² μ + (1 / q) b² H` when `b = 176 q² bitLen k`.
-/

namespace TruthMines.SuperlinearSpaceCircuitLowerBounds

open scoped BigOperators

/-! ## Section 1: Contiguous Buckets and Matrix Totals -/

/-- The `i`-th slot (`i : Fin b`) inside bucket `s : Fin k` in `Fin (k * b)`. -/
def bucketSlot (k b : ℕ) (s : Fin k) (i : Fin b) : Fin (k * b) :=
  ⟨s.val * b + i.val, by
    have hs : (s.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt s.isLt)
    have hi := i.isLt
    nlinarith⟩

lemma bucketSlot_div {k b : ℕ} (hb : 1 ≤ b) (s : Fin k) (i : Fin b) :
    (bucketSlot k b s i).val / b = s.val := by
  dsimp [bucketSlot]
  rw [Nat.mul_comm s.val b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.isLt, add_zero]

lemma bucketSlot_mod {k b : ℕ} (s : Fin k) (i : Fin b) :
    (bucketSlot k b s i).val % b = i.val := by
  dsimp [bucketSlot]
  rw [Nat.mul_comm s.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

lemma bucketSlot_ne_of_ne {k b : ℕ} {s t : Fin k} (hst : s ≠ t) (i j : Fin b) :
    bucketSlot k b s i ≠ bucketSlot k b t j := by
  have hb : 1 ≤ b := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  intro h
  apply hst
  apply Fin.ext
  have hval : (bucketSlot k b s i).val = (bucketSlot k b t j).val := congrArg Fin.val h
  have hdiv := congrArg (· / b) hval
  simpa [bucketSlot_div hb] using hdiv

lemma bucketSlot_injective (k b : ℕ) (s : Fin k) :
    Function.Injective (bucketSlot k b s) := by
  intro i₁ i₂ h
  apply Fin.ext
  have hval : (bucketSlot k b s i₁).val = (bucketSlot k b s i₂).val := congrArg Fin.val h
  have hmod := congrArg (· % b) hval
  simpa [bucketSlot_mod] using hmod

/-- Total crossing weight between bucket `s` and bucket `t` under assignment `π`. -/
def bucketCrossingCost {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (π : Fin (k * b) → Fin (k * b)) (s t : Fin k) : ℕ :=
  ∑ i : Fin b, ∑ j : Fin b, κ (π (bucketSlot k b s i)) (π (bucketSlot k b t j))

/-- Total sum of all entries of `κ`. When `κ v v = 0`, this equals the sum over all `g(g - 1)`
ordered pairs of distinct vertices. -/
def matrixTotal {g : ℕ} (κ : Fin g → Fin g → ℕ) : ℕ :=
  ∑ v : Fin g, ∑ w : Fin g, κ v w

/-! ## Section 2: Cleared-Denominator Conditional Expectation -/

/-- Step-only denominator `max 1 u * max 1 (u - 1)` clearing `u` and `u * (u - 1)`. -/
def stepDenom (u : ℕ) : ℕ :=
  max 1 u * max 1 (u - 1)

lemma stepDenom_pos (u : ℕ) : 0 < stepDenom u := by
  unfold stepDenom
  have h1 : 0 < max 1 u := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 u)
  have h2 : 0 < max 1 (u - 1) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (u - 1))
  exact Nat.mul_pos h1 h2

lemma stepDenom_cast_pos (u : ℕ) : (0 : ℝ) < (stepDenom u : ℝ) := by
  exact_mod_cast stepDenom_pos u

lemma stepDenom_eq_mul_of_one_le {u : ℕ} (hu : 1 ≤ u) :
    stepDenom u = u * max 1 (u - 1) := by
  unfold stepDenom
  rw [max_eq_right hu]

lemma stepDenom_eq_mul_sub_of_two_le {u : ℕ} (hu : 2 ≤ u) :
    stepDenom u = u * (u - 1) := by
  unfold stepDenom
  have hu1 : 1 ≤ u := by omega
  have hu2 : 1 ≤ u - 1 := by omega
  rw [max_eq_right hu1, max_eq_right hu2]

/-- Cleared `ℕ` numerator for a single pair of slots `(i, j)` after `m` prefix choices `pref`
with remaining vertex pool `U`. -/
def slotExpNum {g : ℕ} (κ : Fin g → Fin g → ℕ) (m : ℕ) (pref : Fin g → Fin g)
    (U : Finset (Fin g)) (i j : Fin g) : ℕ :=
  let u := U.card
  if i.val < m then
    if j.val < m then
      stepDenom u * κ (pref i) (pref j)
    else
      max 1 (u - 1) * ∑ w ∈ U, κ (pref i) w
  else
    if j.val < m then
      max 1 (u - 1) * ∑ v ∈ U, κ v (pref j)
    else
      ∑ v ∈ U, ∑ w ∈ U, κ v w

/-- Cleared `ℕ` numerator for the total conditional expectation between buckets `s` and `t`. -/
def pairExpNum {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ) (m : ℕ)
    (pref : Fin (k * b) → Fin (k * b)) (U : Finset (Fin (k * b))) (s t : Fin k) : ℕ :=
  ∑ i : Fin b, ∑ j : Fin b,
    slotExpNum κ m pref U (bucketSlot k b s i) (bucketSlot k b t j)

/-- Exact real conditional expectation for a single pair of slots `(i, j)`. -/
noncomputable def slotExpReal {g : ℕ} (κ : Fin g → Fin g → ℕ) (m : ℕ) (pref : Fin g → Fin g)
    (U : Finset (Fin g)) (i j : Fin g) : ℝ :=
  (slotExpNum κ m pref U i j : ℝ) / (stepDenom U.card : ℝ)

/-- Exact real conditional expectation between buckets `s` and `t`. -/
noncomputable def pairExpReal {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ) (m : ℕ)
    (pref : Fin (k * b) → Fin (k * b)) (U : Finset (Fin (k * b))) (s t : Fin k) : ℝ :=
  (pairExpNum κ m pref U s t : ℝ) / (stepDenom U.card : ℝ)

lemma pairExpReal_eq_sum {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ) (m : ℕ)
    (pref : Fin (k * b) → Fin (k * b)) (U : Finset (Fin (k * b))) (s t : Fin k) :
    pairExpReal κ m pref U s t =
      ∑ i : Fin b, ∑ j : Fin b,
        slotExpReal κ m pref U (bucketSlot k b s i) (bucketSlot k b t j) := by
  unfold pairExpReal pairExpNum slotExpReal
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]

lemma slotExpReal_lt_lt {g : ℕ} (κ : Fin g → Fin g → ℕ) (m : ℕ) (pref : Fin g → Fin g)
    (U : Finset (Fin g)) {i j : Fin g} (hi : i.val < m) (hj : j.val < m) :
    slotExpReal κ m pref U i j = (κ (pref i) (pref j) : ℝ) := by
  unfold slotExpReal slotExpNum
  simp only [ite_eq_left hi, ite_eq_left hj, Nat.cast_mul]
  have hpos : (stepDenom U.card : ℝ) ≠ 0 := ne_of_gt (stepDenom_cast_pos U.card)
  exact mul_div_cancel_left₀ _ hpos

lemma slotExpReal_lt_ge {g : ℕ} (κ : Fin g → Fin g → ℕ) (m : ℕ) (pref : Fin g → Fin g)
    (U : Finset (Fin g)) (hu : 1 ≤ U.card) {i j : Fin g} (hi : i.val < m) (hj : ¬(j.val < m)) :
    slotExpReal κ m pref U i j = (∑ w ∈ U, (κ (pref i) w : ℝ)) / (U.card : ℝ) := by
  unfold slotExpReal slotExpNum
  simp only [ite_eq_left hi, ite_eq_right hj, stepDenom_eq_mul_of_one_le hu, Nat.cast_mul]
  have hm1 : ((max 1 (U.card - 1) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < max 1 (U.card - 1) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    exact_mod_cast ne_of_gt this
  rw [mul_comm (U.card : ℝ) _, mul_div_mul_left _ _ hm1]
  push_cast
  rfl

lemma slotExpReal_ge_lt {g : ℕ} (κ : Fin g → Fin g → ℕ) (m : ℕ) (pref : Fin g → Fin g)
    (U : Finset (Fin g)) (hu : 1 ≤ U.card) {i j : Fin g} (hi : ¬(i.val < m)) (hj : j.val < m) :
    slotExpReal κ m pref U i j = (∑ v ∈ U, (κ v (pref j) : ℝ)) / (U.card : ℝ) := by
  unfold slotExpReal slotExpNum
  simp only [ite_eq_right hi, ite_eq_left hj, stepDenom_eq_mul_of_one_le hu, Nat.cast_mul]
  have hm1 : ((max 1 (U.card - 1) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < max 1 (U.card - 1) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    exact_mod_cast ne_of_gt this
  rw [mul_comm (U.card : ℝ) _, mul_div_mul_left _ _ hm1]
  push_cast
  rfl

lemma slotExpReal_ge_ge {g : ℕ} (κ : Fin g → Fin g → ℕ) (m : ℕ) (pref : Fin g → Fin g)
    (U : Finset (Fin g)) (hu : 2 ≤ U.card) {i j : Fin g} (hi : ¬(i.val < m)) (hj : ¬(j.val < m)) :
    slotExpReal κ m pref U i j =
      (∑ v ∈ U, ∑ w ∈ U, (κ v w : ℝ)) / ((U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ)) := by
  unfold slotExpReal slotExpNum
  simp only [ite_eq_right hi, ite_eq_right hj, stepDenom_eq_mul_sub_of_two_le hu]
  push_cast
  rfl

lemma pairExpReal_zero {k b : ℕ} (hk : 2 ≤ k) (hb : 1 ≤ b)
    (κ : Fin (k * b) → Fin (k * b) → ℕ) (pref : Fin (k * b) → Fin (k * b)) (s t : Fin k) :
    pairExpReal κ 0 pref Finset.univ s t =
      (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) /
        (((k * b : ℕ) : ℝ) * ((k * b - 1 : ℕ) : ℝ)) := by
  have hcard : (Finset.univ : Finset (Fin (k * b))).card = k * b := by simp
  have hu2 : 2 ≤ (Finset.univ : Finset (Fin (k * b))).card := by
    rw [hcard]; nlinarith
  rw [pairExpReal_eq_sum]
  have hterm : ∀ (i j : Fin b),
      slotExpReal κ 0 pref Finset.univ (bucketSlot k b s i) (bucketSlot k b t j) =
        (matrixTotal κ : ℝ) / (((k * b : ℕ) : ℝ) * ((k * b - 1 : ℕ) : ℝ)) := by
    intro i j
    rw [slotExpReal_ge_ge κ 0 pref Finset.univ hu2 (Nat.not_lt_zero _) (Nat.not_lt_zero _)]
    rw [hcard]
    unfold matrixTotal
    push_cast
    rfl
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma pairExpReal_full {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (π : Fin (k * b) → Fin (k * b)) (U : Finset (Fin (k * b))) (s t : Fin k) :
    pairExpReal κ (k * b) π U s t = (bucketCrossingCost κ π s t : ℝ) := by
  rw [pairExpReal_eq_sum]
  unfold bucketCrossingCost
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact slotExpReal_lt_lt κ (k * b) π U (bucketSlot k b s i).isLt (bucketSlot k b t j).isLt

/-! ## Section 3: One-Step Martingale Identity and Pointwise Slot Increment Bounds -/

lemma sum_offDiag_le {g H : ℕ} (κ : Fin g → Fin g → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H)
    (S : Finset (Fin g)) :
    (∑ v ∈ S, ∑ w ∈ S, (κ v w : ℝ)) ≤
      (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * (H : ℝ) := by
  have hinner : ∀ v ∈ S,
      (∑ w ∈ S, (κ v w : ℝ)) ≤ ((S.card - 1 : ℕ) : ℝ) * (H : ℝ) := by
    intro v hv
    rw [← Finset.add_sum_erase S (fun w => (κ v w : ℝ)) hv, hdiag v, Nat.cast_zero, zero_add]
    calc
      (∑ w ∈ S.erase v, (κ v w : ℝ)) ≤ ∑ _w ∈ S.erase v, (H : ℝ) :=
        Finset.sum_le_sum fun w _ => by exact_mod_cast hbound v w
      _ = ((S.erase v).card : ℝ) * (H : ℝ) := by simp
      _ = ((S.card - 1 : ℕ) : ℝ) * (H : ℝ) := by rw [Finset.card_erase_of_mem hv]
  calc
    (∑ v ∈ S, ∑ w ∈ S, (κ v w : ℝ)) ≤ ∑ _v ∈ S, ((S.card - 1 : ℕ) : ℝ) * (H : ℝ) :=
      Finset.sum_le_sum hinner
    _ = (S.card : ℝ) * (((S.card - 1 : ℕ) : ℝ) * (H : ℝ)) := by simp
    _ = (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * (H : ℝ) := by ring

lemma double_sum_erase_zero_diag {g : ℕ} (f : Fin g → Fin g → ℝ)
    (S : Finset (Fin g)) {r : Fin g} (hr : r ∈ S) (hrr : f r r = 0) :
    (∑ v ∈ S, ∑ w ∈ S, f v w) =
      (∑ v ∈ S.erase r, ∑ w ∈ S.erase r, f v w) +
        ∑ w ∈ S.erase r, (f r w + f w r) := by
  rw [← Finset.add_sum_erase S _ hr]
  rw [← Finset.add_sum_erase S (fun w => f r w) hr, hrr, zero_add]
  have hrest :
      (∑ v ∈ S.erase r, ∑ w ∈ S, f v w) =
        (∑ v ∈ S.erase r, f v r) + ∑ v ∈ S.erase r, ∑ w ∈ S.erase r, f v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact (Finset.add_sum_erase S (fun w => f v w) hr).symm
  rw [hrest, Finset.sum_add_distrib]
  ring

lemma slotExpReal_nonneg {g : ℕ} (κ : Fin g → Fin g → ℕ) (m : ℕ) (pref : Fin g → Fin g)
    (U : Finset (Fin g)) (i j : Fin g) :
    0 ≤ slotExpReal κ m pref U i j := by
  unfold slotExpReal
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (stepDenom_cast_pos _))

lemma slotExpReal_le_H {g H : ℕ} (κ : Fin g → Fin g → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H)
    (m : ℕ) (pref : Fin g → Fin g) (U : Finset (Fin g))
    (hcard : U.card = g - m) {i j : Fin g} (hij : i ≠ j) :
    slotExpReal κ m pref U i j ≤ (H : ℝ) := by
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · rw [slotExpReal_lt_lt κ m pref U hi hj]
      exact_mod_cast hbound (pref i) (pref j)
    · have hu : 1 ≤ U.card := by have := j.isLt; omega
      rw [slotExpReal_lt_ge κ m pref U hu hi hj]
      have hpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hu
      rw [div_le_iff₀ hpos]
      calc
        (∑ w ∈ U, (κ (pref i) w : ℝ)) ≤ ∑ _w ∈ U, (H : ℝ) :=
          Finset.sum_le_sum fun w _ => by exact_mod_cast hbound (pref i) w
        _ = (H : ℝ) * (U.card : ℝ) := by simp [mul_comm]
  · by_cases hj : j.val < m
    · have hu : 1 ≤ U.card := by have := i.isLt; omega
      rw [slotExpReal_ge_lt κ m pref U hu hi hj]
      have hpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hu
      rw [div_le_iff₀ hpos]
      calc
        (∑ v ∈ U, (κ v (pref j) : ℝ)) ≤ ∑ _v ∈ U, (H : ℝ) :=
          Finset.sum_le_sum fun v _ => by exact_mod_cast hbound v (pref j)
        _ = (H : ℝ) * (U.card : ℝ) := by simp [mul_comm]
    · have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hu2 : 2 ≤ U.card := by
        have := i.isLt; have := j.isLt; omega
      rw [slotExpReal_ge_ge κ m pref U hu2 hi hj]
      have hden_pos : (0 : ℝ) < (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
        have h2 : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U.card - 1)
        exact mul_pos h1 h2
      rw [div_le_iff₀ hden_pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using sum_offDiag_le κ hdiag hbound U

/-- Exact single-slot martingale identity: summing `slotExpReal` at step `m + 1` over all `r ∈ U`
equals `|U| * slotExpReal` at step `m`. -/
lemma sum_slotExpReal_step {g : ℕ} (κ : Fin g → Fin g → ℕ)
    (hdiag : ∀ v, κ v v = 0)
    {m : ℕ} (hm : m < g) (pref : Fin g → Fin g) (U : Finset (Fin g))
    (hcard : U.card = g - m) {i j : Fin g} (hij : i ≠ j) :
    (∑ r ∈ U, slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j) =
      (U.card : ℝ) * slotExpReal κ m pref U i j := by
  have hu1 : 1 ≤ U.card := by omega
  have hu_ne : (U.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : U.card ≠ 0)
  by_cases hi_lt : i.val < m
  · have hi_ne : i ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hi_lt (congrArg Fin.val h)
    have hi_lt1 : i.val < m + 1 := by omega
    by_cases hj_lt : j.val < m
    · have hj_ne : j ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hj_lt (congrArg Fin.val h)
      have hj_lt1 : j.val < m + 1 := by omega
      rw [slotExpReal_lt_lt κ m pref U hi_lt hj_lt]
      have hterm : ∀ r ∈ U,
          slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
            (κ (pref i) (pref j) : ℝ) := by
        intro r _
        rw [slotExpReal_lt_lt _ _ _ _ hi_lt1 hj_lt1,
          Function.update_of_ne hi_ne, Function.update_of_ne hj_ne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    · by_cases hj_eq : j.val = m
      · have hj_fin : j = ⟨m, hm⟩ := Fin.ext hj_eq
        have hj_lt1 : j.val < m + 1 := by omega
        rw [slotExpReal_lt_ge κ m pref U hu1 hi_lt hj_lt]
        have hterm : ∀ r ∈ U,
            slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
              (κ (pref i) r : ℝ) := by
          intro r _
          rw [slotExpReal_lt_lt _ _ _ _ hi_lt1 hj_lt1,
            Function.update_of_ne hi_ne, hj_fin, Function.update_self]
        rw [Finset.sum_congr rfl hterm, mul_div_cancel₀ _ hu_ne]
      · have hj_gt : m < j.val := by omega
        have hj_not_lt1 : ¬(j.val < m + 1) := by omega
        have hu2 : 2 ≤ U.card := by have := j.isLt; omega
        have hum1_ne : ((U.card - 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : U.card - 1 ≠ 0)
        rw [slotExpReal_lt_ge κ m pref U hu1 hi_lt hj_lt]
        let S := ∑ w ∈ U, (κ (pref i) w : ℝ)
        have hterm : ∀ r ∈ U,
            slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
              (S - (κ (pref i) r : ℝ)) / ((U.card - 1 : ℕ) : ℝ) := by
          intro r hr
          have hcard_er : (U.erase r).card = U.card - 1 := Finset.card_erase_of_mem hr
          have her1 : 1 ≤ (U.erase r).card := by omega
          rw [slotExpReal_lt_ge _ _ _ _ her1 hi_lt1 hj_not_lt1,
            Function.update_of_ne hi_ne, hcard_er]
          have hsum_er : (∑ w ∈ U.erase r, (κ (pref i) w : ℝ)) = S - (κ (pref i) r : ℝ) := by
            have := Finset.add_sum_erase U (fun w => (κ (pref i) w : ℝ)) hr
            linarith
          rw [hsum_er]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        change ((U.card : ℝ) * S - S) / ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) * (S / (U.card : ℝ))
        have hcast_sub : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
          rw [Nat.cast_sub hu1, Nat.cast_one]
        rw [mul_div_cancel₀ _ hu_ne]
        have hnum : (U.card : ℝ) * S - S = ((U.card - 1 : ℕ) : ℝ) * S := by
          rw [hcast_sub]; ring
        rw [hnum, mul_div_cancel_left₀ _ hum1_ne]
  · by_cases hi_eq : i.val = m
    · have hi_fin : i = ⟨m, hm⟩ := Fin.ext hi_eq
      have hi_lt1 : i.val < m + 1 := by omega
      by_cases hj_lt : j.val < m
      · have hj_ne : j ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hj_lt (congrArg Fin.val h)
        have hj_lt1 : j.val < m + 1 := by omega
        rw [slotExpReal_ge_lt κ m pref U hu1 hi_lt hj_lt]
        have hterm : ∀ r ∈ U,
            slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
              (κ r (pref j) : ℝ) := by
          intro r _
          rw [slotExpReal_lt_lt _ _ _ _ hi_lt1 hj_lt1,
            hi_fin, Function.update_self, Function.update_of_ne hj_ne]
        rw [Finset.sum_congr rfl hterm, mul_div_cancel₀ _ hu_ne]
      · have hj_ne_m : j.val ≠ m := fun h => hij (Fin.ext (hi_eq.trans h.symm))
        have hj_not_lt1 : ¬(j.val < m + 1) := by omega
        have hu2 : 2 ≤ U.card := by have := j.isLt; omega
        have hum1_ne : ((U.card - 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : U.card - 1 ≠ 0)
        rw [slotExpReal_ge_ge κ m pref U hu2 hi_lt hj_lt]
        have hterm : ∀ r ∈ U,
            slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
              (∑ w ∈ U, (κ r w : ℝ)) / ((U.card - 1 : ℕ) : ℝ) := by
          intro r hr
          have hcard_er : (U.erase r).card = U.card - 1 := Finset.card_erase_of_mem hr
          have her1 : 1 ≤ (U.erase r).card := by omega
          rw [slotExpReal_lt_ge _ _ _ _ her1 hi_lt1 hj_not_lt1,
            hi_fin, Function.update_self, hcard_er]
          congr 1
          rw [← Finset.add_sum_erase U (fun w => (κ r w : ℝ)) hr, hdiag r, Nat.cast_zero, zero_add]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        field_simp [hu_ne, hum1_ne]
    · have hi_gt : m < i.val := by omega
      have hi_not_lt1 : ¬(i.val < m + 1) := by omega
      by_cases hj_lt : j.val < m
      · have hj_ne : j ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hj_lt (congrArg Fin.val h)
        have hj_lt1 : j.val < m + 1 := by omega
        have hu2 : 2 ≤ U.card := by have := i.isLt; omega
        have hum1_ne : ((U.card - 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : U.card - 1 ≠ 0)
        rw [slotExpReal_ge_lt κ m pref U hu1 hi_lt hj_lt]
        let S := ∑ v ∈ U, (κ v (pref j) : ℝ)
        have hterm : ∀ r ∈ U,
            slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
              (S - (κ r (pref j) : ℝ)) / ((U.card - 1 : ℕ) : ℝ) := by
          intro r hr
          have hcard_er : (U.erase r).card = U.card - 1 := Finset.card_erase_of_mem hr
          have her1 : 1 ≤ (U.erase r).card := by omega
          rw [slotExpReal_ge_lt _ _ _ _ her1 hi_not_lt1 hj_lt1,
            Function.update_of_ne hj_ne, hcard_er]
          have hsum_er : (∑ v ∈ U.erase r, (κ v (pref j) : ℝ)) = S - (κ r (pref j) : ℝ) := by
            have := Finset.add_sum_erase U (fun v => (κ v (pref j) : ℝ)) hr
            linarith
          rw [hsum_er]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        change ((U.card : ℝ) * S - S) / ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) * (S / (U.card : ℝ))
        have hcast_sub : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
          rw [Nat.cast_sub hu1, Nat.cast_one]
        rw [mul_div_cancel₀ _ hu_ne]
        have hnum : (U.card : ℝ) * S - S = ((U.card - 1 : ℕ) : ℝ) * S := by
          rw [hcast_sub]; ring
        rw [hnum, mul_div_cancel_left₀ _ hum1_ne]
      · by_cases hj_eq : j.val = m
        · have hj_fin : j = ⟨m, hm⟩ := Fin.ext hj_eq
          have hj_lt1 : j.val < m + 1 := by omega
          have hu2 : 2 ≤ U.card := by have := i.isLt; omega
          have hum1_ne : ((U.card - 1 : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : U.card - 1 ≠ 0)
          rw [slotExpReal_ge_ge κ m pref U hu2 hi_lt hj_lt]
          have hterm : ∀ r ∈ U,
              slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
                (∑ v ∈ U, (κ v r : ℝ)) / ((U.card - 1 : ℕ) : ℝ) := by
            intro r hr
            have hcard_er : (U.erase r).card = U.card - 1 := Finset.card_erase_of_mem hr
            have her1 : 1 ≤ (U.erase r).card := by omega
            rw [slotExpReal_ge_lt _ _ _ _ her1 hi_not_lt1 hj_lt1,
              hj_fin, Function.update_self, hcard_er]
            congr 1
            rw [← Finset.add_sum_erase U (fun v => (κ v r : ℝ)) hr, hdiag r, Nat.cast_zero, zero_add]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
          rw [Finset.sum_comm]
          field_simp [hu_ne, hum1_ne]
        · have hj_gt : m < j.val := by omega
          have hj_not_lt1 : ¬(j.val < m + 1) := by omega
          have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hu3 : 3 ≤ U.card := by
            have := i.isLt; have := j.isLt; omega
          have hu2 : 2 ≤ U.card := by omega
          have hum1_ne : ((U.card - 1 : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : U.card - 1 ≠ 0)
          have hum2_ne : ((U.card - 2 : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : U.card - 2 ≠ 0)
          rw [slotExpReal_ge_ge κ m pref U hu2 hi_lt hj_lt]
          let T := ∑ v ∈ U, ∑ w ∈ U, (κ v w : ℝ)
          have hterm : ∀ r ∈ U,
              slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j =
                (T - ((∑ w ∈ U, (κ r w : ℝ)) + (∑ v ∈ U, (κ v r : ℝ)))) /
                  (((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ)) := by
            intro r hr
            have hcard_er : (U.erase r).card = U.card - 1 := Finset.card_erase_of_mem hr
            have her2 : 2 ≤ (U.erase r).card := by omega
            have hsub2 : U.card - 1 - 1 = U.card - 2 := by omega
            rw [slotExpReal_ge_ge _ _ _ _ her2 hi_not_lt1 hj_not_lt1, hcard_er, hsub2]
            congr 1
            have hds := double_sum_erase_zero_diag (fun v w => (κ v w : ℝ)) U hr
              (by simp [hdiag r])
            have hr1 : (∑ w ∈ U.erase r, (κ r w : ℝ)) = ∑ w ∈ U, (κ r w : ℝ) := by
              rw [← Finset.add_sum_erase U (fun w => (κ r w : ℝ)) hr, hdiag r, Nat.cast_zero, zero_add]
            have hr2 : (∑ w ∈ U.erase r, (κ w r : ℝ)) = ∑ v ∈ U, (κ v r : ℝ) := by
              rw [← Finset.add_sum_erase U (fun v => (κ v r : ℝ)) hr, hdiag r, Nat.cast_zero, zero_add]
            rw [Finset.sum_add_distrib, hr1, hr2] at hds
            change (∑ v ∈ U.erase r, ∑ w ∈ U.erase r, (κ v w : ℝ)) = _
            linarith
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib]
          have hT2 : (∑ x ∈ U, ∑ v ∈ U, (κ v x : ℝ)) = T := by
            dsimp [T]; exact Finset.sum_comm
          change ((U.card : ℝ) * T - (T + ∑ x ∈ U, ∑ v ∈ U, (κ v x : ℝ))) /
              (((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ)) =
            (U.card : ℝ) * (T / ((U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ)))
          rw [hT2]
          have hcast2 : ((U.card - 2 : ℕ) : ℝ) = (U.card : ℝ) - 2 := by
            rw [Nat.cast_sub hu2, Nat.cast_ofNat]
          have hnum : (U.card : ℝ) * T - (T + T) = ((U.card - 2 : ℕ) : ℝ) * T := by
            rw [hcast2]; ring
          rw [hnum]
          field_simp [hu_ne, hum1_ne, hum2_ne]

/-! ## Section 4: Additive Slot-Step Bound and `11 b³ H²` Total Variance Proxy -/

/-- Per-slot bound at step `m` with `u` remaining unused vertices and entry cap `H`. -/
noncomputable def slotStepBound {g : ℕ} (H u m : ℕ) (idx : Fin g) : ℝ :=
  if idx.val = m then (H : ℝ)
  else if m < idx.val then (H : ℝ) / (u : ℝ)
  else 0

lemma slotStepBound_nonneg {g : ℕ} (H u m : ℕ) (idx : Fin g) :
    0 ≤ slotStepBound H u m idx := by
  unfold slotStepBound
  split_ifs
  · exact Nat.cast_nonneg H
  · exact div_nonneg (Nat.cast_nonneg H) (Nat.cast_nonneg u)
  · exact le_refl 0

/-- Pointwise single-slot increment bound covering all active and passive cases uniformly. -/
lemma abs_slotExpReal_step_sub_le {g H : ℕ} (κ : Fin g → Fin g → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H)
    {m : ℕ} (hm : m < g) (pref : Fin g → Fin g) (U : Finset (Fin g))
    (hcard : U.card = g - m) {r : Fin g} (hr : r ∈ U)
    {i j : Fin g} (hij : i ≠ j) :
    |slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j -
        slotExpReal κ m pref U i j| ≤
      slotStepBound H U.card m i + slotStepBound H U.card m j := by
  have hcard_er : (U.erase r).card = g - (m + 1) := by
    rw [Finset.card_erase_of_mem hr, hcard]; omega
  have h0_new : 0 ≤ slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j :=
    slotExpReal_nonneg _ _ _ _ _ _
  have hH_new : slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j ≤ (H : ℝ) :=
    slotExpReal_le_H κ hdiag hbound (m + 1) _ _ hcard_er hij
  have h0_old : 0 ≤ slotExpReal κ m pref U i j := slotExpReal_nonneg _ _ _ _ _ _
  have hH_old : slotExpReal κ m pref U i j ≤ (H : ℝ) :=
    slotExpReal_le_H κ hdiag hbound m _ _ hcard hij
  have habs_H :
      |slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) i j -
          slotExpReal κ m pref U i j| ≤ (H : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  by_cases hi_eq : i.val = m
  · have hbi : slotStepBound H U.card m i = (H : ℝ) := by
      unfold slotStepBound; rw [ite_eq_left hi_eq]
    have hbj : 0 ≤ slotStepBound H U.card m j := slotStepBound_nonneg H U.card m j
    linarith
  · by_cases hj_eq : j.val = m
    · have hbj : slotStepBound H U.card m j = (H : ℝ) := by
        unfold slotStepBound; rw [ite_eq_left hj_eq]
      have hbi : 0 ≤ slotStepBound H U.card m i := slotStepBound_nonneg H U.card m i
      linarith
    · by_cases hi_lt : i.val < m
      · have hi_ne : i ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hi_lt (congrArg Fin.val h)
        have hi_lt1 : i.val < m + 1 := by omega
        have hbi : slotStepBound H U.card m i = 0 := by
          unfold slotStepBound
          have hnot_gt : ¬(m < i.val) := by omega
          rw [ite_eq_right hi_eq, ite_eq_right hnot_gt]
        by_cases hj_lt : j.val < m
        · have hj_ne : j ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hj_lt (congrArg Fin.val h)
          have hj_lt1 : j.val < m + 1 := by omega
          have hbj : slotStepBound H U.card m j = 0 := by
            unfold slotStepBound
            have hnot_gt : ¬(m < j.val) := by omega
            rw [ite_eq_right hj_eq, ite_eq_right hnot_gt]
          rw [slotExpReal_lt_lt _ _ _ _ hi_lt1 hj_lt1, slotExpReal_lt_lt _ _ _ _ hi_lt hj_lt,
            Function.update_of_ne hi_ne, Function.update_of_ne hj_ne, sub_self, abs_zero, hbi, hbj,
            add_zero]
        · have hj_gt : m < j.val := by omega
          have hj_not_lt1 : ¬(j.val < m + 1) := by omega
          have hu2 : 2 ≤ U.card := by have := j.isLt; omega
          have hu1 : 1 ≤ U.card := by omega
          have her1 : 1 ≤ (U.erase r).card := by omega
          have hbj : slotStepBound H U.card m j = (H : ℝ) / (U.card : ℝ) := by
            unfold slotStepBound; rw [ite_eq_right hj_eq, ite_eq_left hj_gt]
          rw [hbi, zero_add, hbj,
            slotExpReal_lt_ge _ _ _ _ her1 hi_lt1 hj_not_lt1,
            slotExpReal_lt_ge _ _ _ _ hu1 hi_lt hj_lt,
            Function.update_of_ne hi_ne, Finset.card_erase_of_mem hr]
          let Srem := ∑ w ∈ U.erase r, (κ (pref i) w : ℝ)
          let cr := (κ (pref i) r : ℝ)
          have hsumU : (∑ w ∈ U, (κ (pref i) w : ℝ)) = Srem + cr := by
            have := Finset.add_sum_erase U (fun w => (κ (pref i) w : ℝ)) hr
            dsimp [Srem, cr]; linarith
          rw [hsumU]
          change |Srem / ((U.card - 1 : ℕ) : ℝ) - (Srem + cr) / (U.card : ℝ)| ≤
            (H : ℝ) / (U.card : ℝ)
          have hSrem0 : 0 ≤ Srem := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hSremH : Srem ≤ ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) := by
            calc
              Srem ≤ ∑ _w ∈ U.erase r, (H : ℝ) :=
                Finset.sum_le_sum fun w _ => by exact_mod_cast hbound (pref i) w
              _ = ((U.erase r).card : ℝ) * (H : ℝ) := by simp
              _ = ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) := by rw [Finset.card_erase_of_mem hr]
          have hcr0 : 0 ≤ cr := Nat.cast_nonneg _
          have hcrH : cr ≤ (H : ℝ) := Nat.cast_le.mpr (hbound (pref i) r)
          have hu_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
          have hum1_pos : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < U.card - 1)
          have hcast_sub : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
            rw [Nat.cast_sub hu1, Nat.cast_one]
          have hdiff :
              Srem / ((U.card - 1 : ℕ) : ℝ) - (Srem + cr) / (U.card : ℝ) =
                (Srem - ((U.card - 1 : ℕ) : ℝ) * cr) /
                  (((U.card - 1 : ℕ) : ℝ) * (U.card : ℝ)) := by
            rw [div_sub_div _ _ (ne_of_gt hum1_pos) (ne_of_gt hu_pos)]
            congr 1
            rw [hcast_sub]; ring
          rw [hdiff, abs_div, abs_of_pos (mul_pos hum1_pos hu_pos)]
          rw [div_le_div_iff₀ (mul_pos hum1_pos hu_pos) hu_pos]
          have habs_num : |Srem - ((U.card - 1 : ℕ) : ℝ) * cr| ≤
              ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) := by
            have hmul_le : ((U.card - 1 : ℕ) : ℝ) * cr ≤ ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) :=
              mul_le_mul_of_nonneg_left hcrH (le_of_lt hum1_pos)
            have hmul0 : 0 ≤ ((U.card - 1 : ℕ) : ℝ) * cr :=
              mul_nonneg (le_of_lt hum1_pos) hcr0
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          nlinarith
      · have hi_gt : m < i.val := by omega
        have hi_not_lt1 : ¬(i.val < m + 1) := by omega
        have hbi : slotStepBound H U.card m i = (H : ℝ) / (U.card : ℝ) := by
          unfold slotStepBound; rw [ite_eq_right hi_eq, ite_eq_left hi_gt]
        by_cases hj_lt : j.val < m
        · have hj_ne : j ≠ ⟨m, hm⟩ := fun h => Nat.ne_of_lt hj_lt (congrArg Fin.val h)
          have hj_lt1 : j.val < m + 1 := by omega
          have hu2 : 2 ≤ U.card := by have := i.isLt; omega
          have hu1 : 1 ≤ U.card := by omega
          have her1 : 1 ≤ (U.erase r).card := by omega
          have hbj : slotStepBound H U.card m j = 0 := by
            unfold slotStepBound
            have hnot_gt : ¬(m < j.val) := by omega
            rw [ite_eq_right hj_eq, ite_eq_right hnot_gt]
          rw [hbj, add_zero, hbi,
            slotExpReal_ge_lt _ _ _ _ her1 hi_not_lt1 hj_lt1,
            slotExpReal_ge_lt _ _ _ _ hu1 hi_lt hj_lt,
            Function.update_of_ne hj_ne, Finset.card_erase_of_mem hr]
          let Srem := ∑ v ∈ U.erase r, (κ v (pref j) : ℝ)
          let cr := (κ r (pref j) : ℝ)
          have hsumU : (∑ v ∈ U, (κ v (pref j) : ℝ)) = Srem + cr := by
            have := Finset.add_sum_erase U (fun v => (κ v (pref j) : ℝ)) hr
            dsimp [Srem, cr]; linarith
          rw [hsumU]
          change |Srem / ((U.card - 1 : ℕ) : ℝ) - (Srem + cr) / (U.card : ℝ)| ≤
            (H : ℝ) / (U.card : ℝ)
          have hSrem0 : 0 ≤ Srem := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hSremH : Srem ≤ ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) := by
            calc
              Srem ≤ ∑ _v ∈ U.erase r, (H : ℝ) :=
                Finset.sum_le_sum fun v _ => by exact_mod_cast hbound v (pref j)
              _ = ((U.erase r).card : ℝ) * (H : ℝ) := by simp
              _ = ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) := by rw [Finset.card_erase_of_mem hr]
          have hcr0 : 0 ≤ cr := Nat.cast_nonneg _
          have hcrH : cr ≤ (H : ℝ) := Nat.cast_le.mpr (hbound r (pref j))
          have hu_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
          have hum1_pos : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < U.card - 1)
          have hcast_sub : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
            rw [Nat.cast_sub hu1, Nat.cast_one]
          have hdiff :
              Srem / ((U.card - 1 : ℕ) : ℝ) - (Srem + cr) / (U.card : ℝ) =
                (Srem - ((U.card - 1 : ℕ) : ℝ) * cr) /
                  (((U.card - 1 : ℕ) : ℝ) * (U.card : ℝ)) := by
            rw [div_sub_div _ _ (ne_of_gt hum1_pos) (ne_of_gt hu_pos)]
            congr 1
            rw [hcast_sub]; ring
          rw [hdiff, abs_div, abs_of_pos (mul_pos hum1_pos hu_pos)]
          rw [div_le_div_iff₀ (mul_pos hum1_pos hu_pos) hu_pos]
          have habs_num : |Srem - ((U.card - 1 : ℕ) : ℝ) * cr| ≤
              ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) := by
            have hmul_le : ((U.card - 1 : ℕ) : ℝ) * cr ≤ ((U.card - 1 : ℕ) : ℝ) * (H : ℝ) :=
              mul_le_mul_of_nonneg_left hcrH (le_of_lt hum1_pos)
            have hmul0 : 0 ≤ ((U.card - 1 : ℕ) : ℝ) * cr :=
              mul_nonneg (le_of_lt hum1_pos) hcr0
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          nlinarith
        · have hj_gt : m < j.val := by omega
          have hj_not_lt1 : ¬(j.val < m + 1) := by omega
          have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hu3 : 3 ≤ U.card := by
            have := i.isLt; have := j.isLt; omega
          have hu2 : 2 ≤ U.card := by omega
          have her2 : 2 ≤ (U.erase r).card := by
            rw [Finset.card_erase_of_mem hr]; omega
          have hbj : slotStepBound H U.card m j = (H : ℝ) / (U.card : ℝ) := by
            unfold slotStepBound; rw [ite_eq_right hj_eq, ite_eq_left hj_gt]
          rw [hbi, hbj,
            slotExpReal_ge_ge _ _ _ _ her2 hi_not_lt1 hj_not_lt1,
            slotExpReal_ge_ge _ _ _ _ hu2 hi_lt hj_lt]
          have hcard_er1 : (U.erase r).card = U.card - 1 := Finset.card_erase_of_mem hr
          have hcard_er2 : U.card - 1 - 1 = U.card - 2 := by omega
          rw [hcard_er1, hcard_er2]
          let T' := ∑ v ∈ U.erase r, ∑ w ∈ U.erase r, (κ v w : ℝ)
          let Rr := ∑ w ∈ U.erase r, ((κ r w : ℝ) + (κ w r : ℝ))
          have hTU : (∑ v ∈ U, ∑ w ∈ U, (κ v w : ℝ)) = T' + Rr :=
            double_sum_erase_zero_diag (fun v w => (κ v w : ℝ)) U hr (by simp [hdiag r])
          rw [hTU]
          change |T' / (((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ)) -
              (T' + Rr) / ((U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ))| ≤
            (H : ℝ) / (U.card : ℝ) + (H : ℝ) / (U.card : ℝ)
          have hu_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
          have hum1_pos : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < U.card - 1)
          have hum2_pos : (0 : ℝ) < ((U.card - 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < U.card - 2)
          have hcast1 : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ U.card), Nat.cast_one]
          have hcast2 : ((U.card - 2 : ℕ) : ℝ) = (U.card : ℝ) - 2 := by
            rw [Nat.cast_sub hu2, Nat.cast_ofNat]
          have hT'0 : 0 ≤ T' :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hT'H : T' ≤ ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ) * (H : ℝ) := by
            have := sum_offDiag_le κ hdiag hbound (U.erase r)
            rwa [hcard_er1, hcard_er2] at this
          have hRr0 : 0 ≤ Rr :=
            Finset.sum_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hRrH : Rr ≤ ((U.card - 1 : ℕ) : ℝ) * (2 * (H : ℝ)) := by
            calc
              Rr ≤ ∑ _w ∈ U.erase r, (2 * (H : ℝ)) :=
                Finset.sum_le_sum fun w _ => by
                  have h1 : (κ r w : ℝ) ≤ (H : ℝ) := by exact_mod_cast hbound r w
                  have h2 : (κ w r : ℝ) ≤ (H : ℝ) := by exact_mod_cast hbound w r
                  linarith
              _ = ((U.erase r).card : ℝ) * (2 * (H : ℝ)) := by simp
              _ = ((U.card - 1 : ℕ) : ℝ) * (2 * (H : ℝ)) := by rw [hcard_er1]
          have hden1_pos : (0 : ℝ) < ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ) :=
            mul_pos hum1_pos hum2_pos
          have hden2_pos : (0 : ℝ) < (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) :=
            mul_pos hu_pos hum1_pos
          have hden3_pos :
              (0 : ℝ) < (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ) :=
            mul_pos hden2_pos hum2_pos
          have hdiff :
              T' / (((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ)) -
                  (T' + Rr) / ((U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ)) =
                (2 * T' - ((U.card - 2 : ℕ) : ℝ) * Rr) /
                  ((U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ)) := by
            field_simp [ne_of_gt hu_pos, ne_of_gt hum1_pos, ne_of_gt hum2_pos]
            rw [hcast2]; ring
          rw [hdiff, abs_div, abs_of_pos hden3_pos]
          have h2H : (H : ℝ) / (U.card : ℝ) + (H : ℝ) / (U.card : ℝ) = (2 * (H : ℝ)) / (U.card : ℝ) := by
            ring
          rw [h2H, div_le_div_iff₀ hden3_pos hu_pos]
          have habs_num :
              |2 * T' - ((U.card - 2 : ℕ) : ℝ) * Rr| ≤
                2 * ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ) * (H : ℝ) := by
            have hA : 2 * T' ≤ 2 * ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ) * (H : ℝ) := by
              nlinarith
            have hB : ((U.card - 2 : ℕ) : ℝ) * Rr ≤
                2 * ((U.card - 1 : ℕ) : ℝ) * ((U.card - 2 : ℕ) : ℝ) * (H : ℝ) := by
              have := mul_le_mul_of_nonneg_left hRrH (le_of_lt hum2_pos)
              linarith
            have hB0 : 0 ≤ ((U.card - 2 : ℕ) : ℝ) * Rr :=
              mul_nonneg (le_of_lt hum2_pos) hRr0
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          nlinarith

/-- Sum of `slotStepBound` over bucket `s`. -/
noncomputable def bucketStepSum (k b H m u : ℕ) (s : Fin k) : ℝ :=
  ∑ i : Fin b, slotStepBound H u m (bucketSlot k b s i)

/-- Per-step bound on `|pairExpReal_{m+1}(r) - pairExpReal_m|` for bucket pair `(s, t)`. -/
noncomputable def pairStepBound (k b H m : ℕ) (s t : Fin k) : ℝ :=
  (b : ℝ) * (bucketStepSum k b H m (k * b - m) s + bucketStepSum k b H m (k * b - m) t)

lemma sum_pairExpReal_step {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (hdiag : ∀ v, κ v v = 0)
    {m : ℕ} (hm : m < k * b) (pref : Fin (k * b) → Fin (k * b))
    (U : Finset (Fin (k * b))) (hcard : U.card = k * b - m)
    {s t : Fin k} (hst : s ≠ t) :
    (∑ r ∈ U, pairExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t) =
      (U.card : ℝ) * pairExpReal κ m pref U s t := by
  simp only [pairExpReal_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sum_slotExpReal_step κ hdiag hm pref U hcard (bucketSlot_ne_of_ne hst i j)

lemma abs_pairExpReal_step_sub_le {k b H : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H)
    {m : ℕ} (hm : m < k * b) (pref : Fin (k * b) → Fin (k * b))
    (U : Finset (Fin (k * b))) (hcard : U.card = k * b - m)
    {r : Fin (k * b)} (hr : r ∈ U) {s t : Fin k} (hst : s ≠ t) :
    |pairExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t -
        pairExpReal κ m pref U s t| ≤
      pairStepBound k b H m s t := by
  rw [pairExpReal_eq_sum, pairExpReal_eq_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ i : Fin b,
      |(∑ j : Fin b,
          slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r)
            (bucketSlot k b s i) (bucketSlot k b t j)) -
        (∑ j : Fin b,
          slotExpReal κ m pref U (bucketSlot k b s i) (bucketSlot k b t j))| ≤
        ∑ j : Fin b,
          (slotStepBound H U.card m (bucketSlot k b s i) +
            slotStepBound H U.card m (bucketSlot k b t j)) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun j _ =>
        abs_slotExpReal_step_sub_le κ hdiag hbound hm pref U hcard hr
          (bucketSlot_ne_of_ne hst i j))
  calc
    |∑ i : Fin b,
        ((∑ j : Fin b,
            slotExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r)
              (bucketSlot k b s i) (bucketSlot k b t j)) -
          (∑ j : Fin b,
            slotExpReal κ m pref U (bucketSlot k b s i) (bucketSlot k b t j)))| ≤
      ∑ i : Fin b, ∑ j : Fin b,
        (slotStepBound H U.card m (bucketSlot k b s i) +
          slotStepBound H U.card m (bucketSlot k b t j)) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => hinner i)
    _ = pairStepBound k b H m s t := by
      unfold pairStepBound bucketStepSum
      rw [hcard]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring

lemma pairStepBound_nonneg (k b H m : ℕ) (s t : Fin k) :
    0 ≤ pairStepBound k b H m s t := by
  unfold pairStepBound bucketStepSum
  refine mul_nonneg (Nat.cast_nonneg b) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun _ _ => slotStepBound_nonneg _ _ _ _
  · exact Finset.sum_nonneg fun _ _ => slotStepBound_nonneg _ _ _ _

lemma sum_univ_slotStepBound_le {g H m : ℕ} (hm : m < g) :
    (∑ idx : Fin g, slotStepBound H (g - m) m idx) ≤ 2 * (H : ℝ) := by
  let f : ℕ → ℝ := fun n =>
    if n = m then (H : ℝ)
    else if m < n then (H : ℝ) / ((g - m : ℕ) : ℝ)
    else 0
  have hfin : (∑ idx : Fin g, slotStepBound H (g - m) m idx) = ∑ n ∈ Finset.range g, f n :=
    Fin.sum_univ_eq_sum_range f g
  rw [hfin]
  have hg_split : g = (m + 1) + (g - m - 1) := by omega
  conv_lhs => rw [hg_split]
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hlow : (∑ x ∈ Finset.range m, f x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hlt : x < m := Finset.mem_range.mp hx
    have hne : x ≠ m := by omega
    have hngt : ¬(m < x) := by omega
    dsimp [f]
    rw [ite_eq_right hne, ite_eq_right hngt]
  have hmid : f m = (H : ℝ) := by dsimp [f]; simp
  have hhigh : (∑ x ∈ Finset.range (g - m - 1), f (m + 1 + x)) ≤ (H : ℝ) := by
    have hterm : ∀ x ∈ Finset.range (g - m - 1),
        f (m + 1 + x) = (H : ℝ) / ((g - m : ℕ) : ℝ) := by
      intro x _
      have hne : m + 1 + x ≠ m := by omega
      have hgt : m < m + 1 + x := by omega
      dsimp [f]
      rw [ite_eq_right hne, ite_eq_left hgt]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hu_pos : (0 : ℝ) < ((g - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - m)
    have hle_u : ((g - m - 1 : ℕ) : ℝ) ≤ ((g - m : ℕ) : ℝ) := by exact_mod_cast (by omega : g - m - 1 ≤ g - m)
    have hdiv_nn : 0 ≤ (H : ℝ) / ((g - m : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg H) (le_of_lt hu_pos)
    calc
      ((g - m - 1 : ℕ) : ℝ) * ((H : ℝ) / ((g - m : ℕ) : ℝ)) ≤
          ((g - m : ℕ) : ℝ) * ((H : ℝ) / ((g - m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hle_u hdiv_nn
      _ = (H : ℝ) := mul_div_cancel₀ _ (ne_of_gt hu_pos)
  linarith

lemma pairStepBound_le_two_mul {k b H m : ℕ} (hm : m < k * b) {s t : Fin k} (hst : s ≠ t) :
    pairStepBound k b H m s t ≤ 2 * (b : ℝ) * (H : ℝ) := by
  unfold pairStepBound bucketStepSum
  let Bs := Finset.univ.image (bucketSlot k b s)
  let Bt := Finset.univ.image (bucketSlot k b t)
  have hBs : (∑ i : Fin b, slotStepBound H (k * b - m) m (bucketSlot k b s i)) =
      ∑ idx ∈ Bs, slotStepBound H (k * b - m) m idx :=
    (Finset.sum_image fun i _ j _ h => bucketSlot_injective k b s h).symm
  have hBt : (∑ i : Fin b, slotStepBound H (k * b - m) m (bucketSlot k b t i)) =
      ∑ idx ∈ Bt, slotStepBound H (k * b - m) m idx :=
    (Finset.sum_image fun i _ j _ h => bucketSlot_injective k b t h).symm
  have hdisj : Disjoint Bs Bt := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
    exact bucketSlot_ne_of_ne hst i j hj.symm
  rw [hBs, hBt, ← Finset.sum_union hdisj]
  have hsub :
      (∑ idx ∈ Bs ∪ Bt, slotStepBound H (k * b - m) m idx) ≤
        ∑ idx : Fin (k * b), slotStepBound H (k * b - m) m idx :=
    Finset.sum_le_univ_sum_of_nonneg fun idx => slotStepBound_nonneg _ _ _ idx
  have h2H := le_trans hsub (sum_univ_slotStepBound_le (H := H) hm)
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  calc
    (b : ℝ) * (∑ idx ∈ Bs ∪ Bt, slotStepBound H (k * b - m) m idx) ≤
        (b : ℝ) * (2 * (H : ℝ)) := mul_le_mul_of_nonneg_left h2H hb0
    _ = 2 * (b : ℝ) * (H : ℝ) := by ring

lemma bucketStepSum_eq_of_lt {k b H m u : ℕ} {s : Fin k} (hm : m < s.val * b) :
    bucketStepSum k b H m u s = (b : ℝ) * (H : ℝ) / (u : ℝ) := by
  unfold bucketStepSum
  have hterm : ∀ i : Fin b,
      slotStepBound H u m (bucketSlot k b s i) = (H : ℝ) / (u : ℝ) := by
    intro i
    dsimp [slotStepBound, bucketSlot]
    have hne : s.val * b + i.val ≠ m := by omega
    have hgt : m < s.val * b + i.val := by omega
    rw [ite_eq_right hne, ite_eq_left hgt]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma bucketStepSum_eq_zero_of_ge {k b H m u : ℕ} {s : Fin k} (hm : (s.val + 1) * b ≤ m) :
    bucketStepSum k b H m u s = 0 := by
  unfold bucketStepSum
  refine Finset.sum_eq_zero fun i _ => ?_
  dsimp [slotStepBound, bucketSlot]
  have hi := i.isLt
  have hlt : s.val * b + i.val < m := by nlinarith
  have hne : s.val * b + i.val ≠ m := by omega
  have hngt : ¬(m < s.val * b + i.val) := by omega
  rw [ite_eq_right hne, ite_eq_right hngt]

/-- Telescoping bound `∑_{i=0}^{L-1} 1 / (a + 1 + i)² ≤ 1 / a` for `1 ≤ a`. -/
lemma sum_inv_sq_shift_le {a : ℕ} (ha : 1 ≤ a) :
    ∀ L : ℕ,
      (∑ i ∈ Finset.range L, (1 : ℝ) / (((a + 1 + i : ℕ) : ℝ) ^ 2)) ≤
        (1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((a + L : ℕ) : ℝ)
  | 0 => by simp
  | L + 1 => by
      rw [Finset.sum_range_succ]
      have ih := sum_inv_sq_shift_le ha L
      have h1 : (0 : ℝ) < ((a + L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + L)
      have h2 : (0 : ℝ) < ((a + 1 + L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + 1 + L)
      have hstep :
          (1 : ℝ) / (((a + 1 + L : ℕ) : ℝ) ^ 2) ≤
            (1 : ℝ) / ((a + L : ℕ) : ℝ) - (1 : ℝ) / ((a + (L + 1) : ℕ) : ℝ) := by
        have heq : a + (L + 1) = a + 1 + L := by omega
        rw [heq]
        rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2)]
        have hnum : (1 : ℝ) * ((a + 1 + L : ℕ) : ℝ) - ((a + L : ℕ) : ℝ) * 1 = 1 := by
          push_cast; ring
        rw [hnum, one_div_le_one_div (sq_pos_of_pos h2) (mul_pos h1 h2)]
        push_cast
        nlinarith
      linarith

/-- Reversed-index harmonic square sum: for `M + L ≤ G` and `1 ≤ G - (M + L)`,
`∑_{m ∈ Ico M (M + L)} 1 / (G - m)² ≤ 1 / (G - (M + L))`. -/
lemma sum_Ico_inv_sub_sq_le {G M L : ℕ} (hML : M + L ≤ G) (ha : 1 ≤ G - (M + L)) :
    (∑ m ∈ Finset.Ico M (M + L), (1 : ℝ) / (((G - m : ℕ) : ℝ) ^ 2)) ≤
      (1 : ℝ) / ((G - (M + L) : ℕ) : ℝ) := by
  let a := G - (M + L)
  have hrev :
      (∑ m ∈ Finset.Ico M (M + L), (1 : ℝ) / (((G - m : ℕ) : ℝ) ^ 2)) =
        ∑ i ∈ Finset.range L, (1 : ℝ) / (((a + 1 + i : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    -- reverse range L via Finset.sum_range_reflect
    rw [← Finset.sum_range_reflect (fun j => (1 : ℝ) / (((G - (M + j) : ℕ) : ℝ) ^ 2)) L]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < L := Finset.mem_range.mp hi
    have hnat : G - (M + (L - 1 - i)) = a + 1 + i := by dsimp [a]; omega
    rw [hnat]
  rw [hrev]
  have htele := sum_inv_sq_shift_le (a := a) ha L
  have hpos : 0 ≤ (1 : ℝ) / ((a + L : ℕ) : ℝ) := by positivity
  linarith

/-- Total variance proxy across all `k * b` steps is bounded by `11 b³ H²` for every `s < t`. -/
theorem sum_pairStepBound_sq_le {k b H : ℕ} (hb : 1 ≤ b) {s t : Fin k} (hst : s < t) :
    (∑ m ∈ Finset.range (k * b), (pairStepBound k b H m s t) ^ 2) ≤
      11 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
  have hs_lt_t : s.val < t.val := hst
  have ht_lt_k : t.val < k := t.isLt
  have h01 : 0 ≤ s.val * b := Nat.zero_le _
  have h12 : s.val * b ≤ (s.val + 1) * b := Nat.mul_le_mul_right b (by omega)
  have h23 : (s.val + 1) * b ≤ t.val * b := Nat.mul_le_mul_right b (by omega)
  have h34 : t.val * b ≤ (t.val + 1) * b := Nat.mul_le_mul_right b (by omega)
  have h45 : (t.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
  rw [Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ h01 (le_trans h12 (le_trans h23 (le_trans h34 h45)))]
  rw [← Finset.sum_Ico_consecutive _ h12 (le_trans h23 (le_trans h34 h45))]
  rw [← Finset.sum_Ico_consecutive _ h23 (le_trans h34 h45)]
  rw [← Finset.sum_Ico_consecutive _ h34 h45]
  have hne : s ≠ t := ne_of_lt hst
  -- Segment 1: [0, s * b)
  have hseg1 :
      (∑ m ∈ Finset.Ico 0 (s.val * b), (pairStepBound k b H m s t) ^ 2) ≤
        2 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
    have hterm : ∀ m ∈ Finset.Ico 0 (s.val * b),
        (pairStepBound k b H m s t) ^ 2 =
          4 * (b : ℝ) ^ 4 * (H : ℝ) ^ 2 * ((1 : ℝ) / (((k * b - m : ℕ) : ℝ) ^ 2)) := by
      intro m hm
      have hm_lt_s : m < s.val * b := (Finset.mem_Ico.mp hm).2
      have hm_lt_t : m < t.val * b := lt_of_lt_of_le hm_lt_s (le_trans h12 h23)
      unfold pairStepBound
      rw [bucketStepSum_eq_of_lt hm_lt_s, bucketStepSum_eq_of_lt hm_lt_t]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hML : 0 + s.val * b ≤ k * b := by
      rw [zero_add]; exact le_trans h12 (le_trans h23 (le_trans h34 h45))
    have ha2b : 2 * b ≤ k * b - (0 + s.val * b) := by
      have hs2 : s.val + 2 ≤ k := by omega
      have hmul : s.val * b + 2 * b ≤ k * b := by
        calc
          s.val * b + 2 * b = (s.val + 2) * b := by ring
          _ ≤ k * b := Nat.mul_le_mul_right b hs2
      omega
    have ha1 : 1 ≤ k * b - (0 + s.val * b) := by omega
    have hinv := sum_Ico_inv_sub_sq_le hML ha1
    rw [zero_add] at hinv ha2b
    have h2b_pos : (0 : ℝ) < (2 * (b : ℝ)) := by exact_mod_cast (by omega : 0 < 2 * b)
    have hdiv_le :
        (1 : ℝ) / ((k * b - s.val * b : ℕ) : ℝ) ≤ (1 : ℝ) / (2 * (b : ℝ)) :=
      one_div_le_one_div_of_le h2b_pos (by exact_mod_cast ha2b)
    have htot := le_trans hinv hdiv_le
    have hcoeff : 0 ≤ 4 * (b : ℝ) ^ 4 * (H : ℝ) ^ 2 := by positivity
    calc
      4 * (b : ℝ) ^ 4 * (H : ℝ) ^ 2 *
          (∑ m ∈ Finset.Ico 0 (s.val * b), (1 : ℝ) / (((k * b - m : ℕ) : ℝ) ^ 2)) ≤
        4 * (b : ℝ) ^ 4 * (H : ℝ) ^ 2 * ((1 : ℝ) / (2 * (b : ℝ))) :=
          mul_le_mul_of_nonneg_left htot hcoeff
      _ = 2 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
          have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
          field_simp [hb_ne]; ring
  -- Segment 2: [s * b, (s + 1) * b)
  have hseg2 :
      (∑ m ∈ Finset.Ico (s.val * b) ((s.val + 1) * b), (pairStepBound k b H m s t) ^ 2) ≤
        4 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
    calc
      (∑ m ∈ Finset.Ico (s.val * b) ((s.val + 1) * b), (pairStepBound k b H m s t) ^ 2) ≤
          ∑ _m ∈ Finset.Ico (s.val * b) ((s.val + 1) * b), (2 * (b : ℝ) * (H : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_lt : m < k * b :=
          lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 (le_trans h23 (le_trans h34 h45))
        exact sq_le_sq' (by linarith [pairStepBound_nonneg k b H m s t,
          show (0 : ℝ) ≤ 2 * (b : ℝ) * (H : ℝ) by positivity])
          (pairStepBound_le_two_mul hm_lt hne)
      _ = (((s.val + 1) * b - s.val * b : ℕ) : ℝ) * (2 * (b : ℝ) * (H : ℝ)) ^ 2 := by simp
      _ = 4 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
        have hlen : (s.val + 1) * b - s.val * b = b := by ring_nf; omega
        rw [hlen]; ring
  -- Segment 3: [(s + 1) * b, t * b)
  have hseg3 :
      (∑ m ∈ Finset.Ico ((s.val + 1) * b) (t.val * b), (pairStepBound k b H m s t) ^ 2) ≤
        (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
    have hterm : ∀ m ∈ Finset.Ico ((s.val + 1) * b) (t.val * b),
        (pairStepBound k b H m s t) ^ 2 =
          (b : ℝ) ^ 4 * (H : ℝ) ^ 2 * ((1 : ℝ) / (((k * b - m : ℕ) : ℝ) ^ 2)) := by
      intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨hm_ge_s, hm_lt_t⟩
      unfold pairStepBound
      rw [bucketStepSum_eq_zero_of_ge hm_ge_s, bucketStepSum_eq_of_lt hm_lt_t]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    let L := t.val * b - (s.val + 1) * b
    have hML_eq : (s.val + 1) * b + L = t.val * b := Nat.add_sub_of_le h23
    rw [← hML_eq]
    have hML : (s.val + 1) * b + L ≤ k * b := by rw [hML_eq]; exact le_trans h34 h45
    have hab : b ≤ k * b - ((s.val + 1) * b + L) := by
      rw [hML_eq]
      have hmul : t.val * b + b ≤ k * b := by
        calc
          t.val * b + b = (t.val + 1) * b := by ring
          _ ≤ k * b := h45
      omega
    have ha1 : 1 ≤ k * b - ((s.val + 1) * b + L) := by omega
    have hinv := sum_Ico_inv_sub_sq_le hML ha1
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hdiv_le :
        (1 : ℝ) / ((k * b - ((s.val + 1) * b + L) : ℕ) : ℝ) ≤ (1 : ℝ) / (b : ℝ) :=
      one_div_le_one_div_of_le hb_pos (by exact_mod_cast hab)
    have htot := le_trans hinv hdiv_le
    have hcoeff : 0 ≤ (b : ℝ) ^ 4 * (H : ℝ) ^ 2 := by positivity
    calc
      (b : ℝ) ^ 4 * (H : ℝ) ^ 2 *
          (∑ m ∈ Finset.Ico ((s.val + 1) * b) ((s.val + 1) * b + L),
            (1 : ℝ) / (((k * b - m : ℕ) : ℝ) ^ 2)) ≤
        (b : ℝ) ^ 4 * (H : ℝ) ^ 2 * ((1 : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_left htot hcoeff
      _ = (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
          have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
          field_simp [hb_ne]
  -- Segment 4: [t * b, (t + 1) * b)
  have hseg4 :
      (∑ m ∈ Finset.Ico (t.val * b) ((t.val + 1) * b), (pairStepBound k b H m s t) ^ 2) ≤
        4 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
    calc
      (∑ m ∈ Finset.Ico (t.val * b) ((t.val + 1) * b), (pairStepBound k b H m s t) ^ 2) ≤
          ∑ _m ∈ Finset.Ico (t.val * b) ((t.val + 1) * b), (2 * (b : ℝ) * (H : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_lt : m < k * b := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 h45
        exact sq_le_sq' (by linarith [pairStepBound_nonneg k b H m s t,
          show (0 : ℝ) ≤ 2 * (b : ℝ) * (H : ℝ) by positivity])
          (pairStepBound_le_two_mul hm_lt hne)
      _ = (((t.val + 1) * b - t.val * b : ℕ) : ℝ) * (2 * (b : ℝ) * (H : ℝ)) ^ 2 := by simp
      _ = 4 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
        have hlen : (t.val + 1) * b - t.val * b = b := by ring_nf; omega
        rw [hlen]; ring
  -- Segment 5: [(t + 1) * b, k * b)
  have hseg5 :
      (∑ m ∈ Finset.Ico ((t.val + 1) * b) (k * b), (pairStepBound k b H m s t) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm_ge_t : (t.val + 1) * b ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_ge_s : (s.val + 1) * b ≤ m := le_trans (le_trans h23 h34) hm_ge_t
    unfold pairStepBound
    rw [bucketStepSum_eq_zero_of_ge hm_ge_s, bucketStepSum_eq_zero_of_ge hm_ge_t]
    ring
  linarith


/-! ## Section 5: Exact `ℕ`-Cleared Multiplicative Greedy Derandomization -/

/-- Step-only cleared denominator `44 * q * b * H * D(u) * D(u - 1)` for `1 + η Δ_{m+1}`. -/
def stepScale (q b H u : ℕ) : ℕ :=
  44 * q * b * H * stepDenom u * stepDenom (u - 1)

lemma stepScale_pos {q b H : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) (hH : 1 ≤ H) (u : ℕ) :
    0 < stepScale q b H u := by
  unfold stepScale
  have h1 : 0 < 44 * q * b * H :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 44) hq) hb) hH
  exact Nat.mul_pos (Nat.mul_pos h1 (stepDenom_pos u)) (stepDenom_pos (u - 1))

/-- Cleared `ℕ` numerator for `1 + (1 / (44 q b H)) (X_{m+1}^{(s,t)}(r) - X_m^{(s,t)})`. -/
def stepFactorNum {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ) (q H m : ℕ)
    (hm : m < k * b) (pref : Fin (k * b) → Fin (k * b))
    (U : Finset (Fin (k * b))) (s t : Fin k) (r : Fin (k * b)) : ℕ :=
  let u := U.card
  let D₀ := stepDenom u
  let D₁ := stepDenom (u - 1)
  let N₀ := pairExpNum κ m pref U s t
  let N₁ := pairExpNum κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t
  (44 * q * b * H * D₀ * D₁ + D₀ * N₁) - D₁ * N₀

lemma stepFactorNum_div_eq {k b q H : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) (hH : 1 ≤ H)
    (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H)
    {m : ℕ} (hm : m < k * b) (pref : Fin (k * b) → Fin (k * b))
    (U : Finset (Fin (k * b))) (hcard : U.card = k * b - m)
    {s t : Fin k} (hst : s ≠ t) {r : Fin (k * b)} (hr : r ∈ U) :
    (stepFactorNum κ q H m hm pref U s t r : ℝ) / (stepScale q b H U.card : ℝ) =
      1 + (pairExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t -
            pairExpReal κ m pref U s t) /
          (44 * (q : ℝ) * (b : ℝ) * (H : ℝ)) := by
  let u := U.card
  let D₀ := stepDenom u
  let D₁ := stepDenom (u - 1)
  let N₀ := pairExpNum κ m pref U s t
  let N₁ := pairExpNum κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t
  have hcard_er : (U.erase r).card = u - 1 := Finset.card_erase_of_mem hr
  have hdiff_le :
      |pairExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t -
          pairExpReal κ m pref U s t| ≤ 2 * (b : ℝ) * (H : ℝ) :=
    le_trans (abs_pairExpReal_step_sub_le κ hdiag hbound hm pref U hcard hr hst)
      (pairStepBound_le_two_mul hm hst)
  have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := stepDenom_cast_pos u
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := stepDenom_cast_pos (u - 1)
  have h44_pos : (0 : ℝ) < 44 * (q : ℝ) * (b : ℝ) * (H : ℝ) := by
    have : 0 < 44 * q * b * H :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 44) hq) hb) hH
    exact_mod_cast this
  have hX₀ : pairExpReal κ m pref U s t = (N₀ : ℝ) / (D₀ : ℝ) := rfl
  have hX₁ : pairExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t =
      (N₁ : ℝ) / (D₁ : ℝ) := by
    unfold pairExpReal
    rw [hcard_er]
  have hlow_real : (pairExpReal κ m pref U s t -
      pairExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t) ≤
      44 * (q : ℝ) * (b : ℝ) * (H : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hdiff_le).2
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hbH_nn : 0 ≤ (b : ℝ) * (H : ℝ) := by positivity
    nlinarith
  have hsub_le_real : (D₁ : ℝ) * (N₀ : ℝ) ≤
      44 * (q : ℝ) * (b : ℝ) * (H : ℝ) * (D₀ : ℝ) * (D₁ : ℝ) + (D₀ : ℝ) * (N₁ : ℝ) := by
    rw [hX₀, hX₁] at hlow_real
    have hprod_pos : (0 : ℝ) < (D₀ : ℝ) * (D₁ : ℝ) := mul_pos hD₀_pos hD₁_pos
    have hmul := mul_le_mul_of_nonneg_right hlow_real (le_of_lt hprod_pos)
    have hlhs : ((N₀ : ℝ) / (D₀ : ℝ) - (N₁ : ℝ) / (D₁ : ℝ)) * ((D₀ : ℝ) * (D₁ : ℝ)) =
        (D₁ : ℝ) * (N₀ : ℝ) - (D₀ : ℝ) * (N₁ : ℝ) := by
      field_simp [ne_of_gt hD₀_pos, ne_of_gt hD₁_pos]
    linarith
  have hsub_le_nat : D₁ * N₀ ≤ 44 * q * b * H * D₀ * D₁ + D₀ * N₁ := by
    exact_mod_cast hsub_le_real
  unfold stepFactorNum stepScale
  dsimp only
  change (((44 * q * b * H * D₀ * D₁ + D₀ * N₁) - D₁ * N₀ : ℕ) : ℝ) /
      ((44 * q * b * H * D₀ * D₁ : ℕ) : ℝ) = _
  rw [Nat.cast_sub hsub_le_nat, hX₀, hX₁]
  push_cast
  field_simp [ne_of_gt h44_pos, ne_of_gt hD₀_pos, ne_of_gt hD₁_pos]
  ring

lemma sum_stepFactorNum_eq {k b q H : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) (hH : 1 ≤ H)
    (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H)
    {m : ℕ} (hm : m < k * b) (pref : Fin (k * b) → Fin (k * b))
    (U : Finset (Fin (k * b))) (hcard : U.card = k * b - m)
    {s t : Fin k} (hst : s ≠ t) :
    (∑ r ∈ U, stepFactorNum κ q H m hm pref U s t r) =
      U.card * stepScale q b H U.card := by
  have hscale_pos : (0 : ℝ) < (stepScale q b H U.card : ℝ) := by
    exact_mod_cast stepScale_pos hq hb hH U.card
  suffices hreal :
      ((∑ r ∈ U, stepFactorNum κ q H m hm pref U s t r : ℕ) : ℝ) =
        ((U.card * stepScale q b H U.card : ℕ) : ℝ) by
    exact_mod_cast hreal
  push_cast
  rw [← div_left_inj' (ne_of_gt hscale_pos), Finset.sum_div]
  have hterm : ∀ r ∈ U,
      (stepFactorNum κ q H m hm pref U s t r : ℝ) / (stepScale q b H U.card : ℝ) =
        1 + (pairExpReal κ (m + 1) (Function.update pref ⟨m, hm⟩ r) (U.erase r) s t -
              pairExpReal κ m pref U s t) /
            (44 * (q : ℝ) * (b : ℝ) * (H : ℝ)) :=
    fun r hr => stepFactorNum_div_eq hq hb hH κ hdiag hbound hm pref U hcard hst hr
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_div, Finset.sum_sub_distrib, sum_pairExpReal_step κ hdiag hm pref U hcard hst,
    Finset.sum_const, nsmul_eq_mul, sub_self, zero_div, add_zero,
    mul_div_cancel_right₀ _ (ne_of_gt hscale_pos)]

/-- Canonical deterministic vertex selector: chooses the smallest `r ∈ U` minimizing `score r`. -/
def pickMinVertex {g : ℕ} (U : Finset (Fin g)) (hU : U.Nonempty) (score : Fin g → ℕ) : Fin g :=
  let best := (U.image score).min' (hU.image score)
  (U.filter (fun r => score r = best)).min' (by
    have hmem : best ∈ U.image score := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨r, hrU, hr_eq⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hrU, hr_eq⟩⟩)

lemma pickMinVertex_mem {g : ℕ} (U : Finset (Fin g)) (hU : U.Nonempty) (score : Fin g → ℕ) :
    pickMinVertex U hU score ∈ U := by
  unfold pickMinVertex
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

lemma score_pickMinVertex_le {g : ℕ} (U : Finset (Fin g)) (hU : U.Nonempty) (score : Fin g → ℕ)
    {r' : Fin g} (hr' : r' ∈ U) :
    score (pickMinVertex U hU score) ≤ score r' := by
  let best := (U.image score).min' (hU.image score)
  have hne : (U.filter (fun r => score r = best)).Nonempty := by
    have hmem : best ∈ U.image score := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨r, hrU, hr_eq⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hrU, hr_eq⟩⟩
  have heq : score (pickMinVertex U hU score) = best :=
    (Finset.mem_filter.mp (Finset.min'_mem (U.filter (fun r => score r = best)) hne)).2
  rw [heq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem score hr')

/-- Cumulative product of cleared step scales `∏_{ℓ < m} stepScale q b H (k * b - ℓ)`. -/
def scaleProd (k b q H : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => scaleProd k b q H m * stepScale q b H (k * b - m)

lemma scaleProd_pos {k b q H : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) (hH : 1 ≤ H) :
    ∀ m : ℕ, 0 < scaleProd k b q H m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.mul_pos (scaleProd_pos hq hb hH m) (stepScale_pos hq hb hH _)

/-- Pure `ℕ` greedy state `(pref, U, W)` after `m ≤ k * b` vertex choices. -/
def greedyState {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ) (q H : ℕ) :
    ∀ (m : ℕ), m ≤ k * b →
      (Fin (k * b) → Fin (k * b)) × Finset (Fin (k * b)) × (Fin k → Fin k → ℕ)
  | 0, _ => (id, Finset.univ, fun s t => if s < t then 1 else 0)
  | m + 1, hm1 =>
      let hm : m < k * b := hm1
      let prev := greedyState κ q H m (Nat.le_of_succ_le hm1)
      let pref := prev.1
      let U := prev.2.1
      let W := prev.2.2
      if hU : U.Nonempty then
        let score : Fin (k * b) → ℕ := fun r =>
          ∑ s : Fin k, ∑ t : Fin k,
            if s < t then W s t * stepFactorNum κ q H m hm pref U s t r else 0
        let rStar := pickMinVertex U hU score
        (Function.update pref ⟨m, hm⟩ rStar,
         U.erase rStar,
         fun s t => if s < t then W s t * stepFactorNum κ q H m hm pref U s t rStar else 0)
      else
        prev

/-- The canonical deterministic balanced permutation `π* : Fin (k * b) → Fin (k * b)`. -/
def canonicalBalancedMap {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ) (q H : ℕ) :
    Fin (k * b) → Fin (k * b) :=
  (greedyState κ q H (k * b) (le_refl _)).1

lemma greedyState_struct {k b : ℕ} (κ : Fin (k * b) → Fin (k * b) → ℕ) (q H : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k * b),
      let st := greedyState κ q H m hm
      st.2.1.card = k * b - m ∧
      (∀ i : Fin (k * b), i.val < m → st.1 i ∉ st.2.1) ∧
      (∀ i j : Fin (k * b), i.val < m → j.val < m → st.1 i = st.1 j → i = j)
  | 0, _ => by
      dsimp [greedyState]
      refine ⟨by simp, ?_, ?_⟩
      · intro i hi; omega
      · intro i _ hi; omega
  | m + 1, hm1 => by
      have hm : m < k * b := hm1
      rcases greedyState_struct κ q H m (Nat.le_of_succ_le hm1) with ⟨hcard, hnotin, hinj⟩
      let prev := greedyState κ q H m (Nat.le_of_succ_le hm1)
      have hU : prev.2.1.Nonempty := Finset.card_pos.mp (by dsimp [prev]; omega)
      dsimp [greedyState]
      rw [dite_eq_left hU]
      dsimp
      let score : Fin (k * b) → ℕ := fun r =>
        ∑ s : Fin k, ∑ t : Fin k,
          if s < t then prev.2.2 s t * stepFactorNum κ q H m hm prev.1 prev.2.1 s t r else 0
      let rStar := pickMinVertex prev.2.1 hU score
      have hr_mem : rStar ∈ prev.2.1 := pickMinVertex_mem prev.2.1 hU score
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hr_mem]
        dsimp [prev]; omega
      · intro i hi
        by_cases hieq : i.val = m
        · have hifin : i = ⟨m, hm⟩ := Fin.ext hieq
          rw [hifin, Function.update_self]
          exact fun h => (Finset.mem_erase.mp h).1 rfl
        · have hilt : i.val < m := by omega
          have hine : i ≠ ⟨m, hm⟩ := fun h => hieq (congrArg Fin.val h)
          rw [Function.update_of_ne hine]
          intro hmem
          exact hnotin i hilt (Finset.mem_of_mem_erase hmem)
      · intro i j hi hj heq
        by_cases hieq : i.val = m
        · have hifin : i = ⟨m, hm⟩ := Fin.ext hieq
          by_cases hjeq : j.val = m
          · exact Fin.ext (hieq.trans hjeq.symm)
          · have hjlt : j.val < m := by omega
            have hjne : j ≠ ⟨m, hm⟩ := fun h => hjeq (congrArg Fin.val h)
            rw [hifin, Function.update_self, Function.update_of_ne hjne] at heq
            exfalso
            exact hnotin j hjlt (heq ▸ hr_mem)
        · have hilt : i.val < m := by omega
          have hine : i ≠ ⟨m, hm⟩ := fun h => hieq (congrArg Fin.val h)
          by_cases hjeq : j.val = m
          · have hjfin : j = ⟨m, hm⟩ := Fin.ext hjeq
            rw [Function.update_of_ne hine, hjfin, Function.update_self] at heq
            exfalso
            exact hnotin i hilt (heq.symm ▸ hr_mem)
          · have hjlt : j.val < m := by omega
            have hjne : j ≠ ⟨m, hm⟩ := fun h => hjeq (congrArg Fin.val h)
            rw [Function.update_of_ne hine, Function.update_of_ne hjne] at heq
            exact hinj i j hilt hjlt heq

/-- `canonicalBalancedMap` is always a bijection on `Fin (k * b)`. -/
theorem canonicalBalancedMap_bijective {k b : ℕ}
    (κ : Fin (k * b) → Fin (k * b) → ℕ) (q H : ℕ) :
    Function.Bijective (canonicalBalancedMap κ q H) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro i j heq
  exact (greedyState_struct κ q H (k * b) (le_refl _)).2.2 i j i.isLt j.isLt heq

/-- `canonicalBalancedPerm` packaged as an `Equiv.Perm (Fin (k * b))`. -/
noncomputable def canonicalBalancedPerm {k b : ℕ}
    (κ : Fin (k * b) → Fin (k * b) → ℕ) (q H : ℕ) :
    Equiv.Perm (Fin (k * b)) :=
  Equiv.ofBijective (canonicalBalancedMap κ q H) (canonicalBalancedMap_bijective κ q H)

@[simp]
lemma canonicalBalancedPerm_apply {k b : ℕ}
    (κ : Fin (k * b) → Fin (k * b) → ℕ) (q H : ℕ) (x : Fin (k * b)) :
    canonicalBalancedPerm κ q H x = canonicalBalancedMap κ q H x := rfl

/-- Pure `ℕ` potential invariant across all `m` greedy steps. -/
lemma greedyState_potential_le {k b q H : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) (hH : 1 ≤ H)
    (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H) :
    ∀ (m : ℕ) (hm : m ≤ k * b),
      (∑ s : Fin k, ∑ t : Fin k, (greedyState κ q H m hm).2.2 s t) ≤
        (∑ s : Fin k, ∑ t : Fin k, if s < t then 1 else 0) * scaleProd k b q H m
  | 0, _ => by
      dsimp [greedyState, scaleProd]
      rw [Nat.mul_one]
  | m + 1, hm1 => by
      have hm : m < k * b := hm1
      have ih := greedyState_potential_le hq hb hH κ hdiag hbound m (Nat.le_of_succ_le hm1)
      let prev := greedyState κ q H m (Nat.le_of_succ_le hm1)
      have hcard : prev.2.1.card = k * b - m :=
        (greedyState_struct κ q H m (Nat.le_of_succ_le hm1)).1
      have hU : prev.2.1.Nonempty := Finset.card_pos.mp (by omega)
      dsimp [greedyState]
      rw [dite_eq_left hU]
      dsimp
      let score : Fin (k * b) → ℕ := fun r =>
        ∑ s : Fin k, ∑ t : Fin k,
          if s < t then prev.2.2 s t * stepFactorNum κ q H m hm prev.1 prev.2.1 s t r else 0
      let rStar := pickMinVertex prev.2.1 hU score
      change score rStar ≤
        (∑ s : Fin k, ∑ t : Fin k, if s < t then 1 else 0) *
          (scaleProd k b q H m * stepScale q b H (k * b - m))
      have hmul_le : prev.2.1.card * score rStar ≤ ∑ r ∈ prev.2.1, score r := by
        calc
          prev.2.1.card * score rStar = ∑ _r ∈ prev.2.1, score rStar := by simp
          _ ≤ ∑ r ∈ prev.2.1, score r :=
            Finset.sum_le_sum fun r hr => score_pickMinVertex_le prev.2.1 hU score hr
      have hsum_score :
          (∑ r ∈ prev.2.1, score r) =
            prev.2.1.card *
              (stepScale q b H (k * b - m) *
                ∑ s : Fin k, ∑ t : Fin k, if s < t then prev.2.2 s t else 0) := by
        dsimp [score]
        rw [Finset.sum_comm]
        have h1 :
            (∑ s : Fin k, ∑ r ∈ prev.2.1, ∑ t : Fin k,
                if s < t then prev.2.2 s t * stepFactorNum κ q H m hm prev.1 prev.2.1 s t r else 0) =
              ∑ s : Fin k, ∑ t : Fin k,
                if s < t then prev.2.2 s t * (prev.2.1.card * stepScale q b H (k * b - m)) else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with hst
          · rw [← Finset.mul_sum,
              sum_stepFactorNum_eq hq hb hH κ hdiag hbound hm prev.1 prev.2.1 hcard (ne_of_lt hst),
              hcard]
          · simp
        rw [h1]
        have hfactor : ∀ (s t : Fin k),
            (if s < t then prev.2.2 s t * (prev.2.1.card * stepScale q b H (k * b - m)) else 0) =
              (prev.2.1.card * stepScale q b H (k * b - m)) *
                (if s < t then prev.2.2 s t else 0) := by
          intro s t; split_ifs <;> ring
        simp only [hfactor, ← Finset.mul_sum]
        ring
      have hW_eq :
          (∑ s : Fin k, ∑ t : Fin k, if s < t then prev.2.2 s t else 0) =
            ∑ s : Fin k, ∑ t : Fin k, prev.2.2 s t := by
        -- verify prev.2.2 s t = 0 when ¬(s < t)
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        split_ifs with hst
        · rfl
        · dsimp [prev]
          cases m with
          | zero => dsimp [greedyState]; rw [ite_eq_right hst]
          | succ m' =>
              dsimp [greedyState]
              split_ifs with hU'
              · dsimp; rw [ite_eq_right hst]
              · exfalso
                have hc' := (greedyState_struct κ q H (m' + 1) (Nat.le_of_succ_le hm1)).1
                have hc0 := (greedyState_struct κ q H m' (by omega)).1
                exact hU' (Finset.card_pos.mp (by omega))
      rw [hW_eq] at hsum_score
      rw [hsum_score] at hmul_le
      have hstep : score rStar ≤
          stepScale q b H (k * b - m) * ∑ s : Fin k, ∑ t : Fin k, prev.2.2 s t :=
        Nat.le_of_mul_le_mul_left hmul_le (by omega)
      calc
        score rStar ≤ stepScale q b H (k * b - m) * ∑ s : Fin k, ∑ t : Fin k, prev.2.2 s t := hstep
        _ ≤ stepScale q b H (k * b - m) *
              ((∑ s : Fin k, ∑ t : Fin k, if s < t then 1 else 0) * scaleProd k b q H m) :=
            Nat.mul_le_mul_left _ ih
        _ = (∑ s : Fin k, ∑ t : Fin k, if s < t then 1 else 0) *
              (scaleProd k b q H m * stepScale q b H (k * b - m)) := by ring

/-- Three-line exponential lower bound `exp(x - 2x²) ≤ 1 + x` for all `x ≥ -1/2`, proved solely
from `Real.add_one_le_exp`. -/
lemma exp_sub_two_sq_le_one_add {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    Real.exp (x - 2 * x ^ 2) ≤ 1 + x := by
  have h1x_pos : 0 < 1 + x := by
    by_cases h : -(1 / 2 : ℝ) < x
    · linarith
    · have : x = -(1 / 2 : ℝ) := by linarith
      rw [this]; norm_num
  have hpoly : 1 ≤ (1 + x) * (1 - x + 2 * x ^ 2) := by
    have h2x : 0 ≤ 1 + 2 * x := by linarith
    have hsq : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) h2x
    nlinarith
  have hexp1 : 1 - x + 2 * x ^ 2 ≤ Real.exp (2 * x ^ 2 - x) := by
    have := Real.add_one_le_exp (2 * x ^ 2 - x)
    linarith
  have hmul1 : 1 ≤ (1 + x) * Real.exp (2 * x ^ 2 - x) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hexp1 (le_of_lt h1x_pos))
  have hmul2 := mul_le_mul_of_nonneg_left hmul1 (le_of_lt (Real.exp_pos (x - 2 * x ^ 2)))
  have hcancel : Real.exp (x - 2 * x ^ 2) * ((1 + x) * Real.exp (2 * x ^ 2 - x)) = 1 + x := by
    calc
      Real.exp (x - 2 * x ^ 2) * ((1 + x) * Real.exp (2 * x ^ 2 - x)) =
          (1 + x) * (Real.exp (x - 2 * x ^ 2) * Real.exp (2 * x ^ 2 - x)) := by ring
      _ = (1 + x) * Real.exp ((x - 2 * x ^ 2) + (2 * x ^ 2 - x)) := by rw [← Real.exp_add]
      _ = (1 + x) * Real.exp 0 := by ring_nf
      _ = 1 + x := by simp
  linarith

/-- Inductive exponential lower bound on each pair's running product `W_m(s, t) / scaleProd m`. -/
lemma exp_le_greedyWeight_div_scaleProd {k b q H : ℕ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hb : 1 ≤ b) (hH : 1 ≤ H)
    (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H)
    {s t : Fin k} (hst : s < t) :
    ∀ (m : ℕ) (hm : m ≤ k * b),
      let st := greedyState κ q H m hm
      Real.exp
        ((pairExpReal κ m st.1 st.2.1 s t -
            pairExpReal κ 0 id Finset.univ s t) /
          (44 * (q : ℝ) * (b : ℝ) * (H : ℝ)) -
          (2 / (44 * (q : ℝ) * (b : ℝ) * (H : ℝ)) ^ 2) *
            ∑ ℓ ∈ Finset.range m, (pairStepBound k b H ℓ s t) ^ 2) ≤
        (st.2.2 s t : ℝ) / (scaleProd k b q H m : ℝ)
  | 0, _ => by
      dsimp [greedyState, scaleProd]
      rw [ite_eq_left hst]
      simp
  | m + 1, hm1 => by
      have hm : m < k * b := hm1
      have ih := exp_le_greedyWeight_div_scaleProd hk hq hb hH κ hdiag hbound hst m
        (Nat.le_of_succ_le hm1)
      let prev := greedyState κ q H m (Nat.le_of_succ_le hm1)
      have hcard : prev.2.1.card = k * b - m :=
        (greedyState_struct κ q H m (Nat.le_of_succ_le hm1)).1
      have hU : prev.2.1.Nonempty := Finset.card_pos.mp (by omega)
      dsimp [greedyState]
      rw [dite_eq_left hU]
      dsimp
      rw [ite_eq_left hst]
      let score : Fin (k * b) → ℕ := fun r =>
        ∑ s' : Fin k, ∑ t' : Fin k,
          if s' < t' then prev.2.2 s' t' * stepFactorNum κ q H m hm prev.1 prev.2.1 s' t' r else 0
      let rStar := pickMinVertex prev.2.1 hU score
      have hr_mem : rStar ∈ prev.2.1 := pickMinVertex_mem prev.2.1 hU score
      let D := 44 * (q : ℝ) * (b : ℝ) * (H : ℝ)
      have hD_pos : 0 < D := by
        dsimp [D]
        have : 0 < 44 * q * b * H :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 44) hq) hb) hH
        exact_mod_cast this
      let Δ := pairExpReal κ (m + 1) (Function.update prev.1 ⟨m, hm⟩ rStar) (prev.2.1.erase rStar) s t -
        pairExpReal κ m prev.1 prev.2.1 s t
      have hΔ_bound : |Δ| ≤ pairStepBound k b H m s t :=
        abs_pairExpReal_step_sub_le κ hdiag hbound hm prev.1 prev.2.1 hcard hr_mem (ne_of_lt hst)
      have hΔ_2bH : |Δ| ≤ 2 * (b : ℝ) * (H : ℝ) :=
        le_trans hΔ_bound (pairStepBound_le_two_mul hm (ne_of_lt hst))
      let x := Δ / D
      have hx_half : -(1 / 2 : ℝ) ≤ x := by
        have hlow : -(2 * (b : ℝ) * (H : ℝ)) ≤ Δ := by
          have := neg_abs_le Δ; linarith
        have hdiv : -(2 * (b : ℝ) * (H : ℝ)) / D ≤ Δ / D :=
          div_le_div_of_nonneg_right hlow (le_of_lt hD_pos)
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hbH_pos : 0 < (b : ℝ) * (H : ℝ) := by
          have : 0 < b * H := Nat.mul_pos hb hH
          exact_mod_cast this
        have hhalf : -(1 / 2 : ℝ) ≤ -(2 * (b : ℝ) * (H : ℝ)) / D := by
          rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp [D]
          nlinarith
        exact le_trans hhalf hdiv
      have hx_sq : x ^ 2 ≤ (pairStepBound k b H m s t) ^ 2 / D ^ 2 := by
        dsimp [x]
        rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
        rw [← sq_abs Δ]
        exact sq_le_sq' (by linarith [abs_nonneg Δ, pairStepBound_nonneg k b H m s t]) hΔ_bound
      have hexp_step :
          Real.exp (x - (2 / D ^ 2) * (pairStepBound k b H m s t) ^ 2) ≤
            (stepFactorNum κ q H m hm prev.1 prev.2.1 s t rStar : ℝ) /
              (stepScale q b H prev.2.1.card : ℝ) := by
        have hmono : x - (2 / D ^ 2) * (pairStepBound k b H m s t) ^ 2 ≤ x - 2 * x ^ 2 := by
          have : 2 * x ^ 2 ≤ (2 / D ^ 2) * (pairStepBound k b H m s t) ^ 2 := by
            calc
              2 * x ^ 2 ≤ 2 * ((pairStepBound k b H m s t) ^ 2 / D ^ 2) := by linarith
              _ = (2 / D ^ 2) * (pairStepBound k b H m s t) ^ 2 := by ring
          linarith
        refine le_trans (Real.exp_le_exp.mpr hmono) ?_
        refine le_trans (exp_sub_two_sq_le_one_add hx_half) ?_
        rw [stepFactorNum_div_eq hq hb hH κ hdiag hbound hm prev.1 prev.2.1 hcard (ne_of_lt hst) hr_mem]
      rw [Finset.sum_range_succ, scaleProd]
      have hsplit_exp :
          ((pairExpReal κ (m + 1) (Function.update prev.1 ⟨m, hm⟩ rStar) (prev.2.1.erase rStar) s t -
              pairExpReal κ 0 id Finset.univ s t) / D -
            (2 / D ^ 2) *
              ((∑ ℓ ∈ Finset.range m, (pairStepBound k b H ℓ s t) ^ 2) +
                (pairStepBound k b H m s t) ^ 2)) =
          ((pairExpReal κ m prev.1 prev.2.1 s t -
              pairExpReal κ 0 id Finset.univ s t) / D -
            (2 / D ^ 2) * ∑ ℓ ∈ Finset.range m, (pairStepBound k b H ℓ s t) ^ 2) +
          (x - (2 / D ^ 2) * (pairStepBound k b H m s t) ^ 2) := by
        dsimp [x, Δ]; ring
      change Real.exp ((pairExpReal κ (m + 1) _ _ s t - pairExpReal κ 0 id Finset.univ s t) / D -
          (2 / D ^ 2) * ((∑ ℓ ∈ Finset.range m, (pairStepBound k b H ℓ s t) ^ 2) +
            (pairStepBound k b H m s t) ^ 2)) ≤
        ((prev.2.2 s t * stepFactorNum κ q H m hm prev.1 prev.2.1 s t rStar : ℕ) : ℝ) /
          ((scaleProd k b q H m * stepScale q b H (k * b - m) : ℕ) : ℝ)
      rw [hsplit_exp, Real.exp_add]
      have hmul := mul_le_mul ih hexp_step (le_of_lt (Real.exp_pos _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      refine le_trans hmul ?_
      rw [← hcard]
      push_cast
      rw [div_mul_div_comm]

/-- Canonical bucket size `b = 176 * q² * bitLen k` (automatically divisible by `q`). -/
def balancedBucketSize (q k : ℕ) : ℕ :=
  176 * q ^ 2 * bitLen k

lemma q_dvd_balancedBucketSize (q k : ℕ) : q ∣ balancedBucketSize q k := by
  unfold balancedBucketSize
  refine ⟨176 * q * bitLen k, ?_⟩
  ring

lemma balancedBucketSize_pos {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    1 ≤ balancedBucketSize q k := by
  unfold balancedBucketSize bitLen
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hbl : 1 ≤ Nat.log 2 k + 1 := by omega
  nlinarith

lemma num_pairs_lt_sq {k : ℕ} (hk : 2 ≤ k) :
    (∑ s : Fin k, ∑ t : Fin k, if s < t then (1 : ℕ) else 0) < k * k := by
  let z : Fin k := ⟨0, by omega⟩
  have hle_row : ∀ s : Fin k,
      (∑ t : Fin k, if s < t then (1 : ℕ) else 0) ≤ k := by
    intro s
    calc
      (∑ t : Fin k, if s < t then (1 : ℕ) else 0) ≤ ∑ _t : Fin k, 1 :=
        Finset.sum_le_sum fun t _ => by split_ifs <;> omega
      _ = k := by simp
  have hlt_z : (∑ t : Fin k, if z < t then (1 : ℕ) else 0) < k := by
    have hnot : ¬(z < z) := lt_irrefl z
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z), ite_eq_right hnot, zero_add]
    calc
      (∑ t ∈ (Finset.univ : Finset (Fin k)).erase z, if z < t then (1 : ℕ) else 0) ≤
          ∑ _t ∈ (Finset.univ : Finset (Fin k)).erase z, 1 :=
        Finset.sum_le_sum fun t _ => by split_ifs <;> omega
      _ = ((Finset.univ : Finset (Fin k)).erase z).card := by simp
      _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ z)]; simp
      _ < k := by omega
  calc
    (∑ s : Fin k, ∑ t : Fin k, if s < t then (1 : ℕ) else 0) < ∑ _s : Fin k, k :=
      Finset.sum_lt_sum (fun s _ => hle_row s) ⟨z, Finset.mem_univ z, hlt_z⟩
    _ = k * k := by simp

/-- **Main Deterministic Azuma-Hoeffding Derandomization Theorem**:
Whenever `k ≥ 2`, `q ≥ 1`, `H ≥ 1`, `176 * q² * bitLen k ≤ b`, `κ v v = 0`, and `κ v w ≤ H`, the
canonical `ℕ`-cleared greedy permutation `π* = canonicalBalancedPerm κ q H` satisfies
`bucketCrossingCost κ π* s t < b² * (matrixTotal κ) / ((k * b) * (k * b - 1)) + (b² * H) / q`
simultaneously for every distinct pair of buckets `s ≠ t`! -/
theorem canonicalBalancedPerm_crossing_lt {k b q H : ℕ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hb_big : 176 * q ^ 2 * bitLen k ≤ b)
    (κ : Fin (k * b) → Fin (k * b) → ℕ)
    (hdiag : ∀ v, κ v v = 0) (hbound : ∀ v w, κ v w ≤ H) :
    ∀ {s t : Fin k}, s < t →
      (bucketCrossingCost κ (canonicalBalancedPerm κ q H) s t : ℝ) <
        (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) /
            (((k * b : ℕ) : ℝ) * ((k * b - 1 : ℕ) : ℝ)) +
          ((b : ℝ) ^ 2 * (H : ℝ)) / (q : ℝ) := by
  have hb : 1 ≤ b := by
    have := balancedBucketSize_pos hq k
    unfold balancedBucketSize at this
    omega
  intro s t hst
  by_contra hnot_lt
  have hnot := not_lt.mp hnot_lt
  let st := greedyState κ q H (k * b) (le_refl _)
  have hexp := exp_le_greedyWeight_div_scaleProd hk hq hb hH κ hdiag hbound hst (k * b) (le_refl _)
  dsimp only at hexp
  have hX_full : pairExpReal κ (k * b) st.1 st.2.1 s t =
      (bucketCrossingCost κ (canonicalBalancedPerm κ q H) s t : ℝ) := by
    rw [pairExpReal_full]
    rfl
  have hX_zero : pairExpReal κ 0 id Finset.univ s t =
      (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) /
        (((k * b : ℕ) : ℝ) * ((k * b - 1 : ℕ) : ℝ)) :=
    pairExpReal_zero hk hb κ id s t
  rw [hX_full, hX_zero] at hexp
  -- Upper bound on st.2.2 s t / scaleProd: strictly less than k²
  have hW_le_sum : st.2.2 s t ≤ ∑ s' : Fin k, ∑ t' : Fin k, st.2.2 s' t' := by
    have h1 : st.2.2 s t ≤ ∑ t' : Fin k, st.2.2 s t' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    exact le_trans h1
      (Finset.single_le_sum (f := fun s' => ∑ t' : Fin k, st.2.2 s' t')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  have hpot := greedyState_potential_le hq hb hH κ hdiag hbound (k * b) (le_refl _)
  have hsp_pos : 0 < scaleProd k b q H (k * b) := scaleProd_pos hq hb hH (k * b)
  have hW_lt : st.2.2 s t < (k * k) * scaleProd k b q H (k * b) :=
    lt_of_le_of_lt (le_trans hW_le_sum hpot)
      (Nat.mul_lt_mul_of_pos_right (num_pairs_lt_sq hk) hsp_pos)
  have hratio_lt : (st.2.2 s t : ℝ) / (scaleProd k b q H (k * b) : ℝ) < (k : ℝ) ^ 2 := by
    have hspR : (0 : ℝ) < (scaleProd k b q H (k * b) : ℝ) := by exact_mod_cast hsp_pos
    rw [div_lt_iff₀ hspR]
    have hW_ltR : (st.2.2 s t : ℝ) < (((k * k) * scaleProd k b q H (k * b) : ℕ) : ℝ) := by
      exact_mod_cast hW_lt
    push_cast at hW_ltR
    nlinarith
  -- Lower bound on the exponent: ≥ 2 * bitLen k
  have hvar := sum_pairStepBound_sq_le (H := H) hb hst
  let D := 44 * (q : ℝ) * (b : ℝ) * (H : ℝ)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbR_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hterm1 :
      (b : ℝ) / (44 * (q : ℝ) ^ 2) ≤
        ((bucketCrossingCost κ (canonicalBalancedPerm κ q H) s t : ℝ) -
          (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) /
            (((k * b : ℕ) : ℝ) * ((k * b - 1 : ℕ) : ℝ))) / D := by
    have hdiff : ((b : ℝ) ^ 2 * (H : ℝ)) / (q : ℝ) ≤
        (bucketCrossingCost κ (canonicalBalancedPerm κ q H) s t : ℝ) -
          (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) /
            (((k * b : ℕ) : ℝ) * ((k * b - 1 : ℕ) : ℝ)) := by linarith
    have hdiv := div_le_div_of_nonneg_right hdiff (le_of_lt hD_pos)
    have hsimp : (((b : ℝ) ^ 2 * (H : ℝ)) / (q : ℝ)) / D = (b : ℝ) / (44 * (q : ℝ) ^ 2) := by
      dsimp [D]
      field_simp [ne_of_gt hqR_pos, ne_of_gt hbR_pos, ne_of_gt hHR_pos]
    linarith
  have hterm2 :
      (2 / D ^ 2) * (∑ ℓ ∈ Finset.range (k * b), (pairStepBound k b H ℓ s t) ^ 2) ≤
        (b : ℝ) / (88 * (q : ℝ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 2 / D ^ 2 by positivity)
    have hsimp : (2 / D ^ 2) * (11 * (b : ℝ) ^ 3 * (H : ℝ) ^ 2) = (b : ℝ) / (88 * (q : ℝ) ^ 2) := by
      dsimp [D]
      field_simp [ne_of_gt hqR_pos, ne_of_gt hbR_pos, ne_of_gt hHR_pos]
      ring
    linarith
  have hexp_arg :
      (2 * bitLen k : ℕ) ≤
        ((bucketCrossingCost κ (canonicalBalancedPerm κ q H) s t : ℝ) -
          (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) /
            (((k * b : ℕ) : ℝ) * ((k * b - 1 : ℕ) : ℝ))) / D -
          (2 / D ^ 2) * ∑ ℓ ∈ Finset.range (k * b), (pairStepBound k b H ℓ s t) ^ 2 := by
    have hb_geR : (176 : ℝ) * (q : ℝ) ^ 2 * (bitLen k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_big
    have hbl_le : ((2 * bitLen k : ℕ) : ℝ) ≤ (b : ℝ) / (88 * (q : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 88 * (q : ℝ) ^ 2), Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hdiff_b : (b : ℝ) / (44 * (q : ℝ) ^ 2) - (b : ℝ) / (88 * (q : ℝ) ^ 2) =
        (b : ℝ) / (88 * (q : ℝ) ^ 2) := by
      field_simp [ne_of_gt hqR_pos]; ring
    linarith
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hk_lt_pow : (k : ℝ) ≤ (2 : ℝ) ^ bitLen k := by
    have := lt_two_pow_bitLen k
    exact le_of_lt (by exact_mod_cast this)
  have hksq_le_exp : (k : ℝ) ^ 2 ≤ Real.exp ((2 * bitLen k : ℕ) : ℝ) := by
    calc
      (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ bitLen k) ^ 2 :=
        sq_le_sq' (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity,
          show (0 : ℝ) ≤ (2 : ℝ) ^ bitLen k by positivity]) hk_lt_pow
      _ = (2 : ℝ) ^ (2 * bitLen k) := by rw [← pow_mul, mul_comm]
      _ ≤ (Real.exp 1) ^ (2 * bitLen k) :=
        pow_le_pow_left₀ (by norm_num) h2_le_e (2 * bitLen k)
      _ = Real.exp ((2 * bitLen k : ℕ) : ℝ) := by
        rw [← Real.exp_nat_mul, mul_one]
  have hchain : (k : ℝ) ^ 2 ≤ (st.2.2 s t : ℝ) / (scaleProd k b q H (k * b) : ℝ) :=
    le_trans hksq_le_exp (le_trans (Real.exp_le_exp.mpr hexp_arg) hexp)
  linarith

end TruthMines.SuperlinearSpaceCircuitLowerBounds
