import TruthMines.GiugaPrimalityConjecture.ReciprocalSumAndFactorBounds
import Mathlib.Tactic.Ring

/-!
# Method Barriers and Exact Two-Prime Completion for Giuga's Conjecture

This module establishes three structural barriers and reductions:
1. **Relaxed Two-Branch Reciprocal-Sum Barrier at `27`
   (`reciprocal_normality_two_branch_barrier_at_27`)**:
   the `27`-element set `barrierTwentySevenPrimes = {5, 7, 11, ..., 109}` of the first `27`
   primes `≥ 5` satisfies `∏ p < ∑ p, (∏ q ∈ S.erase p, q)` (i.e., `∑_{p ∈ S} 1/p > 1`).
   Note that `barrierTwentySevenPrimes` is not pairwise normal (both `5` and `11` occur, with
   `5 ∣ 11 - 1`), so this witness certifies `27` as the exact ceiling specifically of the
   relaxed two-branch estimate (where the `3 ∉ S` branch retains no pairwise normality
   exclusions among primes `≥ 5`), rather than sharpness under full pairwise normality.
2. **Two-Prime Giuga Completion Equivalence (`two_prime_giuga_completion_iff`)**:
   for any partial product `P`, reciprocal numerator `S_num`, target integer `v`, and multiplier
   `u = v * P - S_num ≠ 0`, two-factor completions `x, y` satisfying `u * x * y = P * (x + y) - 1`
   over `ℤ²` are in exact bijection with divisor pairs of `P ^ 2 - u` via
   `(u * x - P) * (u * y - P) = P ^ 2 - u`.
3. **Universal Odd-Giuga Mod-4 Parity Law (`odd_giuga_mod_four_parity_law`)**:
   for any finite set `S` of odd integers with product `n = ∏ q ∈ S, q` and
   `∑ q ∈ S, (n / q) = v * n + 1`, we have `(S.card : ZMod 4) - (v : ZMod 4) = 1`
   (in particular, `S.card % 4 = 2` whenever `v = 1`, ruling out `S.card = 27` for `v = 1`).
-/

set_option autoImplicit false

namespace TruthMines.GiugaPrimalityConjecture

/-- The `27`-element set of the first `27` primes `≥ 5`. -/
def barrierTwentySevenPrimes : Finset ℕ :=
  {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
    103, 107, 109}

/-- `100000`-scaled lower-floor reciprocals for `barrierTwentySevenPrimes` (`sum = 100746 > 100000`). -/
def barrierTwentySevenFloors : List ℕ :=
  [20000, 14285, 9090, 7692, 5882, 5263, 4347, 3448, 3225, 2702, 2439, 2325, 2127, 1886, 1694,
    1639, 1492, 1408, 1369, 1265, 1204, 1123, 1030, 990, 970, 934, 917]

/-- Inductive proposition certifying `f * p ≤ 100000` across paired lists `L` and `F`. -/
def ValidFloorPairsProp : List ℕ → List ℕ → Prop
  | [], [] => True
  | p :: ps, f :: fs => f * p ≤ 100000 ∧ ValidFloorPairsProp ps fs
  | _, _ => False

/-- Lower bound on `100000 * (L.map (fun p => N / p)).sum` when every `p ∈ L` divides `N` and
`ValidFloorPairsProp L F` holds. -/
theorem list_sum_div_scaled_ge_of_floors (N : ℕ) :
    ∀ (L F : List ℕ),
      (∀ p ∈ L, p ∣ N) →
      ValidFloorPairsProp L F →
      F.sum * N ≤ 100000 * (L.map (fun p => N / p)).sum
  | [], [], _, _ => by simp
  | [], _ :: _, _, hvalid => False.elim hvalid
  | _ :: _, [], _, hvalid => False.elim hvalid
  | p :: ps, f :: fs, hdvd, hvalid => by
    rcases hvalid with ⟨hfp, hrest⟩
    have hpN : p ∣ N := hdvd p (by simp)
    have hhead : f * N ≤ 100000 * (N / p) := by
      calc f * N = f * (p * (N / p)) := by rw [Nat.mul_div_cancel' hpN]
        _ = (f * p) * (N / p) := by ring
        _ ≤ 100000 * (N / p) := Nat.mul_le_mul_right _ hfp
    have ih := list_sum_div_scaled_ge_of_floors N ps fs
      (fun q hq => hdvd q (by simp [hq])) hrest
    simp only [List.sum_cons, List.map_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add hhead ih

/-- **Relaxed Two-Branch Sharpness Barrier at `27` Primes**: `barrierTwentySevenPrimes` has
cardinality `27`, consists exclusively of primes `≥ 5`, and strictly exceeds reciprocal-sum
threshold `1` (`∏ p < ∑ p, ∏ q ∈ S.erase p, q`). Since `5` and `11` both appear (`5 ∣ 11 - 1`),
this witness is not pairwise normal and establishes sharpness only for the relaxed two-branch
estimate where the `3 ∉ S` branch imposes no pairwise exclusions among primes `≥ 5`. -/
theorem reciprocal_normality_two_branch_barrier_at_27 :
    barrierTwentySevenPrimes.card = 27 ∧
    (∀ p ∈ barrierTwentySevenPrimes, p.Prime ∧ 5 ≤ p) ∧
    (∏ p ∈ barrierTwentySevenPrimes, p) <
      ∑ p ∈ barrierTwentySevenPrimes, ∏ q ∈ barrierTwentySevenPrimes.erase p, q := by
  refine ⟨by decide, fun p hp => ?_, ?_⟩
  · simp only [barrierTwentySevenPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by omega⟩
  · let N := ∏ p ∈ barrierTwentySevenPrimes, p
    have hN_pos : 0 < N := by
      apply Finset.prod_pos
      intro p hp
      have h5 : ∀ q ∈ barrierTwentySevenPrimes, 5 ≤ q := by decide
      have := h5 p hp
      omega
    have hprod_eq : ∀ p ∈ barrierTwentySevenPrimes,
        p * (∏ q ∈ barrierTwentySevenPrimes.erase p, q) = N := by
      intro p hp
      exact Finset.mul_prod_erase barrierTwentySevenPrimes id hp
    let L := no3PrimesRef ++ [109]
    have hL_nodup : L.Nodup := by decide
    have hL_toFinset : L.toFinset = barrierTwentySevenPrimes := by decide
    have hsum_eq : ∑ p ∈ barrierTwentySevenPrimes, ∏ q ∈ barrierTwentySevenPrimes.erase p, q =
        (L.map (fun p => N / p)).sum := by
      have hcongr : ∑ p ∈ barrierTwentySevenPrimes, ∏ q ∈ barrierTwentySevenPrimes.erase p, q =
          ∑ p ∈ barrierTwentySevenPrimes, N / p := by
        apply Finset.sum_congr rfl
        intro p hp
        have h5 : ∀ q ∈ barrierTwentySevenPrimes, 5 ≤ q := by decide
        have hp_pos : 0 < p := by have := h5 p hp; omega
        have hpeq := hprod_eq p hp
        calc ∏ q ∈ barrierTwentySevenPrimes.erase p, q
            = (p * ∏ q ∈ barrierTwentySevenPrimes.erase p, q) / p := (Nat.mul_div_right _ hp_pos).symm
          _ = N / p := by rw [hpeq]
      rw [hcongr, ← hL_toFinset, List.sum_toFinset _ hL_nodup]
    rw [hsum_eq]
    have hdvd_L : ∀ p ∈ L, p ∣ N := by
      intro p hp
      have hp_S : p ∈ barrierTwentySevenPrimes := by
        rw [← hL_toFinset]
        exact List.mem_toFinset.mpr hp
      exact Finset.dvd_prod_of_mem id hp_S
    have hvalid_floors : ValidFloorPairsProp L barrierTwentySevenFloors := by
      simp only [L, no3PrimesRef, List.cons_append, List.nil_append, barrierTwentySevenFloors,
        ValidFloorPairsProp]
      norm_num
    have hsum_gt : 100000 < barrierTwentySevenFloors.sum := by
      simp only [barrierTwentySevenFloors, List.sum_cons, List.sum_nil]
      norm_num
    have hsum_scaled := list_sum_div_scaled_ge_of_floors N L barrierTwentySevenFloors
      hdvd_L hvalid_floors
    have hlt_scaled : 100000 * N < 100000 * (L.map (fun p => N / p)).sum := by
      calc 100000 * N < barrierTwentySevenFloors.sum * N :=
            Nat.mul_lt_mul_of_pos_right hsum_gt hN_pos
        _ ≤ 100000 * (L.map (fun p => N / p)).sum := hsum_scaled
    exact Nat.lt_of_mul_lt_mul_left hlt_scaled

/-- **Two-Prime Giuga Completion Equivalence**: for any `u, P, x, y : ℤ` with `u ≠ 0`,
`u * x * y = P * (x + y) - 1 ↔ (u * x - P) * (u * y - P) = P ^ 2 - u`. -/
theorem two_prime_giuga_completion_iff (u P x y : ℤ) (hu : u ≠ 0) :
    u * x * y = P * (x + y) - 1 ↔ (u * x - P) * (u * y - P) = P ^ 2 - u := by
  constructor
  · intro h
    calc (u * x - P) * (u * y - P)
        = u * (u * x * y - P * (x + y)) + P ^ 2 := by ring
      _ = u * (-1) + P ^ 2 := by rw [h]; ring
      _ = P ^ 2 - u := by ring
  · intro h
    have hmul : u * (u * x * y - (P * (x + y) - 1)) = 0 := by
      linear_combination h
    have hzero : u * x * y - (P * (x + y) - 1) = 0 := (mul_eq_zero.mp hmul).resolve_left hu
    linarith

/-- **Universal Odd-Giuga Mod-4 Parity Law**: if `S : Finset ℕ` consists of odd integers
(`∀ q ∈ S, q % 2 = 1`), `n = ∏ q ∈ S, q`, and `∑ q ∈ S, (n / q) = v * n + 1`, then
`(S.card : ZMod 4) - (v : ZMod 4) = 1`. -/
theorem odd_giuga_mod_four_parity_law {S : Finset ℕ} (hodd : ∀ q ∈ S, q % 2 = 1)
    {v : ℕ} (hsum : ∑ q ∈ S, (∏ r ∈ S, r) / q = v * (∏ r ∈ S, r) + 1) :
    (S.card : ZMod 4) - (v : ZMod 4) = 1 := by
  let n := ∏ r ∈ S, r
  have hsq_mod4 : ∀ q ∈ S, (q : ZMod 4) ^ 2 = 1 := by
    intro q hq
    have hq_odd := hodd q hq
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · have : (q : ZMod 4) = 1 := by
        rw [← ZMod.natCast_mod q 4, h1]; rfl
      rw [this]; norm_num
    · have : (q : ZMod 4) = 3 := by
        rw [← ZMod.natCast_mod q 4, h3]; rfl
      rw [this]; decide
  have hterm : ∀ q ∈ S, ((n / q : ℕ) : ZMod 4) = (n : ZMod 4) * (q : ZMod 4) := by
    intro q hq
    have hdvd : q ∣ n := Finset.dvd_prod_of_mem id hq
    have hmul : q * (n / q) = n := Nat.mul_div_cancel' hdvd
    have hcast : (q : ZMod 4) * ((n / q : ℕ) : ZMod 4) = (n : ZMod 4) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod 4) hmul
    calc ((n / q : ℕ) : ZMod 4)
        = ((q : ZMod 4) * (q : ZMod 4)) * ((n / q : ℕ) : ZMod 4) := by
          rw [← sq, hsq_mod4 q hq, one_mul]
      _ = (q : ZMod 4) * ((q : ZMod 4) * ((n / q : ℕ) : ZMod 4)) := by ring
      _ = (n : ZMod 4) * (q : ZMod 4) := by rw [hcast, mul_comm]
  have hcast_sum : ((v * n + 1 : ℕ) : ZMod 4) =
      (n : ZMod 4) * ∑ q ∈ S, (q : ZMod 4) := by
    calc ((v * n + 1 : ℕ) : ZMod 4)
        = ((∑ q ∈ S, n / q : ℕ) : ZMod 4) := by rw [hsum]
      _ = ∑ q ∈ S, ((n / q : ℕ) : ZMod 4) := by push_cast; rfl
      _ = ∑ q ∈ S, (n : ZMod 4) * (q : ZMod 4) := Finset.sum_congr rfl hterm
      _ = (n : ZMod 4) * ∑ q ∈ S, (q : ZMod 4) := (Finset.mul_sum _ _ _).symm
  let k := (S.filter (fun q => q % 4 = 3)).card
  have hn_mod4 : (n : ZMod 4) = (-1 : ZMod 4) ^ k := by
    have hprod_cast : (n : ZMod 4) = ∏ q ∈ S, (q : ZMod 4) := by
      change ((∏ r ∈ S, r : ℕ) : ZMod 4) = ∏ q ∈ S, (q : ZMod 4)
      push_cast
      rfl
    rw [hprod_cast]
    have hval : ∀ q ∈ S, (q : ZMod 4) = if q % 4 = 3 then (-1 : ZMod 4) else 1 := by
      intro q hq
      have hq_odd := hodd q hq
      have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hmod with h1 | h3
      · simp [h1]
        rw [← ZMod.natCast_mod q 4, h1]; rfl
      · simp [h3]
        rw [← ZMod.natCast_mod q 4, h3]; decide
    rw [Finset.prod_congr rfl hval, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
  have hsum_mod4 : ∑ q ∈ S, (q : ZMod 4) = (S.card : ZMod 4) + 2 * (k : ZMod 4) := by
    have hval : ∀ q ∈ S, (q : ZMod 4) = 1 + if q % 4 = 3 then (2 : ZMod 4) else 0 := by
      intro q hq
      have hq_odd := hodd q hq
      have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hmod with h1 | h3
      · simp [h1]
        rw [← ZMod.natCast_mod q 4, h1]; rfl
      · simp [h3]
        rw [← ZMod.natCast_mod q 4, h3]; decide
    rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hn_mod4, hsum_mod4] at hcast_sum
  push_cast at hcast_sum
  rw [hn_mod4] at hcast_sum
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj] at hcast_sum
    have heven : (-1 : ZMod 4) ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have h2k : (2 : ZMod 4) * ((j + j : ℕ) : ZMod 4) = 0 := by
      push_cast
      have : (2 : ZMod 4) * 2 = 0 := by decide
      calc (2 : ZMod 4) * ((j : ZMod 4) + j) = (2 * 2) * (j : ZMod 4) := by ring
        _ = 0 * (j : ZMod 4) := by rw [this]
        _ = 0 := zero_mul _
    rw [heven, h2k, add_zero, one_mul, mul_one] at hcast_sum
    linear_combination -hcast_sum
  · rw [hj] at hcast_sum
    have hodd_pow : (-1 : ZMod 4) ^ (2 * j + 1) = -1 := by
      rw [pow_add, pow_mul, pow_one]
      norm_num
    have h2k : (2 : ZMod 4) * ((2 * j + 1 : ℕ) : ZMod 4) = 2 := by
      push_cast
      have h4 : (2 : ZMod 4) * 2 = 0 := by decide
      calc (2 : ZMod 4) * (2 * (j : ZMod 4) + 1) = (2 * 2) * (j : ZMod 4) + 2 := by ring
        _ = 0 * (j : ZMod 4) + 2 := by rw [h4]
        _ = 2 := by ring
    rw [hodd_pow, h2k] at hcast_sum
    have h4z : (4 : ZMod 4) = 0 := by decide
    linear_combination hcast_sum - h4z

end TruthMines.GiugaPrimalityConjecture
