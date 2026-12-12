import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.FugledeLonelyPdTiles.Defs

/-!
# Universal `r < p q` Phase Transition for Complementary Product PD-Tiles on `ℤ/(p² q² r²)ℤ`

For three primes `2 ≤ p < q < r`, consider the complementary product subsets of cardinality `p q r`
inside `ℤ/(p² q² r²)ℤ ≅ ℤ/p²ℤ × ℤ/q²ℤ × ℤ/r²ℤ`:
* `firstBranchTile T` (`{0, ..., p - 1} × {0, ..., q - 1} × r(ℤ/r²ℤ)`),
* `secondBranchTile T` (`p(ℤ/p²ℤ) × q(ℤ/q²ℤ) × {0, ..., r - 1}`).

At `(p, q, r) = (2, 3, 5)` (`p² q² r² = 900`), these are verbatim the two `30`-element branch sets
`A₁, A₂ ⊂ ℤ/900ℤ` of Pullagurla (`doi:10.5281/zenodo.24881465`, §2–3).

This module proves the **exact universal phase-transition theorem** across all prime triples
`p < q < r`:
1. **Closed-form rational positive-definite existence (`r < p * q`)**: whenever `r < p * q`, an
   explicit valuation-indexed rational weight `primeTriplePdWeight T` is simultaneously a
   positive-definite weak complement to both `firstBranchTile T` and `secondBranchTile T`.
2. **Universal four-subgroup Poisson Farkas obstruction (`p * q < r`)**: whenever `p * q < r`,
   **no** common weak complement `w : ZMod (p² q² r²) → ℝ` exists at all — even without assuming
   positive-definiteness (`ŵ ≥ 0`) or `gcd`-invariance.
3. **Exact equivalence (`primeTriple_commonPdComplement_iff`)**: `firstBranchTile T` and
   `secondBranchTile T` admit a common positive-definite weak complement (equivalently, a common
   weak complement) if and only if `r < p * q`.
-/

set_option autoImplicit false

namespace FugledeLonelyPdTiles

open scoped BigOperators

/-! ## Prime-Square Valuation Classes, Factor Tiles, and Ramanujan Sums on `ZMod (prime ^ 2)` -/

/-- Three valuation / character-order strata on `ZMod (prime ^ 2)`:
* `unitClass`: units `prime ∤ x` (character order `prime²`, size `prime (prime - 1)`),
* `midClass`: proper multiples `prime ∣ x, x ≠ 0` (character order `prime`, size `prime - 1`),
* `zeroClass`: origin `x = 0` (character order `1`, size `1`). -/
inductive PrimeSqClass : Type
  | unitClass
  | midClass
  | zeroClass
  deriving DecidableEq

instance : Fintype PrimeSqClass where
  elems := {.unitClass, .midClass, .zeroClass}
  complete elem := by cases elem <;> simp

theorem sum_primeSqClass {M : Type*} [AddCommMonoid M] (fn : PrimeSqClass → M) :
    (∑ cls : PrimeSqClass, fn cls) = fn .unitClass + fn .midClass + fn .zeroClass := by
  change (({.unitClass, .midClass, .zeroClass} : Finset PrimeSqClass).sum fn) = _
  simp [add_assoc]

/-- Valuation / character-order stratum of `elem ∈ ZMod (prime ^ 2)`. -/
def elemPrimeSqClass (prime : ℕ) (elem : ZMod (prime ^ 2)) : PrimeSqClass :=
  if elem = 0 then .zeroClass
  else if prime ∣ elem.val then .midClass
  else .unitClass

/-- Interval tile `{0, 1, ..., prime - 1} ⊂ ZMod (prime ^ 2)` of cardinality `prime`. -/
def primeIntervalTile (prime : ℕ) : Finset (ZMod (prime ^ 2)) :=
  (Finset.range prime).image Nat.cast

/-- Subgroup tile `prime · ZMod (prime ^ 2) = {0, prime, ..., prime(prime - 1)}` of cardinality
`prime`. -/
def primeSubgroupTile (prime : ℕ) : Finset (ZMod (prime ^ 2)) :=
  (Finset.range prime).image (fun idx => ((prime * idx : ℕ) : ZMod (prime ^ 2)))

/-- Closed-form Ramanujan character sum `∑_{x ∈ elemCls} exp(-2π i · freq · x / prime²)` on
`ZMod (prime ^ 2)`. -/
def ramanujanPrimeSq (prime : ℕ) (freqCls elemCls : PrimeSqClass) : ℝ :=
  match elemCls with
  | .zeroClass => 1
  | .midClass =>
      match freqCls with
      | .unitClass => -1
      | .midClass => (prime : ℝ) - 1
      | .zeroClass => (prime : ℝ) - 1
  | .unitClass =>
      match freqCls with
      | .zeroClass => (prime : ℝ) * ((prime : ℝ) - 1)
      | .midClass => -(prime : ℝ)
      | .unitClass => 0

theorem neZero_prime_sq {prime : ℕ} (hPrime : Nat.Prime prime) : NeZero (prime ^ 2) :=
  ⟨pow_ne_zero 2 hPrime.ne_zero⟩

theorem card_primeIntervalTile {prime : ℕ} (hPrime : Nat.Prime prime) :
    (primeIntervalTile prime).card = prime := by
  have : NeZero (prime ^ 2) := neZero_prime_sq hPrime
  unfold primeIntervalTile
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro leftIdx hLeft rightIdx hRight hEq
  rw [Finset.mem_coe, Finset.mem_range] at hLeft hRight
  have hTwo : 2 ≤ prime := hPrime.two_le
  have hLeftLt : leftIdx < prime ^ 2 := by nlinarith
  have hRightLt : rightIdx < prime ^ 2 := by nlinarith
  have hVal := congrArg ZMod.val hEq
  rwa [ZMod.val_natCast_of_lt hLeftLt, ZMod.val_natCast_of_lt hRightLt] at hVal

theorem card_primeSubgroupTile {prime : ℕ} (hPrime : Nat.Prime prime) :
    (primeSubgroupTile prime).card = prime := by
  have : NeZero (prime ^ 2) := neZero_prime_sq hPrime
  unfold primeSubgroupTile
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro leftIdx hLeft rightIdx hRight hEq
  rw [Finset.mem_coe, Finset.mem_range] at hLeft hRight
  have hPos : 0 < prime := hPrime.pos
  have hLeftLt : prime * leftIdx < prime ^ 2 := by nlinarith
  have hRightLt : prime * rightIdx < prime ^ 2 := by nlinarith
  have hVal := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt hLeftLt, ZMod.val_natCast_of_lt hRightLt] at hVal
  exact Nat.mul_left_cancel hPos hVal

theorem mem_primeSubgroupTile_iff {prime : ℕ} (hPrime : Nat.Prime prime)
    (elem : ZMod (prime ^ 2)) :
    elem ∈ primeSubgroupTile prime ↔ prime ∣ elem.val := by
  have : NeZero (prime ^ 2) := neZero_prime_sq hPrime
  constructor
  · intro hMem
    rcases Finset.mem_image.mp hMem with ⟨idx, hIdx, rfl⟩
    rw [Finset.mem_range] at hIdx
    have hLt : prime * idx < prime ^ 2 := by nlinarith [hPrime.pos]
    rw [ZMod.val_natCast_of_lt hLt]
    exact dvd_mul_right prime idx
  · rintro ⟨idx, hVal⟩
    have hBound : elem.val < prime ^ 2 := elem.val_lt
    have hIdxLt : idx < prime := by nlinarith [hPrime.pos]
    refine Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hIdxLt, ?_⟩
    rw [← hVal, ZMod.natCast_zmod_val]

theorem cyclicPhase_scale_modulus {n scale : ℕ} (hScale : scale ≠ 0) (expInt : ℤ) :
    cyclicPhase (scale * n) ((scale : ℤ) * expInt) = cyclicPhase n expInt := by
  unfold cyclicPhase
  have hScaleC : (scale : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hScale
  congr 1
  push_cast
  by_cases hn : (n : ℂ) = 0
  · simp [hn]
  · field_simp [hScaleC, hn]

/-- Exact Fourier transform of `primeSubgroupTile prime` on `ZMod (prime ^ 2)`:
equals `prime` if `prime ∣ freq.val`, and `0` otherwise. -/
theorem cyclicSetFourier_primeSubgroupTile {prime : ℕ} (hPrime : Nat.Prime prime)
    (freq : ZMod (prime ^ 2)) :
    cyclicSetFourier (prime ^ 2) (primeSubgroupTile prime) freq =
      if prime ∣ freq.val then (prime : ℂ) else 0 := by
  have : NeZero prime := ⟨hPrime.ne_zero⟩
  have : NeZero (prime ^ 2) := neZero_prime_sq hPrime
  unfold cyclicSetFourier primeSubgroupTile
  have hInj : Set.InjOn (fun idx : ℕ => ((prime * idx : ℕ) : ZMod (prime ^ 2)))
      (Finset.range prime) := by
    intro leftIdx hLeft rightIdx hRight hEq
    rw [Finset.mem_coe, Finset.mem_range] at hLeft hRight
    have hLeftLt : prime * leftIdx < prime ^ 2 := by nlinarith [hPrime.pos]
    have hRightLt : prime * rightIdx < prime ^ 2 := by nlinarith [hPrime.pos]
    have hVal := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hLeftLt, ZMod.val_natCast_of_lt hRightLt] at hVal
    exact Nat.mul_left_cancel hPrime.pos hVal
  rw [Finset.sum_image hInj]
  have hTerm : ∀ idx ∈ Finset.range prime,
      cyclicChar (prime ^ 2) freq ((prime * idx : ℕ) : ZMod (prime ^ 2)) =
        cyclicChar prime (freq.val : ZMod prime) (idx : ZMod prime) := by
    intro idx hIdx
    rw [Finset.mem_range] at hIdx
    have hMulLt : prime * idx < prime ^ 2 := by nlinarith [hPrime.pos]
    unfold cyclicChar
    rw [ZMod.val_natCast_of_lt hMulLt, ZMod.val_natCast_of_lt hIdx, ZMod.val_natCast]
    have hScale :
        cyclicPhase (prime ^ 2) (-((freq.val * (prime * idx) : ℕ) : ℤ)) =
          cyclicPhase prime (-((freq.val * idx : ℕ) : ℤ)) := by
      unfold cyclicPhase
      have hPrimeC : (prime : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPrime.ne_zero
      congr 1
      push_cast
      field_simp [hPrimeC]
    rw [hScale]
    apply cyclicPhase_congr_mod
    have hMod : ((freq.val % prime : ℕ) : ℤ) ≡ (freq.val : ℤ) [ZMOD (prime : ℤ)] := by
      exact_mod_cast Nat.mod_modEq freq.val prime
    have hMul := (hMod.symm.mul_right (idx : ℤ)).neg
    convert hMul using 1 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hTerm]
  have hBij :
      (∑ idx ∈ Finset.range prime, cyclicChar prime (freq.val : ZMod prime) (idx : ZMod prime)) =
        ∑ elemP : ZMod prime, cyclicChar prime (freq.val : ZMod prime) elemP := by
    refine Finset.sum_bij (fun idx _ => (idx : ZMod prime)) ?_ ?_ ?_ ?_
    · intro idx _; exact Finset.mem_univ _
    · intro leftIdx hLeft rightIdx hRight hEq
      rw [Finset.mem_range] at hLeft hRight
      have hVal := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast_of_lt hLeft, ZMod.val_natCast_of_lt hRight] at hVal
    · intro elemP _
      exact ⟨elemP.val, Finset.mem_range.mpr elemP.val_lt, ZMod.natCast_zmod_val elemP⟩
    · intro idx _; rfl
  rw [hBij, sum_cyclicChar_univ]
  have hZeroIff : ((freq.val : ZMod prime) = 0) ↔ prime ∣ freq.val :=
    ZMod.natCast_eq_zero_iff freq.val prime
  simp only [hZeroIff]

/-- On `.midClass` (`freq ≠ 0` and `prime ∣ freq.val`), `primeIntervalTile prime` has vanishing
Fourier transform. -/
theorem cyclicSetFourier_primeIntervalTile_of_midClass {prime : ℕ} (hPrime : Nat.Prime prime)
    {freq : ZMod (prime ^ 2)} (hCls : elemPrimeSqClass prime freq = .midClass) :
    cyclicSetFourier (prime ^ 2) (primeIntervalTile prime) freq = 0 := by
  have : NeZero prime := ⟨hPrime.ne_zero⟩
  have : NeZero (prime ^ 2) := neZero_prime_sq hPrime
  unfold elemPrimeSqClass at hCls
  have hNe : freq ≠ 0 := by
    intro h0; simp [h0] at hCls
  have hDvd : prime ∣ freq.val := by
    by_contra hNot
    simp [hNe, hNot] at hCls
  rcases hDvd with ⟨quotFreq, hFreqVal⟩
  have hFreqPos : 0 < freq.val :=
    Nat.pos_of_ne_zero fun hv => hNe ((ZMod.val_eq_zero freq).mp hv)
  have hQuotPos : 0 < quotFreq := by
    by_contra h0
    have hq0 : quotFreq = 0 := by omega
    rw [hq0, mul_zero] at hFreqVal
    omega
  have hQuotLt : quotFreq < prime := by
    have hBound : freq.val < prime ^ 2 := freq.val_lt
    nlinarith
  unfold cyclicSetFourier primeIntervalTile
  have hInj : Set.InjOn (Nat.cast : ℕ → ZMod (prime ^ 2)) (Finset.range prime) := by
    intro leftIdx hLeft rightIdx hRight hEq
    rw [Finset.mem_coe, Finset.mem_range] at hLeft hRight
    have hTwo : 2 ≤ prime := hPrime.two_le
    have hVal := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at hVal
  rw [Finset.sum_image hInj]
  have hTerm : ∀ idx ∈ Finset.range prime,
      cyclicChar (prime ^ 2) freq (idx : ZMod (prime ^ 2)) =
        cyclicChar prime (quotFreq : ZMod prime) (idx : ZMod prime) := by
    intro idx hIdx
    rw [Finset.mem_range] at hIdx
    have hTwo : 2 ≤ prime := hPrime.two_le
    have hIdxSq : idx < prime ^ 2 := by nlinarith
    unfold cyclicChar
    rw [ZMod.val_natCast_of_lt hIdxSq, hFreqVal, ZMod.val_natCast_of_lt hQuotLt,
      ZMod.val_natCast_of_lt hIdx]
    unfold cyclicPhase
    have hPrimeC : (prime : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPrime.ne_zero
    congr 1
    push_cast
    field_simp [hPrimeC]
  rw [Finset.sum_congr rfl hTerm]
  have hBij :
      (∑ idx ∈ Finset.range prime, cyclicChar prime (quotFreq : ZMod prime) (idx : ZMod prime)) =
        ∑ elemP : ZMod prime, cyclicChar prime (quotFreq : ZMod prime) elemP := by
    refine Finset.sum_bij (fun idx _ => (idx : ZMod prime)) ?_ ?_ ?_ ?_
    · intro idx _; exact Finset.mem_univ _
    · intro leftIdx hLeft rightIdx hRight hEq
      rw [Finset.mem_range] at hLeft hRight
      have hVal := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast_of_lt hLeft, ZMod.val_natCast_of_lt hRight] at hVal
    · intro elemP _
      exact ⟨elemP.val, Finset.mem_range.mpr elemP.val_lt, ZMod.natCast_zmod_val elemP⟩
    · intro idx _; rfl
  rw [hBij, sum_cyclicChar_univ]
  have hQuotNeZero : (quotFreq : ZMod prime) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff quotFreq prime).mp h0
    exact Nat.not_lt.mpr (Nat.le_of_dvd hQuotPos hd) hQuotLt
  simp [hQuotNeZero]

/-- On `.unitClass` (`prime ∤ freq.val`), `primeIntervalTile prime` has **nonzero** Fourier
transform. -/
theorem cyclicSetFourier_primeIntervalTile_ne_zero_of_unitClass {prime : ℕ}
    (hPrime : Nat.Prime prime) {freq : ZMod (prime ^ 2)}
    (hCls : elemPrimeSqClass prime freq = .unitClass) :
    cyclicSetFourier (prime ^ 2) (primeIntervalTile prime) freq ≠ 0 := by
  have : NeZero (prime ^ 2) := neZero_prime_sq hPrime
  have hTwo : 2 ≤ prime := hPrime.two_le
  have hGtOne : 1 < prime ^ 2 := by nlinarith
  have : Fact (1 < prime ^ 2) := ⟨hGtOne⟩
  unfold elemPrimeSqClass at hCls
  have hNotDvd : ¬ (prime ∣ freq.val) := by
    intro hDvd
    by_cases h0 : freq = 0 <;> simp [h0, hDvd] at hCls
  unfold cyclicSetFourier primeIntervalTile
  have hInj : Set.InjOn (Nat.cast : ℕ → ZMod (prime ^ 2)) (Finset.range prime) := by
    intro leftIdx hLeft rightIdx hRight hEq
    rw [Finset.mem_coe, Finset.mem_range] at hLeft hRight
    have hVal := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at hVal
  rw [Finset.sum_image hInj]
  have hPow : ∀ idx : ℕ,
      cyclicChar (prime ^ 2) freq (idx : ZMod (prime ^ 2)) =
        (cyclicChar (prime ^ 2) freq 1) ^ idx := by
    intro idx
    induction idx with
    | zero => simp
    | succ m ih =>
        rw [Nat.cast_succ, cyclicChar_add_right, ih, pow_succ (cyclicChar (prime ^ 2) freq 1) m]
  simp_rw [hPow]
  have hGeom : (∑ idx ∈ Finset.range prime, (cyclicChar (prime ^ 2) freq 1) ^ idx) *
      (cyclicChar (prime ^ 2) freq 1 - 1) = (cyclicChar (prime ^ 2) freq 1) ^ prime - 1 := by
    have hAux : ∀ len : ℕ,
        (∑ idx ∈ Finset.range len, (cyclicChar (prime ^ 2) freq 1) ^ idx) *
          (cyclicChar (prime ^ 2) freq 1 - 1) = (cyclicChar (prime ^ 2) freq 1) ^ len - 1 := by
      intro len
      induction len with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, add_mul, pow_succ (cyclicChar (prime ^ 2) freq 1) m]
          linear_combination ih
    exact hAux prime
  intro hSumZero
  rw [hSumZero, zero_mul] at hGeom
  have hPowPrime :
      (cyclicChar (prime ^ 2) freq 1) ^ prime = cyclicPhase prime (-(freq.val : ℤ)) := by
    rw [← hPow prime]
    unfold cyclicChar
    have hPrimeLt : prime < prime ^ 2 := by nlinarith
    rw [ZMod.val_natCast_of_lt hPrimeLt]
    unfold cyclicPhase
    have hPrimeC : (prime : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPrime.ne_zero
    congr 1
    push_cast
    field_simp [hPrimeC]
  have hPhaseOne : cyclicPhase prime (-(freq.val : ℤ)) = 1 := by
    rw [← hPowPrime]
    exact sub_eq_zero.mp hGeom.symm
  unfold cyclicPhase at hPhaseOne
  rcases Complex.exp_eq_one_iff.mp hPhaseOne with ⟨mult, hMult⟩
  have hPiNe : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hPrimeC : (prime : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPrime.ne_zero
  have hDiv : (-(freq.val : ℤ) : ℂ) = (mult : ℂ) * (prime : ℂ) := by
    apply mul_left_cancel₀ hPiNe
    have h2 := (div_eq_iff hPrimeC).mp hMult
    push_cast at h2 ⊢
    linear_combination h2
  have hInt : -(freq.val : ℤ) = mult * (prime : ℤ) := by exact_mod_cast hDiv
  have hDvdZ : (prime : ℤ) ∣ (freq.val : ℤ) := ⟨-mult, by linarith⟩
  exact hNotDvd (Int.ofNat_dvd.mp hDvdZ)

/-- Exact evaluation of `1D` Ramanujan class sums on `ZMod (prime ^ 2)`. -/
theorem sum_cyclicChar_primeSqClass {prime : ℕ} (hPrime : Nat.Prime prime)
    [NeZero (prime ^ 2)] (freq : ZMod (prime ^ 2)) (elemCls : PrimeSqClass) :
    (∑ elem ∈ Finset.univ.filter (fun x => elemPrimeSqClass prime x = elemCls),
        cyclicChar (prime ^ 2) freq elem) =
      (ramanujanPrimeSq prime (elemPrimeSqClass prime freq) elemCls : ℂ) := by
  cases elemCls with
  | zeroClass =>
      have hFilt :
          Finset.univ.filter (fun x : ZMod (prime ^ 2) => elemPrimeSqClass prime x = .zeroClass) =
            {0} := by
        ext elem
        rw [Finset.mem_filter, Finset.mem_singleton]
        unfold elemPrimeSqClass
        by_cases h0 : elem = 0
        · simp [h0]
        · by_cases hd : prime ∣ elem.val <;> simp [h0, hd]
      have hSumEq :
          (∑ elem ∈ Finset.univ.filter (fun x => elemPrimeSqClass prime x = .zeroClass),
            cyclicChar (prime ^ 2) freq elem) =
          ∑ elem ∈ ({0} : Finset (ZMod (prime ^ 2))), cyclicChar (prime ^ 2) freq elem := by
        congr 1
      rw [hSumEq, Finset.sum_singleton, cyclicChar_zero_right]
      simp [ramanujanPrimeSq]
  | midClass =>
      have hZeroMem : (0 : ZMod (prime ^ 2)) ∈ primeSubgroupTile prime :=
        (mem_primeSubgroupTile_iff hPrime 0).mpr (by simp)
      have hFilt :
          Finset.univ.filter (fun x : ZMod (prime ^ 2) => elemPrimeSqClass prime x = .midClass) =
            (primeSubgroupTile prime).erase 0 := by
        ext elem
        rw [Finset.mem_filter, Finset.mem_erase, mem_primeSubgroupTile_iff hPrime]
        unfold elemPrimeSqClass
        by_cases h0 : elem = 0
        · simp [h0]
        · by_cases hd : prime ∣ elem.val <;> simp [h0, hd]
      have hSumEq :
          (∑ elem ∈ Finset.univ.filter (fun x => elemPrimeSqClass prime x = .midClass),
            cyclicChar (prime ^ 2) freq elem) =
          ∑ elem ∈ (primeSubgroupTile prime).erase 0, cyclicChar (prime ^ 2) freq elem := by
        congr 1
      rw [hSumEq]
      have hErase :
          (∑ elem ∈ (primeSubgroupTile prime).erase 0, cyclicChar (prime ^ 2) freq elem) =
            cyclicSetFourier (prime ^ 2) (primeSubgroupTile prime) freq - 1 := by
        unfold cyclicSetFourier
        have hAdd := Finset.add_sum_erase (primeSubgroupTile prime)
          (fun elem => cyclicChar (prime ^ 2) freq elem) hZeroMem
        rw [cyclicChar_zero_right] at hAdd
        linear_combination hAdd
      rw [hErase, cyclicSetFourier_primeSubgroupTile hPrime]
      unfold elemPrimeSqClass ramanujanPrimeSq
      by_cases h0 : freq = 0
      · subst h0; simp
      · by_cases hd : prime ∣ freq.val <;> simp [h0, hd]
  | unitClass =>
      have hFilt :
          Finset.univ.filter (fun x : ZMod (prime ^ 2) => elemPrimeSqClass prime x = .unitClass) =
            Finset.univ \ primeSubgroupTile prime := by
        ext elem
        rw [Finset.mem_filter, Finset.mem_sdiff, mem_primeSubgroupTile_iff hPrime]
        unfold elemPrimeSqClass
        by_cases h0 : elem = 0
        · subst h0; simp
        · by_cases hd : prime ∣ elem.val <;> simp [h0, hd]
      have hSumEq :
          (∑ elem ∈ Finset.univ.filter (fun x => elemPrimeSqClass prime x = .unitClass),
            cyclicChar (prime ^ 2) freq elem) =
          ∑ elem ∈ Finset.univ \ primeSubgroupTile prime, cyclicChar (prime ^ 2) freq elem := by
        congr 1
      rw [hSumEq]
      have hSub : primeSubgroupTile prime ⊆ Finset.univ := Finset.subset_univ _
      have hSdiff :
          (∑ elem ∈ Finset.univ \ primeSubgroupTile prime, cyclicChar (prime ^ 2) freq elem) =
            (∑ elem : ZMod (prime ^ 2), cyclicChar (prime ^ 2) freq elem) -
              cyclicSetFourier (prime ^ 2) (primeSubgroupTile prime) freq := by
        unfold cyclicSetFourier
        have hAdd := Finset.sum_sdiff hSub (f := fun elem => cyclicChar (prime ^ 2) freq elem)
        linear_combination hAdd
      rw [hSdiff, sum_cyclicChar_univ, cyclicSetFourier_primeSubgroupTile hPrime]
      unfold elemPrimeSqClass ramanujanPrimeSq
      by_cases h0 : freq = 0
      · subst h0
        simp only [ZMod.val_zero, dvd_zero, ↓reduceIte]
        push_cast
        ring
      · by_cases hd : prime ∣ freq.val <;> simp [h0, hd]

/-! ## Three-Prime CRT Factorization on `ZMod (p² q² r²)` -/

/-- Ordered triple of primes `2 ≤ p < q < r`. -/
structure PrimeTriple where
  p : ℕ
  q : ℕ
  r : ℕ
  hp : Nat.Prime p
  hq : Nat.Prime q
  hr : Nat.Prime r
  hpq : p < q
  hqr : q < r

/-- Squared product modulus `M = p² q² r²`. -/
def tripleMod (T : PrimeTriple) : ℕ :=
  T.p ^ 2 * T.q ^ 2 * T.r ^ 2

instance instNeZeroTripleMod (T : PrimeTriple) : NeZero (tripleMod T) :=
  ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 T.hp.ne_zero) (pow_ne_zero 2 T.hq.ne_zero))
    (pow_ne_zero 2 T.hr.ne_zero)⟩

/-- Spatial CRT projection `ZMod (p² q² r²) → ZMod p² × ZMod q² × ZMod r²`. -/
def tripleProj (T : PrimeTriple) (elem : ZMod (tripleMod T)) :
    ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2) :=
  ((elem.val : ZMod (T.p ^ 2)), (elem.val : ZMod (T.q ^ 2)), (elem.val : ZMod (T.r ^ 2)))

/-- Cofactor-scaled dual frequency combination
`(fp, fq, fr) ↦ q² r² fp + p² r² fq + p² q² fr ∈ ZMod (p² q² r²)`. -/
def dualFreqCombine (T : PrimeTriple)
    (fp : ZMod (T.p ^ 2)) (fq : ZMod (T.q ^ 2)) (fr : ZMod (T.r ^ 2)) :
    ZMod (tripleMod T) :=
  ((T.q ^ 2 * T.r ^ 2 * fp.val + T.p ^ 2 * T.r ^ 2 * fq.val + T.p ^ 2 * T.q ^ 2 * fr.val : ℕ) :
    ZMod (tripleMod T))

theorem primeTriple_coprimes (T : PrimeTriple) :
    Nat.Coprime (T.p ^ 2) (T.q ^ 2) ∧
    Nat.Coprime (T.p ^ 2) (T.r ^ 2) ∧
    Nat.Coprime (T.q ^ 2) (T.r ^ 2) := by
  have hpq_ne : T.p ≠ T.q := Nat.ne_of_lt T.hpq
  have hpr_ne : T.p ≠ T.r := Nat.ne_of_lt (T.hpq.trans T.hqr)
  have hqr_ne : T.q ≠ T.r := Nat.ne_of_lt T.hqr
  have cpq : Nat.Coprime T.p T.q :=
    (T.hp.coprime_iff_not_dvd).mpr fun hd => hpq_ne (T.hq.eq_one_or_self_of_dvd T.p hd |>.resolve_left T.hp.ne_one)
  have cpr : Nat.Coprime T.p T.r :=
    (T.hp.coprime_iff_not_dvd).mpr fun hd => hpr_ne (T.hr.eq_one_or_self_of_dvd T.p hd |>.resolve_left T.hp.ne_one)
  have cqr : Nat.Coprime T.q T.r :=
    (T.hq.coprime_iff_not_dvd).mpr fun hd => hqr_ne (T.hr.eq_one_or_self_of_dvd T.q hd |>.resolve_left T.hq.ne_one)
  exact ⟨cpq.pow 2 2, cpr.pow 2 2, cqr.pow 2 2⟩

theorem tripleProj_bijective (T : PrimeTriple) : Function.Bijective (tripleProj T) := by
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  rcases primeTriple_coprimes T with ⟨cpq, cpr, cqr⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro leftElem rightElem hEq
    have hEqP : (leftElem.val : ZMod (T.p ^ 2)) = (rightElem.val : ZMod (T.p ^ 2)) :=
      congrArg Prod.fst hEq
    have hEqQ : (leftElem.val : ZMod (T.q ^ 2)) = (rightElem.val : ZMod (T.q ^ 2)) :=
      congrArg (fun t => t.2.1) hEq
    have hEqR : (leftElem.val : ZMod (T.r ^ 2)) = (rightElem.val : ZMod (T.r ^ 2)) :=
      congrArg (fun t => t.2.2) hEq
    let diffNat := (leftElem.val : ℤ) - (rightElem.val : ℤ)
    have hdP : T.p ^ 2 ∣ diffNat.natAbs := by
      rw [← Int.ofNat_dvd_left]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by exact_mod_cast hEqP.symm)
    have hdQ : T.q ^ 2 ∣ diffNat.natAbs := by
      rw [← Int.ofNat_dvd_left]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by exact_mod_cast hEqQ.symm)
    have hdR : T.r ^ 2 ∣ diffNat.natAbs := by
      rw [← Int.ofNat_dvd_left]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by exact_mod_cast hEqR.symm)
    have hdPQ : T.p ^ 2 * T.q ^ 2 ∣ diffNat.natAbs := cpq.mul_dvd_of_dvd_of_dvd hdP hdQ

    have hdAll : tripleMod T ∣ diffNat.natAbs :=
      (Nat.Coprime.mul_left cpr cqr).mul_dvd_of_dvd_of_dvd hdPQ hdR
    have hLtL : leftElem.val < tripleMod T := leftElem.val_lt
    have hLtR : rightElem.val < tripleMod T := rightElem.val_lt
    have hAbsLt : diffNat.natAbs < tripleMod T := by
      dsimp [diffNat]; omega
    have hAbsZero : diffNat.natAbs = 0 := by
      by_contra hNe
      exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hNe) hdAll) hAbsLt
    have hValEq : leftElem.val = rightElem.val := by
      have h0 : diffNat = 0 := Int.natAbs_eq_zero.mp hAbsZero
      dsimp [diffNat] at h0
      omega
    exact ZMod.val_injective (tripleMod T) hValEq
  · simp [tripleMod, ZMod.card, mul_assoc]

theorem dualFreqCombine_bijective (T : PrimeTriple) :
    Function.Bijective
      (fun f : ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2) =>
        dualFreqCombine T f.1 f.2.1 f.2.2) := by
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  rcases primeTriple_coprimes T with ⟨cpq, cpr, cqr⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨fpA, fqA, frA⟩ ⟨fpB, fqB, frB⟩ hEq
    dsimp [dualFreqCombine] at hEq
    have hDvdM : (tripleMod T : ℤ) ∣
        ((T.q ^ 2 * T.r ^ 2 * fpB.val + T.p ^ 2 * T.r ^ 2 * fqB.val +
            T.p ^ 2 * T.q ^ 2 * frB.val : ℕ) : ℤ) -
        ((T.q ^ 2 * T.r ^ 2 * fpA.val + T.p ^ 2 * T.r ^ 2 * fqA.val +
            T.p ^ 2 * T.q ^ 2 * frA.val : ℕ) : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (tripleMod T)).mp (by exact_mod_cast hEq)
    have hEqP : fpA = fpB := by
      have hdP : (T.p ^ 2 : ℤ) ∣ (T.q ^ 2 * T.r ^ 2 : ℤ) * ((fpB.val : ℤ) - (fpA.val : ℤ)) := by
        have hfactor : (T.p ^ 2 : ℤ) ∣ (tripleMod T : ℤ) :=
          ⟨(T.q ^ 2 * T.r ^ 2 : ℤ), by dsimp [tripleMod]; ring⟩
        have h1 := dvd_trans hfactor hDvdM
        have hrem : (T.p ^ 2 : ℤ) ∣
            (T.p ^ 2 : ℤ) * ((T.r ^ 2 : ℤ) * ((fqB.val : ℤ) - (fqA.val : ℤ)) +
              (T.q ^ 2 : ℤ) * ((frB.val : ℤ) - (frA.val : ℤ))) := dvd_mul_right _ _
        have hsub := dvd_sub h1 hrem
        convert hsub using 1
        push_cast; ring
      have hCopP : IsCoprime (T.p ^ 2 : ℤ) (T.q ^ 2 * T.r ^ 2 : ℤ) := by
        exact_mod_cast cpq.mul_right cpr
      have hdDiff : (T.p ^ 2 : ℤ) ∣ ((fpB.val : ℤ) - (fpA.val : ℤ)) :=
        hCopP.dvd_of_dvd_mul_left hdP
      have hCast := (ZMod.intCast_eq_intCast_iff_dvd_sub (fpA.val : ℤ) (fpB.val : ℤ) (T.p ^ 2)).mpr hdDiff
      simpa using hCast
    have hEqQ : fqA = fqB := by
      have hdQ : (T.q ^ 2 : ℤ) ∣ (T.p ^ 2 * T.r ^ 2 : ℤ) * ((fqB.val : ℤ) - (fqA.val : ℤ)) := by
        have hfactor : (T.q ^ 2 : ℤ) ∣ (tripleMod T : ℤ) :=
          ⟨(T.p ^ 2 * T.r ^ 2 : ℤ), by dsimp [tripleMod]; ring⟩
        have h1 := dvd_trans hfactor hDvdM
        have hrem : (T.q ^ 2 : ℤ) ∣
            (T.q ^ 2 : ℤ) * ((T.r ^ 2 : ℤ) * ((fpB.val : ℤ) - (fpA.val : ℤ)) +
              (T.p ^ 2 : ℤ) * ((frB.val : ℤ) - (frA.val : ℤ))) := dvd_mul_right _ _
        have hsub := dvd_sub h1 hrem
        convert hsub using 1
        push_cast; ring
      have hCopQ : IsCoprime (T.q ^ 2 : ℤ) (T.p ^ 2 * T.r ^ 2 : ℤ) := by
        exact_mod_cast cpq.symm.mul_right cqr
      have hdDiff : (T.q ^ 2 : ℤ) ∣ ((fqB.val : ℤ) - (fqA.val : ℤ)) :=
        hCopQ.dvd_of_dvd_mul_left hdQ
      have hCast := (ZMod.intCast_eq_intCast_iff_dvd_sub (fqA.val : ℤ) (fqB.val : ℤ) (T.q ^ 2)).mpr hdDiff
      simpa using hCast
    have hEqR : frA = frB := by
      have hdR : (T.r ^ 2 : ℤ) ∣ (T.p ^ 2 * T.q ^ 2 : ℤ) * ((frB.val : ℤ) - (frA.val : ℤ)) := by
        have hfactor : (T.r ^ 2 : ℤ) ∣ (tripleMod T : ℤ) :=
          ⟨(T.p ^ 2 * T.q ^ 2 : ℤ), by dsimp [tripleMod]; ring⟩
        have h1 := dvd_trans hfactor hDvdM
        have hrem : (T.r ^ 2 : ℤ) ∣
            (T.r ^ 2 : ℤ) * ((T.q ^ 2 : ℤ) * ((fpB.val : ℤ) - (fpA.val : ℤ)) +
              (T.p ^ 2 : ℤ) * ((fqB.val : ℤ) - (fqA.val : ℤ))) := dvd_mul_right _ _
        have hsub := dvd_sub h1 hrem
        convert hsub using 1
        push_cast; ring
      have hCopR : IsCoprime (T.r ^ 2 : ℤ) (T.p ^ 2 * T.q ^ 2 : ℤ) := by
        exact_mod_cast cpr.symm.mul_right cqr.symm
      have hdDiff : (T.r ^ 2 : ℤ) ∣ ((frB.val : ℤ) - (frA.val : ℤ)) :=
        hCopR.dvd_of_dvd_mul_left hdR
      have hCast := (ZMod.intCast_eq_intCast_iff_dvd_sub (frA.val : ℤ) (frB.val : ℤ) (T.r ^ 2)).mpr hdDiff
      simpa using hCast
    rw [hEqP, hEqQ, hEqR]
  · simp [tripleMod, ZMod.card, mul_assoc]

@[simp]
theorem dualFreqCombine_zero (T : PrimeTriple) :
    dualFreqCombine T 0 0 0 = 0 := by
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  simp [dualFreqCombine]

theorem dualFreqCombine_eq_zero_iff (T : PrimeTriple)
    (fp : ZMod (T.p ^ 2)) (fq : ZMod (T.q ^ 2)) (fr : ZMod (T.r ^ 2)) :
    dualFreqCombine T fp fq fr = 0 ↔ fp = 0 ∧ fq = 0 ∧ fr = 0 := by
  constructor
  · intro h0
    have hInj := (dualFreqCombine_bijective T).1
    have hEq : (fp, fq, fr) = (0, 0, 0) :=
      hInj (by dsimp; rw [h0, dualFreqCombine_zero])
    exact ⟨congrArg Prod.fst hEq, congrArg (fun t => t.2.1) hEq, congrArg (fun t => t.2.2) hEq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact dualFreqCombine_zero T

/-- Exact CRT tensor factorization of additive characters on `ZMod (p² q² r²)`. -/
theorem cyclicChar_dualFreqCombine (T : PrimeTriple)
    (fp : ZMod (T.p ^ 2)) (fq : ZMod (T.q ^ 2)) (fr : ZMod (T.r ^ 2))
    (elem : ZMod (tripleMod T)) :
    cyclicChar (tripleMod T) (dualFreqCombine T fp fq fr) elem =
      cyclicChar (T.p ^ 2) fp (tripleProj T elem).1 *
        cyclicChar (T.q ^ 2) fq (tripleProj T elem).2.1 *
        cyclicChar (T.r ^ 2) fr (tripleProj T elem).2.2 := by
  have hp2_ne : T.p ^ 2 ≠ 0 := pow_ne_zero 2 T.hp.ne_zero
  have hq2_ne : T.q ^ 2 ≠ 0 := pow_ne_zero 2 T.hq.ne_zero
  have hr2_ne : T.r ^ 2 ≠ 0 := pow_ne_zero 2 T.hr.ne_zero
  unfold cyclicChar tripleProj
  rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast]
  set ev : ℕ := elem.val
  clear_value ev
  clear elem
  have hScaleP :
      cyclicPhase (T.p ^ 2) (-((fp.val * (ev % T.p ^ 2) : ℕ) : ℤ)) =
        cyclicPhase (tripleMod T)
          (-((T.q ^ 2 * T.r ^ 2 * fp.val * (ev % T.p ^ 2) : ℕ) : ℤ)) := by
    have hM : tripleMod T = (T.q ^ 2 * T.r ^ 2) * T.p ^ 2 := by dsimp [tripleMod]; ring
    rw [hM, ← cyclicPhase_scale_modulus (mul_ne_zero hq2_ne hr2_ne)]
    congr 1; push_cast; ring
  have hScaleQ :
      cyclicPhase (T.q ^ 2) (-((fq.val * (ev % T.q ^ 2) : ℕ) : ℤ)) =
        cyclicPhase (tripleMod T)
          (-((T.p ^ 2 * T.r ^ 2 * fq.val * (ev % T.q ^ 2) : ℕ) : ℤ)) := by
    have hM : tripleMod T = (T.p ^ 2 * T.r ^ 2) * T.q ^ 2 := by dsimp [tripleMod]; ring
    rw [hM, ← cyclicPhase_scale_modulus (mul_ne_zero hp2_ne hr2_ne)]
    congr 1; push_cast; ring
  have hScaleR :
      cyclicPhase (T.r ^ 2) (-((fr.val * (ev % T.r ^ 2) : ℕ) : ℤ)) =
        cyclicPhase (tripleMod T)
          (-((T.p ^ 2 * T.q ^ 2 * fr.val * (ev % T.r ^ 2) : ℕ) : ℤ)) := by
    have hM : tripleMod T = (T.p ^ 2 * T.q ^ 2) * T.r ^ 2 := rfl
    rw [hM, ← cyclicPhase_scale_modulus (mul_ne_zero hp2_ne hq2_ne)]
    congr 1; push_cast; ring
  rw [hScaleP, hScaleQ, hScaleR, ← cyclicPhase_add, ← cyclicPhase_add]
  apply cyclicPhase_congr_mod
  unfold dualFreqCombine
  rw [ZMod.val_natCast]
  let rawFreq : ℕ :=
    T.q ^ 2 * T.r ^ 2 * fp.val + T.p ^ 2 * T.r ^ 2 * fq.val + T.p ^ 2 * T.q ^ 2 * fr.val
  rw [Int.modEq_iff_dvd]
  have hRawDiv : ((rawFreq % tripleMod T : ℕ) : ℤ) +
      (tripleMod T : ℤ) * ((rawFreq / tripleMod T : ℕ) : ℤ) = (rawFreq : ℤ) := by
    exact_mod_cast Nat.mod_add_div rawFreq (tripleMod T)
  have hEvP : ((ev % T.p ^ 2 : ℕ) : ℤ) + (T.p ^ 2 : ℤ) * ((ev / T.p ^ 2 : ℕ) : ℤ) = (ev : ℤ) := by
    exact_mod_cast Nat.mod_add_div ev (T.p ^ 2)
  have hEvQ : ((ev % T.q ^ 2 : ℕ) : ℤ) + (T.q ^ 2 : ℤ) * ((ev / T.q ^ 2 : ℕ) : ℤ) = (ev : ℤ) := by
    exact_mod_cast Nat.mod_add_div ev (T.q ^ 2)
  have hEvR : ((ev % T.r ^ 2 : ℕ) : ℤ) + (T.r ^ 2 : ℤ) * ((ev / T.r ^ 2 : ℕ) : ℤ) = (ev : ℤ) := by
    exact_mod_cast Nat.mod_add_div ev (T.r ^ 2)
  refine ⟨-(ev : ℤ) * ((rawFreq / tripleMod T : ℕ) : ℤ) +
      (fp.val : ℤ) * ((ev / T.p ^ 2 : ℕ) : ℤ) +
      (fq.val : ℤ) * ((ev / T.q ^ 2 : ℕ) : ℤ) +
      (fr.val : ℤ) * ((ev / T.r ^ 2 : ℕ) : ℤ), ?_⟩
  dsimp [rawFreq, tripleMod] at hRawDiv ⊢
  push_cast at hRawDiv hEvP hEvQ hEvR ⊢
  linear_combination
    (ev : ℤ) * hRawDiv
    - ((T.q : ℤ) ^ 2 * (T.r : ℤ) ^ 2 * (fp.val : ℤ)) * hEvP
    - ((T.p : ℤ) ^ 2 * (T.r : ℤ) ^ 2 * (fq.val : ℤ)) * hEvQ
    - ((T.p : ℤ) ^ 2 * (T.q : ℤ) ^ 2 * (fr.val : ℤ)) * hEvR

/-! ## Complementary Product Branch Tiles and Class-Indexed Fourier Transform -/

/-- First branch tile `I_p × I_q × H_r ⊂ ZMod (p² q² r²)` of cardinality `p q r`. -/
def firstBranchTile (T : PrimeTriple) : Finset (ZMod (tripleMod T)) :=
  Finset.univ.filter fun elem =>
    (tripleProj T elem).1 ∈ primeIntervalTile T.p ∧
      (tripleProj T elem).2.1 ∈ primeIntervalTile T.q ∧
      (tripleProj T elem).2.2 ∈ primeSubgroupTile T.r

/-- Second branch tile `H_p × H_q × I_r ⊂ ZMod (p² q² r²)` of cardinality `p q r`. -/
def secondBranchTile (T : PrimeTriple) : Finset (ZMod (tripleMod T)) :=
  Finset.univ.filter fun elem =>
    (tripleProj T elem).1 ∈ primeSubgroupTile T.p ∧
      (tripleProj T elem).2.1 ∈ primeSubgroupTile T.q ∧
      (tripleProj T elem).2.2 ∈ primeIntervalTile T.r

theorem card_productFilter (T : PrimeTriple)
    (setP : Finset (ZMod (T.p ^ 2)))
    (setQ : Finset (ZMod (T.q ^ 2)))
    (setR : Finset (ZMod (T.r ^ 2))) :
    (Finset.univ.filter fun elem : ZMod (tripleMod T) =>
      (tripleProj T elem).1 ∈ setP ∧
        (tripleProj T elem).2.1 ∈ setQ ∧
        (tripleProj T elem).2.2 ∈ setR).card =
      setP.card * setQ.card * setR.card := by
  let eqv := Equiv.ofBijective (tripleProj T) (tripleProj_bijective T)
  have hCard :
      (Finset.univ.filter fun elem : ZMod (tripleMod T) =>
        (tripleProj T elem).1 ∈ setP ∧
          (tripleProj T elem).2.1 ∈ setQ ∧
          (tripleProj T elem).2.2 ∈ setR).card =
      (setP ×ˢ (setQ ×ˢ setR)).card := by
    refine Finset.card_bij (fun elem _ => tripleProj T elem) ?_ ?_ ?_
    · intro elem hMem
      rcases (Finset.mem_filter.mp hMem).2 with ⟨hp, hq, hr⟩
      exact Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩
    · intro a _ b _ hEq
      exact eqv.injective hEq
    · intro triple hMem
      rcases Finset.mem_product.mp hMem with ⟨hp, hqr⟩
      rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
      refine ⟨eqv.symm triple, ?_, eqv.apply_symm_apply triple⟩
      rw [Finset.mem_filter]
      have hApp : tripleProj T (eqv.symm triple) = triple := eqv.apply_symm_apply triple
      rw [hApp]
      exact ⟨Finset.mem_univ _, hp, hq, hr⟩
  rw [hCard, Finset.card_product, Finset.card_product, mul_assoc]

theorem card_firstBranchTile (T : PrimeTriple) :
    (firstBranchTile T).card = T.p * T.q * T.r := by
  unfold firstBranchTile
  rw [card_productFilter, card_primeIntervalTile T.hp, card_primeIntervalTile T.hq,
    card_primeSubgroupTile T.hr]

theorem card_secondBranchTile (T : PrimeTriple) :
    (secondBranchTile T).card = T.p * T.q * T.r := by
  unfold secondBranchTile
  rw [card_productFilter, card_primeSubgroupTile T.hp, card_primeSubgroupTile T.hq,
    card_primeIntervalTile T.hr]

theorem cyclicSetFourier_productFilter (T : PrimeTriple)
    (setP : Finset (ZMod (T.p ^ 2)))
    (setQ : Finset (ZMod (T.q ^ 2)))
    (setR : Finset (ZMod (T.r ^ 2)))
    (fp : ZMod (T.p ^ 2)) (fq : ZMod (T.q ^ 2)) (fr : ZMod (T.r ^ 2)) :
    cyclicSetFourier (tripleMod T)
      (Finset.univ.filter fun elem : ZMod (tripleMod T) =>
        (tripleProj T elem).1 ∈ setP ∧
          (tripleProj T elem).2.1 ∈ setQ ∧
          (tripleProj T elem).2.2 ∈ setR)
      (dualFreqCombine T fp fq fr) =
      cyclicSetFourier (T.p ^ 2) setP fp *
        cyclicSetFourier (T.q ^ 2) setQ fq *
        cyclicSetFourier (T.r ^ 2) setR fr := by
  let eqv := Equiv.ofBijective (tripleProj T) (tripleProj_bijective T)
  unfold cyclicSetFourier
  have hBij :
      (∑ elem ∈ Finset.univ.filter (fun x : ZMod (tripleMod T) =>
          (tripleProj T x).1 ∈ setP ∧
            (tripleProj T x).2.1 ∈ setQ ∧
            (tripleProj T x).2.2 ∈ setR),
        cyclicChar (tripleMod T) (dualFreqCombine T fp fq fr) elem) =
      ∑ triple ∈ setP ×ˢ (setQ ×ˢ setR),
        (cyclicChar (T.p ^ 2) fp triple.1 *
          cyclicChar (T.q ^ 2) fq triple.2.1 *
          cyclicChar (T.r ^ 2) fr triple.2.2) := by
    refine Finset.sum_bij (fun elem _ => tripleProj T elem) ?_ ?_ ?_ ?_
    · intro elem hMem
      rcases (Finset.mem_filter.mp hMem).2 with ⟨hp, hq, hr⟩
      exact Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩
    · intro a _ b _ hEq
      exact eqv.injective hEq
    · intro triple hMem
      rcases Finset.mem_product.mp hMem with ⟨hp, hqr⟩
      rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
      refine ⟨eqv.symm triple, ?_, eqv.apply_symm_apply triple⟩
      rw [Finset.mem_filter]
      have hApp : tripleProj T (eqv.symm triple) = triple := eqv.apply_symm_apply triple
      rw [hApp]
      exact ⟨Finset.mem_univ _, hp, hq, hr⟩
    · intro elem _
      exact cyclicChar_dualFreqCombine T fp fq fr elem
  rw [hBij, Finset.sum_product]
  simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact Ramanujan tensor formula for the discrete Fourier transform of any valuation-class weight
on `ZMod (p² q² r²)`. -/
theorem cyclicFourier_classWeight (T : PrimeTriple)
    (clsWt : PrimeSqClass → PrimeSqClass → PrimeSqClass → ℝ)
    (fp : ZMod (T.p ^ 2)) (fq : ZMod (T.q ^ 2)) (fr : ZMod (T.r ^ 2)) :
    cyclicFourier (tripleMod T)
      (fun elem =>
        clsWt (elemPrimeSqClass T.p (tripleProj T elem).1)
          (elemPrimeSqClass T.q (tripleProj T elem).2.1)
          (elemPrimeSqClass T.r (tripleProj T elem).2.2))
      (dualFreqCombine T fp fq fr) =
      ((∑ cp : PrimeSqClass, ∑ cq : PrimeSqClass, ∑ cr : PrimeSqClass,
        clsWt cp cq cr *
          ramanujanPrimeSq T.p (elemPrimeSqClass T.p fp) cp *
          ramanujanPrimeSq T.q (elemPrimeSqClass T.q fq) cq *
          ramanujanPrimeSq T.r (elemPrimeSqClass T.r fr) cr : ℝ) : ℂ) := by
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  let eqv := Equiv.ofBijective (tripleProj T) (tripleProj_bijective T)
  unfold cyclicFourier
  simp_rw [cyclicChar_dualFreqCombine]
  have hReindex :
      (∑ elem : ZMod (tripleMod T),
        (clsWt (elemPrimeSqClass T.p (tripleProj T elem).1)
            (elemPrimeSqClass T.q (tripleProj T elem).2.1)
            (elemPrimeSqClass T.r (tripleProj T elem).2.2) : ℂ) *
          (cyclicChar (T.p ^ 2) fp (tripleProj T elem).1 *
            cyclicChar (T.q ^ 2) fq (tripleProj T elem).2.1 *
            cyclicChar (T.r ^ 2) fr (tripleProj T elem).2.2)) =
      ∑ xp : ZMod (T.p ^ 2), ∑ xq : ZMod (T.q ^ 2), ∑ xr : ZMod (T.r ^ 2),
        (clsWt (elemPrimeSqClass T.p xp) (elemPrimeSqClass T.q xq)
            (elemPrimeSqClass T.r xr) : ℂ) *
          (cyclicChar (T.p ^ 2) fp xp * cyclicChar (T.q ^ 2) fq xq *
            cyclicChar (T.r ^ 2) fr xr) := by
    have hEqvSum :
        (∑ elem : ZMod (tripleMod T),
          (clsWt (elemPrimeSqClass T.p (tripleProj T elem).1)
              (elemPrimeSqClass T.q (tripleProj T elem).2.1)
              (elemPrimeSqClass T.r (tripleProj T elem).2.2) : ℂ) *
            (cyclicChar (T.p ^ 2) fp (tripleProj T elem).1 *
              cyclicChar (T.q ^ 2) fq (tripleProj T elem).2.1 *
              cyclicChar (T.r ^ 2) fr (tripleProj T elem).2.2)) =
        ∑ triple : ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2),
          (clsWt (elemPrimeSqClass T.p triple.1) (elemPrimeSqClass T.q triple.2.1)
              (elemPrimeSqClass T.r triple.2.2) : ℂ) *
            (cyclicChar (T.p ^ 2) fp triple.1 * cyclicChar (T.q ^ 2) fq triple.2.1 *
              cyclicChar (T.r ^ 2) fr triple.2.2) :=
      Fintype.sum_equiv eqv _ _ (fun _ => rfl)
    rw [hEqvSum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xp _ => ?_
    exact Fintype.sum_prod_type _
  rw [hReindex]
  have hPartP : ∀ (fn : ZMod (T.p ^ 2) → ℂ),
      (∑ xp : ZMod (T.p ^ 2), fn xp) =
        ∑ cp : PrimeSqClass,
          ∑ xp ∈ Finset.univ.filter (fun x => elemPrimeSqClass T.p x = cp), fn xp := by
    intro fn
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) fn).symm
  have hPartQ : ∀ (fn : ZMod (T.q ^ 2) → ℂ),
      (∑ xq : ZMod (T.q ^ 2), fn xq) =
        ∑ cq : PrimeSqClass,
          ∑ xq ∈ Finset.univ.filter (fun x => elemPrimeSqClass T.q x = cq), fn xq := by
    intro fn
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) fn).symm
  have hPartR : ∀ (fn : ZMod (T.r ^ 2) → ℂ),
      (∑ xr : ZMod (T.r ^ 2), fn xr) =
        ∑ cr : PrimeSqClass,
          ∑ xr ∈ Finset.univ.filter (fun x => elemPrimeSqClass T.r x = cr), fn xr := by
    intro fn
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) fn).symm
  rw [hPartP]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun cp _ => ?_
  have hInnerP :
      (∑ xp ∈ Finset.univ.filter (fun x => elemPrimeSqClass T.p x = cp),
        ∑ xq : ZMod (T.q ^ 2), ∑ xr : ZMod (T.r ^ 2),
          (clsWt (elemPrimeSqClass T.p xp) (elemPrimeSqClass T.q xq)
              (elemPrimeSqClass T.r xr) : ℂ) *
            (cyclicChar (T.p ^ 2) fp xp * cyclicChar (T.q ^ 2) fq xq *
              cyclicChar (T.r ^ 2) fr xr)) =
      ∑ cq : PrimeSqClass, ∑ cr : PrimeSqClass,
        (clsWt cp cq cr : ℂ) *
          (ramanujanPrimeSq T.p (elemPrimeSqClass T.p fp) cp : ℂ) *
          (ramanujanPrimeSq T.q (elemPrimeSqClass T.q fq) cq : ℂ) *
          (ramanujanPrimeSq T.r (elemPrimeSqClass T.r fr) cr : ℂ) := by
    have hCongrP : ∀ xp ∈ Finset.univ.filter (fun x => elemPrimeSqClass T.p x = cp),
        (∑ xq : ZMod (T.q ^ 2), ∑ xr : ZMod (T.r ^ 2),
          (clsWt (elemPrimeSqClass T.p xp) (elemPrimeSqClass T.q xq)
              (elemPrimeSqClass T.r xr) : ℂ) *
            (cyclicChar (T.p ^ 2) fp xp * cyclicChar (T.q ^ 2) fq xq *
              cyclicChar (T.r ^ 2) fr xr)) =
        cyclicChar (T.p ^ 2) fp xp *
          ∑ cq : PrimeSqClass, ∑ cr : PrimeSqClass,
            (clsWt cp cq cr : ℂ) *
              (ramanujanPrimeSq T.q (elemPrimeSqClass T.q fq) cq : ℂ) *
              (ramanujanPrimeSq T.r (elemPrimeSqClass T.r fr) cr : ℂ) := by
      intro xp hxp
      rw [(Finset.mem_filter.mp hxp).2, hPartQ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cq _ => ?_
      have hCongrQ : ∀ xq ∈ Finset.univ.filter (fun x => elemPrimeSqClass T.q x = cq),
          (∑ xr : ZMod (T.r ^ 2),
            (clsWt cp (elemPrimeSqClass T.q xq) (elemPrimeSqClass T.r xr) : ℂ) *
              (cyclicChar (T.p ^ 2) fp xp * cyclicChar (T.q ^ 2) fq xq *
                cyclicChar (T.r ^ 2) fr xr)) =
          cyclicChar (T.q ^ 2) fq xq *
            (cyclicChar (T.p ^ 2) fp xp *
              ∑ cr : PrimeSqClass,
                (clsWt cp cq cr : ℂ) *
                  (ramanujanPrimeSq T.r (elemPrimeSqClass T.r fr) cr : ℂ)) := by
        intro xq hxq
        rw [(Finset.mem_filter.mp hxq).2, hPartR, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun cr _ => ?_
        have hCongrR : ∀ xr ∈ Finset.univ.filter (fun x => elemPrimeSqClass T.r x = cr),
            (clsWt cp cq (elemPrimeSqClass T.r xr) : ℂ) *
              (cyclicChar (T.p ^ 2) fp xp * cyclicChar (T.q ^ 2) fq xq *
                cyclicChar (T.r ^ 2) fr xr) =
            (clsWt cp cq cr : ℂ) * cyclicChar (T.p ^ 2) fp xp * cyclicChar (T.q ^ 2) fq xq *
              cyclicChar (T.r ^ 2) fr xr := by
          intro xr hxr
          rw [(Finset.mem_filter.mp hxr).2]
          ring
        rw [Finset.sum_congr rfl hCongrR, ← Finset.mul_sum, sum_cyclicChar_primeSqClass T.hr]
        ring
      rw [Finset.sum_congr rfl hCongrQ, ← Finset.sum_mul, sum_cyclicChar_primeSqClass T.hq]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cr _ => by ring
    rw [Finset.sum_congr rfl hCongrP, ← Finset.sum_mul, sum_cyclicChar_primeSqClass T.hp,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun cq _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cr _ => by ring
  rw [hInnerP]

/-! ## Closed-Form Rational Positive-Definite Weak Complement for `r < p * q` -/

/-- Symbolic closed-form primal valuation weight on `(vp, vq, vr) ∈ PrimeSqClass³` for `r < p * q`. -/
noncomputable def primeTripleClassWeight (T : PrimeTriple)
    (vp vq vr : PrimeSqClass) : ℝ :=
  let pr : ℝ := T.p
  let qr : ℝ := T.q
  let rr : ℝ := T.r
  match vp, vq, vr with
  | .unitClass, _, .unitClass => 1 / (pr * qr * (rr - 1))
  | .midClass, .unitClass, .unitClass => (rr - pr) / (pr * rr * (qr - 1) * (rr - 1))
  | .zeroClass, .unitClass, .unitClass => (rr - pr) / (pr * rr * (qr - 1) * (rr - 1))
  | .midClass, .unitClass, .midClass => (pr * qr - rr) / (qr * rr * (pr - 1) * (qr - 1))
  | .midClass, .unitClass, .zeroClass => (pr * qr - rr) / (qr * rr * (pr - 1) * (qr - 1))
  | .midClass, .midClass, .midClass => (rr - qr) / (qr * (pr - 1) * (rr - 1))
  | .midClass, .zeroClass, .midClass => (rr - qr) / (qr * (pr - 1) * (rr - 1))
  | .zeroClass, .midClass, .midClass => 1 / (rr - 1)
  | .zeroClass, .zeroClass, .zeroClass => 1
  | _, _, _ => 0

/-- Spatial positive-definite weak complement on `ZMod (p² q² r²)`. -/
noncomputable def primeTriplePdWeight (T : PrimeTriple) (elem : ZMod (tripleMod T)) : ℝ :=
  primeTripleClassWeight T
    (elemPrimeSqClass T.p (tripleProj T elem).1)
    (elemPrimeSqClass T.q (tripleProj T elem).2.1)
    (elemPrimeSqClass T.r (tripleProj T elem).2.2)

/-- Closed-form dual Fourier transform values on `(dp, dq, dr) ∈ PrimeSqClass³`. -/
noncomputable def primeTripleDualClassVal (T : PrimeTriple)
    (dp dq dr : PrimeSqClass) : ℝ :=
  let pr : ℝ := T.p
  let qr : ℝ := T.q
  let rr : ℝ := T.r
  match dp, dq, dr with
  | .zeroClass, .zeroClass, .zeroClass => pr * qr * rr
  | .midClass, .zeroClass, .midClass => (pr * qr * rr) / (rr - 1)
  | .unitClass, .unitClass, .unitClass => rr / (rr - 1)
  | .midClass, .unitClass, .unitClass => rr / (rr - 1)
  | .zeroClass, .unitClass, .unitClass => rr / (rr - 1)
  | .midClass, .midClass, .midClass => (qr * rr * (rr - pr)) / ((qr - 1) * (rr - 1))
  | .zeroClass, .midClass, .midClass => (qr * rr * (rr - pr)) / ((qr - 1) * (rr - 1))
  | .unitClass, .midClass, .unitClass => (pr * (rr - qr)) / ((pr - 1) * (rr - 1))
  | .unitClass, .zeroClass, .unitClass => (pr * (rr - qr)) / ((pr - 1) * (rr - 1))
  | .unitClass, .midClass, .midClass => (qr * (pr * qr - rr)) / ((pr - 1) * (qr - 1))
  | .unitClass, .midClass, .zeroClass => (qr * (pr * qr - rr)) / ((pr - 1) * (qr - 1))
  | _, _, _ => 0

theorem primeTriple_denominators_pos (T : PrimeTriple) :
    (0 : ℝ) < T.p ∧ (0 : ℝ) < T.q ∧ (0 : ℝ) < T.r ∧
    (0 : ℝ) < (T.p : ℝ) - 1 ∧ (0 : ℝ) < (T.q : ℝ) - 1 ∧ (0 : ℝ) < (T.r : ℝ) - 1 ∧
    (0 : ℝ) < (T.r : ℝ) - (T.p : ℝ) ∧ (0 : ℝ) < (T.r : ℝ) - (T.q : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (T.p : ℝ) := by exact_mod_cast T.hp.two_le
  have hpq : (T.p : ℝ) < (T.q : ℝ) := by exact_mod_cast T.hpq
  have hqr : (T.q : ℝ) < (T.r : ℝ) := by exact_mod_cast T.hqr
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- Algebraic verification of all `27` Ramanujan dual entries of `primeTripleClassWeight T`. -/
theorem sum_primeTripleClassWeight_ramanujan (T : PrimeTriple)
    (dp dq dr : PrimeSqClass) :
    (∑ cp : PrimeSqClass, ∑ cq : PrimeSqClass, ∑ cr : PrimeSqClass,
      primeTripleClassWeight T cp cq cr *
        ramanujanPrimeSq T.p dp cp *
        ramanujanPrimeSq T.q dq cq *
        ramanujanPrimeSq T.r dr cr) =
      primeTripleDualClassVal T dp dq dr := by
  rcases primeTriple_denominators_pos T with ⟨hp, hq, hr, hp1, hq1, hr1, _, _⟩
  have hp_ne : (T.p : ℝ) ≠ 0 := ne_of_gt hp
  have hq_ne : (T.q : ℝ) ≠ 0 := ne_of_gt hq
  have hr_ne : (T.r : ℝ) ≠ 0 := ne_of_gt hr
  have hp1_ne : (T.p : ℝ) - 1 ≠ 0 := ne_of_gt hp1
  have hq1_ne : (T.q : ℝ) - 1 ≠ 0 := ne_of_gt hq1
  have hr1_ne : (T.r : ℝ) - 1 ≠ 0 := ne_of_gt hr1
  simp only [sum_primeSqClass]
  cases dp <;> cases dq <;> cases dr <;>
    dsimp [primeTripleClassWeight, primeTripleDualClassVal, ramanujanPrimeSq] <;>
    field_simp <;> ring

/-- **Closed-Form Positive-Definite Weak-Tiling Existence Theorem (`r < p * q`)**:
For every prime triple `p < q < r` satisfying `r < p * q`, `primeTriplePdWeight T` is a
simultaneous positive-definite weak complement to both `firstBranchTile T` and
`secondBranchTile T` on `ZMod (p² q² r²)`. -/
theorem primeTriple_commonPdComplement_of_lt_mul (T : PrimeTriple) (hLt : T.r < T.p * T.q) :
    IsPositiveDefiniteComplement (tripleMod T) (firstBranchTile T) (primeTriplePdWeight T) ∧
    IsPositiveDefiniteComplement (tripleMod T) (secondBranchTile T) (primeTriplePdWeight T) := by
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  rcases primeTriple_denominators_pos T with ⟨hp, hq, hr, hp1, hq1, hr1, hrp, hrq⟩
  have hpqr_lt : (0 : ℝ) < (T.p : ℝ) * (T.q : ℝ) - (T.r : ℝ) := by
    have hCast : (T.r : ℝ) < (T.p : ℝ) * (T.q : ℝ) := by exact_mod_cast hLt
    linarith
  have hNonneg : ∀ elem : ZMod (tripleMod T), 0 ≤ primeTriplePdWeight T elem := by
    intro elem
    unfold primeTriplePdWeight
    cases elemPrimeSqClass T.p (tripleProj T elem).1 <;>
      cases elemPrimeSqClass T.q (tripleProj T elem).2.1 <;>
      cases elemPrimeSqClass T.r (tripleProj T elem).2.2 <;>
      dsimp [primeTripleClassWeight] <;> positivity
  have hOrigin : primeTriplePdWeight T 0 = 1 := by
    unfold primeTriplePdWeight tripleProj
    simp [elemPrimeSqClass, primeTripleClassWeight]
  let dualEqv := Equiv.ofBijective
    (fun f : ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2) =>
      dualFreqCombine T f.1 f.2.1 f.2.2)
    (dualFreqCombine_bijective T)
  have hFourierPD : ∀ freq : ZMod (tripleMod T),
      (cyclicFourier (tripleMod T) (primeTriplePdWeight T) freq).im = 0 ∧
      0 ≤ (cyclicFourier (tripleMod T) (primeTriplePdWeight T) freq).re := by
    intro freq
    rcases dualEqv.surjective freq with ⟨⟨fp, fq, fr⟩, rfl⟩
    dsimp [dualEqv]
    unfold primeTriplePdWeight
    rw [cyclicFourier_classWeight, sum_primeTripleClassWeight_ramanujan]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    cases elemPrimeSqClass T.p fp <;>
      cases elemPrimeSqClass T.q fq <;>
      cases elemPrimeSqClass T.r fr <;>
      dsimp [primeTripleDualClassVal] <;> positivity
  have hZeroFreq : ∀ (cardVal : ℕ), cardVal = T.p * T.q * T.r →
      cyclicFourier (tripleMod T) (primeTriplePdWeight T) 0 * (cardVal : ℂ) =
        (tripleMod T : ℂ) := by
    intro cardVal hCard
    rw [← dualFreqCombine_zero T]
    unfold primeTriplePdWeight
    rw [cyclicFourier_classWeight, sum_primeTripleClassWeight_ramanujan]
    have hClsP : elemPrimeSqClass T.p 0 = .zeroClass := by simp [elemPrimeSqClass]
    have hClsQ : elemPrimeSqClass T.q 0 = .zeroClass := by simp [elemPrimeSqClass]
    have hClsR : elemPrimeSqClass T.r 0 = .zeroClass := by simp [elemPrimeSqClass]
    rw [hClsP, hClsQ, hClsR, hCard]
    dsimp [primeTripleDualClassVal, tripleMod]
    push_cast
    ring
  have hWeakFirst : IsWeakComplement (tripleMod T) (firstBranchTile T) (primeTriplePdWeight T) := by
    refine isWeakComplement_of_fourier hNonneg hOrigin (hZeroFreq _ (card_firstBranchTile T)) ?_
    intro freq hFreqNe
    rcases dualEqv.surjective freq with ⟨⟨fp, fq, fr⟩, rfl⟩
    dsimp [dualEqv] at hFreqNe ⊢
    unfold firstBranchTile primeTriplePdWeight
    rw [cyclicSetFourier_productFilter, cyclicFourier_classWeight,
      sum_primeTripleClassWeight_ramanujan]
    by_cases hcp : elemPrimeSqClass T.p fp = .midClass
    · rw [cyclicSetFourier_primeIntervalTile_of_midClass T.hp hcp]; simp
    · by_cases hcq : elemPrimeSqClass T.q fq = .midClass
      · rw [cyclicSetFourier_primeIntervalTile_of_midClass T.hq hcq]; simp
      · by_cases hcr : elemPrimeSqClass T.r fr = .unitClass
        · have hNotDvdR : ¬ (T.r ∣ fr.val) := by
            unfold elemPrimeSqClass at hcr
            intro hd; by_cases h0 : fr = 0 <;> simp [h0, hd] at hcr
          rw [cyclicSetFourier_primeSubgroupTile T.hr]; simp [hNotDvdR]
        · -- Remaining classes where firstBranchTile is nonzero: `dp ∈ {unit, zero}`, `dq ∈ {unit, zero}`, `dr ∈ {mid, zero}`, not all zero!
          have hDualZero :
              primeTripleDualClassVal T (elemPrimeSqClass T.p fp)
                (elemPrimeSqClass T.q fq) (elemPrimeSqClass T.r fr) = 0 := by
            cases hdp : elemPrimeSqClass T.p fp <;>
              cases hdq : elemPrimeSqClass T.q fq <;>
              cases hdr : elemPrimeSqClass T.r fr
            all_goals try contradiction
            all_goals dsimp [primeTripleDualClassVal]
            · -- `(zeroClass, zeroClass, zeroClass)` contradicts `freq ≠ 0`!
              have hp0 : fp = 0 := by
                unfold elemPrimeSqClass at hdp
                by_contra hne; by_cases hd : T.p ∣ fp.val <;> simp [hne, hd] at hdp
              have hq0 : fq = 0 := by
                unfold elemPrimeSqClass at hdq
                by_contra hne; by_cases hd : T.q ∣ fq.val <;> simp [hne, hd] at hdq
              have hr0 : fr = 0 := by
                unfold elemPrimeSqClass at hdr
                by_contra hne; by_cases hd : T.r ∣ fr.val <;> simp [hne, hd] at hdr
              exact (hFreqNe ((dualFreqCombine_eq_zero_iff T fp fq fr).mpr ⟨hp0, hq0, hr0⟩)).elim
          rw [hDualZero]; simp
  have hWeakSecond :
      IsWeakComplement (tripleMod T) (secondBranchTile T) (primeTriplePdWeight T) := by
    refine isWeakComplement_of_fourier hNonneg hOrigin (hZeroFreq _ (card_secondBranchTile T)) ?_
    intro freq hFreqNe
    rcases dualEqv.surjective freq with ⟨⟨fp, fq, fr⟩, rfl⟩
    dsimp [dualEqv] at hFreqNe ⊢
    unfold secondBranchTile primeTriplePdWeight
    rw [cyclicSetFourier_productFilter, cyclicFourier_classWeight,
      sum_primeTripleClassWeight_ramanujan]
    by_cases hcp : elemPrimeSqClass T.p fp = .unitClass
    · have hNotDvdP : ¬ (T.p ∣ fp.val) := by
        unfold elemPrimeSqClass at hcp
        intro hd; by_cases h0 : fp = 0 <;> simp [h0, hd] at hcp
      rw [cyclicSetFourier_primeSubgroupTile T.hp]; simp [hNotDvdP]
    · by_cases hcq : elemPrimeSqClass T.q fq = .unitClass
      · have hNotDvdQ : ¬ (T.q ∣ fq.val) := by
          unfold elemPrimeSqClass at hcq
          intro hd; by_cases h0 : fq = 0 <;> simp [h0, hd] at hcq
        rw [cyclicSetFourier_primeSubgroupTile T.hq]; simp [hNotDvdQ]
      · by_cases hcr : elemPrimeSqClass T.r fr = .midClass
        · rw [cyclicSetFourier_primeIntervalTile_of_midClass T.hr hcr]; simp
        · have hDualZero :
              primeTripleDualClassVal T (elemPrimeSqClass T.p fp)
                (elemPrimeSqClass T.q fq) (elemPrimeSqClass T.r fr) = 0 := by
            cases hdp : elemPrimeSqClass T.p fp <;>
              cases hdq : elemPrimeSqClass T.q fq <;>
              cases hdr : elemPrimeSqClass T.r fr
            all_goals try contradiction
            all_goals dsimp [primeTripleDualClassVal]
            · have hp0 : fp = 0 := by
                unfold elemPrimeSqClass at hdp
                by_contra hne; by_cases hd : T.p ∣ fp.val <;> simp [hne, hd] at hdp
              have hq0 : fq = 0 := by
                unfold elemPrimeSqClass at hdq
                by_contra hne; by_cases hd : T.q ∣ fq.val <;> simp [hne, hd] at hdq
              have hr0 : fr = 0 := by
                unfold elemPrimeSqClass at hdr
                by_contra hne; by_cases hd : T.r ∣ fr.val <;> simp [hne, hd] at hdr
              exact (hFreqNe ((dualFreqCombine_eq_zero_iff T fp fq fr).mpr ⟨hp0, hq0, hr0⟩)).elim
          rw [hDualZero]; simp
  exact ⟨⟨hWeakFirst, hFourierPD⟩, ⟨hWeakSecond, hFourierPD⟩⟩

/-! ## Universal Four-Subgroup Poisson Farkas Obstruction for `p * q < r` -/

/-- Four-subgroup inclusion-exclusion Farkas dual test weight on `PrimeSqClass³`:
equals `1` on `p r² ℤ` (`vp ∈ {mid, zero}`, `vr = zero`), `1 / (r - 1)` on `{vp = unit, vr = mid}`,
and `0` elsewhere. -/
noncomputable def farkasUpperClassTest (T : PrimeTriple)
    (vp _vq vr : PrimeSqClass) : ℝ :=
  match vp, vr with
  | .midClass, .zeroClass => 1
  | .zeroClass, .zeroClass => 1
  | .unitClass, .midClass => 1 / ((T.r : ℝ) - 1)
  | _, _ => 0

/-- Spatial Farkas dual test function on `ZMod (p² q² r²)`. -/
noncomputable def farkasUpperSpatialTest (T : PrimeTriple) (elem : ZMod (tripleMod T)) : ℝ :=
  farkasUpperClassTest T
    (elemPrimeSqClass T.p (tripleProj T elem).1)
    (elemPrimeSqClass T.q (tripleProj T elem).2.1)
    (elemPrimeSqClass T.r (tripleProj T elem).2.2)

/-- Closed-form dual Fourier transform of `farkasUpperClassTest T`: supported exclusively on the
trivial class `(zero, zero, zero)` (where it equals `p² q²`) and three forbidden classes where one
of `firstBranchTile T` or `secondBranchTile T` has nonvanishing Fourier transform! -/
noncomputable def farkasUpperDualVal (T : PrimeTriple)
    (dp dq dr : PrimeSqClass) : ℝ :=
  let pr : ℝ := T.p
  let qr : ℝ := T.q
  let rr : ℝ := T.r
  match dp, dq, dr with
  | .zeroClass, .zeroClass, .zeroClass => pr ^ 2 * qr ^ 2
  | .midClass, .zeroClass, .unitClass => (pr * qr ^ 2 * rr) / (rr - 1)
  | .zeroClass, .zeroClass, .unitClass => (pr * qr ^ 2 * (rr - pr)) / (rr - 1)
  | .zeroClass, .zeroClass, .midClass => pr ^ 2 * qr ^ 2
  | _, _, _ => 0

theorem sum_farkasUpperClassTest_ramanujan (T : PrimeTriple)
    (dp dq dr : PrimeSqClass) :
    (∑ cp : PrimeSqClass, ∑ cq : PrimeSqClass, ∑ cr : PrimeSqClass,
      farkasUpperClassTest T cp cq cr *
        ramanujanPrimeSq T.p dp cp *
        ramanujanPrimeSq T.q dq cq *
        ramanujanPrimeSq T.r dr cr) =
      farkasUpperDualVal T dp dq dr := by
  rcases primeTriple_denominators_pos T with ⟨_, _, _, _, _, hr1, _, _⟩
  have hr1_ne : (T.r : ℝ) - 1 ≠ 0 := ne_of_gt hr1
  simp only [sum_primeSqClass]
  cases dp <;> cases dq <;> cases dr <;>
    dsimp [farkasUpperClassTest, farkasUpperDualVal, ramanujanPrimeSq] <;>
    field_simp <;> ring

theorem parseval_real_weights {n : ℕ} [NeZero n] (leftWt rightWt : ZMod n → ℝ) :
    (n : ℂ) * ((∑ elem : ZMod n, leftWt elem * rightWt elem : ℝ) : ℂ) =
      ∑ freq : ZMod n, cyclicFourier n leftWt freq * star (cyclicFourier n rightWt freq) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Finset.mul_sum, ← mul_assoc]
  have hInv : ∀ elem : ZMod n,
      (n : ℂ) * (leftWt elem : ℂ) * (rightWt elem : ℂ) =
        (∑ freq : ZMod n, cyclicFourier n leftWt freq * star (cyclicChar n freq elem)) *
          (rightWt elem : ℂ) := by
    intro elem
    rw [cyclicFourier_inversion]
  simp_rw [hInv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun freq _ => ?_
  unfold cyclicFourier
  change ∑ elem : ZMod n,
      (∑ pos : ZMod n, (leftWt pos : ℂ) * cyclicChar n freq pos) *
        star (cyclicChar n freq elem) * (rightWt elem : ℂ) =
    (∑ pos : ZMod n, (leftWt pos : ℂ) * cyclicChar n freq pos) *
      (starRingEnd ℂ) (∑ elem : ZMod n, (rightWt elem : ℂ) * cyclicChar n freq elem)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun elem _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  change _ = _ * ((rightWt elem : ℂ) * star (cyclicChar n freq elem))
  ring

/-- Weak complement orthogonality: at every nonzero frequency `freq ≠ 0` where `1̂_A(freq) ≠ 0`,
any weak complement `w` to `A` satisfies `ŵ(freq) = 0`. -/
theorem IsWeakComplement.fourier_eq_zero_of_setFourier_ne_zero {n : ℕ} [NeZero n]
    {support : Finset (ZMod n)} {weight : ZMod n → ℝ}
    (hWeak : IsWeakComplement n support weight)
    {freq : ZMod n} (hFreqNe : freq ≠ 0)
    (hSetNe : cyclicSetFourier n support freq ≠ 0) :
    cyclicFourier n weight freq = 0 := by
  have hConvFn : (fun shift => cyclicConv n weight support shift) = fun _ => (1 : ℝ) :=
    funext hWeak.2.2
  have hFour := cyclicFourier_cyclicConv n weight support freq
  rw [hConvFn] at hFour
  unfold cyclicFourier at hFour
  simp only [Complex.ofReal_one, one_mul] at hFour
  rw [sum_cyclicChar_univ] at hFour
  simp only [hFreqNe, ↓reduceIte] at hFour
  exact (mul_eq_zero.mp hFour.symm).resolve_right hSetNe

/-- **Universal Farkas Impossibility Theorem (`p * q < r`)**:
When `p * q < r`, **no** common weak complement `w : ZMod (p² q² r²) → ℝ` exists for
`firstBranchTile T` and `secondBranchTile T` — even without positive-definiteness or
`gcd`-invariance! -/
theorem not_exists_commonWeakComplement_of_gt_mul (T : PrimeTriple) (hGt : T.p * T.q < T.r) :
    ¬ ∃ weight : ZMod (tripleMod T) → ℝ,
      IsWeakComplement (tripleMod T) (firstBranchTile T) weight ∧
      IsWeakComplement (tripleMod T) (secondBranchTile T) weight := by
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  rcases primeTriple_denominators_pos T with ⟨hp, hq, hr, _, _, hr1, _, _⟩
  rintro ⟨weight, hWeakFirst, hWeakSecond⟩
  have hTestNonneg : ∀ elem : ZMod (tripleMod T), 0 ≤ farkasUpperSpatialTest T elem := by
    intro elem
    unfold farkasUpperSpatialTest
    cases elemPrimeSqClass T.p (tripleProj T elem).1 <;>
      cases elemPrimeSqClass T.r (tripleProj T elem).2.2 <;>
      dsimp [farkasUpperClassTest] <;> positivity
  have hTestZero : farkasUpperSpatialTest T 0 = 1 := by
    unfold farkasUpperSpatialTest tripleProj
    simp [elemPrimeSqClass, farkasUpperClassTest]
  have hLowerBound : (1 : ℝ) ≤ ∑ elem : ZMod (tripleMod T),
      farkasUpperSpatialTest T elem * weight elem := by
    have hSingle :
        farkasUpperSpatialTest T 0 * weight 0 ≤
          ∑ elem : ZMod (tripleMod T), farkasUpperSpatialTest T elem * weight elem :=
      Finset.single_le_sum
        (fun elem _ => mul_nonneg (hTestNonneg elem) (hWeakFirst.1 elem))
        (Finset.mem_univ 0)
    rwa [hTestZero, hWeakFirst.2.1, mul_one] at hSingle
  -- Evaluate the Parseval pairing exactly: every nonzero frequency vanishes!
  let dualEqv := Equiv.ofBijective
    (fun f : ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2) =>
      dualFreqCombine T f.1 f.2.1 f.2.2)
    (dualFreqCombine_bijective T)
  have hParseval := parseval_real_weights (farkasUpperSpatialTest T) weight
  have hZeroTerm : ∀ freq : ZMod (tripleMod T), freq ≠ 0 →
      cyclicFourier (tripleMod T) (farkasUpperSpatialTest T) freq *
        star (cyclicFourier (tripleMod T) weight freq) = 0 := by
    intro freq hFreqNe
    rcases dualEqv.surjective freq with ⟨⟨fp, fq, fr⟩, rfl⟩
    dsimp [dualEqv] at hFreqNe ⊢
    unfold farkasUpperSpatialTest
    rw [cyclicFourier_classWeight, sum_farkasUpperClassTest_ramanujan]
    -- Check the 3 nonzero nontrivial classes of `farkasUpperDualVal`:
    cases hdp : elemPrimeSqClass T.p fp <;>
      cases hdq : elemPrimeSqClass T.q fq <;>
      cases hdr : elemPrimeSqClass T.r fr
    all_goals dsimp [farkasUpperDualVal]
    all_goals try simp
    · -- `(.midClass, .zeroClass, .unitClass)` -> `secondBranchTile` Fourier is nonzero!
      have hSetNe : cyclicSetFourier (tripleMod T) (secondBranchTile T)
          (dualFreqCombine T fp fq fr) ≠ 0 := by
        unfold secondBranchTile
        rw [cyclicSetFourier_productFilter]
        have hdP : T.p ∣ fp.val := by
          unfold elemPrimeSqClass at hdp
          by_cases h0 : fp = 0
          · subst h0; simp
          · by_contra hn; simp [h0, hn] at hdp
        have hdQ : T.q ∣ fq.val := by
          unfold elemPrimeSqClass at hdq
          by_cases h0 : fq = 0
          · subst h0; simp
          · by_contra hn; simp [h0, hn] at hdq
        rw [cyclicSetFourier_primeSubgroupTile T.hp, cyclicSetFourier_primeSubgroupTile T.hq]
        simp only [hdP, hdQ, ↓reduceIte]
        exact mul_ne_zero
          (mul_ne_zero (Nat.cast_ne_zero.mpr T.hp.ne_zero) (Nat.cast_ne_zero.mpr T.hq.ne_zero))
          (cyclicSetFourier_primeIntervalTile_ne_zero_of_unitClass T.hr hdr)
      have hw0 := hWeakSecond.fourier_eq_zero_of_setFourier_ne_zero hFreqNe hSetNe
      rw [hw0]; simp
    · -- `(.zeroClass, .zeroClass, .unitClass)` -> `secondBranchTile` Fourier is nonzero!
      have hSetNe : cyclicSetFourier (tripleMod T) (secondBranchTile T)
          (dualFreqCombine T fp fq fr) ≠ 0 := by
        unfold secondBranchTile
        rw [cyclicSetFourier_productFilter]
        have hdP : T.p ∣ fp.val := by
          unfold elemPrimeSqClass at hdp
          by_cases h0 : fp = 0
          · subst h0; simp
          · by_contra hn; simp [h0, hn] at hdp
        have hdQ : T.q ∣ fq.val := by
          unfold elemPrimeSqClass at hdq
          by_cases h0 : fq = 0
          · subst h0; simp
          · by_contra hn; simp [h0, hn] at hdq
        rw [cyclicSetFourier_primeSubgroupTile T.hp, cyclicSetFourier_primeSubgroupTile T.hq]
        simp only [hdP, hdQ, ↓reduceIte]
        exact mul_ne_zero
          (mul_ne_zero (Nat.cast_ne_zero.mpr T.hp.ne_zero) (Nat.cast_ne_zero.mpr T.hq.ne_zero))
          (cyclicSetFourier_primeIntervalTile_ne_zero_of_unitClass T.hr hdr)
      have hw0 := hWeakSecond.fourier_eq_zero_of_setFourier_ne_zero hFreqNe hSetNe
      rw [hw0]; simp
    · -- `(.zeroClass, .zeroClass, .midClass)` -> `firstBranchTile` Fourier is nonzero!
      have hSetNe : cyclicSetFourier (tripleMod T) (firstBranchTile T)
          (dualFreqCombine T fp fq fr) ≠ 0 := by
        unfold firstBranchTile
        rw [cyclicSetFourier_productFilter]
        have hp0 : fp = 0 := by
          unfold elemPrimeSqClass at hdp
          by_contra hn; by_cases hd : T.p ∣ fp.val <;> simp [hn, hd] at hdp
        have hq0 : fq = 0 := by
          unfold elemPrimeSqClass at hdq
          by_contra hn; by_cases hd : T.q ∣ fq.val <;> simp [hn, hd] at hdq
        have hdR : T.r ∣ fr.val := by
          unfold elemPrimeSqClass at hdr
          by_cases h0 : fr = 0
          · subst h0; simp
          · by_contra hn; simp [h0, hn] at hdr
        subst hp0; subst hq0
        rw [cyclicSetFourier_zero, cyclicSetFourier_zero, card_primeIntervalTile T.hp,
          card_primeIntervalTile T.hq, cyclicSetFourier_primeSubgroupTile T.hr]
        simp only [hdR, ↓reduceIte]
        exact mul_ne_zero
          (mul_ne_zero (Nat.cast_ne_zero.mpr T.hp.ne_zero) (Nat.cast_ne_zero.mpr T.hq.ne_zero))
          (Nat.cast_ne_zero.mpr T.hr.ne_zero)
      have hw0 := hWeakFirst.fourier_eq_zero_of_setFourier_ne_zero hFreqNe hSetNe
      rw [hw0]; simp
    · -- `(.zeroClass, .zeroClass, .zeroClass)` contradicts `freq ≠ 0`!
      have hp0 : fp = 0 := by
        unfold elemPrimeSqClass at hdp
        by_contra hn; by_cases hd : T.p ∣ fp.val <;> simp [hn, hd] at hdp
      have hq0 : fq = 0 := by
        unfold elemPrimeSqClass at hdq
        by_contra hn; by_cases hd : T.q ∣ fq.val <;> simp [hn, hd] at hdq
      have hr0 : fr = 0 := by
        unfold elemPrimeSqClass at hdr
        by_contra hn; by_cases hd : T.r ∣ fr.val <;> simp [hn, hd] at hdr
      exact (hFreqNe ((dualFreqCombine_eq_zero_iff T fp fq fr).mpr ⟨hp0, hq0, hr0⟩)).elim
  have hFreqSum :
      (∑ freq : ZMod (tripleMod T),
        cyclicFourier (tripleMod T) (farkasUpperSpatialTest T) freq *
          star (cyclicFourier (tripleMod T) weight freq)) =
      cyclicFourier (tripleMod T) (farkasUpperSpatialTest T) 0 *
        star (cyclicFourier (tripleMod T) weight 0) := by
    refine Finset.sum_eq_single 0 ?_ ?_
    · intro freq _ hNe
      exact hZeroTerm freq hNe
    · intro hNot
      exact (hNot (Finset.mem_univ 0)).elim
  have hTestFourZero :
      cyclicFourier (tripleMod T) (farkasUpperSpatialTest T) 0 =
        (((T.p : ℝ) ^ 2 * (T.q : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [← dualFreqCombine_zero T]
    unfold farkasUpperSpatialTest
    rw [cyclicFourier_classWeight, sum_farkasUpperClassTest_ramanujan]
    have hcp : elemPrimeSqClass T.p 0 = .zeroClass := by simp [elemPrimeSqClass]
    have hcq : elemPrimeSqClass T.q 0 = .zeroClass := by simp [elemPrimeSqClass]
    have hcr : elemPrimeSqClass T.r 0 = .zeroClass := by simp [elemPrimeSqClass]
    rw [hcp, hcq, hcr]
    dsimp [farkasUpperDualVal]
  have hWtSum : ∑ elem : ZMod (tripleMod T), weight elem = (T.p : ℝ) * (T.q : ℝ) * (T.r : ℝ) := by
    have hMul := hWeakFirst.sum_weight_mul_card
    rw [card_firstBranchTile] at hMul
    have hCardNe : ((T.p * T.q * T.r : ℕ) : ℝ) ≠ 0 := by
      push_cast; positivity
    apply mul_left_cancel₀ hCardNe
    rw [hMul]
    dsimp [tripleMod]
    push_cast; ring
  have hWtFourZero :
      star (cyclicFourier (tripleMod T) weight 0) =
        (((T.p : ℝ) * (T.q : ℝ) * (T.r : ℝ) : ℝ) : ℂ) := by
    unfold cyclicFourier
    simp only [cyclicChar_zero_left, mul_one, ← Complex.ofReal_sum, hWtSum]
    exact Complex.conj_ofReal _
  rw [hFreqSum, hTestFourZero, hWtFourZero] at hParseval
  have hRealEq :
      (tripleMod T : ℝ) * (∑ elem : ZMod (tripleMod T), farkasUpperSpatialTest T elem * weight elem) =
        ((T.p : ℝ) ^ 2 * (T.q : ℝ) ^ 2) * ((T.p : ℝ) * (T.q : ℝ) * (T.r : ℝ)) := by
    exact_mod_cast hParseval
  have hModEq : (tripleMod T : ℝ) = (T.p : ℝ) ^ 2 * (T.q : ℝ) ^ 2 * (T.r : ℝ) ^ 2 := by
    dsimp [tripleMod]; push_cast; ring
  rw [hModEq] at hRealEq
  have hM_pos : (0 : ℝ) < (T.p : ℝ) ^ 2 * (T.q : ℝ) ^ 2 * (T.r : ℝ) ^ 2 := by positivity
  have hLe : (T.p : ℝ) ^ 2 * (T.q : ℝ) ^ 2 * (T.r : ℝ) ^ 2 * 1 ≤
      ((T.p : ℝ) ^ 2 * (T.q : ℝ) ^ 2) * ((T.p : ℝ) * (T.q : ℝ) * (T.r : ℝ)) := by
    rw [← hRealEq]
    exact mul_le_mul_of_nonneg_left hLowerBound (le_of_lt hM_pos)
  have hFactorPos : (0 : ℝ) < (T.p : ℝ) ^ 2 * (T.q : ℝ) ^ 2 * (T.r : ℝ) := by positivity
  have hR_le_PQ : (T.r : ℝ) ≤ (T.p : ℝ) * (T.q : ℝ) := by
    nlinarith
  have hGtR : (T.p : ℝ) * (T.q : ℝ) < (T.r : ℝ) := by exact_mod_cast hGt
  linarith

/-- **Exact Prime-Triple Phase-Transition Theorem (`r < p * q`)**:
For any prime triple `2 ≤ p < q < r`, the complementary product tiles `firstBranchTile T` and
`secondBranchTile T` admit a common positive-definite weak complement on `ZMod (p² q² r²)`
(equivalently, a common weak complement without positive-definiteness) **if and only if
`r < p * q`**. -/
theorem primeTriple_commonPdComplement_iff (T : PrimeTriple) :
    (∃ weight : ZMod (tripleMod T) → ℝ,
      IsPositiveDefiniteComplement (tripleMod T) (firstBranchTile T) weight ∧
      IsPositiveDefiniteComplement (tripleMod T) (secondBranchTile T) weight) ↔
    T.r < T.p * T.q := by
  constructor
  · rintro ⟨weight, hPD1, hPD2⟩
    by_contra hNotLt
    have hGe : T.p * T.q ≤ T.r := Nat.le_of_not_lt hNotLt
    have hNe : T.p * T.q ≠ T.r := by
      intro hEq
      have hd : T.p ∣ T.r := ⟨T.q, hEq.symm⟩
      rcases T.hr.eq_one_or_self_of_dvd T.p hd with hp1 | hpr
      · exact T.hp.ne_one hp1
      · exact Nat.ne_of_lt (T.hpq.trans T.hqr) hpr
    have hGt : T.p * T.q < T.r := lt_of_le_of_ne hGe hNe
    exact not_exists_commonWeakComplement_of_gt_mul T hGt ⟨weight, hPD1.1, hPD2.1⟩
  · intro hLt
    exact ⟨primeTriplePdWeight T, primeTriple_commonPdComplement_of_lt_mul T hLt⟩

end FugledeLonelyPdTiles
