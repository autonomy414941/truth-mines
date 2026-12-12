import Mathlib.NumberTheory.Bertrand
import TruthMines.FugledeLonelyPdTiles.PrimeTriplePhaseTransition

/-!
# Infinite Family of Cyclic Lonely Positive-Definite Tiles via Bertrand's Postulate

This module lifts the prime-triple common positive-definite weak complement theorem on
`ZMod (p² q² r²)` at `p = 2` (`r < 2 q`) by general even-odd interleaving to `ZMod (8 q² r²)`.

## Main results

1. **General Even-Odd Interleaving (`interleavedWeight_isPositiveDefiniteComplement`)**:
   Whenever `firstSet, secondSet ⊆ ZMod modulus` share a common positive-definite weak complement
   `baseWeight`, the interleaved subset
   `interleavedTile modulus firstSet secondSet = 2 · firstSet ∪ (2 · secondSet + 1) ⊆ ZMod (2 * modulus)`
   of cardinality `firstSet.card + secondSet.card` admits the positive-definite weak complement
   `interleavedWeight modulus baseWeight`.
2. **Universal Non-Spectrality via Complete `{0, 1, 2, 5} ⊂ ZMod 8` Difference Cover
   (`bertrandLonelyTile_not_isCyclicSpectral`)**:
   For every odd prime pair `3 ≤ q < r < 2 q`, `bertrandLonelyTile P ⊂ ZMod (8 q² r²)` contains
   four elements in a single mod-`(q² r²)` CRT fiber whose mod-`8` residues are `{0, 1, 2, 5}`.
   Because `{0, 1, 2, 5} - {0, 1, 2, 5} = ZMod 8`, every nonzero multiple of `q² r²` lies in the
   difference set, forcing `8 ∣ 4 q r` for any putative spectrum — impossible since `q r` is odd.
3. **Universal Non-Tiling via Pure Root-of-Unity Vanishing (`bertrandLonelyTile_not_isCyclicTile`)**:
   At all six order-`8` frequencies `k · (q² r²)` with `k ∈ {1, 2, 3, 5, 6, 7}`, the Fourier
   transform of `bertrandLonelyTile P` is `q r (1 + ζ + ζ² + ζ⁵) ≠ 0`, while `(1 + (-1)) = 0`
   annihilates `k = 4`, forcing `8 ∣ 4 q r` for any tiling complement `B`.
4. **Infinite Family and `180×` Cyclic Record (`infinite_lonelyPdTiles`,
   `pullagurlaCyclicTile_isLonelyPdTile`)**:
   Combining Mathlib's Bertrand postulate (`Nat.exists_prime_lt_and_le_two_mul`) yields an infinite
   family of cyclic lonely pd-tiles of size `4 q r` in `ZMod (8 q² r²)`. The minimal pair
   `(q, r) = (3, 5)` gives size `60` in `ZMod 1800`, settling Pullagurla's cyclic spectrality
   question in the negative and improving Fan–Kiss's `10,800` in `ZMod 324,000` by `180×` in both
   set cardinality and group order.
-/

set_option autoImplicit false

namespace FugledeLonelyPdTiles

open scoped BigOperators

/-! ## Section 1: General Even-Odd Interleaving of Common PD Weak Tiles -/

lemma neZero_double (modulus : ℕ) [NeZero modulus] : NeZero (2 * modulus) :=
  ⟨mul_ne_zero (by decide) (NeZero.ne modulus)⟩

/-- Doubling map `elem ↦ 2 * elem.val` from `ZMod modulus` into even residues of `ZMod (2 * modulus)`. -/
def evenDoubledEmbed (modulus : ℕ) (elem : ZMod modulus) : ZMod (2 * modulus) :=
  ((2 * elem.val : ℕ) : ZMod (2 * modulus))

/-- Shifted doubling map `elem ↦ 2 * elem.val + 1` into odd residues of `ZMod (2 * modulus)`. -/
def oddDoubledEmbed (modulus : ℕ) (elem : ZMod modulus) : ZMod (2 * modulus) :=
  ((2 * elem.val + 1 : ℕ) : ZMod (2 * modulus))

@[simp]
lemma val_evenDoubledEmbed (modulus : ℕ) [NeZero modulus] (elem : ZMod modulus) :
    (evenDoubledEmbed modulus elem).val = 2 * elem.val := by
  have : NeZero (2 * modulus) := neZero_double modulus
  have hLt : 2 * elem.val < 2 * modulus := by
    have hv := elem.val_lt
    omega
  exact ZMod.val_natCast_of_lt hLt

@[simp]
lemma val_oddDoubledEmbed (modulus : ℕ) [NeZero modulus] (elem : ZMod modulus) :
    (oddDoubledEmbed modulus elem).val = 2 * elem.val + 1 := by
  have : NeZero (2 * modulus) := neZero_double modulus
  have hLt : 2 * elem.val + 1 < 2 * modulus := by
    have hv := elem.val_lt
    omega
  exact ZMod.val_natCast_of_lt hLt

lemma evenDoubledEmbed_injective (modulus : ℕ) [NeZero modulus] :
    Function.Injective (evenDoubledEmbed modulus) := by
  intro leftElem rightElem hEq
  have hVal := congrArg ZMod.val hEq
  rw [val_evenDoubledEmbed, val_evenDoubledEmbed] at hVal
  exact ZMod.val_injective modulus (by omega)

lemma oddDoubledEmbed_injective (modulus : ℕ) [NeZero modulus] :
    Function.Injective (oddDoubledEmbed modulus) := by
  intro leftElem rightElem hEq
  have hVal := congrArg ZMod.val hEq
  rw [val_oddDoubledEmbed, val_oddDoubledEmbed] at hVal
  exact ZMod.val_injective modulus (by omega)

lemma evenDoubledEmbed_ne_oddDoubledEmbed (modulus : ℕ) [NeZero modulus]
    (leftElem rightElem : ZMod modulus) :
    evenDoubledEmbed modulus leftElem ≠ oddDoubledEmbed modulus rightElem := by
  intro hEq
  have hVal := congrArg ZMod.val hEq
  rw [val_evenDoubledEmbed, val_oddDoubledEmbed] at hVal
  omega

lemma evenDoubledEmbed_zero (modulus : ℕ) [NeZero modulus] :
    evenDoubledEmbed modulus 0 = 0 := by
  unfold evenDoubledEmbed
  simp

lemma evenDoubledEmbed_sub (modulus : ℕ) [NeZero modulus]
    (leftElem rightElem : ZMod modulus) :
    evenDoubledEmbed modulus leftElem - evenDoubledEmbed modulus rightElem =
      evenDoubledEmbed modulus (leftElem - rightElem) := by
  have hSubCast :
      (((leftElem - rightElem).val : ℤ) : ZMod modulus) =
        (((leftElem.val : ℤ) - (rightElem.val : ℤ) : ℤ) : ZMod modulus) := by
    rw [Int.cast_sub]
    simp
  have hDvd : (modulus : ℤ) ∣
      ((leftElem.val : ℤ) - (rightElem.val : ℤ)) - ((leftElem - rightElem).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ modulus).mp hSubCast
  rcases hDvd with ⟨quotInt, hQuot⟩
  have hDvdDouble : ((2 * modulus : ℕ) : ℤ) ∣
      ((2 * (leftElem - rightElem).val : ℕ) : ℤ) -
        (((2 * leftElem.val : ℕ) : ℤ) - ((2 * rightElem.val : ℕ) : ℤ)) := by
    refine ⟨-quotInt, ?_⟩
    push_cast
    linear_combination -2 * hQuot
  have hEqCast :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * modulus)).mpr hDvdDouble
  unfold evenDoubledEmbed
  simpa [Nat.cast_mul] using hEqCast

lemma oddDoubledEmbed_sub_oddDoubledEmbed (modulus : ℕ) [NeZero modulus]
    (leftElem rightElem : ZMod modulus) :
    oddDoubledEmbed modulus leftElem - oddDoubledEmbed modulus rightElem =
      evenDoubledEmbed modulus (leftElem - rightElem) := by
  have hSubCast :
      (((leftElem - rightElem).val : ℤ) : ZMod modulus) =
        (((leftElem.val : ℤ) - (rightElem.val : ℤ) : ℤ) : ZMod modulus) := by
    rw [Int.cast_sub]
    simp
  have hDvd : (modulus : ℤ) ∣
      ((leftElem.val : ℤ) - (rightElem.val : ℤ)) - ((leftElem - rightElem).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ modulus).mp hSubCast
  rcases hDvd with ⟨quotInt, hQuot⟩
  have hDvdDouble : ((2 * modulus : ℕ) : ℤ) ∣
      ((2 * (leftElem - rightElem).val : ℕ) : ℤ) -
        (((2 * leftElem.val + 1 : ℕ) : ℤ) - ((2 * rightElem.val + 1 : ℕ) : ℤ)) := by
    refine ⟨-quotInt, ?_⟩
    push_cast
    linear_combination -2 * hQuot
  have hEqCast :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * modulus)).mpr hDvdDouble
  unfold evenDoubledEmbed oddDoubledEmbed
  simpa [Nat.cast_add, Nat.cast_mul] using hEqCast

lemma val_evenDoubledEmbed_sub_oddDoubledEmbed_mod_two (modulus : ℕ) [NeZero modulus]
    (leftElem rightElem : ZMod modulus) :
    (evenDoubledEmbed modulus leftElem - oddDoubledEmbed modulus rightElem).val % 2 = 1 := by
  have : NeZero (2 * modulus) := neZero_double modulus
  set diffElem := evenDoubledEmbed modulus leftElem - oddDoubledEmbed modulus rightElem
  have hCast :
      ((diffElem.val : ℤ) : ZMod (2 * modulus)) =
        ((((2 * leftElem.val : ℕ) : ℤ) - ((2 * rightElem.val + 1 : ℕ) : ℤ) : ℤ) :
          ZMod (2 * modulus)) := by
    rw [Int.cast_sub]
    simp [diffElem, evenDoubledEmbed, oddDoubledEmbed]
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * modulus)).mp hCast with ⟨quotInt, hQuot⟩
  have hIntEq : (diffElem.val : ℤ) =
      2 * ((leftElem.val : ℤ) - (rightElem.val : ℤ) - (modulus : ℤ) * quotInt) - 1 := by
    push_cast at hQuot
    linarith
  omega

lemma val_oddDoubledEmbed_sub_evenDoubledEmbed_mod_two (modulus : ℕ) [NeZero modulus]
    (leftElem rightElem : ZMod modulus) :
    (oddDoubledEmbed modulus leftElem - evenDoubledEmbed modulus rightElem).val % 2 = 1 := by
  have : NeZero (2 * modulus) := neZero_double modulus
  set diffElem := oddDoubledEmbed modulus leftElem - evenDoubledEmbed modulus rightElem
  have hCast :
      ((diffElem.val : ℤ) : ZMod (2 * modulus)) =
        ((((2 * leftElem.val + 1 : ℕ) : ℤ) - ((2 * rightElem.val : ℕ) : ℤ) : ℤ) :
          ZMod (2 * modulus)) := by
    rw [Int.cast_sub]
    simp [diffElem, evenDoubledEmbed, oddDoubledEmbed]
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * modulus)).mp hCast with ⟨quotInt, hQuot⟩
  have hIntEq : (diffElem.val : ℤ) =
      2 * ((leftElem.val : ℤ) - (rightElem.val : ℤ) - (modulus : ℤ) * quotInt) + 1 := by
    push_cast at hQuot
    linarith
  omega

lemma eq_evenDoubledEmbed_of_val_even (modulus : ℕ) [NeZero modulus]
    (pos : ZMod (2 * modulus)) (hEven : pos.val % 2 = 0) :
    pos = evenDoubledEmbed modulus ((pos.val / 2 : ℕ) : ZMod modulus) := by
  have : NeZero (2 * modulus) := neZero_double modulus
  have hHalfLt : pos.val / 2 < modulus := by
    have hv := pos.val_lt
    omega
  apply ZMod.val_injective (2 * modulus)
  rw [val_evenDoubledEmbed, ZMod.val_natCast_of_lt hHalfLt]
  omega

lemma eq_oddDoubledEmbed_of_val_odd (modulus : ℕ) [NeZero modulus]
    (pos : ZMod (2 * modulus)) (hOdd : pos.val % 2 ≠ 0) :
    pos = oddDoubledEmbed modulus ((pos.val / 2 : ℕ) : ZMod modulus) := by
  have : NeZero (2 * modulus) := neZero_double modulus
  have hHalfLt : pos.val / 2 < modulus := by
    have hv := pos.val_lt
    omega
  apply ZMod.val_injective (2 * modulus)
  rw [val_oddDoubledEmbed, ZMod.val_natCast_of_lt hHalfLt]
  omega

/-- Interleaved subset `2 · firstSet ∪ (2 · secondSet + 1) ⊆ ZMod (2 * modulus)`. -/
def interleavedTile (modulus : ℕ) (firstSet secondSet : Finset (ZMod modulus)) :
    Finset (ZMod (2 * modulus)) :=
  firstSet.image (evenDoubledEmbed modulus) ∪ secondSet.image (oddDoubledEmbed modulus)

lemma disjoint_interleaved_branches (modulus : ℕ) [NeZero modulus]
    (firstSet secondSet : Finset (ZMod modulus)) :
    Disjoint (firstSet.image (evenDoubledEmbed modulus))
      (secondSet.image (oddDoubledEmbed modulus)) := by
  rw [Finset.disjoint_left]
  intro elem hEvenMem hOddMem
  rcases Finset.mem_image.mp hEvenMem with ⟨leftElem, _, rfl⟩
  rcases Finset.mem_image.mp hOddMem with ⟨rightElem, _, hEq⟩
  exact evenDoubledEmbed_ne_oddDoubledEmbed modulus leftElem rightElem hEq.symm

theorem card_interleavedTile (modulus : ℕ) [NeZero modulus]
    (firstSet secondSet : Finset (ZMod modulus)) :
    (interleavedTile modulus firstSet secondSet).card = firstSet.card + secondSet.card := by
  unfold interleavedTile
  rw [Finset.card_union_of_disjoint (disjoint_interleaved_branches modulus firstSet secondSet),
    Finset.card_image_of_injective firstSet (evenDoubledEmbed_injective modulus),
    Finset.card_image_of_injective secondSet (oddDoubledEmbed_injective modulus)]

/-- Even-supported lift of a weight `baseWeight : ZMod modulus → ℝ` to `ZMod (2 * modulus)`. -/
def interleavedWeight (modulus : ℕ) (baseWeight : ZMod modulus → ℝ)
    (pos : ZMod (2 * modulus)) : ℝ :=
  if pos.val % 2 = 0 then baseWeight ((pos.val / 2 : ℕ) : ZMod modulus) else 0

@[simp]
lemma interleavedWeight_evenDoubledEmbed (modulus : ℕ) [NeZero modulus]
    (baseWeight : ZMod modulus → ℝ) (elem : ZMod modulus) :
    interleavedWeight modulus baseWeight (evenDoubledEmbed modulus elem) = baseWeight elem := by
  unfold interleavedWeight
  rw [val_evenDoubledEmbed]
  have hMod : (2 * elem.val) % 2 = 0 := Nat.mul_mod_right 2 elem.val
  have hDiv : (2 * elem.val) / 2 = elem.val := Nat.mul_div_right elem.val (by decide)
  simp [hMod, hDiv]

@[simp]
lemma interleavedWeight_oddDoubledEmbed (modulus : ℕ) [NeZero modulus]
    (baseWeight : ZMod modulus → ℝ) (elem : ZMod modulus) :
    interleavedWeight modulus baseWeight (oddDoubledEmbed modulus elem) = 0 := by
  unfold interleavedWeight
  rw [val_oddDoubledEmbed]
  have hMod : (2 * elem.val + 1) % 2 = 1 := by omega
  simp [hMod]

/-- Interleaving lifts any common weak complement of `(firstSet, secondSet)` on `ZMod modulus` to a
weak complement of `interleavedTile modulus firstSet secondSet` on `ZMod (2 * modulus)`. -/
theorem interleavedWeight_isWeakComplement (modulus : ℕ) [NeZero modulus]
    {firstSet secondSet : Finset (ZMod modulus)} {baseWeight : ZMod modulus → ℝ}
    (hFirst : IsWeakComplement modulus firstSet baseWeight)
    (hSecond : IsWeakComplement modulus secondSet baseWeight) :
    IsWeakComplement (2 * modulus) (interleavedTile modulus firstSet secondSet)
      (interleavedWeight modulus baseWeight) := by
  have : NeZero (2 * modulus) := neZero_double modulus
  refine ⟨?_, ?_, ?_⟩
  · intro pos
    unfold interleavedWeight
    split_ifs
    · exact hFirst.1 _
    · exact le_rfl
  · rw [← evenDoubledEmbed_zero modulus, interleavedWeight_evenDoubledEmbed]
    exact hFirst.2.1
  · intro shift
    unfold cyclicConv interleavedTile
    rw [Finset.sum_union (disjoint_interleaved_branches modulus firstSet secondSet),
      Finset.sum_image (fun x _ y _ h => evenDoubledEmbed_injective modulus h),
      Finset.sum_image (fun x _ y _ h => oddDoubledEmbed_injective modulus h)]
    by_cases hEven : shift.val % 2 = 0
    · set halfShift : ZMod modulus := ((shift.val / 2 : ℕ) : ZMod modulus)
      have hShiftEq : shift = evenDoubledEmbed modulus halfShift :=
        eq_evenDoubledEmbed_of_val_even modulus shift hEven
      rw [hShiftEq]
      have hFirstSum :
          (∑ elem ∈ firstSet,
            interleavedWeight modulus baseWeight
              (evenDoubledEmbed modulus halfShift - evenDoubledEmbed modulus elem)) =
          cyclicConv modulus baseWeight firstSet halfShift := by
        unfold cyclicConv
        refine Finset.sum_congr rfl fun elem _ => ?_
        rw [evenDoubledEmbed_sub, interleavedWeight_evenDoubledEmbed]
      have hSecondSum :
          (∑ elem ∈ secondSet,
            interleavedWeight modulus baseWeight
              (evenDoubledEmbed modulus halfShift - oddDoubledEmbed modulus elem)) = 0 := by
        refine Finset.sum_eq_zero fun elem _ => ?_
        unfold interleavedWeight
        have hOddDiff :=
          val_evenDoubledEmbed_sub_oddDoubledEmbed_mod_two modulus halfShift elem
        simp [hOddDiff]
      rw [hFirstSum, hSecondSum, add_zero]
      exact hFirst.2.2 halfShift
    · set halfShift : ZMod modulus := ((shift.val / 2 : ℕ) : ZMod modulus)
      have hShiftEq : shift = oddDoubledEmbed modulus halfShift :=
        eq_oddDoubledEmbed_of_val_odd modulus shift hEven
      rw [hShiftEq]
      have hFirstSum :
          (∑ elem ∈ firstSet,
            interleavedWeight modulus baseWeight
              (oddDoubledEmbed modulus halfShift - evenDoubledEmbed modulus elem)) = 0 := by
        refine Finset.sum_eq_zero fun elem _ => ?_
        unfold interleavedWeight
        have hOddDiff :=
          val_oddDoubledEmbed_sub_evenDoubledEmbed_mod_two modulus halfShift elem
        simp [hOddDiff]
      have hSecondSum :
          (∑ elem ∈ secondSet,
            interleavedWeight modulus baseWeight
              (oddDoubledEmbed modulus halfShift - oddDoubledEmbed modulus elem)) =
          cyclicConv modulus baseWeight secondSet halfShift := by
        unfold cyclicConv
        refine Finset.sum_congr rfl fun elem _ => ?_
        rw [oddDoubledEmbed_sub_oddDoubledEmbed, interleavedWeight_evenDoubledEmbed]
      rw [hFirstSum, hSecondSum, zero_add]
      exact hSecond.2.2 halfShift

lemma univ_eq_even_union_odd_doubledEmbed (modulus : ℕ) [NeZero modulus] :
    (Finset.univ : Finset (ZMod (2 * modulus))) =
      Finset.univ.image (evenDoubledEmbed modulus) ∪
        Finset.univ.image (oddDoubledEmbed modulus) := by
  ext pos
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
  by_cases hEven : pos.val % 2 = 0
  · exact Or.inl ⟨((pos.val / 2 : ℕ) : ZMod modulus),
      (eq_evenDoubledEmbed_of_val_even modulus pos hEven).symm⟩
  · exact Or.inr ⟨((pos.val / 2 : ℕ) : ZMod modulus),
      (eq_oddDoubledEmbed_of_val_odd modulus pos hEven).symm⟩

lemma cyclicChar_evenDoubledEmbed (modulus : ℕ) [NeZero modulus]
    (freq : ZMod (2 * modulus)) (elem : ZMod modulus) :
    cyclicChar (2 * modulus) freq (evenDoubledEmbed modulus elem) =
      cyclicChar modulus (freq.val : ZMod modulus) elem := by
  unfold cyclicChar
  rw [val_evenDoubledEmbed, ZMod.val_natCast]
  have hLhs :
      cyclicPhase (2 * modulus) (-((freq.val * (2 * elem.val) : ℕ) : ℤ)) =
        cyclicPhase modulus (-((freq.val * elem.val : ℕ) : ℤ)) := by
    rw [← cyclicPhase_scale_modulus (by decide : (2 : ℕ) ≠ 0) (-((freq.val * elem.val : ℕ) : ℤ))]
    congr 1
    push_cast
    ring
  rw [hLhs]
  apply cyclicPhase_congr_mod
  rw [Int.modEq_iff_dvd]
  have hDivMod : ((freq.val % modulus : ℕ) : ℤ) +
      (modulus : ℤ) * ((freq.val / modulus : ℕ) : ℤ) = (freq.val : ℤ) := by
    exact_mod_cast Nat.mod_add_div freq.val modulus
  refine ⟨((freq.val / modulus : ℕ) : ℤ) * (elem.val : ℤ), ?_⟩
  push_cast at hDivMod ⊢
  linear_combination -(elem.val : ℤ) * hDivMod

/-- Exact Fourier projection identity for `interleavedWeight`:
`Ŵ_{2M}(freq) = ŵ_M(freq.val mod M)`. -/
theorem cyclicFourier_interleavedWeight (modulus : ℕ) [NeZero modulus]
    (baseWeight : ZMod modulus → ℝ) (freq : ZMod (2 * modulus)) :
    cyclicFourier (2 * modulus) (interleavedWeight modulus baseWeight) freq =
      cyclicFourier modulus baseWeight (freq.val : ZMod modulus) := by
  unfold cyclicFourier
  rw [univ_eq_even_union_odd_doubledEmbed modulus,
    Finset.sum_union (disjoint_interleaved_branches modulus Finset.univ Finset.univ),
    Finset.sum_image (fun x _ y _ h => evenDoubledEmbed_injective modulus h),
    Finset.sum_image (fun x _ y _ h => oddDoubledEmbed_injective modulus h)]
  have hOddZero :
      (∑ elem : ZMod modulus,
        (interleavedWeight modulus baseWeight (oddDoubledEmbed modulus elem) : ℂ) *
          cyclicChar (2 * modulus) freq (oddDoubledEmbed modulus elem)) = 0 := by
    refine Finset.sum_eq_zero fun elem _ => ?_
    simp [interleavedWeight_oddDoubledEmbed]
  rw [hOddZero, add_zero]
  refine Finset.sum_congr rfl fun elem _ => ?_
  rw [interleavedWeight_evenDoubledEmbed, cyclicChar_evenDoubledEmbed]

/-- **General Even-Odd Interleaving Theorem for Common PD Weak Tiles**:
Any common positive-definite weak complement on `ZMod modulus` lifts directly to a
positive-definite weak complement of `interleavedTile modulus firstSet secondSet` on
`ZMod (2 * modulus)`. -/
theorem interleavedWeight_isPositiveDefiniteComplement (modulus : ℕ) [NeZero modulus]
    {firstSet secondSet : Finset (ZMod modulus)} {baseWeight : ZMod modulus → ℝ}
    (hFirst : IsPositiveDefiniteComplement modulus firstSet baseWeight)
    (hSecond : IsPositiveDefiniteComplement modulus secondSet baseWeight) :
    IsPositiveDefiniteComplement (2 * modulus)
      (interleavedTile modulus firstSet secondSet)
      (interleavedWeight modulus baseWeight) := by
  refine ⟨interleavedWeight_isWeakComplement modulus hFirst.1 hSecond.1, ?_⟩
  intro freq
  rw [cyclicFourier_interleavedWeight]
  exact hFirst.2 (freq.val : ZMod modulus)

/-! ## Section 2: Bertrand Odd-Prime Pairs (`3 ≤ q < r < 2 * q`) and `ZMod (8 q² r²)` PD Tiles -/

/-- A pair of odd primes `(q, r)` in a Bertrand interval `3 ≤ q < r < 2 * q`. -/
structure BertrandOddPrimePair where
  q : ℕ
  r : ℕ
  hq : Nat.Prime q
  hr : Nat.Prime r
  hThreeLe : 3 ≤ q
  hLt : q < r
  hLtDouble : r < 2 * q

/-- Associated prime triple `(2, q, r)` satisfying `r < p * q = 2 * q`. -/
def BertrandOddPrimePair.toPrimeTriple (P : BertrandOddPrimePair) : PrimeTriple where
  p := 2
  q := P.q
  r := P.r
  hp := Nat.prime_two
  hq := P.hq
  hr := P.hr
  hpq := by have := P.hThreeLe; omega
  hqr := P.hLt

/-- Cyclic ambient order `8 q² r² = 2 * tripleMod (2, q, r)`. -/
abbrev bertrandModulus (P : BertrandOddPrimePair) : ℕ :=
  2 * tripleMod P.toPrimeTriple

theorem bertrandModulus_eq (P : BertrandOddPrimePair) :
    bertrandModulus P = 8 * P.q ^ 2 * P.r ^ 2 := by
  unfold bertrandModulus tripleMod BertrandOddPrimePair.toPrimeTriple
  ring

instance neZero_tripleMod (T : PrimeTriple) : NeZero (tripleMod T) :=
  ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 T.hp.ne_zero) (pow_ne_zero 2 T.hq.ne_zero))
    (pow_ne_zero 2 T.hr.ne_zero)⟩

instance neZero_bertrandModulus (P : BertrandOddPrimePair) : NeZero (bertrandModulus P) :=
  neZero_double (tripleMod P.toPrimeTriple)

/-- The interleaved subset `2 · A₁ ∪ (2 · A₂ + 1) ⊆ ZMod (8 q² r²)` of cardinality `4 q r`. -/
def bertrandLonelyTile (P : BertrandOddPrimePair) : Finset (ZMod (bertrandModulus P)) :=
  interleavedTile (tripleMod P.toPrimeTriple)
    (firstBranchTile P.toPrimeTriple) (secondBranchTile P.toPrimeTriple)

theorem card_bertrandLonelyTile (P : BertrandOddPrimePair) :
    (bertrandLonelyTile P).card = 4 * P.q * P.r := by
  unfold bertrandLonelyTile
  rw [card_interleavedTile, card_firstBranchTile, card_secondBranchTile]
  dsimp [BertrandOddPrimePair.toPrimeTriple]
  ring

/-- Every `bertrandLonelyTile P` (`3 ≤ q < r < 2 * q`) is a positive-definite weak tile in
`ZMod (8 q² r²)`. -/
theorem bertrandLonelyTile_isPdWeakTile (P : BertrandOddPrimePair) :
    IsPdWeakTile (bertrandModulus P) (bertrandLonelyTile P) := by
  have hCommon :=
    primeTriple_commonPdComplement_of_lt_mul P.toPrimeTriple P.hLtDouble
  exact ⟨interleavedWeight (tripleMod P.toPrimeTriple) (primeTriplePdWeight P.toPrimeTriple),
    interleavedWeight_isPositiveDefiniteComplement (tripleMod P.toPrimeTriple)
      hCommon.1 hCommon.2⟩

/-! ## Section 3: Complete `{0, 1, 2, 5} ⊂ ZMod 8` Difference Cover and Non-Spectrality -/

lemma odd_prime_mod_two {prime : ℕ} (hPrime : Nat.Prime prime) (hThreeLe : 3 ≤ prime) :
    prime % 2 = 1 := by
  rcases hPrime.eq_two_or_odd with rfl | hOdd
  · omega
  · exact hOdd

lemma BertrandOddPrimePair.q_mod_two (P : BertrandOddPrimePair) : P.q % 2 = 1 :=
  odd_prime_mod_two P.hq P.hThreeLe

lemma BertrandOddPrimePair.r_mod_two (P : BertrandOddPrimePair) : P.r % 2 = 1 :=
  odd_prime_mod_two P.hr (by have := P.hThreeLe; have := P.hLt; omega)

lemma odd_sq_mod_eight {num : ℕ} (hOdd : num % 2 = 1) : num ^ 2 % 8 = 1 := by
  set halfNum := num / 2
  have hNum : num = 2 * halfNum + 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one halfNum with hEvenHalf | hOddHalf
  · set quarterNum := halfNum / 2
    have hHalf : halfNum = 2 * quarterNum := by omega
    have hSq : num ^ 2 = 8 * (2 * quarterNum ^ 2 + quarterNum) + 1 := by
      rw [hNum, hHalf]; ring
    omega
  · set quarterNum := halfNum / 2
    have hHalf : halfNum = 2 * quarterNum + 1 := by omega
    have hSq : num ^ 2 = 8 * (2 * quarterNum ^ 2 + 3 * quarterNum + 1) + 1 := by
      rw [hNum, hHalf]; ring
    omega

lemma oddPrimeSqProd_mod_eight (P : BertrandOddPrimePair) :
    (P.q ^ 2 * P.r ^ 2) % 8 = 1 := by
  rw [Nat.mul_mod, odd_sq_mod_eight P.q_mod_two, odd_sq_mod_eight P.r_mod_two]

lemma eq_in_bertrandModulus_of_crt_dvd (P : BertrandOddPrimePair) (leftInt rightInt : ℤ)
    (hEight : (8 : ℤ) ∣ leftInt - rightInt)
    (hQ : ((P.q ^ 2 : ℕ) : ℤ) ∣ leftInt - rightInt)
    (hR : ((P.r ^ 2 : ℕ) : ℤ) ∣ leftInt - rightInt) :
    (leftInt : ZMod (bertrandModulus P)) = (rightInt : ZMod (bertrandModulus P)) := by
  have hCopQR : Nat.Coprime (P.q ^ 2) (P.r ^ 2) :=
    ((Nat.coprime_primes P.hq P.hr).mpr (ne_of_lt P.hLt)).pow 2 2
  have hCopEightQ : Nat.Coprime 8 (P.q ^ 2) := by
    change Nat.Coprime (2 ^ 3) (P.q ^ 2)
    exact ((Nat.coprime_primes Nat.prime_two P.hq).mpr (by have := P.hThreeLe; omega)).pow 3 2
  have hCopEightR : Nat.Coprime 8 (P.r ^ 2) := by
    change Nat.Coprime (2 ^ 3) (P.r ^ 2)
    exact ((Nat.coprime_primes Nat.prime_two P.hr).mpr
      (by have := P.hThreeLe; have := P.hLt; omega)).pow 3 2
  have hQR : ((P.q ^ 2 * P.r ^ 2 : ℕ) : ℤ) ∣ leftInt - rightInt := by
    have hCopZ : IsCoprime ((P.q ^ 2 : ℕ) : ℤ) ((P.r ^ 2 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hCopQR
    simpa [Nat.cast_mul] using hCopZ.mul_dvd hQ hR
  have hAll : ((8 * (P.q ^ 2 * P.r ^ 2) : ℕ) : ℤ) ∣ leftInt - rightInt := by
    have hCopEightQR : IsCoprime (8 : ℤ) ((P.q ^ 2 * P.r ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast (hCopEightQ.mul_right hCopEightR)
    simpa [Nat.cast_mul] using hCopEightQR.mul_dvd hEight hQR
  have hModEq : bertrandModulus P = 8 * (P.q ^ 2 * P.r ^ 2) := by
    rw [bertrandModulus_eq]; ring
  rw [← hModEq] at hAll
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub rightInt leftInt (bertrandModulus P)).mpr hAll).symm

/-- Order-`8` step generator `(q² r² : ZMod (8 q² r²))`. -/
def octStep (P : BertrandOddPrimePair) : ZMod (bertrandModulus P) :=
  ((P.q ^ 2 * P.r ^ 2 : ℕ) : ZMod (bertrandModulus P))

lemma val_mul_octStep (P : BertrandOddPrimePair) {mult : ℕ} (hLt : mult < 8) :
    (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P).val =
      mult * (P.q ^ 2 * P.r ^ 2) := by
  unfold octStep
  rw [← Nat.cast_mul]
  have hPos : 0 < P.q ^ 2 * P.r ^ 2 := by
    have hq0 := P.hq.pos
    have hr0 := P.hr.pos
    positivity
  have hBound : mult * (P.q ^ 2 * P.r ^ 2) < bertrandModulus P := by
    rw [bertrandModulus_eq]
    nlinarith
  exact ZMod.val_natCast_of_lt hBound

lemma mul_octStep_ne_zero (P : BertrandOddPrimePair) {mult : ℕ}
    (hPos : 0 < mult) (hLt : mult < 8) :
    ((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P ≠ 0 := by
  intro hZero
  have hVal := congrArg ZMod.val hZero
  rw [val_mul_octStep P hLt, ZMod.val_zero] at hVal
  have hQRPos : 0 < P.q ^ 2 * P.r ^ 2 := by
    have := P.hq.pos
    have := P.hr.pos
    positivity
  nlinarith

lemma tripleProj_crt_congr (T : PrimeTriple) (elem : ZMod (tripleMod T)) :
    ((T.p ^ 2 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((tripleProj T elem).1.val : ℤ) ∧
      ((T.q ^ 2 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((tripleProj T elem).2.1.val : ℤ) ∧
      ((T.r ^ 2 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((tripleProj T elem).2.2.val : ℤ) := by
  unfold tripleProj
  rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast]
  refine ⟨⟨((elem.val / T.p ^ 2 : ℕ) : ℤ), ?_⟩,
    ⟨((elem.val / T.q ^ 2 : ℕ) : ℤ), ?_⟩,
    ⟨((elem.val / T.r ^ 2 : ℕ) : ℤ), ?_⟩⟩
  · have h := Nat.mod_add_div elem.val (T.p ^ 2)
    have hZ : ((elem.val % T.p ^ 2 : ℕ) : ℤ) + ((T.p ^ 2 : ℕ) : ℤ) * ((elem.val / T.p ^ 2 : ℕ) : ℤ) =
        (elem.val : ℤ) := by exact_mod_cast h
    linarith
  · have h := Nat.mod_add_div elem.val (T.q ^ 2)
    have hZ : ((elem.val % T.q ^ 2 : ℕ) : ℤ) + ((T.q ^ 2 : ℕ) : ℤ) * ((elem.val / T.q ^ 2 : ℕ) : ℤ) =
        (elem.val : ℤ) := by exact_mod_cast h
    linarith
  · have h := Nat.mod_add_div elem.val (T.r ^ 2)
    have hZ : ((elem.val % T.r ^ 2 : ℕ) : ℤ) + ((T.r ^ 2 : ℕ) : ℤ) * ((elem.val / T.r ^ 2 : ℕ) : ℤ) =
        (elem.val : ℤ) := by exact_mod_cast h
    linarith

/-- **Single-Fiber `{0, 1, 2, 5}` Witness Lemma**:
In the single mod-`(q² r²)` CRT fiber `((q + 1) mod q², r mod r²)`, `bertrandLonelyTile P`
contains four elements `zZero, zOne, zTwo, zFive` with mod-`8` residues `0, 1, 2, 5`, whose
pairwise differences realize every nonzero multiple `1 · octStep P, ..., 7 · octStep P`. -/
theorem bertrandLonelyTile_all_nonzero_octSteps_in_diff (P : BertrandOddPrimePair) :
    ∀ mult : ℕ, 0 < mult → mult < 8 →
      ∃ leftElem ∈ bertrandLonelyTile P, ∃ rightElem ∈ bertrandLonelyTile P,
        leftElem ≠ rightElem ∧
          leftElem - rightElem = ((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
  let T := P.toPrimeTriple
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  let halfQplus : ℕ := (P.q + 1) / 2
  let halfRminus : ℕ := (P.r - 1) / 2
  let halfRplus : ℕ := (P.r + 1) / 2
  have hQodd := P.q_mod_two
  have hRodd := P.r_mod_two
  have hThreeLe := P.hThreeLe
  have hQRlt := P.hLt
  have hHalfQplus_lt : halfQplus < P.q := by dsimp [halfQplus]; omega
  have hHalfQplus_pos : 0 < halfQplus := by dsimp [halfQplus]; omega
  have hHalfRminus_lt : halfRminus < P.r := by dsimp [halfRminus]; omega
  have hHalfRplus_lt : halfRplus < P.r := by dsimp [halfRplus]; omega
  have hHalfRplus_pos : 0 < halfRplus := by dsimp [halfRplus]; omega
  have hTwoHalfQplus : 2 * halfQplus = P.q + 1 := by dsimp [halfQplus]; omega
  have hTwoHalfRminus : 2 * halfRminus + 1 = P.r := by dsimp [halfRminus]; omega
  have hTwoHalfRplus : 2 * halfRplus = P.r + 1 := by dsimp [halfRplus]; omega
  -- Surjectivity of `tripleProj T` constructs the four base elements on `ZMod (4 q² r²)`:
  rcases (tripleProj_bijective T).2
      ((0 : ZMod 4), ((halfQplus : ℕ) : ZMod (P.q ^ 2)),
        ((P.r * halfRplus : ℕ) : ZMod (P.r ^ 2))) with ⟨aZero, haZero⟩
  rcases (tripleProj_bijective T).2
      ((1 : ZMod 4), ((halfQplus : ℕ) : ZMod (P.q ^ 2)),
        ((P.r * halfRplus : ℕ) : ZMod (P.r ^ 2))) with ⟨aTwo, haTwo⟩
  rcases (tripleProj_bijective T).2
      ((0 : ZMod 4), ((P.q * halfQplus : ℕ) : ZMod (P.q ^ 2)),
        ((halfRminus : ℕ) : ZMod (P.r ^ 2))) with ⟨bOne, hbOne⟩
  rcases (tripleProj_bijective T).2
      (((2 : ℕ) : ZMod 4), ((P.q * halfQplus : ℕ) : ZMod (P.q ^ 2)),
        ((halfRminus : ℕ) : ZMod (P.r ^ 2))) with ⟨bFive, hbFive⟩
  have hMemIntervalTwoZero : (0 : ZMod 4) ∈ primeIntervalTile 2 :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), by simp⟩
  have hMemIntervalTwoOne : (1 : ZMod 4) ∈ primeIntervalTile 2 :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by decide), by simp⟩
  have hMemSubgroupTwoZero : (0 : ZMod 4) ∈ primeSubgroupTile 2 :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), by simp⟩
  have hMemSubgroupTwoTwo : ((2 : ℕ) : ZMod 4) ∈ primeSubgroupTile 2 :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by decide), by simp⟩
  have hMemIntervalQ : ((halfQplus : ℕ) : ZMod (P.q ^ 2)) ∈ primeIntervalTile P.q :=
    Finset.mem_image.mpr ⟨halfQplus, Finset.mem_range.mpr hHalfQplus_lt, rfl⟩
  have hMemSubgroupQ : ((P.q * halfQplus : ℕ) : ZMod (P.q ^ 2)) ∈ primeSubgroupTile P.q :=
    Finset.mem_image.mpr ⟨halfQplus, Finset.mem_range.mpr hHalfQplus_lt, rfl⟩
  have hMemIntervalR : ((halfRminus : ℕ) : ZMod (P.r ^ 2)) ∈ primeIntervalTile P.r :=
    Finset.mem_image.mpr ⟨halfRminus, Finset.mem_range.mpr hHalfRminus_lt, rfl⟩
  have hMemSubgroupR : ((P.r * halfRplus : ℕ) : ZMod (P.r ^ 2)) ∈ primeSubgroupTile P.r :=
    Finset.mem_image.mpr ⟨halfRplus, Finset.mem_range.mpr hHalfRplus_lt, rfl⟩
  have haZeroMem : aZero ∈ firstBranchTile T := by
    unfold firstBranchTile
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [haZero]
    exact ⟨hMemIntervalTwoZero, hMemIntervalQ, hMemSubgroupR⟩
  have haTwoMem : aTwo ∈ firstBranchTile T := by
    unfold firstBranchTile
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [haTwo]
    exact ⟨hMemIntervalTwoOne, hMemIntervalQ, hMemSubgroupR⟩
  have hbOneMem : bOne ∈ secondBranchTile T := by
    unfold secondBranchTile
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hbOne]
    exact ⟨hMemSubgroupTwoZero, hMemSubgroupQ, hMemIntervalR⟩
  have hbFiveMem : bFive ∈ secondBranchTile T := by
    unfold secondBranchTile
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hbFive]
    exact ⟨hMemSubgroupTwoTwo, hMemSubgroupQ, hMemIntervalR⟩
  let zZero : ZMod (bertrandModulus P) := evenDoubledEmbed (tripleMod T) aZero
  let zTwo : ZMod (bertrandModulus P) := evenDoubledEmbed (tripleMod T) aTwo
  let zOne : ZMod (bertrandModulus P) := oddDoubledEmbed (tripleMod T) bOne
  let zFive : ZMod (bertrandModulus P) := oddDoubledEmbed (tripleMod T) bFive
  have hzZeroMem : zZero ∈ bertrandLonelyTile P :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨aZero, haZeroMem, rfl⟩)
  have hzTwoMem : zTwo ∈ bertrandLonelyTile P :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨aTwo, haTwoMem, rfl⟩)
  have hzOneMem : zOne ∈ bertrandLonelyTile P :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨bOne, hbOneMem, rfl⟩)
  have hzFiveMem : zFive ∈ bertrandLonelyTile P :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨bFive, hbFiveMem, rfl⟩)
  -- Establish uniform CRT congruences for `(z.val : ℤ)` against `(resEight, q + 1, r)`:
  have hValHalfQ : (((halfQplus : ℕ) : ZMod (P.q ^ 2))).val = halfQplus :=
    ZMod.val_natCast_of_lt (by nlinarith)
  have hValSubQ : (((P.q * halfQplus : ℕ) : ZMod (P.q ^ 2))).val = P.q * halfQplus :=
    ZMod.val_natCast_of_lt (by nlinarith)
  have hValHalfR : (((halfRminus : ℕ) : ZMod (P.r ^ 2))).val = halfRminus :=
    ZMod.val_natCast_of_lt (by nlinarith)
  have hValSubR : (((P.r * halfRplus : ℕ) : ZMod (P.r ^ 2))).val = P.r * halfRplus :=
    ZMod.val_natCast_of_lt (by nlinarith)
  have hCongrEven : ∀ (elem : ZMod (tripleMod T)) (resFour : ℕ),
      resFour < 4 →
      tripleProj T elem =
        (((resFour : ℕ) : ZMod 4), ((halfQplus : ℕ) : ZMod (P.q ^ 2)),
          ((P.r * halfRplus : ℕ) : ZMod (P.r ^ 2))) →
      (8 : ℤ) ∣ ((evenDoubledEmbed (tripleMod T) elem).val : ℤ) - (2 * resFour : ℤ) ∧
        ((P.q ^ 2 : ℕ) : ℤ) ∣ ((evenDoubledEmbed (tripleMod T) elem).val : ℤ) - ((P.q + 1 : ℕ) : ℤ) ∧
        ((P.r ^ 2 : ℕ) : ℤ) ∣ ((evenDoubledEmbed (tripleMod T) elem).val : ℤ) - (P.r : ℤ) := by
    intro elem resFour hResLt hProj
    rcases tripleProj_crt_congr T elem with ⟨hdP, hdQ, hdR⟩
    rw [hProj] at hdP hdQ hdR
    change ((4 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((((resFour : ℕ) : ZMod 4)).val : ℤ) at hdP
    change ((P.q ^ 2 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((((halfQplus : ℕ) : ZMod (P.q ^ 2))).val : ℤ) at hdQ
    change ((P.r ^ 2 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((((P.r * halfRplus : ℕ) : ZMod (P.r ^ 2))).val : ℤ) at hdR
    rw [ZMod.val_natCast_of_lt hResLt] at hdP
    rw [hValHalfQ] at hdQ
    rw [hValSubR] at hdR
    rw [val_evenDoubledEmbed]
    refine ⟨?_, ?_, ?_⟩
    · rcases hdP with ⟨c, hc⟩
      exact ⟨c, by push_cast at hc ⊢; linear_combination 2 * hc⟩
    · rcases hdQ with ⟨c, hc⟩
      refine ⟨2 * c, ?_⟩
      have hTwoZ : (2 : ℤ) * (halfQplus : ℤ) = (P.q : ℤ) + 1 := by exact_mod_cast hTwoHalfQplus
      push_cast at hc ⊢
      linear_combination 2 * hc + hTwoZ
    · rcases hdR with ⟨c, hc⟩
      refine ⟨2 * c + 1, ?_⟩
      have hTwoZ : (2 : ℤ) * (P.r : ℤ) * (halfRplus : ℤ) = (P.r : ℤ) ^ 2 + (P.r : ℤ) := by
        have h2 : 2 * P.r * halfRplus = P.r ^ 2 + P.r := by
          calc 2 * P.r * halfRplus = P.r * (2 * halfRplus) := by ring
            _ = P.r * (P.r + 1) := by rw [hTwoHalfRplus]
            _ = P.r ^ 2 + P.r := by ring
        exact_mod_cast h2
      push_cast at hc ⊢
      linear_combination 2 * hc + hTwoZ
  have hCongrOdd : ∀ (elem : ZMod (tripleMod T)) (resFour : ℕ),
      resFour < 4 →
      tripleProj T elem =
        (((resFour : ℕ) : ZMod 4), ((P.q * halfQplus : ℕ) : ZMod (P.q ^ 2)),
          ((halfRminus : ℕ) : ZMod (P.r ^ 2))) →
      (8 : ℤ) ∣ ((oddDoubledEmbed (tripleMod T) elem).val : ℤ) - (2 * resFour + 1 : ℤ) ∧
        ((P.q ^ 2 : ℕ) : ℤ) ∣ ((oddDoubledEmbed (tripleMod T) elem).val : ℤ) - ((P.q + 1 : ℕ) : ℤ) ∧
        ((P.r ^ 2 : ℕ) : ℤ) ∣ ((oddDoubledEmbed (tripleMod T) elem).val : ℤ) - (P.r : ℤ) := by
    intro elem resFour hResLt hProj
    rcases tripleProj_crt_congr T elem with ⟨hdP, hdQ, hdR⟩
    rw [hProj] at hdP hdQ hdR
    change ((4 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((((resFour : ℕ) : ZMod 4)).val : ℤ) at hdP
    change ((P.q ^ 2 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((((P.q * halfQplus : ℕ) : ZMod (P.q ^ 2))).val : ℤ) at hdQ
    change ((P.r ^ 2 : ℕ) : ℤ) ∣ (elem.val : ℤ) - ((((halfRminus : ℕ) : ZMod (P.r ^ 2))).val : ℤ) at hdR
    rw [ZMod.val_natCast_of_lt hResLt] at hdP
    rw [hValSubQ] at hdQ
    rw [hValHalfR] at hdR
    rw [val_oddDoubledEmbed]
    refine ⟨?_, ?_, ?_⟩
    · rcases hdP with ⟨c, hc⟩
      exact ⟨c, by push_cast at hc ⊢; linear_combination 2 * hc⟩
    · rcases hdQ with ⟨c, hc⟩
      refine ⟨2 * c + 1, ?_⟩
      have hTwoZ : (2 : ℤ) * (P.q : ℤ) * (halfQplus : ℤ) + 1 = (P.q : ℤ) ^ 2 + (P.q : ℤ) + 1 := by
        have h2 : 2 * P.q * halfQplus + 1 = P.q ^ 2 + P.q + 1 := by
          calc 2 * P.q * halfQplus + 1 = P.q * (2 * halfQplus) + 1 := by ring
            _ = P.q * (P.q + 1) + 1 := by rw [hTwoHalfQplus]
            _ = P.q ^ 2 + P.q + 1 := by ring
        exact_mod_cast h2
      push_cast at hc ⊢
      linear_combination 2 * hc + hTwoZ
    · rcases hdR with ⟨c, hc⟩
      refine ⟨2 * c, ?_⟩
      have hTwoZ : (2 : ℤ) * (halfRminus : ℤ) + 1 = (P.r : ℤ) := by exact_mod_cast hTwoHalfRminus
      push_cast at hc ⊢
      linear_combination 2 * hc + hTwoZ
  rcases hCongrEven aZero 0 (by decide) haZero with ⟨hZeroE, hZeroQ, hZeroR⟩
  rcases hCongrEven aTwo 1 (by decide) haTwo with ⟨hTwoE, hTwoQ, hTwoR⟩
  rcases hCongrOdd bOne 0 (by decide) hbOne with ⟨hOneE, hOneQ, hOneR⟩
  rcases hCongrOdd bFive 2 (by decide) hbFive with ⟨hFiveE, hFiveQ, hFiveR⟩
  have hOctModEight : (8 : ℤ) ∣ ((P.q ^ 2 * P.r ^ 2 : ℕ) : ℤ) - 1 := by
    have hMod := oddPrimeSqProd_mod_eight P
    refine ⟨(((P.q ^ 2 * P.r ^ 2) / 8 : ℕ) : ℤ), ?_⟩
    have hDiv := Nat.mod_add_div (P.q ^ 2 * P.r ^ 2) 8
    rw [hMod] at hDiv
    have hZ : (1 : ℤ) + 8 * (((P.q ^ 2 * P.r ^ 2) / 8 : ℕ) : ℤ) = ((P.q ^ 2 * P.r ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hDiv
    linarith
  -- General helper verifying `u - v = mult * octStep P` from their mod-8 residues `ru, rv`:
  have hDiffStep : ∀ (u v : ZMod (bertrandModulus P)) (ru rv mult : ℤ),
      (8 : ℤ) ∣ (u.val : ℤ) - ru →
      (8 : ℤ) ∣ (v.val : ℤ) - rv →
      ((P.q ^ 2 : ℕ) : ℤ) ∣ (u.val : ℤ) - ((P.q + 1 : ℕ) : ℤ) →
      ((P.q ^ 2 : ℕ) : ℤ) ∣ (v.val : ℤ) - ((P.q + 1 : ℕ) : ℤ) →
      ((P.r ^ 2 : ℕ) : ℤ) ∣ (u.val : ℤ) - (P.r : ℤ) →
      ((P.r ^ 2 : ℕ) : ℤ) ∣ (v.val : ℤ) - (P.r : ℤ) →
      (8 : ℤ) ∣ (ru - rv) - mult →
      u - v = (mult : ZMod (bertrandModulus P)) * octStep P := by
    intro u v ru rv mult huE hvE huQ hvQ huR hvR hResE
    have hEqCast :
        (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ZMod (bertrandModulus P)) =
          ((mult * ((P.q ^ 2 * P.r ^ 2 : ℕ) : ℤ) : ℤ) : ZMod (bertrandModulus P)) := by
      apply eq_in_bertrandModulus_of_crt_dvd P
      · rcases huE with ⟨cu, hcu⟩
        rcases hvE with ⟨cv, hcv⟩
        rcases hResE with ⟨cr, hcr⟩
        rcases hOctModEight with ⟨co, hco⟩
        exact ⟨cu - cv + cr - mult * co, by linear_combination hcu - hcv + hcr - mult * hco⟩
      · rcases huQ with ⟨cu, hcu⟩
        rcases hvQ with ⟨cv, hcv⟩
        refine ⟨cu - cv - mult * ((P.r ^ 2 : ℕ) : ℤ), ?_⟩
        push_cast at hcu hcv ⊢
        linear_combination hcu - hcv
      · rcases huR with ⟨cu, hcu⟩
        rcases hvR with ⟨cv, hcv⟩
        refine ⟨cu - cv - mult * ((P.q ^ 2 : ℕ) : ℤ), ?_⟩
        push_cast at hcu hcv ⊢
        linear_combination hcu - hcv
    unfold octStep
    simpa using hEqCast
  intro mult hPos hLt
  have hNeFromEq : ∀ {u v : ZMod (bertrandModulus P)},
      u - v = ((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P → u ≠ v := by
    intro u v hEq hSame
    rw [hSame, sub_self] at hEq
    exact mul_octStep_ne_zero P hPos hLt hEq.symm
  interval_cases mult
  · have hEq : zOne - zZero = ((1 : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
      simpa using hDiffStep zOne zZero 1 0 1 hOneE hZeroE hOneQ hZeroQ hOneR hZeroR ⟨0, by ring⟩
    exact ⟨zOne, hzOneMem, zZero, hzZeroMem, hNeFromEq hEq, hEq⟩
  · have hEq : zTwo - zZero = ((2 : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
      simpa using hDiffStep zTwo zZero 2 0 2 hTwoE hZeroE hTwoQ hZeroQ hTwoR hZeroR ⟨0, by ring⟩
    exact ⟨zTwo, hzTwoMem, zZero, hzZeroMem, hNeFromEq hEq, hEq⟩
  · have hEq : zFive - zTwo = ((3 : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
      simpa using hDiffStep zFive zTwo 5 2 3 hFiveE hTwoE hFiveQ hTwoQ hFiveR hTwoR ⟨0, by ring⟩
    exact ⟨zFive, hzFiveMem, zTwo, hzTwoMem, hNeFromEq hEq, hEq⟩
  · have hEq : zFive - zOne = ((4 : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
      simpa using hDiffStep zFive zOne 5 1 4 hFiveE hOneE hFiveQ hOneQ hFiveR hOneR ⟨0, by ring⟩
    exact ⟨zFive, hzFiveMem, zOne, hzOneMem, hNeFromEq hEq, hEq⟩
  · have hEq : zTwo - zFive = ((5 : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
      simpa using hDiffStep zTwo zFive 2 5 5 hTwoE hFiveE hTwoQ hFiveQ hTwoR hFiveR ⟨-1, by ring⟩
    exact ⟨zTwo, hzTwoMem, zFive, hzFiveMem, hNeFromEq hEq, hEq⟩
  · have hEq : zZero - zTwo = ((6 : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
      simpa using hDiffStep zZero zTwo 0 2 6 hZeroE hTwoE hZeroQ hTwoQ hZeroR hTwoR ⟨-1, by ring⟩
    exact ⟨zZero, hzZeroMem, zTwo, hzTwoMem, hNeFromEq hEq, hEq⟩
  · have hEq : zZero - zOne = ((7 : ℕ) : ZMod (bertrandModulus P)) * octStep P := by
      simpa using hDiffStep zZero zOne 0 1 7 hZeroE hOneE hZeroQ hOneQ hZeroR hOneR ⟨-1, by ring⟩
    exact ⟨zZero, hzZeroMem, zOne, hzOneMem, hNeFromEq hEq, hEq⟩

lemma cyclicChar_mul_octStep (P : BertrandOddPrimePair)
    (freq : ZMod (bertrandModulus P)) {mult : ℕ} (hLt : mult < 8) :
    cyclicChar (bertrandModulus P) freq
        (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) =
      cyclicChar 8 (freq.val : ZMod 8) (mult : ZMod 8) := by
  unfold cyclicChar
  rw [val_mul_octStep P hLt, ZMod.val_natCast, ZMod.val_natCast_of_lt hLt]
  have hQR_ne : P.q ^ 2 * P.r ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 P.hq.ne_zero) (pow_ne_zero 2 P.hr.ne_zero)
  have hModEq : bertrandModulus P = (P.q ^ 2 * P.r ^ 2) * 8 := by
    rw [bertrandModulus_eq]; ring
  set fv : ℕ := freq.val
  clear_value fv
  clear freq
  rw [hModEq]
  have hLhs :
      cyclicPhase (P.q ^ 2 * P.r ^ 2 * 8) (-((fv * (mult * (P.q ^ 2 * P.r ^ 2)) : ℕ) : ℤ)) =
        cyclicPhase 8 (-((fv * mult : ℕ) : ℤ)) := by
    rw [← cyclicPhase_scale_modulus hQR_ne (-((fv * mult : ℕ) : ℤ))]
    congr 1
    push_cast
    ring
  rw [hLhs]
  apply cyclicPhase_congr_mod
  rw [Int.modEq_iff_dvd]
  have hDivMod : ((fv % 8 : ℕ) : ℤ) + 8 * ((fv / 8 : ℕ) : ℤ) = (fv : ℤ) := by
    exact_mod_cast Nat.mod_add_div fv 8
  refine ⟨((fv / 8 : ℕ) : ℤ) * (mult : ℤ), ?_⟩
  push_cast at hDivMod ⊢
  linear_combination -(mult : ℤ) * hDivMod

lemma sum_range_eight_cyclicChar (freqEight : ZMod 8) :
    (∑ mult ∈ Finset.range 8, cyclicChar 8 freqEight (mult : ZMod 8)) =
      if freqEight = 0 then (8 : ℂ) else 0 := by
  have hBij :
      (∑ mult ∈ Finset.range 8, cyclicChar 8 freqEight (mult : ZMod 8)) =
        ∑ elem : ZMod 8, cyclicChar 8 freqEight elem := by
    refine Finset.sum_bij (fun mult _ => (mult : ZMod 8)) ?_ ?_ ?_ ?_
    · intro mult _; exact Finset.mem_univ _
    · intro leftIdx hLeft rightIdx hRight hEq
      rw [Finset.mem_range] at hLeft hRight
      have hVal := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast_of_lt hLeft, ZMod.val_natCast_of_lt hRight] at hVal
    · intro elem _
      exact ⟨elem.val, Finset.mem_range.mpr elem.val_lt, ZMod.natCast_zmod_val elem⟩
    · intro mult _; rfl
  rw [hBij, sum_cyclicChar_univ]
  norm_num

/-- **Universal Non-Spectrality Theorem (`bertrandLonelyTile_not_isCyclicSpectral`)**:
For every odd prime pair `3 ≤ q < r < 2 * q`, `bertrandLonelyTile P ⊂ ZMod (8 q² r²)` is
**not spectral**. -/
theorem bertrandLonelyTile_not_isCyclicSpectral (P : BertrandOddPrimePair) :
    ¬ IsCyclicSpectral (bertrandModulus P) (bertrandLonelyTile P) := by
  rintro ⟨spectrum, hSpec⟩
  have hCardSpec : spectrum.card = 4 * P.q * P.r := by
    rw [hSpec.2.1, card_bertrandLonelyTile]
  -- Evaluate `∑ mult ∈ range 8, ∑ freq ∈ spectrum, cyclicChar ... (mult * octStep P)`:
  have hTermVanish : ∀ mult ∈ Finset.range 8,
      (∑ freq ∈ spectrum,
        cyclicChar (bertrandModulus P) freq
          (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)) =
      if mult = 0 then ((4 * P.q * P.r : ℕ) : ℂ) else 0 := by
    intro mult hMult
    rw [Finset.mem_range] at hMult
    by_cases hZero : mult = 0
    · subst hZero
      simp [hCardSpec]
    · have hPos : 0 < mult := Nat.pos_of_ne_zero hZero
      rcases bertrandLonelyTile_all_nonzero_octSteps_in_diff P mult hPos hMult with
        ⟨leftElem, hLeftMem, rightElem, hRightMem, hNe, hDiff⟩
      have hDual :=
        hSpec.dual_spatial_orthogonality hLeftMem hRightMem hNe
      rw [hDiff] at hDual
      simp [hZero, hDual]
  have hSumOuter :
      (∑ mult ∈ Finset.range 8,
        ∑ freq ∈ spectrum,
          cyclicChar (bertrandModulus P) freq
            (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)) =
      ((4 * P.q * P.r : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hTermVanish]
    simp
  have hSumSwapped :
      (∑ mult ∈ Finset.range 8,
        ∑ freq ∈ spectrum,
          cyclicChar (bertrandModulus P) freq
            (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)) =
      ((8 * (spectrum.filter (fun freq => (freq.val : ZMod 8) = 0)).card : ℕ) : ℂ) := by
    have hRewriteInner :
        (∑ mult ∈ Finset.range 8,
          ∑ freq ∈ spectrum,
            cyclicChar (bertrandModulus P) freq
              (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)) =
        ∑ mult ∈ Finset.range 8,
          ∑ freq ∈ spectrum, cyclicChar 8 (freq.val : ZMod 8) (mult : ZMod 8) := by
      refine Finset.sum_congr rfl fun mult hMult => ?_
      rw [Finset.mem_range] at hMult
      refine Finset.sum_congr rfl fun freq _ => ?_
      exact cyclicChar_mul_octStep P freq hMult
    rw [hRewriteInner, Finset.sum_comm]
    simp_rw [sum_range_eight_cyclicChar]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    push_cast
    ring
  have hNatEq :
      8 * (spectrum.filter (fun freq => (freq.val : ZMod 8) = 0)).card = 4 * P.q * P.r :=
    Nat.cast_injective (R := ℂ) (hSumSwapped.symm.trans hSumOuter)
  have hOddProd : (P.q * P.r) % 2 = 1 := by
    rw [Nat.mul_mod, P.q_mod_two, P.r_mod_two]
  have hFourMod : (4 * (P.q * P.r)) % 8 = 4 := by omega
  have hMulAssoc : 4 * P.q * P.r = 4 * (P.q * P.r) := by ring
  rw [hMulAssoc] at hNatEq
  omega

/-! ## Section 4: Pure Root-of-Unity Vanishing Identity and Universal Non-Tiling -/

lemma cyclicPhase_natMul (modulus : ℕ) (step : ℤ) :
    ∀ mult : ℕ, cyclicPhase modulus ((mult : ℤ) * step) = (cyclicPhase modulus step) ^ mult
  | 0 => by simp
  | mult + 1 => by
      have hStep : ((mult + 1 : ℕ) : ℤ) * step = (mult : ℤ) * step + step := by
        push_cast; ring
      rw [hStep, cyclicPhase_add, cyclicPhase_natMul modulus step mult, pow_succ]

lemma cyclicPhase_eight_four : cyclicPhase 8 4 = -1 := by
  unfold cyclicPhase
  have hArg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hArg, Complex.exp_pi_mul_I]

lemma cyclicPhase_eight_neg_four : cyclicPhase 8 (-4) = -1 := by
  have hCongr : cyclicPhase 8 (-4) = cyclicPhase 8 4 :=
    cyclicPhase_congr_mod (by decide : (-4 : ℤ) ≡ 4 [ZMOD (8 : ℤ)])
  rw [hCongr, cyclicPhase_eight_four]

/-- Pure algebraic root-of-unity nonvanishing: for every `k ∈ {1, 2, 3, 5, 6, 7}`,
`1 + ζ + ζ² + ζ⁵ ≠ 0` at `ζ = exp(-2πi k / 8)`. -/
lemma octResidueSum_ne_zero {mult : ℕ} (hLt : mult < 8) (hNeZero : mult ≠ 0)
    (hNeFour : mult ≠ 4) :
    cyclicPhase 8 0 + cyclicPhase 8 (-(mult : ℤ)) +
        cyclicPhase 8 (-((2 * mult : ℕ) : ℤ)) +
        cyclicPhase 8 (-((5 * mult : ℕ) : ℤ)) ≠ 0 := by
  set zeta : ℂ := cyclicPhase 8 (-(mult : ℤ))
  have hTwo : cyclicPhase 8 (-((2 * mult : ℕ) : ℤ)) = zeta ^ 2 := by
    have hEq : -((2 * mult : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (-(mult : ℤ)) := by push_cast; ring
    rw [hEq]; exact cyclicPhase_natMul 8 (-(mult : ℤ)) 2
  have hFive : cyclicPhase 8 (-((5 * mult : ℕ) : ℤ)) = zeta ^ 5 := by
    have hEq : -((5 * mult : ℕ) : ℤ) = ((5 : ℕ) : ℤ) * (-(mult : ℤ)) := by push_cast; ring
    rw [hEq]; exact cyclicPhase_natMul 8 (-(mult : ℤ)) 5
  have hFour : zeta ^ 4 = cyclicPhase 8 (-(4 * (mult : ℤ))) := by
    have hEq : -(4 * (mult : ℤ)) = ((4 : ℕ) : ℤ) * (-(mult : ℤ)) := by push_cast; ring
    rw [hEq]; exact (cyclicPhase_natMul 8 (-(mult : ℤ)) 4).symm
  rw [cyclicPhase_zero, hTwo, hFive]
  interval_cases mult
  · exact (hNeZero rfl).elim
  · -- mult = 1: zeta ^ 4 = -1
    have hz4 : zeta ^ 4 = -1 := by
      rw [hFour]; simpa using cyclicPhase_eight_neg_four
    intro hSum
    have hSq : zeta ^ 2 = -1 := by linear_combination hSum - zeta * hz4
    have hSqSq : zeta ^ 4 = 1 := by
      calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hSq]
        _ = 1 := by norm_num
    rw [hz4] at hSqSq
    norm_num at hSqSq
  · -- mult = 2: zeta ^ 2 = -1, zeta ^ 4 = 1
    have hz2 : zeta ^ 2 = -1 := by
      rw [← hTwo]; simpa using cyclicPhase_eight_neg_four
    have hz4 : zeta ^ 4 = 1 := by
      calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hz2]
        _ = 1 := by norm_num
    have hZetaNe : zeta ≠ 0 := by
      intro hz0
      rw [hz0] at hz4
      norm_num at hz4
    intro hSum
    have hTwoZeta : 2 * zeta = 0 := by linear_combination hSum - hz2 - zeta * hz4
    exact mul_ne_zero two_ne_zero hZetaNe hTwoZeta
  · -- mult = 3: zeta ^ 4 = -1
    have hz4 : zeta ^ 4 = -1 := by
      rw [hFour, cyclicPhase_congr_mod (by decide : (-(4 * ((3 : ℕ) : ℤ))) ≡ -4 [ZMOD (8 : ℤ)])]
      exact cyclicPhase_eight_neg_four
    intro hSum
    have hSq : zeta ^ 2 = -1 := by linear_combination hSum - zeta * hz4
    have hSqSq : zeta ^ 4 = 1 := by
      calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hSq]
        _ = 1 := by norm_num
    rw [hz4] at hSqSq
    norm_num at hSqSq
  · exact (hNeFour rfl).elim
  · -- mult = 5: zeta ^ 4 = -1
    have hz4 : zeta ^ 4 = -1 := by
      rw [hFour, cyclicPhase_congr_mod (by decide : (-(4 * ((5 : ℕ) : ℤ))) ≡ -4 [ZMOD (8 : ℤ)])]
      exact cyclicPhase_eight_neg_four
    intro hSum
    have hSq : zeta ^ 2 = -1 := by linear_combination hSum - zeta * hz4
    have hSqSq : zeta ^ 4 = 1 := by
      calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hSq]
        _ = 1 := by norm_num
    rw [hz4] at hSqSq
    norm_num at hSqSq
  · -- mult = 6: zeta ^ 2 = -1, zeta ^ 4 = 1
    have hz2 : zeta ^ 2 = -1 := by
      rw [← hTwo, cyclicPhase_congr_mod (by decide : (-((2 * 6 : ℕ) : ℤ)) ≡ -4 [ZMOD (8 : ℤ)])]
      exact cyclicPhase_eight_neg_four
    have hz4 : zeta ^ 4 = 1 := by
      calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hz2]
        _ = 1 := by norm_num
    have hZetaNe : zeta ≠ 0 := by
      intro hz0
      rw [hz0] at hz4
      norm_num at hz4
    intro hSum
    have hTwoZeta : 2 * zeta = 0 := by linear_combination hSum - hz2 - zeta * hz4
    exact mul_ne_zero two_ne_zero hZetaNe hTwoZeta
  · -- mult = 7: zeta ^ 4 = -1
    have hz4 : zeta ^ 4 = -1 := by
      rw [hFour, cyclicPhase_congr_mod (by decide : (-(4 * ((7 : ℕ) : ℤ))) ≡ -4 [ZMOD (8 : ℤ)])]
      exact cyclicPhase_eight_neg_four
    intro hSum
    have hSq : zeta ^ 2 = -1 := by linear_combination hSum - zeta * hz4
    have hSqSq : zeta ^ 4 = 1 := by
      calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hSq]
        _ = 1 := by norm_num
    rw [hz4] at hSqSq
    norm_num at hSqSq

lemma cyclicChar_octFreq_right (P : BertrandOddPrimePair) {mult : ℕ} (hLt : mult < 8)
    (pos : ZMod (bertrandModulus P)) :
    cyclicChar (bertrandModulus P)
        (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) pos =
      cyclicPhase 8 (-((mult * pos.val : ℕ) : ℤ)) := by
  rw [cyclicChar_comm, cyclicChar_mul_octStep P pos hLt]
  unfold cyclicChar
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hLt]
  apply cyclicPhase_congr_mod
  rw [Int.modEq_iff_dvd]
  have hDivMod : ((pos.val % 8 : ℕ) : ℤ) + 8 * ((pos.val / 8 : ℕ) : ℤ) = (pos.val : ℤ) := by
    exact_mod_cast Nat.mod_add_div pos.val 8
  refine ⟨-(((pos.val / 8 : ℕ) : ℤ) * (mult : ℤ)), ?_⟩
  push_cast at hDivMod ⊢
  linear_combination (mult : ℤ) * hDivMod

lemma cyclicSetFourier_bertrandLonelyTile_octStep (P : BertrandOddPrimePair)
    {mult : ℕ} (hLt : mult < 8) :
    cyclicSetFourier (bertrandModulus P) (bertrandLonelyTile P)
        (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) =
      ((P.q * P.r : ℕ) : ℂ) *
        (cyclicPhase 8 0 + cyclicPhase 8 (-(mult : ℤ)) +
          cyclicPhase 8 (-((2 * mult : ℕ) : ℤ)) +
          cyclicPhase 8 (-((5 * mult : ℕ) : ℤ))) := by
  let T := P.toPrimeTriple
  have : NeZero (T.p ^ 2) := neZero_prime_sq T.hp
  have : NeZero (T.q ^ 2) := neZero_prime_sq T.hq
  have : NeZero (T.r ^ 2) := neZero_prime_sq T.hr
  unfold cyclicSetFourier bertrandLonelyTile interleavedTile
  rw [Finset.sum_union (disjoint_interleaved_branches (tripleMod T)
      (firstBranchTile T) (secondBranchTile T)),
    Finset.sum_image (fun x _ y _ h => evenDoubledEmbed_injective (tripleMod T) h),
    Finset.sum_image (fun x _ y _ h => oddDoubledEmbed_injective (tripleMod T) h)]
  let eqv := Equiv.ofBijective (tripleProj T) (tripleProj_bijective T)
  -- Evaluate the first branch (`2 * a₁`):
  have hFirstBranch :
      (∑ elem ∈ firstBranchTile T,
        cyclicChar (bertrandModulus P)
          (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)
          (evenDoubledEmbed (tripleMod T) elem)) =
      ((P.q * P.r : ℕ) : ℂ) *
        (cyclicPhase 8 0 + cyclicPhase 8 (-((2 * mult : ℕ) : ℤ))) := by
    have hTerm : ∀ elem ∈ firstBranchTile T,
        cyclicChar (bertrandModulus P)
          (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)
          (evenDoubledEmbed (tripleMod T) elem) =
        cyclicPhase 8 (-((mult * (2 * (tripleProj T elem).1.val) : ℕ) : ℤ)) := by
      intro elem _
      rw [cyclicChar_octFreq_right P hLt, val_evenDoubledEmbed]
      apply cyclicPhase_congr_mod
      rw [Int.modEq_iff_dvd]
      rcases (tripleProj_crt_congr T elem).1 with ⟨c, hc⟩
      have hTpZ : ((T.p ^ 2 : ℕ) : ℤ) = 4 := rfl
      rw [hTpZ] at hc
      refine ⟨(mult : ℤ) * c, ?_⟩
      push_cast at hc ⊢
      linear_combination (2 * (mult : ℤ)) * hc
    rw [Finset.sum_congr rfl hTerm]
    unfold firstBranchTile
    rw [Finset.sum_filter]
    have hEqv :
        (∑ elem : ZMod (tripleMod T),
          if ((tripleProj T elem).1 ∈ primeIntervalTile T.p ∧
              (tripleProj T elem).2.1 ∈ primeIntervalTile T.q ∧
              (tripleProj T elem).2.2 ∈ primeSubgroupTile T.r)
          then cyclicPhase 8 (-((mult * (2 * (tripleProj T elem).1.val) : ℕ) : ℤ))
          else 0) =
        ∑ triple : ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2),
          if (triple.1 ∈ primeIntervalTile T.p ∧
              triple.2.1 ∈ primeIntervalTile T.q ∧
              triple.2.2 ∈ primeSubgroupTile T.r)
          then cyclicPhase 8 (-((mult * (2 * triple.1.val) : ℕ) : ℤ))
          else 0 := by
      refine Fintype.sum_equiv eqv _ _ fun elem => ?_
      simp [eqv]
    rw [hEqv, Fintype.sum_prod_type]
    have hFactorP : ∀ xp : ZMod (T.p ^ 2),
        (∑ yz : ZMod (T.q ^ 2) × ZMod (T.r ^ 2),
          if (xp ∈ primeIntervalTile T.p ∧
              yz.1 ∈ primeIntervalTile T.q ∧
              yz.2 ∈ primeSubgroupTile T.r)
          then cyclicPhase 8 (-((mult * (2 * xp.val) : ℕ) : ℤ))
          else 0) =
        (if xp ∈ primeIntervalTile T.p
          then cyclicPhase 8 (-((mult * (2 * xp.val) : ℕ) : ℤ)) else 0) *
          ((P.q * P.r : ℕ) : ℂ) := by
      intro xp
      rw [Fintype.sum_prod_type]
      by_cases hxp : xp ∈ primeIntervalTile T.p
      · simp only [hxp, true_and]
        have hInner : ∀ xq : ZMod (T.q ^ 2),
            (∑ xr : ZMod (T.r ^ 2),
              if (xq ∈ primeIntervalTile T.q ∧ xr ∈ primeSubgroupTile T.r)
              then cyclicPhase 8 (-((mult * (2 * xp.val) : ℕ) : ℤ)) else 0) =
            if xq ∈ primeIntervalTile T.q
            then ((P.r : ℕ) : ℂ) * cyclicPhase 8 (-((mult * (2 * xp.val) : ℕ) : ℤ)) else 0 := by
          intro xq
          by_cases hxq : xq ∈ primeIntervalTile T.q
          · simp only [hxq, true_and, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const]
            have hCardR : (Finset.univ.filter (fun xr => xr ∈ primeSubgroupTile T.r)).card = P.r := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact card_primeSubgroupTile P.hr
            rw [hCardR]
            push_cast; ring
          · simp [hxq]
        simp_rw [hInner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
        have hCardQ : (Finset.univ.filter (fun xq => xq ∈ primeIntervalTile T.q)).card = P.q := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact card_primeIntervalTile P.hq
        rw [hCardQ]
        push_cast; ring
      · simp [hxp]
    simp_rw [hFactorP, ← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    dsimp [T, BertrandOddPrimePair.toPrimeTriple, primeIntervalTile]
    have hRangeTwo : Finset.range 2 = {0, 1} := rfl
    rw [hRangeTwo, Finset.image_insert, Finset.image_singleton,
      Finset.sum_pair (by decide : ((0 : ℕ) : ZMod 4) ≠ ((1 : ℕ) : ZMod 4))]
    have hv0 : (((0 : ℕ) : ZMod 4)).val = 0 := rfl
    have hv1 : (((1 : ℕ) : ZMod 4)).val = 1 := rfl
    rw [hv0, hv1]
    push_cast
    ring_nf
  -- Evaluate the second branch (`2 * a₂ + 1`):
  have hSecondBranch :
      (∑ elem ∈ secondBranchTile T,
        cyclicChar (bertrandModulus P)
          (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)
          (oddDoubledEmbed (tripleMod T) elem)) =
      ((P.q * P.r : ℕ) : ℂ) *
        (cyclicPhase 8 (-(mult : ℤ)) + cyclicPhase 8 (-((5 * mult : ℕ) : ℤ))) := by
    have hTerm : ∀ elem ∈ secondBranchTile T,
        cyclicChar (bertrandModulus P)
          (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)
          (oddDoubledEmbed (tripleMod T) elem) =
        cyclicPhase 8 (-((mult * (2 * (tripleProj T elem).1.val + 1) : ℕ) : ℤ)) := by
      intro elem _
      rw [cyclicChar_octFreq_right P hLt, val_oddDoubledEmbed]
      apply cyclicPhase_congr_mod
      rw [Int.modEq_iff_dvd]
      rcases (tripleProj_crt_congr T elem).1 with ⟨c, hc⟩
      have hTpZ : ((T.p ^ 2 : ℕ) : ℤ) = 4 := rfl
      rw [hTpZ] at hc
      refine ⟨(mult : ℤ) * c, ?_⟩
      push_cast at hc ⊢
      linear_combination (2 * (mult : ℤ)) * hc
    rw [Finset.sum_congr rfl hTerm]
    unfold secondBranchTile
    rw [Finset.sum_filter]
    have hEqv :
        (∑ elem : ZMod (tripleMod T),
          if ((tripleProj T elem).1 ∈ primeSubgroupTile T.p ∧
              (tripleProj T elem).2.1 ∈ primeSubgroupTile T.q ∧
              (tripleProj T elem).2.2 ∈ primeIntervalTile T.r)
          then cyclicPhase 8 (-((mult * (2 * (tripleProj T elem).1.val + 1) : ℕ) : ℤ))
          else 0) =
        ∑ triple : ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2),
          if (triple.1 ∈ primeSubgroupTile T.p ∧
              triple.2.1 ∈ primeSubgroupTile T.q ∧
              triple.2.2 ∈ primeIntervalTile T.r)
          then cyclicPhase 8 (-((mult * (2 * triple.1.val + 1) : ℕ) : ℤ))
          else 0 := by
      refine Fintype.sum_equiv eqv _ _ fun elem => ?_
      simp [eqv]
    rw [hEqv, Fintype.sum_prod_type]
    have hFactorP : ∀ xp : ZMod (T.p ^ 2),
        (∑ yz : ZMod (T.q ^ 2) × ZMod (T.r ^ 2),
          if (xp ∈ primeSubgroupTile T.p ∧
              yz.1 ∈ primeSubgroupTile T.q ∧
              yz.2 ∈ primeIntervalTile T.r)
          then cyclicPhase 8 (-((mult * (2 * xp.val + 1) : ℕ) : ℤ))
          else 0) =
        (if xp ∈ primeSubgroupTile T.p
          then cyclicPhase 8 (-((mult * (2 * xp.val + 1) : ℕ) : ℤ)) else 0) *
          ((P.q * P.r : ℕ) : ℂ) := by
      intro xp
      rw [Fintype.sum_prod_type]
      by_cases hxp : xp ∈ primeSubgroupTile T.p
      · simp only [hxp, true_and]
        have hInner : ∀ xq : ZMod (T.q ^ 2),
            (∑ xr : ZMod (T.r ^ 2),
              if (xq ∈ primeSubgroupTile T.q ∧ xr ∈ primeIntervalTile T.r)
              then cyclicPhase 8 (-((mult * (2 * xp.val + 1) : ℕ) : ℤ)) else 0) =
            if xq ∈ primeSubgroupTile T.q
            then ((P.r : ℕ) : ℂ) * cyclicPhase 8 (-((mult * (2 * xp.val + 1) : ℕ) : ℤ)) else 0 := by
          intro xq
          by_cases hxq : xq ∈ primeSubgroupTile T.q
          · simp only [hxq, true_and, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const]
            have hCardR : (Finset.univ.filter (fun xr => xr ∈ primeIntervalTile T.r)).card = P.r := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact card_primeIntervalTile P.hr
            rw [hCardR]
            push_cast; ring
          · simp [hxq]
        simp_rw [hInner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
        have hCardQ : (Finset.univ.filter (fun xq => xq ∈ primeSubgroupTile T.q)).card = P.q := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact card_primeSubgroupTile P.hq
        rw [hCardQ]
        push_cast; ring
      · simp [hxp]
    simp_rw [hFactorP, ← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    dsimp [T, BertrandOddPrimePair.toPrimeTriple, primeSubgroupTile]
    have hRangeTwo : Finset.range 2 = {0, 1} := rfl
    rw [hRangeTwo, Finset.image_insert, Finset.image_singleton,
      Finset.sum_pair (by decide : ((2 * 0 : ℕ) : ZMod 4) ≠ ((2 * 1 : ℕ) : ZMod 4))]
    have hv0 : (((2 * 0 : ℕ) : ZMod 4)).val = 0 := rfl
    have hv2 : (((2 * 1 : ℕ) : ZMod 4)).val = 2 := rfl
    rw [hv0, hv2]
    push_cast
    ring_nf
  rw [hFirstBranch, hSecondBranch]
  ring

/-- **Universal Non-Tiling Theorem (`bertrandLonelyTile_not_isCyclicTile`)**:
For every odd prime pair `3 ≤ q < r < 2 * q`, `bertrandLonelyTile P ⊂ ZMod (8 q² r²)` does
**not** tile `ZMod (8 q² r²)` by translation. -/
theorem bertrandLonelyTile_not_isCyclicTile (P : BertrandOddPrimePair) :
    ¬ IsCyclicTile (bertrandModulus P) (bertrandLonelyTile P) := by
  rintro ⟨complement, hTile⟩
  -- Compute `complement.card = 2 * P.q * P.r` from `|A| * |B| = 8 q² r²`:
  have hCardProd : (bertrandLonelyTile P).card * complement.card = 8 * P.q ^ 2 * P.r ^ 2 :=
    hTile.1.trans (bertrandModulus_eq P)
  rw [card_bertrandLonelyTile] at hCardProd
  have hFactorPos : 0 < 4 * P.q * P.r := by
    have := P.hq.pos; have := P.hr.pos; positivity
  have hCardComp : complement.card = 2 * P.q * P.r := by
    nlinarith
  -- Evaluate `∑ mult ∈ range 8, (1 + cyclicPhase 8 mult) * cyclicSetFourier N B (mult * octStep P)`:
  have hFourTerm : ∀ mult ∈ Finset.range 8,
      (1 + cyclicPhase 8 (mult : ℤ)) *
        cyclicSetFourier (bertrandModulus P) complement
          (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) =
      if mult = 0 then ((4 * P.q * P.r : ℕ) : ℂ) else 0 := by
    intro mult hMult
    rw [Finset.mem_range] at hMult
    by_cases hZero : mult = 0
    · subst hZero
      simp [cyclicSetFourier_zero, hCardComp]
      ring
    · by_cases hFour : mult = 4
      · subst hFour
        have hKill : (1 : ℂ) + cyclicPhase 8 ((4 : ℕ) : ℤ) = 0 := by
          change (1 : ℂ) + cyclicPhase 8 4 = 0
          rw [cyclicPhase_eight_four]; ring
        rw [hKill, zero_mul]
        simp
      · have hPos : 0 < mult := Nat.pos_of_ne_zero hZero
        have hFreqNe : ((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P ≠ 0 :=
          mul_octStep_ne_zero P hPos hMult
        have hFourANe :
            cyclicSetFourier (bertrandModulus P) (bertrandLonelyTile P)
              (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) ≠ 0 := by
          rw [cyclicSetFourier_bertrandLonelyTile_octStep P hMult]
          exact mul_ne_zero
            (Nat.cast_ne_zero.mpr (mul_ne_zero P.hq.ne_zero P.hr.ne_zero))
            (octResidueSum_ne_zero hMult hZero hFour)
        have hProdZero := hTile.fourier_mul_eq_zero hFreqNe
        have hFourBZero :
            cyclicSetFourier (bertrandModulus P) complement
              (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) = 0 :=
          (mul_eq_zero.mp hProdZero).resolve_left hFourANe
        simp [hZero, hFourBZero]
  have hSumLHS :
      (∑ mult ∈ Finset.range 8,
        (1 + cyclicPhase 8 (mult : ℤ)) *
          cyclicSetFourier (bertrandModulus P) complement
            (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)) =
      ((4 * P.q * P.r : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hFourTerm]
    simp
  -- Swap sums to count `b ∈ complement` with `b.val % 8 ∈ {0, 1}`:
  let countZero : ℕ := (complement.filter (fun b => (b.val : ZMod 8) = 0)).card
  let countOne : ℕ := (complement.filter (fun b => (b.val : ZMod 8) - 1 = 0)).card
  have hSumRHS :
      (∑ mult ∈ Finset.range 8,
        (1 + cyclicPhase 8 (mult : ℤ)) *
          cyclicSetFourier (bertrandModulus P) complement
            (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P)) =
      ((8 * (countZero + countOne) : ℕ) : ℂ) := by
    unfold cyclicSetFourier
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hPerElem : ∀ b ∈ complement,
        (∑ mult ∈ Finset.range 8,
          (1 + cyclicPhase 8 (mult : ℤ)) *
            cyclicChar (bertrandModulus P)
              (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) b) =
        (if (b.val : ZMod 8) = 0 then (8 : ℂ) else 0) +
          (if (b.val : ZMod 8) - 1 = 0 then (8 : ℂ) else 0) := by
      intro b _
      have hTermEq : ∀ mult ∈ Finset.range 8,
          (1 + cyclicPhase 8 (mult : ℤ)) *
            cyclicChar (bertrandModulus P)
              (((mult : ℕ) : ZMod (bertrandModulus P)) * octStep P) b =
          cyclicChar 8 (b.val : ZMod 8) (mult : ZMod 8) +
            cyclicChar 8 ((b.val : ZMod 8) - 1) (mult : ZMod 8) := by
        intro mult hMult
        rw [Finset.mem_range] at hMult
        rw [cyclicChar_octFreq_right P hMult b, add_mul, one_mul]
        congr 1
        · unfold cyclicChar
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hMult]
          apply cyclicPhase_congr_mod
          rw [Int.modEq_iff_dvd]
          have hDiv := Nat.mod_add_div b.val 8
          have hDivZ : ((b.val % 8 : ℕ) : ℤ) + 8 * ((b.val / 8 : ℕ) : ℤ) = (b.val : ℤ) := by
            exact_mod_cast hDiv
          exact ⟨((b.val / 8 : ℕ) : ℤ) * (mult : ℤ),
            by push_cast at hDivZ ⊢; linear_combination -(mult : ℤ) * hDivZ⟩
        · rw [← cyclicPhase_add]
          unfold cyclicChar
          rw [ZMod.val_natCast_of_lt hMult]
          apply cyclicPhase_congr_mod
          have hSubCast :
              ((((b.val : ZMod 8) - 1).val : ℤ) : ZMod 8) =
                (((b.val : ℤ) - 1 : ℤ) : ZMod 8) := by
            rw [Int.cast_sub]; simp
          rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mp hSubCast with ⟨c, hc⟩
          rw [Int.modEq_iff_dvd]
          exact ⟨(mult : ℤ) * c, by push_cast at hc ⊢; linear_combination (mult : ℤ) * hc⟩
      rw [Finset.sum_congr rfl hTermEq, Finset.sum_add_distrib,
        sum_range_eight_cyclicChar, sum_range_eight_cyclicChar]
    rw [Finset.sum_congr rfl hPerElem, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    dsimp [countZero, countOne]
    push_cast; ring
  have hNatEq : 8 * (countZero + countOne) = 4 * P.q * P.r :=
    Nat.cast_injective (R := ℂ) (hSumRHS.symm.trans hSumLHS)
  have hOddProd : (P.q * P.r) % 2 = 1 := by
    rw [Nat.mul_mod, P.q_mod_two, P.r_mod_two]
  have hMulAssoc : 4 * P.q * P.r = 4 * (P.q * P.r) := by ring
  rw [hMulAssoc] at hNatEq
  omega

/-- **Main Structural Theorem (`bertrandLonelyTile_isLonelyPdTile`)**:
For every odd prime pair `3 ≤ q < r < 2 * q`, `bertrandLonelyTile P` is a cyclic lonely
positive-definite tile in `ZMod (8 q² r²)` of cardinality `4 q r`. -/
theorem bertrandLonelyTile_isLonelyPdTile (P : BertrandOddPrimePair) :
    IsLonelyPdTile (bertrandModulus P) (bertrandLonelyTile P) :=
  ⟨bertrandLonelyTile_isPdWeakTile P,
    bertrandLonelyTile_not_isCyclicTile P,
    bertrandLonelyTile_not_isCyclicSpectral P⟩

/-! ## Section 5: Infinite Family via Bertrand's Postulate and `ZMod 1800` Record -/

/-- By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), every prime `q ≥ 3` initiates
a valid `BertrandOddPrimePair` `(q, r)` with `q < r < 2 * q`. -/
theorem exists_bertrandOddPrimePair_of_prime {q : ℕ} (hq : Nat.Prime q) (hThreeLe : 3 ≤ q) :
    ∃ P : BertrandOddPrimePair, P.q = q := by
  rcases Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero with ⟨r, hr, hLt, hLe⟩
  have hNeDouble : r ≠ 2 * q := by
    intro hEq
    rw [hEq] at hr
    rcases (Nat.dvd_prime hr).mp ⟨q, rfl⟩ with hTwoOne | hTwoEq
    · omega
    · omega
  exact ⟨{
    q := q
    r := r
    hq := hq
    hr := hr
    hThreeLe := hThreeLe
    hLt := hLt
    hLtDouble := Nat.lt_of_le_of_ne hLe hNeDouble
  }, rfl⟩

/-- **Infinite Family of Cyclic Lonely PD-Tiles**:
There exist cyclic lonely positive-definite tiles of arbitrarily large cardinality in cyclic
groups of arbitrarily large order. -/
theorem infinite_lonelyPdTiles :
    ∀ bound : ℕ, ∃ modulus : ℕ, ∃ _ : NeZero modulus,
      ∃ tile : Finset (ZMod modulus),
        bound < modulus ∧ bound < tile.card ∧ IsLonelyPdTile modulus tile := by
  intro bound
  rcases Nat.exists_infinite_primes (max 3 (bound + 1)) with ⟨q, hGe, hq⟩
  have hThreeLe : 3 ≤ q := le_trans (le_max_left 3 (bound + 1)) hGe
  have hGtBound : bound < q := Nat.lt_of_succ_le (le_trans (le_max_right 3 (bound + 1)) hGe)
  rcases exists_bertrandOddPrimePair_of_prime hq hThreeLe with ⟨P, rfl⟩
  refine ⟨bertrandModulus P, inferInstance, bertrandLonelyTile P, ?_, ?_,
    bertrandLonelyTile_isLonelyPdTile P⟩
  · rw [bertrandModulus_eq]
    have hqPos := P.hq.pos
    have hrPos := P.hr.pos
    have hqSq : P.q ≤ P.q ^ 2 := by nlinarith
    have hrSq : 1 ≤ P.r ^ 2 := by nlinarith
    nlinarith
  · rw [card_bertrandLonelyTile]
    have hrLt := P.hLt
    nlinarith

/-- Minimal Bertrand odd-prime pair `(q, r) = (3, 5)`, giving `ZMod 1800` and size `60`. -/
def minimalBertrandPair : BertrandOddPrimePair where
  q := 3
  r := 5
  hq := by decide
  hr := by decide
  hThreeLe := by decide
  hLt := by decide
  hLtDouble := by decide

theorem bertrandModulus_minimalBertrandPair :
    bertrandModulus minimalBertrandPair = 1800 := by
  rw [bertrandModulus_eq]
  rfl

theorem card_minimalBertrandLonelyTile :
    (bertrandLonelyTile minimalBertrandPair).card = 60 := by
  rw [card_bertrandLonelyTile]
  rfl

/-- Pullagurla's `60`-element subset `2 · A₁ ∪ (2 · A₂ + 1) ⊆ ZMod 1800`
(`bertrandModulus minimalBertrandPair` is definitionally `1800`). -/
def pullagurlaCyclicTile : Finset (ZMod 1800) :=
  bertrandLonelyTile minimalBertrandPair

theorem card_pullagurlaCyclicTile : pullagurlaCyclicTile.card = 60 :=
  card_minimalBertrandLonelyTile

/-- **Resolution of Pullagurla's `ZMod 1800` Spectrality Question & `180×` Cyclic Record**:
`pullagurlaCyclicTile ⊂ ZMod 1800` (`|A₀| = 60`) is a positive-definite weak tile that neither
tiles `ZMod 1800` nor admits any spectrum in `ZMod 1800`, improving Fan–Kiss's cyclic lonely
pd-tile record (`10,800` elements in `ZMod 324,000`) by an exact factor of `180` in both set
cardinality and ambient group order. -/
theorem pullagurlaCyclicTile_isLonelyPdTile :
    IsLonelyPdTile 1800 pullagurlaCyclicTile ∧
      pullagurlaCyclicTile.card = 60 ∧
      180 * pullagurlaCyclicTile.card = 10800 ∧
      180 * 1800 = 324000 := by
  refine ⟨bertrandLonelyTile_isLonelyPdTile minimalBertrandPair,
    card_pullagurlaCyclicTile, ?_, by norm_num⟩
  rw [card_pullagurlaCyclicTile]

end FugledeLonelyPdTiles
