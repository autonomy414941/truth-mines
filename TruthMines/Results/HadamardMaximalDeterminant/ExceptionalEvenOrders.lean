module

import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import TruthMines.Results.HadamardMaximalDeterminant.BicirculantCertificate
public import TruthMines.Results.HadamardMaximalDeterminant.TypeIRationalGram

/-!
# Sign matrices at exceptional even orders

In each case neither 2n − 2 nor t = (n − 2)/4 is a sum of two squares.
The latter condition excludes the Type I Gram pattern even over ℚ.
For the eight orders above 120, each pair of masks gives a sign matrix attaining the
stated determinant. Bit zero specifies the first entry and set bits are
minus signs. The moduli below are cyclotomic polynomial values Φₘ(w),
m = n/2. All their required properties are checked by reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant

open BicirculantCertificate

private theorem noSquares {n : ℕ} (p k r : ℕ)
    (h : p.Prime ∧ p % 4 = 3 ∧ k % 2 = 1 ∧ ¬ p ∣ r ∧ n = p ^ k * r) :
    ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  obtain ⟨hp, hm, hk, hr, rfl⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have hr' : r ≠ 0 := fun h => hr (h ▸ dvd_zero p)
  have hn := mul_ne_zero (pow_ne_zero k hp.ne_zero) hr'
  have hd : p ∣ p ^ k * r := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  intro hs
  have he := Nat.eq_sq_add_sq_iff.mp hs p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) hm
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hr', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hr, add_zero, Nat.even_iff] at he
  omega

/-- At the three exceptional orders below 100 where Lin and Phoa
reported no Type I design, already the one-border Gram pattern fails. -/
theorem typeI_exclusions_aux :
    ¬ TypeI.PartialGram 14 ∧ ¬ TypeI.PartialGram 19 ∧ ¬ TypeI.PartialGram 23 :=
  ⟨fun h => noSquares 7 1 2 (by decide) (TypeI.sum_two_squares (by decide) h),
   fun h => noSquares 19 1 1 (by decide) (TypeI.sum_two_squares (by decide) h),
   fun h => noSquares 23 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

-- Evaluating the factorial in the size check requires extra recursion depth.
set_option maxRecDepth 4096
set_option exponentiation.threshold 600

namespace Order134

private def modulus : ℕ :=
  (4288 ^ 67 - 1) / (4288 - 1)

theorem exact_determinant_aux :
    (evenBicirculant (signs 67 firstMask) (signs 67 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 4288)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 134 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 916371 * ehlichWojtas 134 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 134 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 134 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 33 :=
  ⟨noSquares 7 1 38 (by decide), fun h =>
    noSquares 3 1 11 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order134

namespace Order142

private def modulus : ℕ :=
  (4544 ^ 71 - 1) / (4544 - 1)

theorem exact_determinant_aux :
    (evenBicirculant (signs 71 firstMask) (signs 71 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 4544)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 142 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 895922 * ehlichWojtas 142 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 142 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 142 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 35 :=
  ⟨noSquares 3 1 94 (by decide), fun h =>
    noSquares 7 1 5 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order142

namespace Order190


private def modulus : ℕ :=
  ((97280 ^ 95 - 1) * (97280 ^ 1 - 1)) /
    ((97280 ^ 19 - 1) * (97280 ^ 5 - 1))

theorem exact_determinant_aux :
    (evenBicirculant (signs 95 firstMask) (signs 95 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 97280)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 190 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 924561 * ehlichWojtas 190 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 190 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 190 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 47 :=
  ⟨noSquares 3 3 14 (by decide), fun h =>
    noSquares 47 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order190

namespace Order218

private def modulus : ℕ :=
  (13952 ^ 109 - 1) / (13952 - 1)

theorem exact_determinant_aux :
    (evenBicirculant (signs 109 firstMask) (signs 109 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 13952)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 218 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 880923 * ehlichWojtas 218 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 218 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 218 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 54 :=
  ⟨noSquares 7 1 62 (by decide), fun h =>
    noSquares 3 3 2 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order218

namespace Order238


private def modulus : ℕ :=
  ((121856 ^ 119 - 1) * (121856 ^ 1 - 1)) /
    ((121856 ^ 17 - 1) * (121856 ^ 7 - 1))

theorem exact_determinant_aux :
    (evenBicirculant (signs 119 firstMask) (signs 119 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 121856)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 238 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 885796 * ehlichWojtas 238 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 238 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 238 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 59 :=
  ⟨noSquares 3 1 158 (by decide), fun h =>
    noSquares 59 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order238

namespace Order254

private def modulus : ℕ :=
  (16256 ^ 127 - 1) / (16256 - 1)

theorem exact_determinant_aux :
    (evenBicirculant (signs 127 firstMask) (signs 127 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 16256)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 254 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 906023 * ehlichWojtas 254 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 254 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 254 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 63 :=
  ⟨noSquares 11 1 46 (by decide), fun h =>
    noSquares 7 1 9 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order254

namespace Order310


private def modulus : ℕ :=
  ((317440 ^ 155 - 1) * (317440 ^ 1 - 1)) /
    ((317440 ^ 31 - 1) * (317440 ^ 5 - 1))

theorem exact_determinant_aux :
    (evenBicirculant (signs 155 firstMask) (signs 155 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 317440)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 310 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 900919 * ehlichWojtas 310 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 310 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 310 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 77 :=
  ⟨noSquares 3 1 206 (by decide), fun h =>
    noSquares 7 1 11 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order310

namespace Order414

private def modulus : ℕ :=
  ((13565952 ^ 207 - 1) * (13565952 ^ 3 - 1)) /
    ((13565952 ^ 69 - 1) * (13565952 ^ 9 - 1))

theorem exact_determinant_aux :
    (evenBicirculant (signs 207 firstMask) (signs 207 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 13565952)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound_aux : HadamardMaxDetLowerBound 414 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant_aux.ge⟩

theorem ratio_aux : 943808 * ehlichWojtas 414 < 1000000 * determinant := by decide

theorem comparisons_aux : BeatsBounds 414 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions_aux :
    (¬ ∃ a b : ℕ, 2 * 414 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 103 :=
  ⟨noSquares 7 1 118 (by decide), fun h =>
    noSquares 103 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order414

end TruthMines.Results.HadamardMaximalDeterminant
