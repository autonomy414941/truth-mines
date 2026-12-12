import Mathlib.Data.Nat.Choose.Basic
import TruthMines.HadamardMaximalDeterminant.BicirculantCertificate
import TruthMines.HadamardMaximalDeterminant.TypeIRationalGram

/-!
# Sign matrices at exceptional even orders

In each case neither 2n − 2 nor t = (n − 2)/4 is a sum of two squares.
The latter condition excludes the Type I Gram pattern even over ℚ.
For the eight orders above 120, each pair of masks gives a sign matrix attaining the
stated determinant. Bit zero specifies the first entry and set bits are
minus signs. The moduli below are cyclotomic polynomial values Φₘ(w),
m = n/2. All their required properties are checked by reduction.
-/

set_option autoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

open BicirculantCertificate

def ehlichWojtas (n : ℕ) : ℕ := (2 * n - 2) * (n - 2) ^ (n / 2 - 1)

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
theorem typeI_exclusions :
    ¬ TypeI.PartialGram 14 ∧ ¬ TypeI.PartialGram 19 ∧ ¬ TypeI.PartialGram 23 :=
  ⟨fun h => noSquares 7 1 2 (by decide) (TypeI.sum_two_squares (by decide) h),
   fun h => noSquares 19 1 1 (by decide) (TypeI.sum_two_squares (by decide) h),
   fun h => noSquares 23 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

/-- Exceed the determinant of an order-n minor of a Hadamard matrix of
order n+2, and twice the d=2 lower bound of Brent, Osborn and Smith
(Theorem 3.6), with the latter denominator cleared. -/
def BeatsBounds (n D : ℕ) : Prop :=
  let h := n - 2
  let den := 2 ^ h
  let num := den + h * h.choose (h / 2)
  2 * (n + 2) ^ (n / 2 - 1) < D ∧
    2 * h ^ (h / 2) * (num ^ 2 - den ^ 2) < D * den ^ 2

-- Evaluating the factorial in the size check requires extra recursion depth.
set_option maxRecDepth 4096
set_option exponentiation.threshold 600

namespace Order134

def firstMask : ℕ := 0x58ae4aed3428cb001
def secondMask : ℕ := 0x16bc0e1999ae10541
def determinant : ℕ :=
  2 ^ 133 * 11 ^ 2 * 50603008385793571 ^ 6

private def modulus : ℕ :=
  (4288 ^ 67 - 1) / (4288 - 1)

theorem exact_determinant :
    (evenBicirculant (signs 67 firstMask) (signs 67 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 4288)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 134 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 916371 * ehlichWojtas 134 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 134 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 134 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 33 :=
  ⟨noSquares 7 1 38 (by decide), fun h =>
    noSquares 3 1 11 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order134

namespace Order142

def firstMask : ℕ := 0x3ab13aa685916d3200
def secondMask : ℕ := 0x3ccb383d1cd4c2940
def determinant : ℕ :=
  2 ^ 141 * 11 ^ 2 * 137 ^ 10 * 471656851 ^ 10

private def modulus : ℕ :=
  (4544 ^ 71 - 1) / (4544 - 1)

theorem exact_determinant :
    (evenBicirculant (signs 71 firstMask) (signs 71 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 4544)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 142 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 895922 * ehlichWojtas 142 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 142 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 142 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 35 :=
  ⟨noSquares 3 1 94 (by decide), fun h =>
    noSquares 7 1 5 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order142

namespace Order190

def firstMask : ℕ := 0x74108bae79a55b0980226271
def secondMask : ℕ := 0x45bb2578176141718b05b581
def determinant : ℕ :=
  2 ^ 189 * 11 ^ 6 * 173 *
    2928175570051370360317996593092811338549406626121098408502900410239254815267 ^ 2

private def modulus : ℕ :=
  ((97280 ^ 95 - 1) * (97280 ^ 1 - 1)) /
    ((97280 ^ 19 - 1) * (97280 ^ 5 - 1))

theorem exact_determinant :
    (evenBicirculant (signs 95 firstMask) (signs 95 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 97280)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 190 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 924561 * ehlichWojtas 190 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 190 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 190 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 47 :=
  ⟨noSquares 3 3 14 (by decide), fun h =>
    noSquares 47 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order190

namespace Order218

def firstMask : ℕ := 0x1899f1f424b117b8491681086550
def secondMask : ℕ := 0x1752639f4e85b003685cbe7192ba
def determinant : ℕ :=
  2 ^ 217 * 3 ^ 54 * 181 * 921120677 ^ 18

private def modulus : ℕ :=
  (13952 ^ 109 - 1) / (13952 - 1)

theorem exact_determinant :
    (evenBicirculant (signs 109 firstMask) (signs 109 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 13952)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 218 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 880923 * ehlichWojtas 218 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 218 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 218 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 54 :=
  ⟨noSquares 7 1 62 (by decide), fun h =>
    noSquares 3 3 2 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order218

namespace Order238

def firstMask : ℕ := 0x6c482940c209ae78b00b716e4da151
def secondMask : ℕ := 0x472a03dca7ce2eafc119349094f9b8
def determinant : ℕ :=
  2 ^ 245 * 3 ^ 2 * 5 ^ 2 * 29 ^ 2 *
    629072485983022789353816183436951954077435354375667978074018288032525736743744277968139092325020347841 ^ 2

private def modulus : ℕ :=
  ((121856 ^ 119 - 1) * (121856 ^ 1 - 1)) /
    ((121856 ^ 17 - 1) * (121856 ^ 7 - 1))

theorem exact_determinant :
    (evenBicirculant (signs 119 firstMask) (signs 119 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 121856)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 238 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 885796 * ehlichWojtas 238 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 238 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 238 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 59 :=
  ⟨noSquares 3 1 158 (by decide), fun h =>
    noSquares 59 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order238

namespace Order254

def firstMask : ℕ := 0x69968738947e5ec096346ee866a8a000
def secondMask : ℕ := 0x6cf4ea21f89c4d12ae81c6b421a61248
def determinant : ℕ :=
  2 ^ 435 * 3 ^ 2 * 5 ^ 2 * 1910961570247 ^ 14

private def modulus : ℕ :=
  (16256 ^ 127 - 1) / (16256 - 1)

theorem exact_determinant :
    (evenBicirculant (signs 127 firstMask) (signs 127 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 16256)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 254 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 906023 * ehlichWojtas 254 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 254 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 254 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 63 :=
  ⟨noSquares 11 1 46 (by decide), fun h =>
    noSquares 7 1 9 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order254

namespace Order310

def firstMask : ℕ := 0x6ca2b844c1872397f48ae0766f464842bc12053
def secondMask : ℕ := 0x5919e46b071ca00ab8902d262fb4f78b05236a9
def determinant : ℕ :=
  2 ^ 319 * 29 ^ 20 * 47 ^ 10 * 293 *
    5741891281387223570972092216475433977996735864161889916589867438451522674054139784553668106629214252688053434077376291403 ^ 2

private def modulus : ℕ :=
  ((317440 ^ 155 - 1) * (317440 ^ 1 - 1)) /
    ((317440 ^ 31 - 1) * (317440 ^ 5 - 1))

theorem exact_determinant :
    (evenBicirculant (signs 155 firstMask) (signs 155 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 317440)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 310 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 900919 * ehlichWojtas 310 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 310 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 310 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 77 :=
  ⟨noSquares 3 1 206 (by decide), fun h =>
    noSquares 7 1 11 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order310

namespace Order414

def firstMask : ℕ := 0x768a82e4118189029b5a2304ad42cb39a4063f2e1e67d03aac91
def secondMask : ℕ := 0x57da2bb03b908386d9fb738ce968de3120449e3eb623f2aba414
def determinant : ℕ :=
  2 ^ 551 * 13 ^ 46 * 37 ^ 46 * 53 ^ 46 * 107 ^ 22 * 421 * 541 ^ 46

private def modulus : ℕ :=
  ((13565952 ^ 207 - 1) * (13565952 ^ 3 - 1)) /
    ((13565952 ^ 69 - 1) * (13565952 ^ 9 - 1))

theorem exact_determinant :
    (evenBicirculant (signs 207 firstMask) (signs 207 secondMask)).det.natAbs = determinant := by
  apply verify (p := modulus) (w := 13565952)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem lower_bound : HadamardMaxDetLowerBound 414 determinant :=
  ⟨_, isSignMatrix_evenBicirculant (isSign firstMask) (isSign secondMask),
    exact_determinant.ge⟩

theorem ratio : 943808 * ehlichWojtas 414 < 1000000 * determinant := by decide

theorem comparisons : BeatsBounds 414 determinant := by
  dsimp only [BeatsBounds]
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

theorem obstructions :
    (¬ ∃ a b : ℕ, 2 * 414 - 2 = a ^ 2 + b ^ 2) ∧ ¬ TypeI.PartialGram 103 :=
  ⟨noSquares 7 1 118 (by decide), fun h =>
    noSquares 103 1 1 (by decide) (TypeI.sum_two_squares (by decide) h)⟩

end Order414

end TruthMines.HadamardMaximalDeterminant
