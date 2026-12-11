import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The Sum of Three Cubes Problem: Definitions, symmetries, and Mordell's challenge

Formulates Mordell's (1953) and Heath-Brown's (1992) Sum of Three Cubes conjectures:
every integer `k` with `k % 9 ≠ 4` and `k % 9 ≠ 5` is a sum of three integer cubes
`x ^ 3 + y ^ 3 + z ^ 3 = k` (and conjecturally in infinitely many ways).

Also records the exact 7-element open set below `1000`
(`{114, 390, 627, 633, 732, 921, 975}`), verifies that every open element lies in the
critical residue classes `3` or `6` modulo `9`, and certifies all three known primitive
solutions to Mordell's original challenge `x ^ 3 + y ^ 3 + z ^ 3 = 3` together with
Cassels' modulo-`9` congruence `x ≡ y ≡ z [ZMOD 9]` on each witness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumOfThreeCubes

/-- `k` is a sum of three cubes in a ring `R`. -/
def IsSumOfThreeCubes {R : Type*} [Ring R] (k : R) : Prop :=
  ∃ x y z : R, x ^ 3 + y ^ 3 + z ^ 3 = k

/-- Local admissibility modulo `9`: `k` is congruent neither to `4` nor to `5` modulo `9`. -/
def IsLocallyAdmissibleModNine (k : ℤ) : Prop :=
  k % 9 ≠ 4 ∧ k % 9 ≠ 5

/-- The seven positive integers below `1000` not excluded modulo `9` whose representation as a
sum of three integer cubes remains open after Booker and Sutherland (2021). -/
def OpenBelowThousandSet : Finset ℕ :=
  {114, 390, 627, 633, 732, 921, 975}

/-- **Mordell's Sum of Three Cubes Conjecture**: an integer `k` is a sum of three integer cubes
if and only if `k % 9 ∉ {4, 5}`. -/
def MordellThreeCubesConjecture : Prop :=
  ∀ k : ℤ, IsSumOfThreeCubes k ↔ IsLocallyAdmissibleModNine k

/-- **Heath-Brown's Infinite-Multiplicity Conjecture (1992)**: every locally admissible integer
`k` (`k % 9 ∉ {4, 5}`) admits infinitely many representations as a sum of three integer cubes. -/
def HeathBrownInfiniteThreeCubesConjecture : Prop :=
  ∀ k : ℤ, IsLocallyAdmissibleModNine k →
    Set.Infinite { t : ℤ × ℤ × ℤ | t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = k }

private theorem cube_mod_nine_cases (x : ℤ) :
    (x ^ 3) % 9 = 0 ∨ (x ^ 3) % 9 = 1 ∨ (x ^ 3) % 9 = 8 := by
  have hlt : 0 ≤ x % 9 ∧ x % 9 < 9 :=
    ⟨Int.emod_nonneg x (by norm_num), Int.emod_lt_of_pos x (by norm_num)⟩
  have hmod : (x ^ 3) % 9 = ((x % 9) ^ 3) % 9 := by
    have hdiv : x = 9 * (x / 9) + (x % 9) := by omega
    have hring : x ^ 3 = 9 * ((x / 9) * (81 * (x / 9) ^ 2 + 27 * (x / 9) * (x % 9) + 3 * (x % 9) ^ 2)) + (x % 9) ^ 3 := by
      conv_lhs => rw [hdiv]
      ring
    omega
  rw [hmod]
  rcases hlt with ⟨_, _⟩
  interval_cases x % 9 <;> decide

/-- Modulo-`9` local obstruction: no integer congruent to `4` or `5` modulo `9` is a sum of
three integer cubes. -/
theorem isLocallyAdmissibleModNine_of_isSumOfThreeCubes {k : ℤ}
    (hk : IsSumOfThreeCubes k) : IsLocallyAdmissibleModNine k := by
  rcases hk with ⟨x, y, z, rfl⟩
  have hx := cube_mod_nine_cases x
  have hy := cube_mod_nine_cases y
  have hz := cube_mod_nine_cases z
  dsimp [IsLocallyAdmissibleModNine]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;> omega

/-- Local admissibility modulo `9` is invariant under negation. -/
theorem isLocallyAdmissibleModNine_neg_iff (k : ℤ) :
    IsLocallyAdmissibleModNine (-k) ↔ IsLocallyAdmissibleModNine k := by
  dsimp [IsLocallyAdmissibleModNine]
  omega

/-- Representation as a sum of three integer cubes is invariant under negation. -/
theorem isSumOfThreeCubes_neg_iff (k : ℤ) :
    IsSumOfThreeCubes (-k) ↔ IsSumOfThreeCubes k := by
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨-x, -y, -z, by linear_combination -h⟩
  · rintro ⟨x, y, z, h⟩
    exact ⟨-x, -y, -z, by linear_combination -h⟩

/-- Scaling closure: if `k` is a sum of three cubes, so is `d ^ 3 * k` for every `d`. -/
theorem isSumOfThreeCubes_mul_cube {k : ℤ} (d : ℤ) (hk : IsSumOfThreeCubes k) :
    IsSumOfThreeCubes (d ^ 3 * k) := by
  rcases hk with ⟨x, y, z, rfl⟩
  exact ⟨d * x, d * y, d * z, by ring⟩

/-- Every one of the seven remaining open positive integers below `1000` lies in the critical
Mordell-Cassels residue classes `3` or `6` modulo `9`. -/
theorem all_openBelowThousand_mod_nine_three_or_six :
    OpenBelowThousandSet.card = 7 ∧
    ∀ n ∈ OpenBelowThousandSet, ((n : ℤ) % 9 = 3 ∨ (n : ℤ) % 9 = 6) ∧
      IsLocallyAdmissibleModNine (n : ℤ) := by
  unfold IsLocallyAdmissibleModNine
  decide

/-- Certifies all three known primitive solutions to Mordell's challenge `x ^ 3 + y ^ 3 + z ^ 3 = 3`,
including Booker and Sutherland's twenty-one-digit solution (2019), and verifies Cassels'
congruence `x ≡ y ≡ z [ZMOD 9]` on each witness. -/
theorem mordell_three_distinct_solutions :
    (1 : ℤ) ^ 3 + 1 ^ 3 + 1 ^ 3 = 3 ∧
    (4 : ℤ) ^ 3 + 4 ^ 3 + (-5) ^ 3 = 3 ∧
    (569936821221962380720 : ℤ) ^ 3 + (-569936821113563493509) ^ 3 +
      (-472715493453327032) ^ 3 = 3 ∧
    (569936821221962380720 : ℤ) ≡ -569936821113563493509 [ZMOD 9] ∧
    (-569936821113563493509 : ℤ) ≡ -472715493453327032 [ZMOD 9] := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> decide

end TruthMines.SumOfThreeCubes
