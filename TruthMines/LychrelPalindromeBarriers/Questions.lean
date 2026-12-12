import TruthMines.Frontier
import TruthMines.LychrelPalindromeBarriers.BinaryAndPowerOfTwoLychrel
import TruthMines.LychrelPalindromeBarriers.ModuloBasePlusOneBarrier
import TruthMines.LychrelPalindromeBarriers.TrajectoryAndWorldRecord

/-!
# Named Questions and Frontier for the 196 Problem & Lychrel Numbers

Registers the open base-10 Lychrel conjectures (`196` and existence of any base-10 Lychrel
number) alongside the unconditionally proved theorems in `TruthMines.LychrelPalindromeBarriers`:
- Sprague–Sutcliffe infinite family of binary Lychrel numbers (`isLychrel_spragueNum`, `22`),
- Universal `(b + 1)`-modular invariants for even-length palindromes and reverse-and-add steps,
- Pure-kernel certifications of `89` (`24` steps), `10911` (`55` steps), the world-record delayed
  palindrome `1186060307891929990` (`261` steps, `119` digits), and `196` (`100` non-palindromic
  steps).
-/

set_option autoImplicit false

namespace TruthMines.LychrelPalindromeBarriers

/-! ## Open Frontier Conjectures (Base 10) -/

/-- **The 196 Problem**: `196` is a base-10 Lychrel number (no iterate of reverse-and-add
starting from `196` is ever a base-10 palindrome). -/
@[open_question, search_keys "196 problem" "Lychrel number" "LychrelNumbers.isLychrel10_196" "reverse-and-add"]
def BaseTenOneNinetySixIsLychrel : Prop :=
  IsLychrel 10 196

/-- **Existence of Base-10 Lychrel Numbers**: There exists at least one natural number `n`
that is a base-10 Lychrel number. -/
@[open_question, search_keys "Lychrel number" "LychrelNumbers.no_lychrel_numbers_base10" "196 algorithm"]
def ExistsBaseTenLychrelNumber : Prop :=
  ∃ n : ℕ, IsLychrel 10 n

/-! ## Settled Binary Lychrel, Modular Barrier, and World-Record Theorems -/

/-- **Sprague–Sutcliffe Binary Lychrel Family**: Every `spragueNum k` (`k ≥ 2`) is an
unconditional base-2 Lychrel number. -/
@[open_question, search_keys "Lychrel number" "Sprague 1948" "binary Lychrel" "base 2"]
def SpragueBinaryLychrelTheorem : Prop :=
  ∀ k : ℕ, 2 ≤ k → IsLychrel 2 (spragueNum k)

theorem spragueBinaryLychrelTheorem_proved : SpragueBinaryLychrelTheorem :=
  isLychrel_spragueNum

/-- **Smallest Binary Lychrel Number (`22`)**: `22 = 10110_2` is an unconditional base-2
Lychrel number. -/
@[open_question, search_keys "Lychrel number" "base 2" "22" "binary 196"]
def BinaryTwentyTwoIsLychrel : Prop :=
  IsLychrel 2 22

theorem binaryTwentyTwoIsLychrel_proved : BinaryTwentyTwoIsLychrel :=
  isLychrel_twenty_two

/-- **Universal `(b + 1)`-Divisibility of Even-Length Palindromes**: For every base `b`
(regardless of parity), every base-`b` palindrome with an even number of digits is divisible
by `b + 1`. -/
@[open_question, search_keys "Lychrel number" "divisibility by 11" "palindrome" "base b+1"]
def EvenPalindromeDivisibleByBaseAddOne : Prop :=
  ∀ (b n : ℕ), IsPalindrome b n → Even (Nat.digits b n).length → b + 1 ∣ n

theorem evenPalindromeDivisibleByBaseAddOne_proved : EvenPalindromeDivisibleByBaseAddOne :=
  even_palindrome_dvd_base_add_one

/-- **World-Record Delayed Palindrome (`261` Steps)**: `1,186,060,307,891,929,990` remains
non-palindromic for steps `1 .. 260` and reaches a `119`-digit base-10 palindrome at step `261`. -/
@[open_question, search_keys "delayed palindrome" "261 steps" "1186060307891929990" "Lychrel"]
def WorldRecordDelayedPalindromeTwoSixtyOne : Prop :=
  (∀ j < 260, ¬IsPalindrome 10 (lychrelOrbit 10 1186060307891929990 (j + 1))) ∧
  IsPalindrome 10 (lychrelOrbit 10 1186060307891929990 261) ∧
  (Nat.digits 10 (lychrelOrbit 10 1186060307891929990 261)).length = 119

theorem worldRecordDelayedPalindromeTwoSixtyOne_proved :
    WorldRecordDelayedPalindromeTwoSixtyOne :=
  world_record_delayed_palindrome_two_sixty_one

/-- **`196` Non-Palindromic Prefix (`100` Steps)**: `196` produces no base-10 palindrome
during its first `100` reverse-and-add steps. -/
@[open_question, search_keys "196 problem" "Lychrel" "100 steps" "reverse-and-add"]
def OneNinetySixNonPalHundredSteps : Prop :=
  ∀ j < 100, ¬IsPalindrome 10 (lychrelOrbit 10 196 (j + 1))

theorem oneNinetySixNonPalHundredSteps_proved : OneNinetySixNonPalHundredSteps :=
  one_ninety_six_nonpal_hundred_steps

#frontier

end TruthMines.LychrelPalindromeBarriers
