import Mathlib.Data.Nat.Digits.Defs

set_option autoImplicit false

/-!
# Core Definitions for Reverse-and-Add Dynamics and Lychrel Numbers

Defines base-`b` digit lists (LSB-first, matching `Nat.digits`), the reverse-and-add
map `reverseAdd`, palindromic predicate `IsPalindrome`, iterated orbits `lychrelOrbit`,
and the Lychrel property `IsLychrel` (never reaching a palindrome after at least one step).
-/

namespace TruthMines.LychrelPalindromeBarriers

/-- Evaluates an LSB-first base-`b` digit list to a natural number. -/
def fromDigitsLSB (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + b * fromDigitsLSB b ds

/-- Reverses the base-`b` digits of `n` (LSB-first `Nat.digits b n`) and re-evaluates. -/
def digitReverse (b n : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits b n).reverse

/-- One step of the reverse-and-add (`196`-algorithm) map in base `b`: `n + rev_b(n)`. -/
def reverseAdd (b n : ℕ) : ℕ :=
  n + digitReverse b n

/-- `n` is a base-`b` palindrome iff its digit list equals its reversal. -/
def IsPalindrome (b n : ℕ) : Prop :=
  (Nat.digits b n).reverse = Nat.digits b n

/-- `k`-th iterate of `reverseAdd b` starting at `n`. -/
def lychrelOrbit (b n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => reverseAdd b (lychrelOrbit b n k)

/-- `n` is a base-`b` Lychrel number if no positive iterate `lychrelOrbit b n (k + 1)`
is a base-`b` palindrome. -/
def IsLychrel (b n : ℕ) : Prop :=
  ∀ k : ℕ, ¬IsPalindrome b (lychrelOrbit b n (k + 1))

theorem lychrelOrbit_add (b n k m : ℕ) :
    lychrelOrbit b n (k + m) = lychrelOrbit b (lychrelOrbit b n k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change reverseAdd b (lychrelOrbit b n (k + m)) = reverseAdd b (lychrelOrbit b (lychrelOrbit b n k) m)
      rw [ih]

theorem isLychrel_of_orbit (b n k : ℕ) (hk : IsLychrel b (lychrelOrbit b n k))
    (hinit : ∀ j : ℕ, j < k → ¬IsPalindrome b (lychrelOrbit b n (j + 1))) :
    IsLychrel b n := by
  intro m
  by_cases hm : m + 1 ≤ k
  · exact hinit m hm
  · have hge : k ≤ m + 1 := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
    cases t with
    | zero =>
        simp only [Nat.add_zero] at ht
        -- Need m + 1 = k; if k = 0 then contradiction with hm, else use hinit
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact absurd (Nat.le_add_left 1 m) (by omega)
        · exact hinit m (by omega)
    | succ t' =>
        rw [ht, lychrelOrbit_add]
        exact hk t'

theorem fromDigitsLSB_eq_ofDigits (b : ℕ) (ds : List ℕ) :
    fromDigitsLSB b ds = Nat.ofDigits b ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [fromDigitsLSB, Nat.ofDigits, ih]

theorem fromDigitsLSB_append (b : ℕ) (xs ys : List ℕ) :
    fromDigitsLSB b (xs ++ ys) = fromDigitsLSB b xs + b ^ xs.length * fromDigitsLSB b ys := by
  induction xs with
  | nil => simp [fromDigitsLSB]
  | cons x xs ih =>
      simp only [List.cons_append, fromDigitsLSB, List.length_cons, pow_succ', ih]
      ring

theorem fromDigitsLSB_replicate_zero (b k : ℕ) :
    fromDigitsLSB b (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, fromDigitsLSB, ih]

theorem fromDigitsLSB_replicate_one (k : ℕ) :
    fromDigitsLSB 2 (List.replicate k 1) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, fromDigitsLSB, ih]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega

end TruthMines.LychrelPalindromeBarriers
