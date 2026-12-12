import TruthMines.LychrelPalindromeBarriers.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

set_option autoImplicit false

/-!
# Unconditional Lychrel Numbers in Base 2 (Sprague–Sutcliffe Theorem)

Proves unconditionally that `22` (`10110₂`) and the infinite family
`spragueNum k` (`10 · 1^k · 01 · 0^k` in binary, for all `k ≥ 2`) are Lychrel numbers
in base `2`, via an exact 4-step periodic state-machine invariant on binary digit lists.
-/

namespace TruthMines.LychrelPalindromeBarriers

/-- State 0 (LSB-first): `0^k ++ [1, 0] ++ 1^k ++ [0, 1]`. -/
def stateZeroDigits (k : ℕ) : List ℕ :=
  List.replicate k 0 ++ [1, 0] ++ List.replicate k 1 ++ [0, 1]

/-- State 1 (LSB-first, `k ≥ 2`): `[1, 0] ++ 1^(k-2) ++ [0, 0, 0, 1] ++ 0^(k-2) ++ [1, 1]`. -/
def stateOneDigits (k : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate (k - 2) 1 ++ [0, 0, 0, 1] ++ List.replicate (k - 2) 0 ++ [1, 1]

/-- State 2 (LSB-first): `0^(k+1) ++ [1, 0] ++ 1^k ++ [0, 1]`. -/
def stateTwoDigits (k : ℕ) : List ℕ :=
  List.replicate (k + 1) 0 ++ [1, 0] ++ List.replicate k 1 ++ [0, 1]

/-- State 3 (LSB-first, `k ≥ 1`): `[1, 0] ++ 1^(k-1) ++ [0, 1] ++ 0^k ++ [1, 1]`. -/
def stateThreeDigits (k : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate (k - 1) 1 ++ [0, 1] ++ List.replicate k 0 ++ [1, 1]

def spragueNum (k : ℕ) : ℕ := fromDigitsLSB 2 (stateZeroDigits k)
def spragueStateOne (k : ℕ) : ℕ := fromDigitsLSB 2 (stateOneDigits k)
def spragueStateTwo (k : ℕ) : ℕ := fromDigitsLSB 2 (stateTwoDigits k)
def spragueStateThree (k : ℕ) : ℕ := fromDigitsLSB 2 (stateThreeDigits k)

private theorem digits_of_valid_msb_one (ds : List ℕ)
    (hdig : ∀ d ∈ ds, d < 2) (hne : ds ≠ []) (hlast : ds.getLast hne ≠ 0) :
    Nat.digits 2 (fromDigitsLSB 2 ds) = ds := by
  rw [fromDigitsLSB_eq_ofDigits]
  exact Nat.digits_ofDigits 2 (by omega) ds hdig (fun _ => hlast)

theorem stateZeroDigits_valid (k : ℕ) : ∀ d ∈ stateZeroDigits k, d < 2 := by
  intro d hd
  simp only [stateZeroDigits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with ((⟨_, rfl⟩ | (rfl | rfl)) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega

theorem stateOneDigits_valid (k : ℕ) : ∀ d ∈ stateOneDigits k, d < 2 := by
  intro d hd
  simp only [stateOneDigits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with ((((rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl | rfl | rfl)) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega

theorem stateTwoDigits_valid (k : ℕ) : ∀ d ∈ stateTwoDigits k, d < 2 := by
  intro d hd
  simp only [stateTwoDigits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with ((⟨_, rfl⟩ | (rfl | rfl)) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega

theorem stateThreeDigits_valid (k : ℕ) : ∀ d ∈ stateThreeDigits k, d < 2 := by
  intro d hd
  simp only [stateThreeDigits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with ((((rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl)) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega

theorem digits_spragueNum (k : ℕ) : Nat.digits 2 (spragueNum k) = stateZeroDigits k := by
  unfold spragueNum
  apply digits_of_valid_msb_one (stateZeroDigits k) (stateZeroDigits_valid k)
  · simp [stateZeroDigits]
  · simp [stateZeroDigits]

theorem digits_spragueStateOne (k : ℕ) : Nat.digits 2 (spragueStateOne k) = stateOneDigits k := by
  unfold spragueStateOne
  apply digits_of_valid_msb_one (stateOneDigits k) (stateOneDigits_valid k)
  · simp [stateOneDigits]
  · simp [stateOneDigits]

theorem digits_spragueStateTwo (k : ℕ) : Nat.digits 2 (spragueStateTwo k) = stateTwoDigits k := by
  unfold spragueStateTwo
  apply digits_of_valid_msb_one (stateTwoDigits k) (stateTwoDigits_valid k)
  · simp [stateTwoDigits]
  · simp [stateTwoDigits]

theorem digits_spragueStateThree (k : ℕ) : Nat.digits 2 (spragueStateThree k) = stateThreeDigits k := by
  unfold spragueStateThree
  apply digits_of_valid_msb_one (stateThreeDigits k) (stateThreeDigits_valid k)
  · simp [stateThreeDigits]
  · simp [stateThreeDigits]

private theorem z_pow_two_sub_two (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℤ) ^ (k - 2) * 4 = (2 : ℤ) ^ k := by
  have h1 : (4 : ℤ) = 2 ^ 2 := by norm_num
  rw [h1, ← pow_add, Nat.sub_add_cancel hk]

private theorem z_pow_two_sub_one (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (k - 1) * 2 = (2 : ℤ) ^ k := by
  rw [← pow_succ, Nat.sub_add_cancel hk]

private theorem spragueNum_int (k : ℕ) :
    (spragueNum k : ℤ) = 12 * (2 : ℤ) ^ (2 * k) - 3 * (2 : ℤ) ^ k := by
  unfold spragueNum stateZeroDigits
  simp only [fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  zify [h1]
  rw [show k + (0 + 1 + 1) = k + 2 by omega, show k + 2 + k = 2 * k + 2 by omega,
    pow_add, pow_add]
  ring

private theorem spragueNum_rev_int (k : ℕ) :
    (digitReverse 2 (spragueNum k) : ℤ) = 12 * (2 : ℤ) ^ k - 3 := by
  unfold digitReverse
  rw [digits_spragueNum, ← fromDigitsLSB_eq_ofDigits]
  simp only [stateZeroDigits, List.reverse_append, List.reverse_replicate,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_replicate, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  zify [h1]
  ring

private theorem spragueStateOne_int (k : ℕ) (hk : 2 ≤ k) :
    (spragueStateOne k : ℤ) = 12 * (2 : ℤ) ^ (2 * k) + 9 * (2 : ℤ) ^ k - 3 := by
  unfold spragueStateOne stateOneDigits
  simp only [fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow (k - 2) 2 (by omega)
  zify [h1]
  rw [show 0 + 1 + 1 + (k - 2) = k by omega,
    show k + (0 + 1 + 1 + 1 + 1) = k + 4 by omega,
    show k + 4 + (k - 2) = 2 * k + 2 by omega,
    pow_add, pow_add]
  have hz := z_pow_two_sub_two k hk
  calc (1 : ℤ) + 2 * (0 + 2 * 0) + 2 ^ 0 * 2 ^ 1 * (2 ^ 0 * 2 ^ 1) * (2 ^ (k - 2) - 1) +
        2 ^ k * (0 + 2 * (0 + 2 * (0 + 2 * (1 + 2 * 0)))) + 2 ^ (k + 4) * 0 +
        2 ^ (2 * k + 2) * (1 + 2 * (1 + 2 * 0))
      = 1 + 4 * 2 ^ (k - 2) - 4 + 8 * 2 ^ k + 12 * 2 ^ (2 * k) := by
          rw [pow_add]; ring
    _ = 12 * 2 ^ (2 * k) + 9 * 2 ^ k - 3 := by
        rw [show 4 * (2 : ℤ) ^ (k - 2) = 2 ^ (k - 2) * 4 by ring, hz]; ring

private theorem spragueStateOne_rev_int (k : ℕ) (hk : 2 ≤ k) :
    (digitReverse 2 (spragueStateOne k) : ℤ) = 12 * (2 : ℤ) ^ (2 * k) - 15 * (2 : ℤ) ^ k + 3 := by
  unfold digitReverse
  rw [digits_spragueStateOne, ← fromDigitsLSB_eq_ofDigits]
  simp only [stateOneDigits, List.reverse_append, List.reverse_replicate,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow (k - 2) 2 (by omega)
  zify [h1]
  have hz := z_pow_two_sub_two k hk
  have hpA : (2 : ℤ) ^ (k - 2 + (k - 2 + 1 + 1 + 1 + 1)) = 16 * (2 : ℤ) ^ (k - 2) * (2 : ℤ) ^ (k - 2) := by
    rw [show k - 2 + (k - 2 + 1 + 1 + 1 + 1) = (k - 2) + (k - 2) + 4 by omega, pow_add, pow_add]; ring
  have hpB : (2 : ℤ) ^ (k - 2 + (k - 2 + 1 + 1 + 1 + 1) + (0 + 1)) = 32 * (2 : ℤ) ^ (k - 2) * (2 : ℤ) ^ (k - 2) := by
    rw [show k - 2 + (k - 2 + 1 + 1 + 1 + 1) + (0 + 1) = (k - 2) + (k - 2) + 5 by omega, pow_add, pow_add]; ring
  rw [hpA, hpB]
  have h2k : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by rw [two_mul, pow_add]
  have h4k : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 2) * 4 := hz.symm
  rw [h2k, h4k]
  ring

private theorem spragueStateTwo_int (k : ℕ) :
    (spragueStateTwo k : ℤ) = 24 * (2 : ℤ) ^ (2 * k) - 6 * (2 : ℤ) ^ k := by
  unfold spragueStateTwo stateTwoDigits
  simp only [fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  zify [h1]
  rw [show k + 1 + (0 + 1 + 1) = k + 3 by omega, show k + 3 + k = 2 * k + 3 by omega,
    pow_add, pow_add]
  ring

private theorem spragueStateTwo_rev_int (k : ℕ) :
    (digitReverse 2 (spragueStateTwo k) : ℤ) = 12 * (2 : ℤ) ^ k - 3 := by
  unfold digitReverse
  rw [digits_spragueStateTwo, ← fromDigitsLSB_eq_ofDigits]
  simp only [stateTwoDigits, List.reverse_append, List.reverse_replicate,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_replicate, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  zify [h1]
  ring

private theorem spragueStateThree_int (k : ℕ) (hk : 1 ≤ k) :
    (spragueStateThree k : ℤ) = 24 * (2 : ℤ) ^ (2 * k) + 6 * (2 : ℤ) ^ k - 3 := by
  unfold spragueStateThree stateThreeDigits
  simp only [fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by omega)
  zify [h1]
  rw [show 0 + 1 + 1 + (k - 1) = k + 1 by omega,
    show k + 1 + (0 + 1 + 1) = k + 3 by omega,
    show k + 3 + k = 2 * k + 3 by omega,
    pow_add, pow_add]
  have hz := z_pow_two_sub_one k hk
  calc (1 : ℤ) + 2 * (0 + 2 * 0) + 2 ^ 0 * 2 ^ 1 * (2 ^ 0 * 2 ^ 1) * (2 ^ (k - 1) - 1) +
        2 ^ (k + 1) * (0 + 2 * (1 + 2 * 0)) + 2 ^ (k + 3) * 0 +
        2 ^ (2 * k + 3) * (1 + 2 * (1 + 2 * 0))
      = 1 + 2 * (2 ^ (k - 1) * 2) - 4 + 4 * 2 ^ k + 24 * 2 ^ (2 * k) := by
        rw [pow_add, pow_add]; ring
    _ = 24 * 2 ^ (2 * k) + 6 * 2 ^ k - 3 := by rw [hz]; ring

private theorem spragueStateThree_rev_int (k : ℕ) (hk : 1 ≤ k) :
    (digitReverse 2 (spragueStateThree k) : ℤ) = 24 * (2 : ℤ) ^ (2 * k) - 12 * (2 : ℤ) ^ k + 3 := by
  unfold digitReverse
  rw [digits_spragueStateThree, ← fromDigitsLSB_eq_ofDigits]
  simp only [stateThreeDigits, List.reverse_append, List.reverse_replicate,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    fromDigitsLSB_append, fromDigitsLSB_replicate_zero, fromDigitsLSB_replicate_one,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, fromDigitsLSB]
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by omega)
  zify [h1]
  have hz := z_pow_two_sub_one k hk
  have hpA : (2 : ℤ) ^ (k + (k - 1 + 1 + 1)) = 4 * (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (k - 1) * 2 := by
    rw [show k + (k - 1 + 1 + 1) = (k - 1) + (k - 1) + 3 by omega, pow_add, pow_add]; ring
  have hpB : (2 : ℤ) ^ (k + (k - 1 + 1 + 1) + (0 + 1)) = 8 * (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (k - 1) * 2 := by
    rw [show k + (k - 1 + 1 + 1) + (0 + 1) = (k - 1) + (k - 1) + 4 by omega, pow_add, pow_add]; ring
  rw [hpA, hpB]
  have h2k : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by rw [two_mul, pow_add]
  have h2k1 : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1) * 2 := hz.symm
  rw [h2k, h2k1]
  ring

theorem step_zero_to_one (k : ℕ) (hk : 2 ≤ k) :
    reverseAdd 2 (spragueNum k) = spragueStateOne k := by
  unfold reverseAdd
  zify
  rw [spragueNum_int, spragueNum_rev_int, spragueStateOne_int k hk]
  ring

theorem step_one_to_two (k : ℕ) (hk : 2 ≤ k) :
    reverseAdd 2 (spragueStateOne k) = spragueStateTwo k := by
  unfold reverseAdd
  zify
  rw [spragueStateOne_int k hk, spragueStateOne_rev_int k hk, spragueStateTwo_int]
  ring

theorem step_two_to_three (k : ℕ) (hk : 1 ≤ k) :
    reverseAdd 2 (spragueStateTwo k) = spragueStateThree k := by
  unfold reverseAdd
  zify
  rw [spragueStateTwo_int, spragueStateTwo_rev_int, spragueStateThree_int k hk]
  ring

theorem step_three_to_next (k : ℕ) (hk : 1 ≤ k) :
    reverseAdd 2 (spragueStateThree k) = spragueNum (k + 1) := by
  unfold reverseAdd
  zify
  rw [spragueStateThree_int k hk, spragueStateThree_rev_int k hk, spragueNum_int (k + 1)]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_add]
  ring

theorem not_pal_zero (k : ℕ) (hk : 1 ≤ k) : ¬IsPalindrome 2 (spragueNum k) := by
  unfold IsPalindrome
  rw [digits_spragueNum]
  intro h
  have hhead := congrArg List.head? h
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  rw [show 1 + m = m + 1 by omega] at hhead
  simp [stateZeroDigits, List.reverse_append, List.replicate_succ] at hhead

theorem not_pal_one (k : ℕ) (hk : 2 ≤ k) : ¬IsPalindrome 2 (spragueStateOne k) := by
  unfold IsPalindrome
  rw [digits_spragueStateOne]
  intro h
  have hget : (stateOneDigits k).reverse[1]? = (stateOneDigits k)[1]? := congrArg (·[1]?) h
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  simp [stateOneDigits, List.reverse_append] at hget

theorem not_pal_two (k : ℕ) : ¬IsPalindrome 2 (spragueStateTwo k) := by
  unfold IsPalindrome
  rw [digits_spragueStateTwo]
  intro h
  have hhead := congrArg List.head? h
  simp [stateTwoDigits, List.reverse_append, List.replicate_succ] at hhead

theorem not_pal_three (k : ℕ) (hk : 1 ≤ k) : ¬IsPalindrome 2 (spragueStateThree k) := by
  unfold IsPalindrome
  rw [digits_spragueStateThree]
  intro h
  have hget : (stateThreeDigits k).reverse[1]? = (stateThreeDigits k)[1]? := congrArg (·[1]?) h
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  simp [stateThreeDigits, List.reverse_append] at hget

/-- For every `k ≥ 2`, `lychrelOrbit 2 (spragueNum k) (4 * q + r)` cycles through the 4
non-palindromic states at `k + q`. -/
theorem sprague_orbit_nonpal (q : ℕ) :
    ∀ (k : ℕ), 2 ≤ k → ∀ r < 4, ¬IsPalindrome 2 (lychrelOrbit 2 (spragueNum k) (4 * q + r)) := by
  induction q with
  | zero =>
      intro k hk r hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · simpa [lychrelOrbit] using not_pal_zero k (by omega)
      · simpa [lychrelOrbit, step_zero_to_one k hk] using not_pal_one k hk
      · simpa [lychrelOrbit, step_zero_to_one k hk, step_one_to_two k hk] using not_pal_two k
      · simpa [lychrelOrbit, step_zero_to_one k hk, step_one_to_two k hk,
          step_two_to_three k (by omega)] using not_pal_three k (by omega)
  | succ q ih =>
      intro k hk r hr
      have hfour : lychrelOrbit 2 (spragueNum k) 4 = spragueNum (k + 1) := by
        simp only [lychrelOrbit, step_zero_to_one k hk, step_one_to_two k hk,
          step_two_to_three k (by omega), step_three_to_next k (by omega)]
      rw [show 4 * (q + 1) + r = 4 + (4 * q + r) by omega, lychrelOrbit_add, hfour]
      exact ih (k + 1) (by omega) r hr

/-- Every `spragueNum k` (`k ≥ 2`) is an unconditional base-2 Lychrel number. -/
theorem isLychrel_spragueNum (k : ℕ) (hk : 2 ≤ k) : IsLychrel 2 (spragueNum k) := by
  intro m
  have hdiv : 4 * ((m + 1) / 4) + (m + 1) % 4 = m + 1 := Nat.div_add_mod (m + 1) 4
  rw [← hdiv]
  exact sprague_orbit_nonpal ((m + 1) / 4) k hk ((m + 1) % 4) (Nat.mod_lt _ (by omega))

/-- Unconditional base-2 Lychrel theorem for `22` (`10110₂`). -/
theorem isLychrel_twenty_two : IsLychrel 2 22 := by
  have horb : lychrelOrbit 2 22 4 = spragueNum 2 := by decide
  apply isLychrel_of_orbit 2 22 4
  · rw [horb]
    exact isLychrel_spragueNum 2 (by omega)
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      · unfold IsPalindrome; decide

end TruthMines.LychrelPalindromeBarriers
