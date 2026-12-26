module

public import TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows

/-!
# Reading a cyclic bit string in bounded space

`join` concatenates a range of words. To check a window or a dilation we
can read just the required portion, starting at an arbitrary bit and
wrapping once if necessary. The full `row` is used only in the proofs.
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenGroupedCharacters

open TruthMines.Core.Combinatorics.VanDerWaerden

variable {b n i a p : Nat} {v : Nat → Nat}

def join (b : Nat) (v : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (v j &&& low b) ||| (join b v (j+1) n <<< b)

theorem bit_join (j : Nat) (hb : 0 < b) (hi : i < n*b) :
    (join b v j n).testBit i = (v (j + i/b)).testBit (i%b) := by
  induction n generalizing i j with
  | zero => simp at hi
  | succ n ih =>
    rw [join, Nat.testBit_or, Nat.testBit_and, bit_low, Nat.testBit_shiftLeft]
    by_cases h : i < b
    · simp [h, Nat.not_le_of_lt h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    rw [Nat.succ_mul] at hi
    have d := Nat.mul_add_div hb 1 (i-b)
    rw [Nat.mul_one, Nat.add_sub_of_le (by omega : b ≤ i)] at d
    simp only [decide_eq_false h, Bool.and_false, Bool.false_or,
      decide_eq_true (Nat.le_of_not_gt h), Bool.true_and]
    rw [ih (j+1) (by omega), d, Nat.add_assoc, ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)]

def extract (b : Nat) (v : Nat → Nat) (a n : Nat) :=
  join b v (a/b) (n+1) >>> (a%b)

theorem bit_extract (hb : 0 < b) (hi : i < n*b) :
    (extract b v a n).testBit i = (v ((a+i)/b)).testBit ((a+i)%b) := by
  have ha := Nat.mod_lt a hb
  have d := Nat.mul_add_div hb (a/b) (a%b+i)
  rw [← Nat.add_assoc, Nat.div_add_mod] at d
  rw [extract, Nat.testBit_shiftRight, bit_join _ hb (by rw [Nat.succ_mul]; omega),
    ← d, Nat.mod_add_mod]

/-- At most one wrap. Do not construct a shift by `p-a` unless needed. -/
def segment (b p : Nat) (v : Nat → Nat) (a n : Nat) :=
  let u := extract b v a n
  if a + n*b ≤ p then u
  else (u &&& low (p-a)) ||| (extract b v 0 n <<< (p-a))

theorem bit_segment (hb : 0 < b) (ha : a < p) (hi : i < n*b) (hp : n*b ≤ p) :
    (segment b p v a n).testBit i =
      (v (((a+i)%p)/b)).testBit (((a+i)%p)%b) := by
  unfold segment
  split
  · rw [bit_extract hb hi, Nat.mod_eq_of_lt (by omega : a+i < p)]
  rw [Nat.testBit_or, Nat.testBit_and, bit_low, Nat.testBit_shiftLeft]
  by_cases h : i < p-a
  · simp [h, Nat.not_le_of_lt h, bit_extract hb hi, Nat.mod_eq_of_lt (by omega : a+i < p)]
  have eq : (a+i)%p = i-(p-a) := by
    rw [Nat.mod_eq_sub_mod (by omega : a+i ≥ p), Nat.mod_eq_of_lt (by omega : a+i-p < p)]
    omega
  simp only [decide_eq_false h, Bool.and_false, Bool.false_or,
    decide_eq_true (Nat.le_of_not_gt h), Bool.true_and]
  rw [bit_extract hb (by omega : i-(p-a) < n*b), Nat.zero_add, eq]

/-- Bit zero of the first word is deliberately unlabelled. -/
def word (b : Nat) (xs : List Nat) (c j : Nat) :=
  let x := xs[j]?.getD 0
  let y := if c = 0 then x else x ^^^ low b
  if j = 0 then (y >>> 1) <<< 1 else y

def row (b p count : Nat) (xs : List Nat) (c : Nat) :=
  join b (word b xs c) 0 count &&& low p

variable {count c : Nat} {xs : List Nat}

theorem bit_row (hb : 0 < b) (hc : p ≤ count*b) (hi : i < p) :
    (row b p count xs c).testBit i = (word b xs c (i/b)).testBit (i%b) := by
  rw [row, Nat.testBit_and, bit_low, decide_eq_true hi, Bool.and_true,
    bit_join _ hb (by omega), Nat.zero_add]

theorem unused (hb : 0 < b) (hc : p ≤ count*b) (hp : 0 < p) :
    (row b p count xs c).testBit 0 = false := by
  rw [bit_row hb hc hp]
  simp [word]

private theorem disjoint (hb : 0 < b) (hc : p ≤ count*b)
    (u : (row b p count xs 0).testBit i) (w : (row b p count xs 1).testBit i) : False := by
  have hi : i < p := by
    simp only [row, Nat.testBit_and, bit_low, Bool.and_eq_true, decide_eq_true_eq] at u
    exact u.2
  rw [bit_row hb hc hi] at u w
  have lt := Nat.mod_lt i hb
  by_cases h : i/b = 0
  · simp only [word, h, ↓reduceIte, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.and_eq_true, decide_eq_true_eq] at u w
    rw [Nat.add_sub_of_le u.1] at u w
    simp [Nat.testBit_xor, bit_low, lt, u.2] at w
  · simp [word, h, Nat.testBit_xor, bit_low, lt] at u w
    simp [u] at w

theorem unique (hb : 0 < b) (hc : p ≤ count*b) :
    ∀ c < 2, ∀ j < 2, ∀ x, (row b p count xs c).testBit x →
      (row b p count xs j).testBit x → c = j := by
  intro c h j hj x u w
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rfl
  · exact (disjoint hb hc u w).elim
  · exact (disjoint hb hc w u).elim
  · rfl

end TruthMines.Results.VanDerWaerdenGroupedCharacters
