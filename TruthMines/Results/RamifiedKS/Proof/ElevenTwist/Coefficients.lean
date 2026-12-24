module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Pencil
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

/-!
# A second parameter varying the ramification set

The two integral parameters of the matrices Q and R will be
h = height t and k = h n². The two polynomial identities are
the discriminants of their last binary blocks.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

def middle : Rect 6 6 := Entries.read 6 6
  [[0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, -3344, 13376, 0, 0],
   [0, 0, 13376, -16720, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0]]

def middleTwist : Rect 6 6 := Entries.read 6 6
  [[0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 36784, 0, 0],
   [0, 0, 36784, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0]]

def height (t : ℕ) : ℕ := (1 - 480*(t : ℤ)^2 + 79380*(t : ℤ)^4).toNat

theorem height_pos_int (t : ℕ) :
    0 < 1 - 480*(t : ℤ)^2 + 79380*(t : ℤ)^4 := by
  have hp : 0 ≤ (158760*(t : ℤ)^2 - 480)^2 := sq_nonneg _
  linarith only [hp]

theorem height_eq (t : ℕ) :
    (height t : ℤ) = 1 - 480*(t : ℤ)^2 + 79380*(t : ℤ)^4 :=
  Int.toNat_of_nonneg (height_pos_int t).le

theorem height_pos (t : ℕ) : 0 < height t := by
  have e := height_pos_int t
  rw [← height_eq] at e
  exact_mod_cast e

def Q (h k : ℕ) := A + ((h : ℤ)-1) • middle + (k : ℤ) • B
def R (h k : ℕ) := C + ((h : ℤ)-1) • middleTwist + (k : ℤ) • D

def factor (k : ℕ) : ℕ := 1 + 12177*k + 18435681*k^2

theorem factor_pos (k : ℕ) : 0 < factor k := by
  unfold factor
  positivity

def a (k : ℕ) : ℤ := 198 + 993168*k
def b (k : ℕ) : ℤ := 110 - 1241460*k
def c (k : ℕ) : ℤ := 682 + 5214132*k
def d (k : ℕ) : ℤ := 550 + 9931680*k

theorem first_factor (k : ℕ) : 5*a k^2 - b k^2 = 183920 * (factor k : ℤ) := by
  unfold a b factor
  push_cast
  ring

theorem second_factor (k : ℕ) : 5*c k^2 - d k^2 = 2023120 * (factor k : ℤ) := by
  unfold c d factor
  push_cast
  ring

end Pencil

end Bend

end

end TruthMines.ElevenTwist
