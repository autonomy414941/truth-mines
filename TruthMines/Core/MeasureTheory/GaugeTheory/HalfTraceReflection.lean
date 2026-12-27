module

public import TruthMines.Core.MeasureTheory.GaugeTheory.HalfTraceWord
import Mathlib.Tactic

/-!
# Reflection positivity for arbitrary real matrix words

Reverse and transpose the opposite arc in a periodic word. The
reflected products give exactly the two squared Hilbert–Schmidt
norms needed in the chessboard estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace

open Matrix Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {m : ℕ} [NeZero m]

def leftPart (u : ZMod (2*m) → Matrix ι ι ℝ) := chain (atNat u) m
def rightPart (u : ZMod (2*m) → Matrix ι ι ℝ) := chain (fun i => atNat u (m+i)) m

omit [NeZero m] in
theorem half (u : ZMod (2*m) → Matrix ι ι ℝ) :
    cycle u = trace (leftPart u * rightPart u) := by
  have h := append (atNat u) m m
  rw [← two_mul] at h
  unfold cycle
  rw [h]
  rfl

omit [NeZero m] in
theorem flip_first {k : ℕ} (hk : k < m) :
    ((m+(m-1-k):ℕ) : ZMod (2*m)) = -(k:ZMod (2*m))-1 := by
  have hn := congrArg (fun n : ℕ => (n:ZMod (2*m)))
    (show m+(m-1-k)+(k+1) = 2*m by omega)
  rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_add k, Nat.cast_one] at hn
  linear_combination hn

omit [NeZero m] in
theorem flip_second {k : ℕ} (hk : k < m) :
    ((m-1-k:ℕ) : ZMod (2*m)) = -((m+k:ℕ):ZMod (2*m))-1 := by
  have hn := congrArg (fun n : ℕ => (n:ZMod (2*m)))
    (show (m-1-k)+(m+k+1) = 2*m by omega)
  rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_add (m+k), Nat.cast_one] at hn
  linear_combination hn

theorem reflect_pos (u : ZMod (2*m) → Matrix ι ι ℝ) :
    cycle (reflectPosWord Matrix.transpose u) =
      trace (leftPart u * (leftPart u)ᵀ) := by
  rw [half]
  congr 2
  · apply congr_chain
    intro i hi
    simp only [atNat, reflectPosWord, ZMod.val_natCast_of_lt (show i < 2*m by omega),
      ite_eq_left hi]
  · unfold rightPart leftPart
    rw [← reverse_chain]
    apply congr_chain
    intro i hi
    simp only [atNat, reflectPosWord, ZMod.val_natCast_of_lt (show m+i < 2*m by omega),
      ite_eq_right (show ¬m+i < m by omega), flip_second hi]

theorem reflect_neg (u : ZMod (2*m) → Matrix ι ι ℝ) :
    cycle (reflectNegWord Matrix.transpose u) =
      trace ((rightPart u)ᵀ * rightPart u) := by
  rw [half]
  congr 2
  · unfold leftPart rightPart
    rw [← reverse_chain]
    apply congr_chain
    intro i hi
    simp only [atNat, reflectNegWord, ZMod.val_natCast_of_lt (show i < 2*m by omega),
      ite_eq_left hi, flip_first hi]
  · apply congr_chain
    intro i hi
    simp only [atNat, reflectNegWord, ZMod.val_natCast_of_lt (show m+i < 2*m by omega),
      ite_eq_right (show ¬m+i < m by omega)]

theorem periodic (u : ZMod (2*m) → Matrix ι ι ℝ) :
    |cycle u| ^ (2*m) ≤ ∏ i, cycle (homAltWord (M := m) Matrix.transpose (u i)) := by
  apply abs_chessboard_zmod_two_mul_pow_le Matrix.transpose Matrix.transpose_transpose
    cycle rotate _ _ u
  · intro w
    rw [reflect_pos]
    exact hs_pos _
  · intro w
    rw [reflect_pos, reflect_neg, half]
    exact hs_dot _ _

end TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace
