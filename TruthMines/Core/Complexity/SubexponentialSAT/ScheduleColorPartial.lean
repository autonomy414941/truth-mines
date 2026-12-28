module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleRow

/-! Partial binary packing of actual seed-row parities. Its magnitude
is bounded by the final constant number of colors. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ScheduleColor

open scoped BigOperators
open Finset

def colorPartial {s : ℕ} (f : Fin s→ZMod 2) (i : ℕ) : ℕ :=
  ∑ j : Fin s,if j.val < i then (f j).val*2^j.val else 0

theorem colorPartial_succ {s : ℕ} (f : Fin s→ZMod 2) (i : ℕ) (hi : i < s) :
    colorPartial f (i+1)=colorPartial f i+(f ⟨i,hi⟩).val*2^i := by
  classical
  unfold colorPartial
  have he : (univ.filter fun j : Fin s => j.val < i+1)=
      insert (⟨i,hi⟩ : Fin s) (univ.filter fun j : Fin s => j.val < i) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [← Finset.sum_filter,← Finset.sum_filter,he,Finset.sum_insert (by simp)]
  exact Nat.add_comm _ _

theorem colorPartial_lt {s : ℕ} (f : Fin s→ZMod 2) (i : ℕ) (hi : i ≤ s) :
    colorPartial f i < 2^i := by
  induction i with
  | zero => simp [colorPartial]
  | succ i ih =>
    have hi' : i < s := by omega
    rw [colorPartial_succ f i hi',pow_succ]
    have hd : (f ⟨i,hi'⟩).val ≤ 1 := by have := ZMod.val_lt (f ⟨i,hi'⟩); omega
    have hp := Nat.mul_le_mul_right (2^i) hd
    simp only [one_mul] at hp
    have hh := ih (by omega)
    omega

theorem colorPartial_full {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d)
    (n : Fin (2^d)) (t : Fin Q) :
    colorPartial (fun j => binaryDot (seed t j) (binaryIndex d n)) s =
      (explicitColorSchedule seed (binaryIndex d n) t).val := by
  rw [explicitColor_val]
  simp [colorPartial]

namespace ScheduleRowFrames

open FiniteStackTM2.Structured BoundedLanguage

variable {S A : Type}

theorem loop_writesScalar (r : ScheduleRow.Roles S) (a : A) (x : S)
    (h0 : r 0≠x) (h1 : r 1≠x) (h4 : r 4≠x) (h6 : r 6≠x) (h7 : r 7≠x)
    (h8 : r 8≠x) (h9 : r 9≠x) (h10 : r 10≠x) : ¬(ScheduleRow.loop r a).writesScalar x := by
  simp [ScheduleRow.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,h0,h1,
    ScheduleRow.step_writesScalar r a x h4 h6 h7 h8 h9 h10]

theorem loop_writesArray (r : ScheduleRow.Roles S) (a b : A) :
    ¬(ScheduleRow.loop r a).writesArray b := by
  simp [ScheduleRow.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,ScheduleRow.step_writesArray]

end ScheduleRowFrames
end TruthMines.Core.Complexity.SubexponentialSAT.ScheduleColor
