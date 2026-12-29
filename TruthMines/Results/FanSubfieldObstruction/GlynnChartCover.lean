module

public import TruthMines.Results.FanSubfieldObstruction.GlynnAdmissibility

/-!
# The three pivot charts for a reduced height line

The second pivot has label 6, 7 or 8. Three free digits describe the origin.
The direction has respectively three, two or one free digits. Each row is
stored with its first quotient coordinate as the least significant digit.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnChartCover

def origin (p : Fin 3) (a : Fin 729) : Nat :=
  1 + 9 * (a.val % 9^p.val) + 9^(p.val+2) * (a.val / 9^p.val)

def direction (p : Fin 3) (b : Fin 729) : Nat :=
  9^(p.val+1) * (1 + 9*b.val)

def height (n : Nat) (i : Fin 10) : F9 :=
  if i.val < 5 then 0 else fin9ToF9 (Fin.ofNat 9 (n / 9^(i.val-5)))

def numDirections (p : Fin 3) : Nat := 9^(3-p.val)

private def digit (x : F9) : Fin 9 := Fin.ofNat 9 (x.re.val + 3*x.im.val)

private theorem digit_spec : ∀ x, fin9ToF9 (digit x) = x := by decide

private def pack (x y z : Fin 9) : Fin 729 := Fin.ofNat 729 (x.val + 9*y.val + 81*z.val)

private theorem unpack_o_at : ∀ (p : Fin 3) (x y z : Fin 9) (i : Fin 10),
    height (origin p (pack x y z)) i = (![
      ![0,0,0,0,0,1,0,fin9ToF9 x,fin9ToF9 y,fin9ToF9 z],
      ![0,0,0,0,0,1,fin9ToF9 x,0,fin9ToF9 y,fin9ToF9 z],
      ![0,0,0,0,0,1,fin9ToF9 x,fin9ToF9 y,0,fin9ToF9 z]] p : Fin 10 → F9) i := by
  intro p x y z i
  have hlt : x.val + 9 * y.val + 81 * z.val < 729 := by omega
  fin_cases p <;> fin_cases i <;>
    first
    | rfl
    | (dsimp [height, origin, pack]
       try rw [show (0 : F9) = fin9ToF9 0 from rfl]
       try rw [show (1 : F9) = fin9ToF9 1 from rfl]
       apply congrArg fin9ToF9
       ext
       dsimp [Fin.ofNat]
       rw [Nat.mod_eq_of_lt hlt]
       omega)

private theorem unpack_o (p : Fin 3) (x y z : Fin 9) :
    height (origin p (pack x y z)) = ![
      ![0,0,0,0,0,1,0,fin9ToF9 x,fin9ToF9 y,fin9ToF9 z],
      ![0,0,0,0,0,1,fin9ToF9 x,0,fin9ToF9 y,fin9ToF9 z],
      ![0,0,0,0,0,1,fin9ToF9 x,fin9ToF9 y,0,fin9ToF9 z]] p :=
  funext (unpack_o_at p x y z)

private theorem unpack_d_at : ∀ (p : Fin 3) (x y z : Fin 9) (i : Fin 10),
    height (direction p (pack x y z)) i = (![
      ![0,0,0,0,0,0,1,fin9ToF9 x,fin9ToF9 y,fin9ToF9 z],
      ![0,0,0,0,0,0,0,1,fin9ToF9 x,fin9ToF9 y],
      ![0,0,0,0,0,0,0,0,1,fin9ToF9 x]] p : Fin 10 → F9) i := by
  intro p x y z i
  have hlt : x.val + 9 * y.val + 81 * z.val < 729 := by omega
  fin_cases p <;> fin_cases i <;>
    first
    | rfl
    | (dsimp [height, direction, pack]
       try rw [show (0 : F9) = fin9ToF9 0 from rfl]
       try rw [show (1 : F9) = fin9ToF9 1 from rfl]
       apply congrArg fin9ToF9
       ext
       dsimp [Fin.ofNat]
       rw [Nat.mod_eq_of_lt hlt]
       omega)

private theorem unpack_d (p : Fin 3) (x y z : Fin 9) :
    height (direction p (pack x y z)) = ![
      ![0,0,0,0,0,0,1,fin9ToF9 x,fin9ToF9 y,fin9ToF9 z],
      ![0,0,0,0,0,0,0,1,fin9ToF9 x,fin9ToF9 y],
      ![0,0,0,0,0,0,0,0,1,fin9ToF9 x]] p :=
  funext (unpack_d_at p x y z)

/-- Every normalized line has a canonical second pivot and two indices in
its reduced chart. The direction bound removes the unused leading digits. -/
theorem chart_of_line (line : GlynnChartLine) :
    ∃ (p : Fin 3) (a b : Fin 729), b.val < numDirections p ∧
      line.pivot.val = p.val + 6 ∧
      height (origin p a) = line.origin ∧ height (direction p b) = line.direction := by
  have fr (i : Fin 10) (hi : i.val < 5) : line.origin i = 0 ∧ line.direction i = 0 :=
    line.frame ⟨i.val,hi⟩
  have pu := line.unit
  have pp := line.pivot_entry
  have before := line.before
  have h := line.pivot_gt
  have casesP : line.pivot = 6 ∨ line.pivot = 7 ∨ line.pivot = 8 := by
    have := line.pivot.isLt
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    change line.pivot.val = 6 ∨ line.pivot.val = 7 ∨ line.pivot.val = 8
    omega
  rcases casesP with h | h | h
  · rw [h] at pp before
    refine ⟨0,pack (digit (line.origin 7)) (digit (line.origin 8)) (digit (line.origin 9)),
      pack (digit (line.direction 7)) (digit (line.direction 8)) (digit (line.direction 9)),
      (Fin.isLt _),by rw [h]; rfl, ?_, ?_⟩
    · rw [unpack_o]
      simp only [digit_spec]
      funext i
      fin_cases i <;> first | rfl | exact (fr _ (by decide)).1.symm | exact pu.1.symm | exact pp.1.symm
    · rw [unpack_d]
      simp only [digit_spec]
      funext i
      fin_cases i <;> first | rfl | exact (fr _ (by decide)).2.symm | exact pu.2.symm | exact pp.2.symm
  · rw [h] at pp before
    refine ⟨1,pack (digit (line.origin 6)) (digit (line.origin 8)) (digit (line.origin 9)),
      pack (digit (line.direction 8)) (digit (line.direction 9)) 0, ?_, by rw [h]; rfl, ?_, ?_⟩
    · exact (show ∀ x y : Fin 9, (pack x y 0).val < numDirections 1 by decide) _ _
    · rw [unpack_o]
      simp only [digit_spec]
      funext i
      fin_cases i <;> first | rfl | exact (fr _ (by decide)).1.symm | exact pu.1.symm | exact pp.1.symm
    · rw [unpack_d]
      simp only [digit_spec]
      funext i
      fin_cases i <;> first | exact (before _ (by decide)).symm | exact pp.2.symm | rfl
  · rw [h] at pp before
    refine ⟨2,pack (digit (line.origin 6)) (digit (line.origin 7)) (digit (line.origin 9)),
      pack (digit (line.direction 9)) 0 0, ?_, by rw [h]; rfl, ?_, ?_⟩
    · exact (show ∀ x : Fin 9, (pack x 0 0).val < numDirections 2 by decide) _
    · rw [unpack_o]
      simp only [digit_spec]
      funext i
      fin_cases i <;> first | rfl | exact (fr _ (by decide)).1.symm | exact pu.1.symm | exact pp.1.symm
    · rw [unpack_d]
      simp only [digit_spec]
      funext i
      fin_cases i <;> first | exact (before _ (by decide)).symm | exact pp.2.symm | rfl

end TruthMines.FanSubfieldObstruction.GlynnChartCover
