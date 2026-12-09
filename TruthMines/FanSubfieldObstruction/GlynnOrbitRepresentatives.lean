import TruthMines.FanSubfieldObstruction.GlynnRationalLines

/-! Reduced quotient rows for the 71 representative Glynn height lines. -/

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

def digit (n k : Nat) : Fin 9 := Fin.ofNat 9 (n / 9^k)

def decode (n : Nat) (j : Fin 10) : F9 :=
  if j.val < 5 then 0 else fin9ToF9 (digit n (j.val - 5))

def pivotOf (v : Nat) : Fin 3 :=
  if digit v 1 ≠ 0 then 0 else if digit v 2 ≠ 0 then 1 else 2

def Reduced (u v : Nat) : Prop :=
  let r := (pivotOf v).val
  digit u 0 = 1 ∧ digit u (r+1) = 0 ∧ digit v (r+1) = 1 ∧
    ∀ j : Fin 4, j.val ≤ r → digit v j.val = 0

instance (u v : Nat) : Decidable (Reduced u v) := by unfold Reduced; infer_instance

def chart (u v : Nat) (h : Reduced u v) : GlynnChartLine where
  origin := decode u
  direction := decode v
  pivot := ⟨6 + (pivotOf v).val, by have := (pivotOf v).isLt; omega⟩
  frame := fun j => by simp [decode, glynnFrameLabel, j.isLt]
  unit := by
    change fin9ToF9 (digit u 0) = 1 ∧ fin9ToF9 (digit v 0) = 0
    rw [h.1, show digit v 0 = 0 from h.2.2.2 0 (Nat.zero_le _)]
    decide
  pivot_gt := by dsimp; omega
  pivot_entry := by
    have hgt : ¬ 6 + (pivotOf v).val < 5 := by omega
    have he : 6 + (pivotOf v).val - 5 = (pivotOf v).val + 1 := by omega
    simp only [decode, Fin.val_castSucc, hgt, ↓reduceIte, he, h.2.1, h.2.2.1]
    decide
  before := by
    intro i hi
    by_cases hlt : i.val < 5
    · simp [decode,hlt]
    · change i.val < 6 + (pivotOf v).val at hi
      have hb : i.val - 5 ≤ (pivotOf v).val := by omega
      have hp := (pivotOf v).isLt
      have hh := h.2.2.2 ⟨i.val-5, by omega⟩ hb
      simp only [decode, hlt, ↓reduceIte]
      rw [show digit v (i.val-5) = 0 from hh]
      decide

def repOrigin (j : Fin 71) : Nat :=
  let block := match j.val / 8 with
    | 0 => 0x4fbd4fbd4fbd361c361c1c7b1c7b1c7b
    | 1 => 0x4fbd4fbd4fbd4fbd4fbd4fbd4fbd4fbd
    | 2 => 0x695e695e695e695e4fbd4fbd4fbd4fbd
    | 3 => 0x9ca09ca09ca09ca082ff82ff82ff695e
    | 4 => 0xb641b641b641b641b641b641b6419ca0
    | 5 => 0x529652965296cfe2cfe2cfe2cfe2cfe2
    | 6 => 0x6c375296529652965296529652965296
    | 7 => 0xbbf3bbf388b16f106f106c376c376c37
    | 8 => 0x807780774d354d35339433943394
    | _ => 0
  (block >>> (16 * (j.val % 8))) % 65536

def repDirection (j : Fin 71) : Nat :=
  let block := match j.val / 8 with
    | 0 => 0x895b22d70936c24fd917c24fd917a2fc
    | 1 => 0x881707f2b5a73114a8ae8f0d25b0d63e
    | 2 => 0x88171be18f0d56194c4a107dbe320acb
    | 3 => 0xcadac24f28897293a49182658f0d246c
    | 4 => 0x57aeb1398f0dbf768c34a2fc5619cc6f
    | 5 => 0xdec991e6a5d532a98af0e47b6fba0936
    | 6 => 0x6fba93cc2d48ddd640e60da4d4facada
    | 7 => 0xc9961eba9c577a2b82b65d6097985bcb
    | 8 => 0x5f46ab8746e9e47bb139c5288c34
    | _ => 0
  (block >>> (16 * (j.val % 8))) % 65536

private theorem rep_reduced : ∀ j, Reduced (repOrigin j) (repDirection j) := by decide +kernel

def rep (j : Fin 71) : GlynnChartLine := chart _ _ (rep_reduced j)

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
