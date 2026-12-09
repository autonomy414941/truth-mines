import TruthMines.FanSubfieldObstruction.GlynnAdmissibility
import TruthMines.FanSubfieldObstruction.GlynnPackedMatrices
import TruthMines.FanSubfieldObstruction.GlynnSplitData

/-!
# Exclusion on the reduced line with quotient rows 10011 and 01236

The digits encode the real and imaginary ternary coordinates in that order.
The two mixed matrices, the 77 split rows, and their inverse are checked by
the kernel before applying the exclusion theorem.
-/

namespace TruthMines.FanSubfieldObstruction.GlynnSplitRepresentative

open Matrix GlynnBoundary GlynnPacked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def line : GlynnChartLine where
  origin := fun i => fin9ToF9 (![0,0,0,0,0,1,0,0,1,1] i)
  direction := fun i => fin9ToF9 (![0,0,0,0,0,0,1,2,3,6] i)
  pivot := 6
  frame := by decide
  unit := by decide
  pivot_gt := by decide
  pivot_entry := by decide
  before := by decide

private def sChunk (off : Nat) (j : Fin 70) : Fin 210 := Fin.ofNat 210 (off + j.val)
private def jChunk (off : Nat) (j : Fin 39) : Fin 77 := Fin.ofNat 77 (off + j.val)

private theorem by_sChunk {P : Fin 210 → Prop}
    (h0 : ∀ j, P (sChunk 0 j)) (h1 : ∀ j, P (sChunk 70 j)) (h2 : ∀ j, P (sChunk 140 j))
    (s : Fin 210) : P s := by
  by_cases c0 : s.val < 70
  · have hs : sChunk 0 ⟨s.val, c0⟩ = s := by
      apply Fin.ext; change (0 + s.val) % 210 = s.val; rw [Nat.zero_add, Nat.mod_eq_of_lt s.isLt]
    exact hs ▸ h0 ⟨s.val, c0⟩
  · by_cases c1 : s.val < 140
    · have hs : sChunk 70 ⟨s.val - 70, by omega⟩ = s := by
        apply Fin.ext; change (70 + (s.val - 70)) % 210 = s.val
        rw [show 70 + (s.val - 70) = s.val by omega, Nat.mod_eq_of_lt s.isLt]
      exact hs ▸ h1 ⟨s.val - 70, by omega⟩
    · have hs : sChunk 140 ⟨s.val - 140, by omega⟩ = s := by
        apply Fin.ext; change (140 + (s.val - 140)) % 210 = s.val
        rw [show 140 + (s.val - 140) = s.val by omega, Nat.mod_eq_of_lt s.isLt]
      exact hs ▸ h2 ⟨s.val - 140, by omega⟩

private theorem by_jChunk {P : Fin 77 → Prop}
    (h0 : ∀ j, P (jChunk 0 j)) (h1 : ∀ j, P (jChunk 39 j)) (k : Fin 77) : P k := by
  by_cases c0 : k.val < 39
  · have hk : jChunk 0 ⟨k.val, c0⟩ = k := by
      apply Fin.ext; change (0 + k.val) % 77 = k.val; rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
    exact hk ▸ h0 ⟨k.val, c0⟩
  · have hk : jChunk 39 ⟨k.val - 39, by omega⟩ = k := by
      apply Fin.ext; change (39 + (k.val - 39)) % 77 = k.val
      rw [show 39 + (k.val - 39) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
    exact hk ▸ h1 ⟨k.val - 39, by omega⟩

private theorem admissible_0 : ∀ j, forbiddenForm (sChunk 0 j) line.origin ≠ 0 ∨ forbiddenForm (sChunk 0 j) line.direction ≠ 0 := by decide +kernel
private theorem admissible_1 : ∀ j, forbiddenForm (sChunk 70 j) line.origin ≠ 0 ∨ forbiddenForm (sChunk 70 j) line.direction ≠ 0 := by decide +kernel
private theorem admissible_2 : ∀ j, forbiddenForm (sChunk 140 j) line.origin ≠ 0 ∨ forbiddenForm (sChunk 140 j) line.direction ≠ 0 := by decide +kernel

theorem admissible : line.Admissible :=
  (admissible_iff_forbidden_forms line).mpr (by_sChunk admissible_0 admissible_1 admissible_2)

def packed (r₁ r₂ i₁ i₂ : Nat → Nat) (i : Nat) : Row 77 :=
  ((BitVec.ofNat 77 (r₁ i),BitVec.ofNat 77 (r₂ i)),(BitVec.ofNat 77 (i₁ i),BitVec.ofNat 77 (i₂ i)))

open GlynnSplitData in
def A (s : Fin 210) := packed originReOne originReTwo originImOne originImTwo s.val
open GlynnSplitData in
def B (s : Fin 210) := packed directionReOne directionReTwo directionImOne directionImTwo s.val
open GlynnSplitData in
def Q (s : Fin 77) := packed rowsReOne rowsReTwo rowsImOne rowsImTwo s.val

def coeff (f : Nat → Nat) (i : Nat) := fin9ToF9 (Fin.ofNat 9 (f i))
def P : Matrix (Fin 77) (Fin 210) F9 := fun j s => coeff GlynnSplitData.combine (210*j.val+s.val)
def undo : Matrix (Fin 77) (Fin 77) F9 := fun j k => coeff GlynnSplitData.undo (77*j.val+k.val)
def l (j : Fin 77) := coeff GlynnSplitData.left j.val
def r (j : Fin 77) := coeff GlynnSplitData.right j.val

private theorem origin_eq_0 : ∀ j, A (sChunk 0 j) = packedMixed line.origin (sChunk 0 j) := by intro j; fin_cases j <;> decide +kernel
private theorem origin_eq_1 : ∀ j, A (sChunk 70 j) = packedMixed line.origin (sChunk 70 j) := by intro j; fin_cases j <;> decide +kernel
private theorem origin_eq_2 : ∀ j, A (sChunk 140 j) = packedMixed line.origin (sChunk 140 j) := by intro j; fin_cases j <;> decide +kernel
theorem origin_eq : ∀ s, A s = packedMixed line.origin s := by_sChunk origin_eq_0 origin_eq_1 origin_eq_2

private theorem direction_eq_0 : ∀ j, B (sChunk 0 j) = packedMixed line.direction (sChunk 0 j) := by intro j; fin_cases j <;> decide +kernel
private theorem direction_eq_1 : ∀ j, B (sChunk 70 j) = packedMixed line.direction (sChunk 70 j) := by intro j; fin_cases j <;> decide +kernel
private theorem direction_eq_2 : ∀ j, B (sChunk 140 j) = packedMixed line.direction (sChunk 140 j) := by intro j; fin_cases j <;> decide +kernel
theorem direction_eq : ∀ s, B s = packedMixed line.direction s := by_sChunk direction_eq_0 direction_eq_1 direction_eq_2

private theorem left_eq_0 : ∀ j, product (P (jChunk 0 j)) A = scale (l (jChunk 0 j)) (Q (jChunk 0 j)) := by intro j; fin_cases j <;> decide +kernel
private theorem left_eq_1 : ∀ j, product (P (jChunk 39 j)) A = scale (l (jChunk 39 j)) (Q (jChunk 39 j)) := by intro j; fin_cases j <;> decide +kernel
theorem left_eq : ∀ j, product (P j) A = scale (l j) (Q j) := by_jChunk left_eq_0 left_eq_1

private theorem right_eq_0 : ∀ j, product (P (jChunk 0 j)) B = scale (r (jChunk 0 j)) (Q (jChunk 0 j)) := by intro j; fin_cases j <;> decide +kernel
private theorem right_eq_1 : ∀ j, product (P (jChunk 39 j)) B = scale (r (jChunk 39 j)) (Q (jChunk 39 j)) := by intro j; fin_cases j <;> decide +kernel
theorem right_eq : ∀ j, product (P j) B = scale (r j) (Q j) := by_jChunk right_eq_0 right_eq_1

private theorem inverse_eq_0 : ∀ j, product (undo (jChunk 0 j)) Q = packedUnit (jChunk 0 j) := by intro j; fin_cases j <;> decide +kernel
private theorem inverse_eq_1 : ∀ j, product (undo (jChunk 39 j)) Q = packedUnit (jChunk 39 j) := by intro j; fin_cases j <;> decide +kernel
theorem inverse_eq : ∀ j, product (undo j) Q = packedUnit j := by_jChunk inverse_eq_0 inverse_eq_1

end TruthMines.FanSubfieldObstruction.GlynnSplitRepresentative
