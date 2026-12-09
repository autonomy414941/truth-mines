import TruthMines.FanSubfieldObstruction.GlynnPackedPencil
import TruthMines.FanSubfieldObstruction.GlynnPencilBasisData
import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Matrix GlynnPacked Finset GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def unpackRow (word : Nat) : Row 77 :=
  ((BitVec.ofNat 77 word, BitVec.ofNat 77 (word >>> 77)),
   (BitVec.ofNat 77 (word >>> 154), BitVec.ofNat 77 (word >>> 231)))

def tailLabel (j : Fin 5) : Fin 10 := ⟨5 + j.val, by omega⟩

def tailUnit (j : Fin 5) (i : Fin 10) : F9 := if i = tailLabel j then 1 else 0

def pencilBasis (j : Fin 5) (s : Fin 210) : Row 77 :=
  unpackRow (pencilBasisWord j.val s.val)

private theorem basis_checked : ∀ j s, pencilBasis j s = packedMixed (tailUnit j) s := by
  intro j
  fin_cases j <;> check_rows

/-- Evaluate the height pencil on the five free coordinates of a chart row. -/
def chartMixed (h : Fin 10 → F9) (s : Fin 210) : Row 77 :=
  product (fun j => h (tailLabel j)) (fun j => pencilBasis j s)

private theorem tail_sum (h : Fin 10 → F9) (hf : ∀ j, h (glynnFrameLabel j) = 0)
    (i : Fin 10) : (∑ j, h (tailLabel j) * tailUnit j i) = h i := by
  by_cases hi : i.val < 5
  · have hh := hf ⟨i.val,hi⟩
    have hz (j : Fin 5) : i ≠ tailLabel j := by
      intro he
      have he' := congrArg Fin.val he
      simp [tailLabel] at he'
      omega
    have eq : glynnFrameLabel ⟨i.val,hi⟩ = i := Fin.ext rfl
    rw [eq] at hh
    simp [tailUnit,hz,hh]
  · let j : Fin 5 := ⟨i.val - 5, by have := i.isLt; omega⟩
    have he : i = tailLabel j := Fin.ext (by dsimp [j,tailLabel]; omega)
    have inj : Function.Injective tailLabel := by
      intro a b hab
      apply Fin.ext
      have := congrArg Fin.val hab
      simpa [tailLabel] using this
    rw [sum_eq_single j]
    · rw [tailUnit, ite_eq_left he, mul_one, ← he]
    · intro b _ hb
      exact mul_eq_zero_of_right _ (ite_eq_right fun hb' => hb (inj (hb'.symm.trans he)))
    · simp

private theorem residual_sum (h : Fin 10 → F9) (hf : ∀ j, h (glynnFrameLabel j) = 0)
    (d : Fin 252) (u : Fin 10) :
    (∑ j, h (tailLabel j) * residualHeight (.id F9) d u (tailUnit j)) =
      residualHeight (.id F9) d u h := by
  simp only [residualHeight,RingHom.id_apply,mul_sub,sum_sub_distrib,tail_sum h hf,mul_sum]
  refine congrArg (h u - ·) ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (h _) (interpolationWeights _ _ _), ← mul_sum, tail_sum h hf]

/-- The same five coefficient matrices evaluate the geometric mixed matrix on
both rows of every reduced height line. -/
theorem read_chartMixed (h : Fin 10 → F9) (hf : ∀ j, h (glynnFrameLabel j) = 0)
    (s : Fin 210) (k : Fin 77) : read (chartMixed h s) k = mixed h s k := by
  simp only [chartMixed,read_product,basis_checked,read_mixed,mixed,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (h _) (basisEntry _ _), ← mul_sum, residual_sum h hf]

end TruthMines.FanSubfieldObstruction.GlynnBoundary
