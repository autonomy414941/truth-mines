import TruthMines.FanSubfieldObstruction.GlynnOrbitImageEvaluation
import TruthMines.FanSubfieldObstruction.GlynnLineTransport

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

open Finset GlynnPacked

private def pad (v : Fin 5 → F9) (i : Fin 10) : F9 :=
  if h : i.val < 5 then 0 else v ⟨i.val-5, by have := i.isLt; omega⟩

private def unitHeight (j : Fin 5) (i : Fin 10) : F9 :=
  if i.val = j.val+5 then 1 else 0

private def shiftEntry (g : Fin 4) (j k : Fin 5) : F9 :=
  fieldDigit (GlynnOrbitData.shift (5*g.val+j.val)) k.val

private def shift (g : Fin 4) (n : Nat) (k : Fin 5) : F9 :=
  ∑ j, fieldDigit n j.val * shiftEntry g j k

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem unit_action : ∀ (g : Fin 4) j i,
    pad (entry g.castSucc j) i =
    (glynnMonomialGenerator g).act (.id F9) (unitHeight j) i +
      ∑ k, shiftEntry g j k * glynnTen i k := by decide +kernel

private theorem expand (n : Nat) (i : Fin 10) :
    decode n i = ∑ j : Fin 5, fieldDigit n j.val * unitHeight j i := by
  fin_cases i <;> simp [decode, unitHeight, Fin.sum_univ_succ, fieldDigit]

private theorem image_action (g : Fin 4) (n : Nat) (i : Fin 10) :
    pad (read (image g.castSucc n)) i =
      (glynnMonomialGenerator g).act (.id F9) (decode n) i + ∑ k, shift g n k * glynnTen i k := by
  calc
    _ = ∑ j : Fin 5, fieldDigit n j.val * pad (entry g.castSucc j) i := by
      by_cases hi : i.val < 5 <;> simp [pad,hi,read_image]
    _ = _ := by
      simp_rw [unit_action]
      simp only [mul_add, sum_add_distrib]
      congr 1
      · simp only [GlynnMonomial.act]
        rw [expand, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      · simp only [shift, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro j _
        ring

private theorem lift_combination (g : Fin 4) (u v w : Nat) (a b : F9)
    (h : image 4 w = add (scale a (image g.castSucc u)) (scale b (image g.castSucc v)))
    (i : Fin 10) :
    decode w i = a * (glynnMonomialGenerator g).act (.id F9) (decode u) i +
      b * (glynnMonomialGenerator g).act (.id F9) (decode v) i +
      ∑ k, (a * shift g u k + b * shift g v k) * glynnTen i k := by
  have hw : decode w i =
      a * pad (read (image g.castSucc u)) i + b * pad (read (image g.castSucc v)) i := by
    by_cases hi : i.val < 5
    · simp [decode,pad,hi]
    · let k : Fin 5 := ⟨i.val-5, by have := i.isLt; omega⟩
      have hr := congrArg (fun z => read z k) h
      rw [read_identity, read_add, read_scale, read_scale] at hr
      simpa [decode,hi,pad,fieldDigit,k] using hr
  rw [hw,image_action,image_action]
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

/-- A verified edge on the five quotient coordinates lifts to a monomial
transport of both height vectors, with the frame shifts restored. -/
theorem transport (i : Fin 19272) (hi : EdgeCheck i) (hn : predecessor i ≠ i) :
    Nonempty (GlynnLineTransport (node (predecessor i)) (node i)) := by
  simp only [EdgeCheck, hn, ↓reduceIte] at hi
  exact ⟨{
    symmetry := glynnMonomialGenerator (generator i)
    a := scalar i 0
    b := scalar i 1
    c := scalar i 2
    d := scalar i 3
    nonsingular := hi.2.1
    originShift := fun k => scalar i 0 * shift (generator i) (originCode (predecessor i)) k +
      scalar i 1 * shift (generator i) (directionCode (predecessor i)) k
    directionShift := fun k => scalar i 2 * shift (generator i) (originCode (predecessor i)) k +
      scalar i 3 * shift (generator i) (directionCode (predecessor i)) k
    origin_eq := lift_combination _ _ _ _ _ _ hi.2.2.1
    direction_eq := lift_combination _ _ _ _ _ _ hi.2.2.2 }⟩

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
