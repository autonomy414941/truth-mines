module

public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitImageEvaluation
public import TruthMines.Results.FanSubfieldObstruction.GlynnLineTransport

@[expose] public section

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

private def padNat (g j i : Nat) : Nat :=
  if i < 5 then 0 else entryNat g j (i - 5)

private def checkUnitAction : Bool :=
  allRange 0 4 fun g =>
    let fg := Fin.ofNat 4 g
    let m := glynnMonomialGenerator fg
    allRange 0 5 fun j =>
      allRange 0 10 fun i =>
        let fi := Fin.ofNat 10 i
        let actVal :=
          if (m.perm fi).val == j + 5 then f9ToNat (m.scale fi) else 0
        let shSum := f9SumAux (fun k =>
          f9Mul (digitNat (GlynnOrbitData.shift (5 * g + j)) k) (glynn10Code i k)) 5
        padNat g j i == f9Add actVal shSum

private theorem checkUnitAction_eq : checkUnitAction = true := rfl

private theorem unit_action : ∀ (g : Fin 4) j i,
    pad (entry g.castSucc j) i =
    (glynnMonomialGenerator g).act (.id F9) (unitHeight j) i +
      ∑ k, shiftEntry g j k * glynn10 i k := by
  intro g j i
  have h1 := allRange_sound checkUnitAction_eq g.val g.isLt
  simp only [Nat.zero_add] at h1
  have h2 := allRange_sound h1 j.val j.isLt
  simp only [Nat.zero_add] at h2
  have h3 := allRange_sound h2 i.val i.isLt
  simp only [Nat.zero_add] at h3
  have h3 := beq_iff_eq.mp h3
  have hg : Fin.ofNat 4 g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
  have hi : Fin.ofNat 10 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hpad : pad (entry g.castSucc j) i = f9OfNat (padNat g.val j.val i.val) := by
    unfold pad padNat
    by_cases hlt : i.val < 5
    · simp [hlt, f9OfNat_zero]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, entry_eq_f9OfNat, Fin.val_castSucc]
  have hact : (glynnMonomialGenerator g).act (.id F9) (unitHeight j) i =
      f9OfNat (if ((glynnMonomialGenerator g).perm i).val == j.val + 5
        then f9ToNat ((glynnMonomialGenerator g).scale i) else 0) := by
    simp only [GlynnMonomial.act, RingHom.id_apply, unitHeight]
    by_cases hp : ((glynnMonomialGenerator g).perm i).val = j.val + 5
    · simp [hp, f9OfNat_toNat]
    · have hne : (((glynnMonomialGenerator g).perm i).val == j.val + 5) = false :=
        beq_false_of_ne hp
      simp [hp, hne, f9OfNat_zero]
  have hsh : (∑ k : Fin 5, shiftEntry g j k * glynn10 i k) =
      f9OfNat (f9SumAux (fun k =>
        f9Mul (digitNat (GlynnOrbitData.shift (5 * g.val + j.val)) k) (glynn10Code i.val k)) 5) := by
    apply f9OfNat_sum_fin
    intro k
    simp only [shiftEntry, fieldDigit_eq_f9OfNat, glynn10_eq_f9OfNat, f9OfNat_mul]
  rw [hpad, hact, hsh, f9OfNat_add]
  exact congrArg f9OfNat (by simpa only [hg, hi] using h3)

private theorem expand (n : Nat) (i : Fin 10) :
    decode n i = ∑ j : Fin 5, fieldDigit n j.val * unitHeight j i := by
  fin_cases i <;> simp [decode, unitHeight, Fin.sum_univ_succ, fieldDigit]

private theorem image_action (g : Fin 4) (n : Nat) (i : Fin 10) :
    pad (read (image g.castSucc n)) i =
      (glynnMonomialGenerator g).act (.id F9) (decode n) i + ∑ k, shift g n k * glynn10 i k := by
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
      ∑ k, (a * shift g u k + b * shift g v k) * glynn10 i k := by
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
