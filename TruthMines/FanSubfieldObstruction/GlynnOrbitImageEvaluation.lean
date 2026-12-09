import TruthMines.FanSubfieldObstruction.GlynnOrbitImages

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

open GlynnPacked

def entry (g : Fin 5) (j k : Fin 5) : F9 :=
  if g.val < 4 then fieldDigit (GlynnOrbitData.action (5*g.val+j.val)) k.val
  else if j = k then 1 else 0

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem low_eval : ∀ g (n : Fin 729) k, read (lowImage g n) k =
    fieldDigit n.val 0 * entry g 0 k + fieldDigit n.val 1 * entry g 1 k +
    fieldDigit n.val 2 * entry g 2 k := by
  suffices h : ∀ (g : Fin 5) (a : Fin 9) (b : Fin 81) (k : Fin 5),
      let n := Fin.ofNat 729 (81*a.val + b.val)
      read (lowImage g n) k = fieldDigit n.val 0 * entry g 0 k +
        fieldDigit n.val 1 * entry g 1 k + fieldDigit n.val 2 * entry g 2 k by
    intro g n k
    let a : Fin 9 := ⟨n.val / 81, by have := n.isLt; omega⟩
    let b : Fin 81 := Fin.ofNat 81 n.val
    have he : Fin.ofNat 729 (81*a.val + b.val) = n := by
      apply Fin.ext
      change (81*(n.val/81)+n.val%81)%729 = n.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt n.isLt]
    exact he ▸ h g a b k
  intro g a
  fin_cases g <;> fin_cases a <;> decide +kernel

private theorem high_eval : ∀ g (n : Fin 81) k, read (highImage g n) k =
    fieldDigit n.val 0 * entry g 3 k + fieldDigit n.val 1 * entry g 4 k := by
  intro g
  fin_cases g <;> decide +kernel

private theorem low_digit (n : Nat) (k : Fin 3) :
    fieldDigit (n%729) k.val = fieldDigit n k.val := by
  apply congrArg fin9ToF9
  apply Fin.ext
  fin_cases k <;> simp [digit, Fin.ofNat] <;> omega

private theorem high_digit (n : Nat) (k : Fin 2) :
    fieldDigit (n/729%81) k.val = fieldDigit n (k.val+3) := by
  apply congrArg fin9ToF9
  apply Fin.ext
  fin_cases k <;> simp [digit, Fin.ofNat] <;> omega

theorem read_image (g : Fin 5) (n : Nat) (k : Fin 5) :
    read (image g n) k = ∑ j : Fin 5, fieldDigit n j.val * entry g j k := by
  rw [image, read_add, low_eval, high_eval]
  change (fieldDigit (n%729) 0 * _ + fieldDigit (n%729) 1 * _ + fieldDigit (n%729) 2 * _) +
    (fieldDigit (n/729%81) 0 * _ + fieldDigit (n/729%81) 1 * _) = _
  have l0 := low_digit n 0
  have l1 := low_digit n 1
  have l2 := low_digit n 2
  have h3 := high_digit n 0
  have h4 := high_digit n 1
  change fieldDigit (n%729) 0 = _ at l0
  change fieldDigit (n%729) 1 = _ at l1
  change fieldDigit (n%729) 2 = _ at l2
  change fieldDigit (n/729%81) 0 = fieldDigit n 3 at h3
  change fieldDigit (n/729%81) 1 = fieldDigit n 4 at h4
  rw [l0,l1,l2,h3,h4]
  simp [Fin.sum_univ_succ, add_assoc]

theorem read_identity (n : Nat) (k : Fin 5) :
    read (image 4 n) k = fieldDigit n k.val := by simp [read_image,entry]

end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
