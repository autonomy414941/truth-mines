import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import TruthMines.MolsSmallOrderBounds.SevenHoleCertificates

/-!
# Eight-Hole Quadratic-Character RDM Certificates (`n = 249, 345`)

Pure-kernel (`decide +kernel`) lower-bound certificates proving `8 ≤ maxMOLS n` at `n = 249` and
`n = 345` (improving `7` in Miller et al. 2024 and Rosin 2026).
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-- Additive vector representation of `GF(9) = F_3[X]/(X^2 + 1)`. -/
abbrev GF9Vec := ZMod 3 × ZMod 3

def gf9ToFin (v : GF9Vec) : Fin 9 :=
  ⟨v.1.val + 3 * v.2.val, by
    have h0 := v.1.val_lt; have h1 := v.2.val_lt; omega⟩

def finToGF9 (i : Fin 9) : GF9Vec :=
  (((i.1 % 3 : ℕ) : ZMod 3), (((i.1 / 3) % 3 : ℕ) : ZMod 3))

lemma gf9_left_inv : Function.LeftInverse finToGF9 gf9ToFin := by
  intro x; revert x; decide +kernel

lemma gf9_right_inv : Function.RightInverse finToGF9 gf9ToFin := by
  intro i; revert i; decide +kernel

def gf9Equiv : GF9Vec ≃ Fin 9 where
  toFun := gf9ToFin
  invFun := finToGF9
  left_inv := gf9_left_inv
  right_inv := gf9_right_inv

/-- Multiplication in `GF(9) = F_3[X]/(X^2 + 1)`. -/
def gf9Mul (x y : GF9Vec) : GF9Vec :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

lemma gf9Mul_sub (x y₁ y₂ : GF9Vec) : gf9Mul x y₁ - gf9Mul x y₂ = gf9Mul x (y₁ - y₂) := by
  rcases x with ⟨a0, a1⟩; rcases y₁ with ⟨b0, b1⟩; rcases y₂ with ⟨c0, c1⟩
  ext <;> dsimp [gf9Mul] <;> ring

def gf9Slopes (s : Fin 8) (y : GF9Vec) : GF9Vec :=
  gf9Mul (finToGF9 s.succ) y

private lemma gf9Slopes_inj : ∀ s : Fin 8, ∀ y : GF9Vec, gf9Slopes s y = 0 → y = 0 := by
  decide +kernel

private lemma gf9Slopes_diff : ∀ a b : Fin 8, a ≠ b → ∀ y : GF9Vec, gf9Slopes a y = gf9Slopes b y → y = 0 := by
  decide +kernel

/-- Shared `OA(81, 9, 10)` hole-filling orthogonal array over `GF(9)`. -/
noncomputable def holeGF9 : OrthogonalArray (GF9Vec × GF9Vec) 9 10 :=
  linearSlopeOA gf9Equiv gf9Slopes (fun s => gf9Mul_sub (finToGF9 s.succ)) gf9Slopes_inj gf9Slopes_diff

lemma holeGF9_zero (c : Fin 10) : holeGF9.entry (0, 0) c = 0 := by
  dsimp [holeGF9, linearSlopeOA, linearSlopeEntry]
  split_ifs
  · rfl
  · rfl
  · have h0 : gf9Slopes ⟨c.1 - 2, by omega⟩ 0 + 0 = 0 := by
      dsimp [gf9Slopes, gf9Mul]; ext <;> simp
    rw [h0]; rfl

/-! ## Order `n = 249 = 8 * 31 + 1` -/

section OrderTwoFortyNine

private instance primeFact31_h8 : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩

private def sq249 (i : Fin 15) : ZMod 31 :=
  let k := i.1
  if k ≤ 7 then
    if k ≤ 3 then
      if k ≤ 1 then
        if k ≤ 0 then
          1
        else
          2
      else
        if k ≤ 2 then
          4
        else
          5
    else
      if k ≤ 5 then
        if k ≤ 4 then
          7
        else
          8
      else
        if k ≤ 6 then
          9
        else
          10
  else
    if k ≤ 11 then
      if k ≤ 9 then
        if k ≤ 8 then
          14
        else
          16
      else
        if k ≤ 10 then
          18
        else
          19
    else
      if k ≤ 13 then
        if k ≤ 12 then
          20
        else
          25
      else
        28

private def chi249 (i : ZMod 31) : Int :=
  let k := i.val
  if k ≤ 15 then
    if k ≤ 7 then
      if k ≤ 3 then
        if k ≤ 1 then
          if k ≤ 0 then
            0
          else
            1
        else
          if k ≤ 2 then
            1
          else
            -1
      else
        if k ≤ 5 then
          if k ≤ 4 then
            1
          else
            1
        else
          if k ≤ 6 then
            -1
          else
            1
    else
      if k ≤ 11 then
        if k ≤ 9 then
          if k ≤ 8 then
            1
          else
            1
        else
          if k ≤ 10 then
            1
          else
            -1
      else
        if k ≤ 13 then
          if k ≤ 12 then
            -1
          else
            -1
        else
          if k ≤ 14 then
            1
          else
            -1
  else
    if k ≤ 23 then
      if k ≤ 19 then
        if k ≤ 17 then
          if k ≤ 16 then
            1
          else
            -1
        else
          if k ≤ 18 then
            1
          else
            1
      else
        if k ≤ 21 then
          if k ≤ 20 then
            1
          else
            -1
        else
          if k ≤ 22 then
            -1
          else
            -1
    else
      if k ≤ 27 then
        if k ≤ 25 then
          if k ≤ 24 then
            -1
          else
            1
        else
          if k ≤ 26 then
            -1
          else
            -1
      else
        if k ≤ 29 then
          if k ≤ 28 then
            1
          else
            -1
        else
          -1

private def coarseH249 (r : Fin 16) (c : Fin 10) : GF8Vec :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 7 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 3 then (0, 0, 0) else (0, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 8 then (0, 0, 0) else (0, 0, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 0)) else (0, 1, 0)) else (if cc ≤ 3 then (1, 1, 0) else (0, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 1) else (0, 1, 1)) else (1, 1, 1)) else (if cc ≤ 8 then (0, 0, 0) else (1, 0, 0))))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 0)) else (0, 0, 1)) else (if cc ≤ 3 then (0, 1, 1) else (0, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 0) else (0, 0, 1)) else (0, 1, 1)) else (if cc ≤ 8 then (1, 1, 0) else (1, 0, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 0)) else (0, 1, 1)) else (if cc ≤ 3 then (1, 0, 1) else (0, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 1) else (0, 1, 0)) else (1, 0, 0)) else (if cc ≤ 8 then (1, 1, 0) else (0, 0, 0))))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 1)) else (0, 0, 0)) else (if cc ≤ 3 then (0, 0, 1) else (1, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 1) else (1, 1, 0)) else (1, 1, 1)) else (if cc ≤ 8 then (0, 1, 1) else (0, 1, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 1)) else (0, 1, 0)) else (if cc ≤ 3 then (1, 1, 1) else (1, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 0) else (1, 0, 1)) else (0, 0, 0)) else (if cc ≤ 8 then (0, 1, 1) else (1, 1, 0))))
      else
        if rr ≤ 6 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 1)) else (0, 0, 1)) else (if cc ≤ 3 then (0, 1, 0) else (1, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 1) else (1, 1, 1)) else (1, 0, 0)) else (if cc ≤ 8 then (1, 0, 1) else (1, 1, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 1)) else (0, 1, 1)) else (if cc ≤ 3 then (1, 0, 0) else (1, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 0) else (1, 0, 0)) else (0, 1, 1)) else (if cc ≤ 8 then (1, 0, 1) else (0, 1, 0))))
  else
    if rr ≤ 11 then
      if rr ≤ 9 then
        if rr ≤ 8 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 0)) else (1, 1, 0)) else (if cc ≤ 3 then (1, 1, 0) else (0, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 1) else (1, 0, 1)) else (1, 0, 1)) else (if cc ≤ 8 then (0, 0, 1) else (0, 0, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 0)) else (1, 0, 0)) else (if cc ≤ 3 then (0, 0, 0) else (0, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 0) else (1, 1, 0)) else (0, 1, 0)) else (if cc ≤ 8 then (0, 0, 1) else (1, 0, 1))))
      else
        if rr ≤ 10 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 0)) else (1, 1, 1)) else (if cc ≤ 3 then (1, 0, 1) else (0, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 1) else (1, 0, 0)) else (1, 1, 0)) else (if cc ≤ 8 then (1, 1, 1) else (1, 0, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 0)) else (1, 0, 1)) else (if cc ≤ 3 then (0, 1, 1) else (0, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 0) else (1, 1, 1)) else (0, 0, 1)) else (if cc ≤ 8 then (1, 1, 1) else (0, 0, 1))))
    else
      if rr ≤ 13 then
        if rr ≤ 12 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 1)) else (1, 1, 0)) else (if cc ≤ 3 then (1, 1, 1) else (1, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 0) else (0, 1, 1)) else (0, 1, 0)) else (if cc ≤ 8 then (0, 1, 0) else (0, 1, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 1)) else (1, 0, 0)) else (if cc ≤ 3 then (0, 0, 1) else (1, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 1) else (0, 0, 0)) else (1, 0, 1)) else (if cc ≤ 8 then (0, 1, 0) else (1, 1, 1))))
      else
        if rr ≤ 14 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 1)) else (1, 1, 1)) else (if cc ≤ 3 then (1, 0, 0) else (1, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 0) else (0, 1, 0)) else (0, 0, 1)) else (if cc ≤ 8 then (1, 0, 0) else (1, 1, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 1)) else (1, 0, 1)) else (if cc ≤ 3 then (0, 1, 0) else (1, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 1) else (0, 0, 1)) else (1, 1, 0)) else (if cc ≤ 8 then (1, 0, 0) else (0, 1, 1))))

private def fineY249 (r : Fin 16) (c : Fin 10) : ZMod 31 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 7 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 8) else (if cc ≤ 3 then 26 else 30)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 21 else 12) else 28) else (if cc ≤ 8 then 11 else 20)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 13) else 22) else (if cc ≤ 3 then 3 else 8)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 7 else 2) else 27) else (if cc ≤ 8 then 20 else 30)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 18) else 24) else (if cc ≤ 3 then 12 else 14)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 11 else 17) else 10) else (if cc ≤ 8 then 8 else 25)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 8) else 4) else (if cc ≤ 3 then 2 else 29)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 25 else 20) else 21) else (if cc ≤ 8 then 3 else 30)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 22) else 12) else (if cc ≤ 3 then 27 else 26)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 23 else 13) else 16) else (if cc ≤ 8 then 9 else 30)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 17) else 20) else (if cc ≤ 3 then 26 else 6)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 9 else 1) else 24) else (if cc ≤ 8 then 21 else 28)))
      else
        if rr ≤ 6 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 29) else 16) else (if cc ≤ 3 then 1 else 5)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 21 else 6) else 28) else (if cc ≤ 8 then 4 else 30)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 18) else 30) else (if cc ≤ 3 then 4 else 2)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 28 else 6) else 11) else (if cc ≤ 8 then 13 else 9)))
  else
    if rr ≤ 11 then
      if rr ≤ 9 then
        if rr ≤ 8 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 29) else 11) else (if cc ≤ 3 then 1 else 18)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 12 else 17) else 13) else (if cc ≤ 8 then 20 else 6)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 20) else (if cc ≤ 3 then 5 else 15)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 2 else 16) else 19) else (if cc ≤ 8 then 3 else 26)))
      else
        if rr ≤ 10 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 29) else 6) else (if cc ≤ 3 then 12 else 22)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 20 else 25) else 30) else (if cc ≤ 8 then 16 else 4)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 12) else 17) else (if cc ≤ 3 then 4 else 7)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 21 else 18) else 16) else (if cc ≤ 8 then 6 else 20)))
    else
      if rr ≤ 13 then
        if rr ≤ 12 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 25) else 1) else (if cc ≤ 3 then 2 else 26)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 8 else 13) else 21) else (if cc ≤ 8 then 16 else 30)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 8) else 17) else (if cc ≤ 3 then 4 else 24)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 13 else 14) else 2) else (if cc ≤ 8 then 30 else 25)))
      else
        if rr ≤ 14 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 10) else 14) else (if cc ≤ 3 then 6 else 7)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 13 else 11) else 30) else (if cc ≤ 8 then 4 else 22)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 30) else 14) else (if cc ≤ 3 then 27 else 2)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 10 else 9) else 4) else (if cc ≤ 8 then 6 else 7)))

private lemma sq249_nz : ∀ m : Fin 15, sq249 m ≠ 0 := by
  decide +kernel

private lemma sq249_inj : Function.Injective sq249 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq249_chi : ∀ m : Fin 15, ∀ d : ZMod 31, chi249 (sq249 m * d) = chi249 d := by
  decide +kernel

private lemma seed249_ok : checkQuadSeed coarseH249 fineY249 chi249 = true := by
  decide +kernel

/-- New world-record lower bound `8 ≤ maxMOLS 249` (improving `7` in Miller et al. 2024 and Rosin 2026). -/
theorem eight_le_maxMOLS_249 : 8 ≤ maxMOLS 249 :=
  le_maxMOLS_of_primeQuadSeed (h := 8) (q := 31) (s := 15) (k := 8)
    (by decide) (by decide) (by decide)
    gf8Equiv sq249 chi249 rfl sq249_nz sq249_inj sq249_chi
    coarseH249 fineY249 seed249_ok holeGF9 (0, 0) holeGF9_zero

end OrderTwoFortyNine

/-! ## Order `n = 345 = 8 * 43 + 1` -/

section OrderThreeFortyFive

private instance primeFact43_h8 : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩

private def sq345 (i : Fin 21) : ZMod 43 :=
  let k := i.1
  if k ≤ 10 then
    if k ≤ 5 then
      if k ≤ 2 then
        if k ≤ 1 then
          if k ≤ 0 then
            1
          else
            4
        else
          6
      else
        if k ≤ 4 then
          if k ≤ 3 then
            9
          else
            10
        else
          11
    else
      if k ≤ 8 then
        if k ≤ 7 then
          if k ≤ 6 then
            13
          else
            14
        else
          15
      else
        if k ≤ 9 then
          16
        else
          17
  else
    if k ≤ 15 then
      if k ≤ 13 then
        if k ≤ 12 then
          if k ≤ 11 then
            21
          else
            23
        else
          24
      else
        if k ≤ 14 then
          25
        else
          31
    else
      if k ≤ 18 then
        if k ≤ 17 then
          if k ≤ 16 then
            35
          else
            36
        else
          38
      else
        if k ≤ 19 then
          40
        else
          41

private def chi345 (i : ZMod 43) : Int :=
  let k := i.val
  if k ≤ 21 then
    if k ≤ 10 then
      if k ≤ 5 then
        if k ≤ 2 then
          if k ≤ 1 then
            if k ≤ 0 then
              0
            else
              1
          else
            -1
        else
          if k ≤ 4 then
            if k ≤ 3 then
              -1
            else
              1
          else
            -1
      else
        if k ≤ 8 then
          if k ≤ 7 then
            if k ≤ 6 then
              1
            else
              -1
          else
            -1
        else
          if k ≤ 9 then
            1
          else
            1
    else
      if k ≤ 16 then
        if k ≤ 13 then
          if k ≤ 12 then
            if k ≤ 11 then
              1
            else
              -1
          else
            1
        else
          if k ≤ 15 then
            if k ≤ 14 then
              1
            else
              1
          else
            1
      else
        if k ≤ 19 then
          if k ≤ 18 then
            if k ≤ 17 then
              1
            else
              -1
          else
            -1
        else
          if k ≤ 20 then
            -1
          else
            1
  else
    if k ≤ 32 then
      if k ≤ 27 then
        if k ≤ 24 then
          if k ≤ 23 then
            if k ≤ 22 then
              -1
            else
              1
          else
            1
        else
          if k ≤ 26 then
            if k ≤ 25 then
              1
            else
              -1
          else
            -1
      else
        if k ≤ 30 then
          if k ≤ 29 then
            if k ≤ 28 then
              -1
            else
              -1
          else
            -1
        else
          if k ≤ 31 then
            1
          else
            -1
    else
      if k ≤ 37 then
        if k ≤ 35 then
          if k ≤ 34 then
            if k ≤ 33 then
              -1
            else
              -1
          else
            1
        else
          if k ≤ 36 then
            1
          else
            -1
      else
        if k ≤ 40 then
          if k ≤ 39 then
            if k ≤ 38 then
              1
            else
              -1
          else
            1
        else
          if k ≤ 41 then
            1
          else
            -1

private def coarseH345 (r : Fin 16) (c : Fin 10) : GF8Vec :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 7 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 3 then (0, 0, 0) else (0, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 8 then (0, 0, 0) else (0, 0, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 0)) else (0, 1, 0)) else (if cc ≤ 3 then (1, 1, 0) else (0, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 1) else (0, 1, 1)) else (1, 1, 1)) else (if cc ≤ 8 then (0, 0, 0) else (1, 0, 0))))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 0)) else (0, 0, 1)) else (if cc ≤ 3 then (0, 1, 1) else (0, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 0) else (0, 0, 1)) else (0, 1, 1)) else (if cc ≤ 8 then (1, 1, 0) else (1, 0, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 0)) else (0, 1, 1)) else (if cc ≤ 3 then (1, 0, 1) else (0, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 1) else (0, 1, 0)) else (1, 0, 0)) else (if cc ≤ 8 then (1, 1, 0) else (0, 0, 0))))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 1)) else (0, 0, 0)) else (if cc ≤ 3 then (0, 0, 1) else (1, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 1) else (1, 1, 0)) else (1, 1, 1)) else (if cc ≤ 8 then (0, 1, 1) else (0, 1, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 1)) else (0, 1, 0)) else (if cc ≤ 3 then (1, 1, 1) else (1, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 0) else (1, 0, 1)) else (0, 0, 0)) else (if cc ≤ 8 then (0, 1, 1) else (1, 1, 0))))
      else
        if rr ≤ 6 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 1)) else (0, 0, 1)) else (if cc ≤ 3 then (0, 1, 0) else (1, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 1) else (1, 1, 1)) else (1, 0, 0)) else (if cc ≤ 8 then (1, 0, 1) else (1, 1, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 1)) else (0, 1, 1)) else (if cc ≤ 3 then (1, 0, 0) else (1, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 0) else (1, 0, 0)) else (0, 1, 1)) else (if cc ≤ 8 then (1, 0, 1) else (0, 1, 0))))
  else
    if rr ≤ 11 then
      if rr ≤ 9 then
        if rr ≤ 8 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 0)) else (1, 1, 0)) else (if cc ≤ 3 then (1, 1, 0) else (0, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 1) else (1, 0, 1)) else (1, 0, 1)) else (if cc ≤ 8 then (0, 0, 1) else (0, 0, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 0)) else (1, 0, 0)) else (if cc ≤ 3 then (0, 0, 0) else (0, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 0) else (1, 1, 0)) else (0, 1, 0)) else (if cc ≤ 8 then (0, 0, 1) else (1, 0, 1))))
      else
        if rr ≤ 10 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 0)) else (1, 1, 1)) else (if cc ≤ 3 then (1, 0, 1) else (0, 1, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 1) else (1, 0, 0)) else (1, 1, 0)) else (if cc ≤ 8 then (1, 1, 1) else (1, 0, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 0)) else (1, 0, 1)) else (if cc ≤ 3 then (0, 1, 1) else (0, 1, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 0) else (1, 1, 1)) else (0, 0, 1)) else (if cc ≤ 8 then (1, 1, 1) else (0, 0, 1))))
    else
      if rr ≤ 13 then
        if rr ≤ 12 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 1)) else (1, 1, 0)) else (if cc ≤ 3 then (1, 1, 1) else (1, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 0) else (0, 1, 1)) else (0, 1, 0)) else (if cc ≤ 8 then (0, 1, 0) else (0, 1, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 0, 1)) else (1, 0, 0)) else (if cc ≤ 3 then (0, 0, 1) else (1, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 0, 1) else (0, 0, 0)) else (1, 0, 1)) else (if cc ≤ 8 then (0, 1, 0) else (1, 1, 1))))
      else
        if rr ≤ 14 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 1)) else (1, 1, 1)) else (if cc ≤ 3 then (1, 0, 0) else (1, 0, 1))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 0) else (0, 1, 0)) else (0, 0, 1)) else (if cc ≤ 8 then (1, 0, 0) else (1, 1, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 1)) else (1, 0, 1)) else (if cc ≤ 3 then (0, 1, 0) else (1, 0, 0))) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then (0, 1, 1) else (0, 0, 1)) else (1, 1, 0)) else (if cc ≤ 8 then (1, 0, 0) else (0, 1, 1))))

private def fineY345 (r : Fin 16) (c : Fin 10) : ZMod 43 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 7 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 38) else 33) else (if cc ≤ 3 then 28 else 36)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 14 else 32) else 3) else (if cc ≤ 8 then 9 else 11)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 17) else 2) else (if cc ≤ 3 then 25 else 8)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 16 else 40) else 37) else (if cc ≤ 8 then 30 else 29)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 29) else 37) else (if cc ≤ 3 then 20 else 19)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 10 else 30) else 35) else (if cc ≤ 8 then 5 else 17)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 18) else 21) else (if cc ≤ 3 then 37 else 13)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 19 else 40) else 3) else (if cc ≤ 8 then 4 else 7)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 27) else 21) else (if cc ≤ 3 then 19 else 14)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 6 else 12) else 41) else (if cc ≤ 8 then 28 else 5)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 10) else 11) else (if cc ≤ 3 then 3 else 24)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 7 else 35) else 40) else (if cc ≤ 8 then 23 else 28)))
      else
        if rr ≤ 6 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 34) else 24) else (if cc ≤ 3 then 16 else 26)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 27 else 5) else 14) else (if cc ≤ 8 then 3 else 23)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 8) else 33) else (if cc ≤ 3 then 22 else 26)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 27 else 40) else 20) else (if cc ≤ 8 then 10 else 17)))
  else
    if rr ≤ 11 then
      if rr ≤ 9 then
        if rr ≤ 8 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 30 else 6)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 13 else 33) else 17) else (if cc ≤ 8 then 31 else 19)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 32) else 26) else (if cc ≤ 3 then 11 else 2)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 8 else 9) else 21) else (if cc ≤ 8 then 18 else 39)))
      else
        if rr ≤ 10 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 31) else 40) else (if cc ≤ 3 then 14 else 42)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 20 else 3) else 12) else (if cc ≤ 8 then 13 else 38)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 23) else 5) else (if cc ≤ 3 then 25 else 21)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 33 else 6) else 28) else (if cc ≤ 8 then 20 else 1)))
    else
      if rr ≤ 13 then
        if rr ≤ 12 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 33) else (if cc ≤ 3 then 40 else 41)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 35 else 2) else 18) else (if cc ≤ 8 then 21 else 38)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 20) else 17) else (if cc ≤ 3 then 1 else 5)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 16 else 36) else 2) else (if cc ≤ 8 then 30 else 31)))
      else
        if rr ≤ 14 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 24) else 27) else (if cc ≤ 3 then 21 else 3)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 15 else 5) else 17) else (if cc ≤ 8 then 7 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 16) else 4) else (if cc ≤ 3 then 20 else 31)) else (if cc ≤ 7 then (if cc ≤ 6 then (if cc ≤ 5 then 30 else 35) else 38) else (if cc ≤ 8 then 21 else 42)))

private lemma sq345_nz : ∀ m : Fin 21, sq345 m ≠ 0 := by
  decide +kernel

private lemma sq345_inj : Function.Injective sq345 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq345_chi : ∀ m : Fin 21, ∀ d : ZMod 43, chi345 (sq345 m * d) = chi345 d := by
  decide +kernel

private lemma seed345_ok : checkQuadSeed coarseH345 fineY345 chi345 = true := by
  decide +kernel

/-- New world-record lower bound `8 ≤ maxMOLS 345` (improving `7` in Miller et al. 2024 and Rosin 2026). -/
theorem eight_le_maxMOLS_345 : 8 ≤ maxMOLS 345 :=
  le_maxMOLS_of_primeQuadSeed (h := 8) (q := 43) (s := 21) (k := 8)
    (by decide) (by decide) (by decide)
    gf8Equiv sq345 chi345 rfl sq345_nz sq345_inj sq345_chi
    coarseH345 fineY345 seed345_ok holeGF9 (0, 0) holeGF9_zero

end OrderThreeFortyFive

end TruthMines.MolsSmallOrderBounds
