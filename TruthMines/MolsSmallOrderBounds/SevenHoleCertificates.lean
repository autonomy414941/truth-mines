import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import TruthMines.MolsSmallOrderBounds.RelativeDifferenceDevelopment

/-!
# Seven-Hole Quadratic-Character RDM Certificates (`n = 134, 190, 204, 218, 260, 330, 498`)

Pure-kernel (`decide +kernel`) lower-bound certificates proving `7 ≤ maxMOLS n` at seven orders
`n = 7 * q + 1 < 500` where both Miller–Abel–Valkov–Fraser (*Symmetry* 16(12), 1678, 2024) and
Rosin (`arXiv:2611.16299`, November 2026) list `N(n) ≥ 6`.
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-- Additive vector representation of `GF(8) = F_2[X]/(X^3 + X + 1)`. -/
abbrev GF8Vec := ZMod 2 × ZMod 2 × ZMod 2

def gf8ToFin (v : GF8Vec) : Fin 8 :=
  ⟨v.1.val + 2 * v.2.1.val + 4 * v.2.2.val, by
    have h0 := v.1.val_lt; have h1 := v.2.1.val_lt; have h2 := v.2.2.val_lt; omega⟩

def finToGF8 (i : Fin 8) : GF8Vec :=
  (((i.1 % 2 : ℕ) : ZMod 2), (((i.1 / 2) % 2 : ℕ) : ZMod 2), (((i.1 / 4) % 2 : ℕ) : ZMod 2))

lemma gf8_left_inv : Function.LeftInverse finToGF8 gf8ToFin := by
  intro x; revert x; decide +kernel

lemma gf8_right_inv : Function.RightInverse finToGF8 gf8ToFin := by
  intro i; revert i; decide +kernel

def gf8Equiv : GF8Vec ≃ Fin 8 where
  toFun := gf8ToFin
  invFun := finToGF8
  left_inv := gf8_left_inv
  right_inv := gf8_right_inv

/-- Multiplication in `GF(8) = F_2[X]/(X^3 + X + 1)`. -/
def gf8Mul (x y : GF8Vec) : GF8Vec :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2
  let b0 := y.1; let b1 := y.2.1; let b2 := y.2.2
  let p0 := a0 * b0
  let p1 := a0 * b1 + a1 * b0
  let p2 := a0 * b2 + a1 * b1 + a2 * b0
  let p3 := a1 * b2 + a2 * b1
  let p4 := a2 * b2
  (p0 + p3, p1 + p3 + p4, p2 + p4)

lemma gf8Mul_sub (x y₁ y₂ : GF8Vec) : gf8Mul x y₁ - gf8Mul x y₂ = gf8Mul x (y₁ - y₂) := by
  rcases x with ⟨a0, a1, a2⟩; rcases y₁ with ⟨b0, b1, b2⟩; rcases y₂ with ⟨c0, c1, c2⟩
  ext <;> dsimp [gf8Mul] <;> ring

def gf8Slopes (s : Fin 7) (y : GF8Vec) : GF8Vec :=
  gf8Mul (finToGF8 s.succ) y

private lemma gf8Slopes_inj : ∀ s : Fin 7, ∀ y : GF8Vec, gf8Slopes s y = 0 → y = 0 := by
  decide +kernel

private lemma gf8Slopes_diff : ∀ a b : Fin 7, a ≠ b → ∀ y : GF8Vec, gf8Slopes a y = gf8Slopes b y → y = 0 := by
  decide +kernel

/-- Shared `OA(64, 8, 9)` hole-filling orthogonal array over `GF(8)`. -/
noncomputable def holeGF8 : OrthogonalArray (GF8Vec × GF8Vec) 8 9 :=
  linearSlopeOA gf8Equiv gf8Slopes (fun s => gf8Mul_sub (finToGF8 s.succ)) gf8Slopes_inj gf8Slopes_diff

lemma holeGF8_zero (c : Fin 9) : holeGF8.entry (0, 0) c = 0 := by
  dsimp [holeGF8, linearSlopeOA, linearSlopeEntry]
  split_ifs
  · rfl
  · rfl
  · have h0 : gf8Slopes ⟨c.1 - 2, by omega⟩ 0 + 0 = 0 := by
      dsimp [gf8Slopes, gf8Mul]; ext <;> simp
    rw [h0]; rfl

def zmod7Equiv : ZMod 7 ≃ Fin 7 := Equiv.refl (Fin 7)

/-! ## Order `n = 134 = 7 * 19 + 1` -/

section OrderOneThirtyFour

private instance primeFact19 : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩

private def sq134 (i : Fin 9) : ZMod 19 :=
  let k := i.1
  if k ≤ 4 then
    if k ≤ 2 then
      if k ≤ 1 then
        if k ≤ 0 then
          1
        else
          4
      else
        5
    else
      if k ≤ 3 then
        6
      else
        7
  else
    if k ≤ 6 then
      if k ≤ 5 then
        9
      else
        11
    else
      if k ≤ 7 then
        16
      else
        17

private def chi134 (i : ZMod 19) : Int :=
  let k := i.val
  if k ≤ 9 then
    if k ≤ 4 then
      if k ≤ 2 then
        if k ≤ 1 then
          if k ≤ 0 then
            0
          else
            1
        else
          -1
      else
        if k ≤ 3 then
          -1
        else
          1
    else
      if k ≤ 7 then
        if k ≤ 6 then
          if k ≤ 5 then
            1
          else
            1
        else
          1
      else
        if k ≤ 8 then
          -1
        else
          1
  else
    if k ≤ 14 then
      if k ≤ 12 then
        if k ≤ 11 then
          if k ≤ 10 then
            -1
          else
            1
        else
          -1
      else
        if k ≤ 13 then
          -1
        else
          -1
    else
      if k ≤ 16 then
        if k ≤ 15 then
          -1
        else
          1
      else
        if k ≤ 17 then
          1
        else
          -1

private def coarseH134 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 0) else (if cc ≤ 3 then 0 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 0) else (if cc ≤ 7 then 0 else 0)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 1) else (if cc ≤ 3 then 1 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 3) else (if cc ≤ 7 then 5 else 6)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 0) else (if cc ≤ 3 then 2 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 6) else (if cc ≤ 7 then 5 else 4)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 5) else (if cc ≤ 3 then 4 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 5) else (if cc ≤ 7 then 2 else 6)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 1) else (if cc ≤ 3 then 2 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 4) else (if cc ≤ 7 then 3 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 4) else (if cc ≤ 3 then 6 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 2) else (if cc ≤ 7 then 4 else 0)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 0 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 1) else (if cc ≤ 7 then 6 else 3)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 6) else (if cc ≤ 3 then 5 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 4) else (if cc ≤ 7 then 0 else 5)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 2) else (if cc ≤ 3 then 6 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 3) else (if cc ≤ 7 then 3 else 5)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 6) else (if cc ≤ 3 then 3 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 2 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 3) else (if cc ≤ 3 then 1 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 0) else (if cc ≤ 7 then 1 else 4)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 5) else (if cc ≤ 3 then 3 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 6) else (if cc ≤ 7 then 4 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 2) else (if cc ≤ 3 then 5 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 5) else (if cc ≤ 7 then 1 else 2)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 3) else (if cc ≤ 3 then 4 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 2) else (if cc ≤ 7 then 6 else 1)))

private def fineY134 (r : Fin 14) (c : Fin 9) : ZMod 19 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 11) else (if cc ≤ 3 then 18 else 17)) else (if cc ≤ 6 then (if cc ≤ 5 then 16 else 13) else (if cc ≤ 7 then 7 else 10)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 2) else (if cc ≤ 3 then 10 else 12)) else (if cc ≤ 6 then (if cc ≤ 5 then 7 else 15) else (if cc ≤ 7 then 5 else 13)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 15) else (if cc ≤ 3 then 16 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 7 else 8) else (if cc ≤ 7 then 13 else 11)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 9) else 3) else (if cc ≤ 3 then 10 else 15)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 7) else (if cc ≤ 7 then 14 else 16)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 14) else 1) else (if cc ≤ 3 then 12 else 9)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 5) else (if cc ≤ 7 then 7 else 8)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 16) else (if cc ≤ 3 then 7 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 18) else (if cc ≤ 7 then 1 else 4)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 10) else 8) else (if cc ≤ 3 then 11 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 12 else 5) else (if cc ≤ 7 then 16 else 4)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 11) else (if cc ≤ 3 then 10 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 8 else 12) else (if cc ≤ 7 then 2 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 14) else 8) else (if cc ≤ 3 then 10 else 17)) else (if cc ≤ 6 then (if cc ≤ 5 then 18 else 4) else (if cc ≤ 7 then 15 else 1)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 17) else 12) else (if cc ≤ 3 then 9 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 15 else 10) else (if cc ≤ 7 then 5 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 15) else 5) else (if cc ≤ 3 then 11 else 14)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 18 else 3)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 4) else (if cc ≤ 3 then 18 else 10)) else (if cc ≤ 6 then (if cc ≤ 5 then 14 else 9) else (if cc ≤ 7 then 3 else 5)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 16) else 9) else (if cc ≤ 3 then 7 else 15)) else (if cc ≤ 6 then (if cc ≤ 5 then 17 else 12) else (if cc ≤ 7 then 6 else 13)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 8) else 12) else (if cc ≤ 3 then 7 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 18 else 17) else (if cc ≤ 7 then 10 else 3)))

private lemma sq134_nz : ∀ m : Fin 9, sq134 m ≠ 0 := by
  decide +kernel

private lemma sq134_inj : Function.Injective sq134 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq134_chi : ∀ m : Fin 9, ∀ d : ZMod 19, chi134 (sq134 m * d) = chi134 d := by
  decide +kernel

private lemma seed134_ok : checkQuadSeed coarseH134 fineY134 chi134 = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 134` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_134 : 7 ≤ maxMOLS 134 :=
  le_maxMOLS_of_primeQuadSeed (h := 7) (q := 19) (s := 9) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv sq134 chi134 rfl sq134_nz sq134_inj sq134_chi
    coarseH134 fineY134 seed134_ok holeGF8 (0, 0) holeGF8_zero

end OrderOneThirtyFour

/-! ## Order `n = 190 = 7 * 27 + 1` -/

section OrderOneNinety

abbrev GF27Vec := ZMod 3 × ZMod 3 × ZMod 3

def gf27ToFin (v : GF27Vec) : Fin 27 :=
  ⟨v.1.val + 3 * v.2.1.val + 9 * v.2.2.val, by
    have h0 := v.1.val_lt; have h1 := v.2.1.val_lt; have h2 := v.2.2.val_lt; omega⟩

def finToGF27 (i : Fin 27) : GF27Vec :=
  (((i.1 % 3 : ℕ) : ZMod 3), (((i.1 / 3) % 3 : ℕ) : ZMod 3), (((i.1 / 9) % 3 : ℕ) : ZMod 3))

lemma gf27_left_inv : Function.LeftInverse finToGF27 gf27ToFin := by
  intro x; revert x; decide +kernel

lemma gf27_right_inv : Function.RightInverse finToGF27 gf27ToFin := by
  intro i; revert i; decide +kernel

def gf27Equiv : GF27Vec ≃ Fin 27 where
  toFun := gf27ToFin
  invFun := finToGF27
  left_inv := gf27_left_inv
  right_inv := gf27_right_inv

/-- Multiplication in `GF(27) = F_3[X]/(X^3 + 2X + 2)`. -/
def gf27Mul (x y : GF27Vec) : GF27Vec :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2
  let b0 := y.1; let b1 := y.2.1; let b2 := y.2.2
  let p0 := a0 * b0
  let p1 := a0 * b1 + a1 * b0
  let p2 := a0 * b2 + a1 * b1 + a2 * b0
  let p3 := a1 * b2 + a2 * b1
  let p4 := a2 * b2
  (p0 + p3, p1 + p3 + p4, p2 + p4)

private lemma gf27Mul_sub (x y₁ y₂ : GF27Vec) : gf27Mul x y₁ - gf27Mul x y₂ = gf27Mul x (y₁ - y₂) := by
  rcases x with ⟨a0, a1, a2⟩; rcases y₁ with ⟨b0, b1, b2⟩; rcases y₂ with ⟨c0, c1, c2⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Mul_assoc (x y z : GF27Vec) : gf27Mul (gf27Mul x y) z = gf27Mul x (gf27Mul y z) := by
  rcases x with ⟨a0, a1, a2⟩; rcases y with ⟨b0, b1, b2⟩; rcases z with ⟨c0, c1, c2⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Mul_one (x : GF27Vec) : gf27Mul x (1, 0, 0) = x := by
  rcases x with ⟨a0, a1, a2⟩
  ext <;> dsimp [gf27Mul] <;> ring

private lemma gf27Mul_zero (x : GF27Vec) : gf27Mul 0 x = 0 := by
  rcases x with ⟨a0, a1, a2⟩
  ext <;> dsimp [gf27Mul] <;> ring

private def sq27 (i : Fin 13) : GF27Vec :=
  let k := i.1
  if k ≤ 6 then
    if k ≤ 3 then
      if k ≤ 1 then
        if k ≤ 0 then
          (1, 0, 0)
        else
          (0, 1, 0)
      else
        if k ≤ 2 then
          (1, 1, 0)
        else
          (2, 1, 0)
    else
      if k ≤ 5 then
        if k ≤ 4 then
          (0, 0, 1)
        else
          (2, 0, 1)
      else
        (0, 1, 1)
  else
    if k ≤ 9 then
      if k ≤ 8 then
        if k ≤ 7 then
          (1, 1, 1)
        else
          (0, 2, 1)
      else
        (1, 2, 1)
    else
      if k ≤ 11 then
        if k ≤ 10 then
          (2, 0, 2)
        else
          (1, 1, 2)
      else
        (1, 2, 2)

private def inv27 (i : GF27Vec) : GF27Vec :=
  let k := (gf27ToFin i).1
  if k ≤ 13 then
    if k ≤ 6 then
      if k ≤ 3 then
        if k ≤ 1 then
          if k ≤ 0 then
            (0, 0, 0)
          else
            (1, 0, 0)
        else
          if k ≤ 2 then
            (2, 0, 0)
          else
            (2, 0, 1)
      else
        if k ≤ 5 then
          if k ≤ 4 then
            (0, 2, 1)
          else
            (0, 1, 1)
        else
          (1, 0, 2)
    else
      if k ≤ 10 then
        if k ≤ 8 then
          if k ≤ 7 then
            (0, 2, 2)
          else
            (0, 1, 2)
        else
          if k ≤ 9 then
            (1, 1, 2)
          else
            (2, 2, 2)
      else
        if k ≤ 12 then
          if k ≤ 11 then
            (0, 1, 0)
          else
            (2, 1, 0)
        else
          (2, 0, 2)
  else
    if k ≤ 20 then
      if k ≤ 17 then
        if k ≤ 15 then
          if k ≤ 14 then
            (2, 1, 2)
          else
            (1, 1, 0)
        else
          if k ≤ 16 then
            (1, 2, 2)
          else
            (0, 0, 2)
      else
        if k ≤ 19 then
          if k ≤ 18 then
            (2, 2, 1)
          else
            (0, 2, 0)
        else
          (1, 1, 1)
    else
      if k ≤ 23 then
        if k ≤ 22 then
          if k ≤ 21 then
            (2, 2, 0)
          else
            (0, 0, 1)
        else
          (2, 1, 1)
      else
        if k ≤ 25 then
          if k ≤ 24 then
            (1, 2, 0)
          else
            (1, 2, 1)
        else
          (1, 0, 1)

private def gf27Chi (i : GF27Vec) : Int :=
  let k := (gf27ToFin i).1
  if k ≤ 13 then
    if k ≤ 6 then
      if k ≤ 3 then
        if k ≤ 1 then
          if k ≤ 0 then
            0
          else
            1
        else
          if k ≤ 2 then
            -1
          else
            1
      else
        if k ≤ 5 then
          if k ≤ 4 then
            1
          else
            1
        else
          -1
    else
      if k ≤ 10 then
        if k ≤ 8 then
          if k ≤ 7 then
            -1
          else
            -1
        else
          if k ≤ 9 then
            1
          else
            -1
      else
        if k ≤ 12 then
          if k ≤ 11 then
            1
          else
            1
        else
          1
  else
    if k ≤ 20 then
      if k ≤ 17 then
        if k ≤ 15 then
          if k ≤ 14 then
            -1
          else
            1
        else
          if k ≤ 16 then
            1
          else
            -1
      else
        if k ≤ 19 then
          if k ≤ 18 then
            -1
          else
            -1
        else
          1
    else
      if k ≤ 23 then
        if k ≤ 22 then
          if k ≤ 21 then
            -1
          else
            1
        else
          -1
      else
        if k ≤ 25 then
          if k ≤ 24 then
            -1
          else
            1
        else
          -1

private def coarseH190 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 0) else (if cc ≤ 3 then 1 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 2) else (if cc ≤ 7 then 4 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 1) else (if cc ≤ 3 then 4 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 4) else (if cc ≤ 7 then 1 else 0)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 4) else (if cc ≤ 3 then 2 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 0 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 2) else (if cc ≤ 3 then 2 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 0) else (if cc ≤ 7 then 1 else 4)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 2) else (if cc ≤ 3 then 4 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 1) else (if cc ≤ 7 then 4 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 1 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 4) else (if cc ≤ 7 then 2 else 2)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 1) else (if cc ≤ 3 then 0 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 2) else (if cc ≤ 7 then 2 else 4)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 0) else (if cc ≤ 3 then 3 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 6) else (if cc ≤ 7 then 5 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 3) else (if cc ≤ 3 then 5 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 5) else (if cc ≤ 7 then 3 else 0)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 5) else (if cc ≤ 3 then 6 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 3) else (if cc ≤ 7 then 0 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 6) else (if cc ≤ 3 then 6 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 0) else (if cc ≤ 7 then 3 else 5)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 6) else (if cc ≤ 3 then 5 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 3) else (if cc ≤ 7 then 5 else 6)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 5) else (if cc ≤ 3 then 3 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 5) else (if cc ≤ 7 then 6 else 6)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 3) else (if cc ≤ 3 then 0 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 6) else (if cc ≤ 7 then 6 else 5)))

private def fineY190 (r : Fin 14) (c : Fin 9) : GF27Vec :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (2, 1, 0)) else (1, 2, 2)) else (if cc ≤ 3 then (2, 0, 2) else (2, 1, 1))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 1) else (2, 1, 2)) else (if cc ≤ 7 then (0, 1, 2) else (2, 2, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 2, 0)) else (2, 0, 1)) else (if cc ≤ 3 then (1, 1, 0) else (0, 0, 2))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 2) else (2, 1, 2)) else (if cc ≤ 7 then (0, 2, 0) else (0, 1, 1))))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 1)) else (2, 0, 0)) else (if cc ≤ 3 then (2, 0, 1) else (1, 2, 1))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 0) else (2, 1, 1)) else (if cc ≤ 7 then (2, 0, 2) else (1, 1, 0))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 0)) else (2, 2, 1)) else (if cc ≤ 3 then (1, 0, 2) else (2, 0, 1))) else (if cc ≤ 6 then (if cc ≤ 5 then (2, 1, 1) else (0, 0, 2)) else (if cc ≤ 7 then (0, 1, 0) else (0, 2, 1))))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (2, 1, 0)) else (1, 2, 1)) else (if cc ≤ 3 then (0, 0, 2) else (1, 2, 2))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 0, 2) else (0, 1, 0)) else (if cc ≤ 7 then (1, 1, 1) else (1, 1, 2))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 2)) else (2, 0, 2)) else (if cc ≤ 3 then (2, 2, 2) else (1, 1, 1))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 2) else (0, 0, 1)) else (if cc ≤ 7 then (0, 2, 0) else (2, 1, 1))))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 0)) else (0, 0, 2)) else (if cc ≤ 3 then (2, 1, 1) else (1, 0, 2))) else (if cc ≤ 6 then (if cc ≤ 5 then (2, 1, 2) else (2, 1, 0)) else (if cc ≤ 7 then (1, 0, 0) else (0, 1, 2))))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (2, 2, 2)) else (2, 2, 1)) else (if cc ≤ 3 then (2, 1, 2) else (0, 1, 2))) else (if cc ≤ 6 then (if cc ≤ 5 then (2, 0, 1) else (2, 0, 2)) else (if cc ≤ 7 then (0, 2, 2) else (1, 1, 2))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 1, 2)) else (2, 0, 0)) else (if cc ≤ 3 then (0, 1, 0) else (2, 1, 1))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 2, 0) else (0, 1, 1)) else (if cc ≤ 7 then (1, 0, 0) else (2, 1, 2))))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 1)) else (2, 1, 1)) else (if cc ≤ 3 then (0, 1, 0) else (0, 1, 1))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 2) else (1, 1, 1)) else (if cc ≤ 7 then (0, 2, 0) else (2, 1, 2))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (2, 1, 1)) else (0, 1, 0)) else (if cc ≤ 3 then (2, 1, 2) else (1, 1, 1))) else (if cc ≤ 6 then (if cc ≤ 5 then (2, 2, 1) else (0, 1, 1)) else (if cc ≤ 7 then (1, 2, 0) else (2, 0, 0))))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 2, 0)) else (2, 0, 0)) else (if cc ≤ 3 then (2, 1, 1) else (2, 0, 2))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 2, 2) else (0, 0, 2)) else (if cc ≤ 7 then (1, 0, 0) else (1, 2, 1))))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (2, 2, 2)) else (0, 1, 0)) else (if cc ≤ 3 then (2, 0, 2) else (2, 0, 0))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 1, 2) else (0, 2, 0)) else (if cc ≤ 7 then (1, 2, 2) else (1, 0, 2))))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (2, 1, 0)) else (0, 0, 1)) else (if cc ≤ 3 then (1, 2, 2) else (1, 0, 2))) else (if cc ≤ 6 then (if cc ≤ 5 then (1, 2, 0) else (2, 2, 0)) else (if cc ≤ 7 then (2, 1, 1) else (0, 1, 0))))

private def gf27Scale (m : Fin 13) (y : GF27Vec) : GF27Vec :=
  gf27Mul (sq27 m) y

private lemma inv27_mul : ∀ d : GF27Vec, d ≠ 0 → gf27Mul d (inv27 d) = (1, 0, 0) := by
  decide +kernel

private lemma sq27_nz : ∀ m : Fin 13, sq27 m ≠ 0 := by
  decide +kernel

private lemma sq27_inj : Function.Injective sq27 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma gf27Scale_nz (m : Fin 13) (d : GF27Vec) (hd : d ≠ 0) : gf27Scale m d ≠ 0 := by
  intro h0
  have h1 : gf27Mul (gf27Mul (sq27 m) d) (inv27 d) = gf27Mul 0 (inv27 d) :=
    congrArg (fun z => gf27Mul z (inv27 d)) h0
  rw [gf27Mul_assoc, inv27_mul d hd, gf27Mul_one, gf27Mul_zero] at h1
  exact sq27_nz m h1

private lemma gf27Scale_inj (d : GF27Vec) (hd : d ≠ 0) :
    Function.Injective (fun m : Fin 13 => gf27Scale m d) := by
  intro m₁ m₂ hEq
  have h1 : gf27Mul (gf27Mul (sq27 m₁) d) (inv27 d) = gf27Mul (gf27Mul (sq27 m₂) d) (inv27 d) :=
    congrArg (fun z => gf27Mul z (inv27 d)) hEq
  rw [gf27Mul_assoc, gf27Mul_assoc, inv27_mul d hd, gf27Mul_one, gf27Mul_one] at h1
  exact sq27_inj h1

private lemma gf27Scale_chi : ∀ m : Fin 13, ∀ d : GF27Vec, gf27Chi (gf27Scale m d) = gf27Chi d := by
  decide +kernel

private lemma seed190_ok : checkQuadSeed coarseH190 fineY190 gf27Chi = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 190` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_190 : 7 ≤ maxMOLS 190 :=
  le_maxMOLS_of_quadSeed (h := 7) (q := 27) (s := 13) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv gf27Equiv gf27Scale gf27Chi rfl
    (fun m y₁ y₂ => gf27Mul_sub (sq27 m) y₂ y₁)
    gf27Scale_nz gf27Scale_chi gf27Scale_inj
    coarseH190 fineY190 seed190_ok holeGF8 (0, 0) holeGF8_zero

end OrderOneNinety

/-! ## Order `n = 204 = 7 * 29 + 1` -/

section OrderTwoZeroFour

private instance primeFact29 : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩

private def sq204 (i : Fin 14) : ZMod 29 :=
  let k := i.1
  if k ≤ 6 then
    if k ≤ 3 then
      if k ≤ 1 then
        if k ≤ 0 then
          1
        else
          4
      else
        if k ≤ 2 then
          5
        else
          6
    else
      if k ≤ 5 then
        if k ≤ 4 then
          7
        else
          9
      else
        13
  else
    if k ≤ 10 then
      if k ≤ 8 then
        if k ≤ 7 then
          16
        else
          20
      else
        if k ≤ 9 then
          22
        else
          23
    else
      if k ≤ 12 then
        if k ≤ 11 then
          24
        else
          25
      else
        28

private def chi204 (i : ZMod 29) : Int :=
  let k := i.val
  if k ≤ 14 then
    if k ≤ 7 then
      if k ≤ 3 then
        if k ≤ 1 then
          if k ≤ 0 then
            0
          else
            1
        else
          if k ≤ 2 then
            -1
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
            1
          else
            1
    else
      if k ≤ 11 then
        if k ≤ 9 then
          if k ≤ 8 then
            -1
          else
            1
        else
          if k ≤ 10 then
            -1
          else
            -1
      else
        if k ≤ 13 then
          if k ≤ 12 then
            -1
          else
            1
        else
          -1
  else
    if k ≤ 21 then
      if k ≤ 18 then
        if k ≤ 16 then
          if k ≤ 15 then
            -1
          else
            1
        else
          if k ≤ 17 then
            -1
          else
            -1
      else
        if k ≤ 20 then
          if k ≤ 19 then
            -1
          else
            1
        else
          -1
    else
      if k ≤ 25 then
        if k ≤ 23 then
          if k ≤ 22 then
            1
          else
            1
        else
          if k ≤ 24 then
            1
          else
            1
      else
        if k ≤ 27 then
          if k ≤ 26 then
            -1
          else
            -1
        else
          1

private def coarseH204 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 0) else (if cc ≤ 3 then 1 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 2) else (if cc ≤ 7 then 4 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 1) else (if cc ≤ 3 then 4 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 4) else (if cc ≤ 7 then 1 else 0)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 4) else (if cc ≤ 3 then 2 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 0 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 2) else (if cc ≤ 3 then 2 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 0) else (if cc ≤ 7 then 1 else 4)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 2) else (if cc ≤ 3 then 4 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 1) else (if cc ≤ 7 then 4 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 1 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 4) else (if cc ≤ 7 then 2 else 2)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 1) else (if cc ≤ 3 then 0 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 2) else (if cc ≤ 7 then 2 else 4)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 0) else (if cc ≤ 3 then 3 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 6) else (if cc ≤ 7 then 5 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 3) else (if cc ≤ 3 then 5 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 5) else (if cc ≤ 7 then 3 else 0)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 5) else (if cc ≤ 3 then 6 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 3) else (if cc ≤ 7 then 0 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 6) else (if cc ≤ 3 then 6 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 0) else (if cc ≤ 7 then 3 else 5)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 6) else (if cc ≤ 3 then 5 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 3) else (if cc ≤ 7 then 5 else 6)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 5) else (if cc ≤ 3 then 3 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 5) else (if cc ≤ 7 then 6 else 6)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 3) else (if cc ≤ 3 then 0 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 6) else (if cc ≤ 7 then 6 else 5)))

private def fineY204 (r : Fin 14) (c : Fin 9) : ZMod 29 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 24) else (if cc ≤ 3 then 21 else 12)) else (if cc ≤ 6 then (if cc ≤ 5 then 18 else 6) else (if cc ≤ 7 then 15 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 10) else 9) else (if cc ≤ 3 then 4 else 11)) else (if cc ≤ 6 then (if cc ≤ 5 then 20 else 21) else (if cc ≤ 7 then 3 else 14)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 2) else (if cc ≤ 3 then 11 else 9)) else (if cc ≤ 6 then (if cc ≤ 5 then 26 else 1) else (if cc ≤ 7 then 16 else 7)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 10) else 2) else (if cc ≤ 3 then 22 else 7)) else (if cc ≤ 6 then (if cc ≤ 5 then 12 else 8) else (if cc ≤ 7 then 16 else 17)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 1) else (if cc ≤ 3 then 17 else 22)) else (if cc ≤ 6 then (if cc ≤ 5 then 21 else 8) else (if cc ≤ 7 then 24 else 4)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 9) else 16) else (if cc ≤ 3 then 24 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 7) else (if cc ≤ 7 then 18 else 12)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 8) else (if cc ≤ 3 then 21 else 10)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 11) else (if cc ≤ 7 then 7 else 6)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 26) else 27) else (if cc ≤ 3 then 10 else 16)) else (if cc ≤ 6 then (if cc ≤ 5 then 7 else 6) else (if cc ≤ 7 then 11 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 6) else (if cc ≤ 3 then 17 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 12 else 10) else (if cc ≤ 7 then 3 else 25)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 13) else 10) else (if cc ≤ 3 then 26 else 17)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 28) else (if cc ≤ 7 then 8 else 20)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 8) else 24) else (if cc ≤ 3 then 5 else 17)) else (if cc ≤ 6 then (if cc ≤ 5 then 15 else 4) else (if cc ≤ 7 then 7 else 22)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 26) else (if cc ≤ 3 then 24 else 13)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 8) else (if cc ≤ 7 then 6 else 25)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 4) else (if cc ≤ 3 then 7 else 15)) else (if cc ≤ 6 then (if cc ≤ 5 then 25 else 23) else (if cc ≤ 7 then 19 else 11)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 21) else 27) else (if cc ≤ 3 then 5 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 16 else 18) else (if cc ≤ 7 then 7 else 2)))

private lemma sq204_nz : ∀ m : Fin 14, sq204 m ≠ 0 := by
  decide +kernel

private lemma sq204_inj : Function.Injective sq204 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq204_chi : ∀ m : Fin 14, ∀ d : ZMod 29, chi204 (sq204 m * d) = chi204 d := by
  decide +kernel

private lemma seed204_ok : checkQuadSeed coarseH204 fineY204 chi204 = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 204` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_204 : 7 ≤ maxMOLS 204 :=
  le_maxMOLS_of_primeQuadSeed (h := 7) (q := 29) (s := 14) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv sq204 chi204 rfl sq204_nz sq204_inj sq204_chi
    coarseH204 fineY204 seed204_ok holeGF8 (0, 0) holeGF8_zero

end OrderTwoZeroFour

/-! ## Order `n = 218 = 7 * 31 + 1` -/

section OrderTwoEighteen

private instance primeFact31 : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩

private def sq218 (i : Fin 15) : ZMod 31 :=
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

private def chi218 (i : ZMod 31) : Int :=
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

private def coarseH218 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 0) else (if cc ≤ 3 then 1 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 2) else (if cc ≤ 7 then 4 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 1) else (if cc ≤ 3 then 4 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 4) else (if cc ≤ 7 then 1 else 0)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 4) else (if cc ≤ 3 then 2 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 0 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 2) else (if cc ≤ 3 then 2 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 0) else (if cc ≤ 7 then 1 else 4)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 2) else (if cc ≤ 3 then 4 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 1) else (if cc ≤ 7 then 4 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 1 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 4) else (if cc ≤ 7 then 2 else 2)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 1) else (if cc ≤ 3 then 0 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 2) else (if cc ≤ 7 then 2 else 4)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 0) else (if cc ≤ 3 then 3 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 6) else (if cc ≤ 7 then 5 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 3) else (if cc ≤ 3 then 5 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 5) else (if cc ≤ 7 then 3 else 0)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 5) else (if cc ≤ 3 then 6 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 3) else (if cc ≤ 7 then 0 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 6) else (if cc ≤ 3 then 6 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 0) else (if cc ≤ 7 then 3 else 5)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 6) else (if cc ≤ 3 then 5 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 3) else (if cc ≤ 7 then 5 else 6)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 5) else (if cc ≤ 3 then 3 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 5) else (if cc ≤ 7 then 6 else 6)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 3) else (if cc ≤ 3 then 0 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 6) else (if cc ≤ 7 then 6 else 5)))

private def fineY218 (r : Fin 14) (c : Fin 9) : ZMod 31 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 14) else 11) else (if cc ≤ 3 then 24 else 10)) else (if cc ≤ 6 then (if cc ≤ 5 then 26 else 22) else (if cc ≤ 7 then 30 else 19)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 24) else (if cc ≤ 3 then 29 else 16)) else (if cc ≤ 6 then (if cc ≤ 5 then 8 else 26) else (if cc ≤ 7 then 22 else 1)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 14) else 15) else (if cc ≤ 3 then 30 else 22)) else (if cc ≤ 6 then (if cc ≤ 5 then 28 else 17) else (if cc ≤ 7 then 18 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 28) else 11) else (if cc ≤ 3 then 25 else 12)) else (if cc ≤ 6 then (if cc ≤ 5 then 22 else 15) else (if cc ≤ 7 then 19 else 27)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 28) else 2) else (if cc ≤ 3 then 19 else 11)) else (if cc ≤ 6 then (if cc ≤ 5 then 24 else 18) else (if cc ≤ 7 then 14 else 9)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 7) else (if cc ≤ 3 then 8 else 11)) else (if cc ≤ 6 then (if cc ≤ 5 then 10 else 20) else (if cc ≤ 7 then 13 else 26)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 1) else (if cc ≤ 3 then 26 else 25)) else (if cc ≤ 6 then (if cc ≤ 5 then 29 else 4) else (if cc ≤ 7 then 9 else 28)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 4) else (if cc ≤ 3 then 2 else 28)) else (if cc ≤ 6 then (if cc ≤ 5 then 13 else 10) else (if cc ≤ 7 then 8 else 18)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 13) else 17) else (if cc ≤ 3 then 19 else 20)) else (if cc ≤ 6 then (if cc ≤ 5 then 9 else 14) else (if cc ≤ 7 then 18 else 30)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 17) else 12) else (if cc ≤ 3 then 6 else 26)) else (if cc ≤ 6 then (if cc ≤ 5 then 9 else 10) else (if cc ≤ 7 then 30 else 29)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 24) else 13) else (if cc ≤ 3 then 5 else 12)) else (if cc ≤ 6 then (if cc ≤ 5 then 7 else 10) else (if cc ≤ 7 then 30 else 28)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 17) else 28) else (if cc ≤ 3 then 27 else 13)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 3) else (if cc ≤ 7 then 24 else 23)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 13) else 2) else (if cc ≤ 3 then 6 else 25)) else (if cc ≤ 6 then (if cc ≤ 5 then 21 else 27) else (if cc ≤ 7 then 26 else 14)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 26) else 16) else (if cc ≤ 3 then 8 else 10)) else (if cc ≤ 6 then (if cc ≤ 5 then 30 else 29) else (if cc ≤ 7 then 4 else 15)))

private lemma sq218_nz : ∀ m : Fin 15, sq218 m ≠ 0 := by
  decide +kernel

private lemma sq218_inj : Function.Injective sq218 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq218_chi : ∀ m : Fin 15, ∀ d : ZMod 31, chi218 (sq218 m * d) = chi218 d := by
  decide +kernel

private lemma seed218_ok : checkQuadSeed coarseH218 fineY218 chi218 = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 218` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_218 : 7 ≤ maxMOLS 218 :=
  le_maxMOLS_of_primeQuadSeed (h := 7) (q := 31) (s := 15) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv sq218 chi218 rfl sq218_nz sq218_inj sq218_chi
    coarseH218 fineY218 seed218_ok holeGF8 (0, 0) holeGF8_zero

end OrderTwoEighteen

/-! ## Order `n = 260 = 7 * 37 + 1` -/

section OrderTwoSixty

private instance primeFact37 : Fact (Nat.Prime 37) := ⟨by decide +kernel⟩

private def sq260 (i : Fin 18) : ZMod 37 :=
  let k := i.1
  if k ≤ 8 then
    if k ≤ 4 then
      if k ≤ 2 then
        if k ≤ 1 then
          if k ≤ 0 then
            1
          else
            3
        else
          4
      else
        if k ≤ 3 then
          7
        else
          9
    else
      if k ≤ 6 then
        if k ≤ 5 then
          10
        else
          11
      else
        if k ≤ 7 then
          12
        else
          16
  else
    if k ≤ 13 then
      if k ≤ 11 then
        if k ≤ 10 then
          if k ≤ 9 then
            21
          else
            25
        else
          26
      else
        if k ≤ 12 then
          27
        else
          28
    else
      if k ≤ 15 then
        if k ≤ 14 then
          30
        else
          33
      else
        if k ≤ 16 then
          34
        else
          36

private def chi260 (i : ZMod 37) : Int :=
  let k := i.val
  if k ≤ 18 then
    if k ≤ 9 then
      if k ≤ 4 then
        if k ≤ 2 then
          if k ≤ 1 then
            if k ≤ 0 then
              0
            else
              1
          else
            -1
        else
          if k ≤ 3 then
            1
          else
            1
      else
        if k ≤ 7 then
          if k ≤ 6 then
            if k ≤ 5 then
              -1
            else
              -1
          else
            1
        else
          if k ≤ 8 then
            -1
          else
            1
    else
      if k ≤ 14 then
        if k ≤ 12 then
          if k ≤ 11 then
            if k ≤ 10 then
              1
            else
              1
          else
            1
        else
          if k ≤ 13 then
            -1
          else
            -1
      else
        if k ≤ 16 then
          if k ≤ 15 then
            -1
          else
            1
        else
          if k ≤ 17 then
            -1
          else
            -1
  else
    if k ≤ 27 then
      if k ≤ 23 then
        if k ≤ 21 then
          if k ≤ 20 then
            if k ≤ 19 then
              -1
            else
              -1
          else
            1
        else
          if k ≤ 22 then
            -1
          else
            -1
      else
        if k ≤ 25 then
          if k ≤ 24 then
            -1
          else
            1
        else
          if k ≤ 26 then
            1
          else
            1
    else
      if k ≤ 32 then
        if k ≤ 30 then
          if k ≤ 29 then
            if k ≤ 28 then
              1
            else
              -1
          else
            1
        else
          if k ≤ 31 then
            -1
          else
            -1
      else
        if k ≤ 34 then
          if k ≤ 33 then
            1
          else
            1
        else
          if k ≤ 35 then
            -1
          else
            1

private def coarseH260 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 0) else (if cc ≤ 3 then 1 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 2) else (if cc ≤ 7 then 4 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 1) else (if cc ≤ 3 then 4 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 4) else (if cc ≤ 7 then 1 else 0)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 4) else (if cc ≤ 3 then 2 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 0 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 2) else (if cc ≤ 3 then 2 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 0) else (if cc ≤ 7 then 1 else 4)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 2) else (if cc ≤ 3 then 4 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 1) else (if cc ≤ 7 then 4 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 1 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 4) else (if cc ≤ 7 then 2 else 2)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 1) else (if cc ≤ 3 then 0 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 2) else (if cc ≤ 7 then 2 else 4)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 0) else (if cc ≤ 3 then 3 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 6) else (if cc ≤ 7 then 5 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 3) else (if cc ≤ 3 then 5 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 5) else (if cc ≤ 7 then 3 else 0)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 5) else (if cc ≤ 3 then 6 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 3) else (if cc ≤ 7 then 0 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 6) else (if cc ≤ 3 then 6 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 0) else (if cc ≤ 7 then 3 else 5)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 6) else (if cc ≤ 3 then 5 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 3) else (if cc ≤ 7 then 5 else 6)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 5) else (if cc ≤ 3 then 3 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 5) else (if cc ≤ 7 then 6 else 6)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 3) else (if cc ≤ 3 then 0 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 6) else (if cc ≤ 7 then 6 else 5)))

private def fineY260 (r : Fin 14) (c : Fin 9) : ZMod 37 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 15) else 11) else (if cc ≤ 3 then 8 else 16)) else (if cc ≤ 6 then (if cc ≤ 5 then 25 else 14) else (if cc ≤ 7 then 20 else 34)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 33) else 14) else (if cc ≤ 3 then 19 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 22 else 15) else (if cc ≤ 7 then 18 else 24)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 34) else 35) else (if cc ≤ 3 then 14 else 24)) else (if cc ≤ 6 then (if cc ≤ 5 then 12 else 33) else (if cc ≤ 7 then 15 else 19)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 10) else 26) else (if cc ≤ 3 then 34 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 28 else 13) else (if cc ≤ 7 then 11 else 17)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 33) else 5) else (if cc ≤ 3 then 7 else 25)) else (if cc ≤ 6 then (if cc ≤ 5 then 18 else 14) else (if cc ≤ 7 then 26 else 10)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 31) else 11) else (if cc ≤ 3 then 34 else 8)) else (if cc ≤ 6 then (if cc ≤ 5 then 24 else 33) else (if cc ≤ 7 then 30 else 14)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 31) else 25) else (if cc ≤ 3 then 11 else 22)) else (if cc ≤ 6 then (if cc ≤ 5 then 24 else 27) else (if cc ≤ 7 then 8 else 34)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 15) else (if cc ≤ 3 then 16 else 7)) else (if cc ≤ 6 then (if cc ≤ 5 then 22 else 35) else (if cc ≤ 7 then 24 else 30)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 26) else 19) else (if cc ≤ 3 then 30 else 32)) else (if cc ≤ 6 then (if cc ≤ 5 then 21 else 17) else (if cc ≤ 7 then 25 else 4)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 21) else (if cc ≤ 3 then 7 else 36)) else (if cc ≤ 6 then (if cc ≤ 5 then 14 else 31) else (if cc ≤ 7 then 26 else 35)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 28) else (if cc ≤ 3 then 35 else 29)) else (if cc ≤ 6 then (if cc ≤ 5 then 24 else 7) else (if cc ≤ 7 then 15 else 34)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 18) else 23) else (if cc ≤ 3 then 32 else 26)) else (if cc ≤ 6 then (if cc ≤ 5 then 16 else 34) else (if cc ≤ 7 then 33 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 24) else 6) else (if cc ≤ 3 then 35 else 26)) else (if cc ≤ 6 then (if cc ≤ 5 then 33 else 27) else (if cc ≤ 7 then 15 else 10)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 26) else 3) else (if cc ≤ 3 then 14 else 18)) else (if cc ≤ 6 then (if cc ≤ 5 then 36 else 21) else (if cc ≤ 7 then 10 else 22)))

private lemma sq260_nz : ∀ m : Fin 18, sq260 m ≠ 0 := by
  decide +kernel

private lemma sq260_inj : Function.Injective sq260 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq260_chi : ∀ m : Fin 18, ∀ d : ZMod 37, chi260 (sq260 m * d) = chi260 d := by
  decide +kernel

private lemma seed260_ok : checkQuadSeed coarseH260 fineY260 chi260 = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 260` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_260 : 7 ≤ maxMOLS 260 :=
  le_maxMOLS_of_primeQuadSeed (h := 7) (q := 37) (s := 18) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv sq260 chi260 rfl sq260_nz sq260_inj sq260_chi
    coarseH260 fineY260 seed260_ok holeGF8 (0, 0) holeGF8_zero

end OrderTwoSixty

/-! ## Order `n = 330 = 7 * 47 + 1` -/

section OrderThreeThirty

private instance primeFact47 : Fact (Nat.Prime 47) := ⟨by decide +kernel⟩

private def sq330 (i : Fin 23) : ZMod 47 :=
  let k := i.1
  if k ≤ 11 then
    if k ≤ 5 then
      if k ≤ 2 then
        if k ≤ 1 then
          if k ≤ 0 then
            1
          else
            2
        else
          3
      else
        if k ≤ 4 then
          if k ≤ 3 then
            4
          else
            6
        else
          7
    else
      if k ≤ 8 then
        if k ≤ 7 then
          if k ≤ 6 then
            8
          else
            9
        else
          12
      else
        if k ≤ 10 then
          if k ≤ 9 then
            14
          else
            16
        else
          17
  else
    if k ≤ 17 then
      if k ≤ 14 then
        if k ≤ 13 then
          if k ≤ 12 then
            18
          else
            21
        else
          24
      else
        if k ≤ 16 then
          if k ≤ 15 then
            25
          else
            27
        else
          28
    else
      if k ≤ 20 then
        if k ≤ 19 then
          if k ≤ 18 then
            32
          else
            34
        else
          36
      else
        if k ≤ 21 then
          37
        else
          42

private def chi330 (i : ZMod 47) : Int :=
  let k := i.val
  if k ≤ 23 then
    if k ≤ 11 then
      if k ≤ 5 then
        if k ≤ 2 then
          if k ≤ 1 then
            if k ≤ 0 then
              0
            else
              1
          else
            1
        else
          if k ≤ 4 then
            if k ≤ 3 then
              1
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
              1
          else
            1
        else
          if k ≤ 10 then
            if k ≤ 9 then
              1
            else
              -1
          else
            -1
    else
      if k ≤ 17 then
        if k ≤ 14 then
          if k ≤ 13 then
            if k ≤ 12 then
              1
            else
              -1
          else
            1
        else
          if k ≤ 16 then
            if k ≤ 15 then
              -1
            else
              1
          else
            1
      else
        if k ≤ 20 then
          if k ≤ 19 then
            if k ≤ 18 then
              1
            else
              -1
          else
            -1
        else
          if k ≤ 22 then
            if k ≤ 21 then
              1
            else
              -1
          else
            -1
  else
    if k ≤ 35 then
      if k ≤ 29 then
        if k ≤ 26 then
          if k ≤ 25 then
            if k ≤ 24 then
              1
            else
              1
          else
            -1
        else
          if k ≤ 28 then
            if k ≤ 27 then
              1
            else
              1
          else
            -1
      else
        if k ≤ 32 then
          if k ≤ 31 then
            if k ≤ 30 then
              -1
            else
              -1
          else
            1
        else
          if k ≤ 34 then
            if k ≤ 33 then
              -1
            else
              1
          else
            -1
    else
      if k ≤ 41 then
        if k ≤ 38 then
          if k ≤ 37 then
            if k ≤ 36 then
              1
            else
              1
          else
            -1
        else
          if k ≤ 40 then
            if k ≤ 39 then
              -1
            else
              -1
          else
            -1
      else
        if k ≤ 44 then
          if k ≤ 43 then
            if k ≤ 42 then
              1
            else
              -1
          else
            -1
        else
          if k ≤ 45 then
            -1
          else
            -1

private def coarseH330 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 0) else (if cc ≤ 3 then 1 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 2) else (if cc ≤ 7 then 4 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 1) else (if cc ≤ 3 then 4 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 4) else (if cc ≤ 7 then 1 else 0)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 4) else (if cc ≤ 3 then 2 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 0 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 2) else (if cc ≤ 3 then 2 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 0) else (if cc ≤ 7 then 1 else 4)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 2) else (if cc ≤ 3 then 4 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 1) else (if cc ≤ 7 then 4 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 1 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 4) else (if cc ≤ 7 then 2 else 2)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 1) else (if cc ≤ 3 then 0 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 2) else (if cc ≤ 7 then 2 else 4)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 0) else (if cc ≤ 3 then 3 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 6) else (if cc ≤ 7 then 5 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 3) else (if cc ≤ 3 then 5 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 5) else (if cc ≤ 7 then 3 else 0)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 5) else (if cc ≤ 3 then 6 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 3) else (if cc ≤ 7 then 0 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 6) else (if cc ≤ 3 then 6 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 0) else (if cc ≤ 7 then 3 else 5)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 6) else (if cc ≤ 3 then 5 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 3) else (if cc ≤ 7 then 5 else 6)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 5) else (if cc ≤ 3 then 3 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 5) else (if cc ≤ 7 then 6 else 6)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 3) else (if cc ≤ 3 then 0 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 6) else (if cc ≤ 7 then 6 else 5)))

private def fineY330 (r : Fin 14) (c : Fin 9) : ZMod 47 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 28) else (if cc ≤ 3 then 10 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 26 else 25) else (if cc ≤ 7 then 38 else 41)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 17) else 6) else (if cc ≤ 3 then 14 else 31)) else (if cc ≤ 6 then (if cc ≤ 5 then 21 else 19) else (if cc ≤ 7 then 26 else 9)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 40) else (if cc ≤ 3 then 37 else 32)) else (if cc ≤ 6 then (if cc ≤ 5 then 33 else 6) else (if cc ≤ 7 then 26 else 36)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 36) else 29) else (if cc ≤ 3 then 45 else 33)) else (if cc ≤ 6 then (if cc ≤ 5 then 41 else 43) else (if cc ≤ 7 then 37 else 28)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 14) else 27) else (if cc ≤ 3 then 39 else 16)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 40) else (if cc ≤ 7 then 6 else 8)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 18) else 24) else (if cc ≤ 3 then 42 else 11)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 14) else (if cc ≤ 7 then 27 else 26)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 43) else 39) else (if cc ≤ 3 then 45 else 46)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 11) else (if cc ≤ 7 then 31 else 10)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 42) else 20) else (if cc ≤ 3 then 17 else 45)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 41) else (if cc ≤ 7 then 18 else 33)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 21) else 11) else (if cc ≤ 3 then 16 else 7)) else (if cc ≤ 6 then (if cc ≤ 5 then 45 else 18) else (if cc ≤ 7 then 27 else 19)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 31) else 25) else (if cc ≤ 3 then 10 else 23)) else (if cc ≤ 6 then (if cc ≤ 5 then 27 else 9) else (if cc ≤ 7 then 2 else 36)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 45) else 22) else (if cc ≤ 3 then 32 else 37)) else (if cc ≤ 6 then (if cc ≤ 5 then 17 else 2) else (if cc ≤ 7 then 26 else 13)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 41) else 27) else (if cc ≤ 3 then 20 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 44 else 45) else (if cc ≤ 7 then 19 else 21)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 10) else (if cc ≤ 3 then 35 else 8)) else (if cc ≤ 6 then (if cc ≤ 5 then 31 else 39) else (if cc ≤ 7 then 34 else 19)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 46) else 27) else (if cc ≤ 3 then 2 else 11)) else (if cc ≤ 6 then (if cc ≤ 5 then 22 else 28) else (if cc ≤ 7 then 44 else 1)))

private lemma sq330_nz : ∀ m : Fin 23, sq330 m ≠ 0 := by
  decide +kernel

private lemma sq330_inj : Function.Injective sq330 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq330_chi : ∀ m : Fin 23, ∀ d : ZMod 47, chi330 (sq330 m * d) = chi330 d := by
  decide +kernel

private lemma seed330_ok : checkQuadSeed coarseH330 fineY330 chi330 = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 330` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_330 : 7 ≤ maxMOLS 330 :=
  le_maxMOLS_of_primeQuadSeed (h := 7) (q := 47) (s := 23) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv sq330 chi330 rfl sq330_nz sq330_inj sq330_chi
    coarseH330 fineY330 seed330_ok holeGF8 (0, 0) holeGF8_zero

end OrderThreeThirty

/-! ## Order `n = 498 = 7 * 71 + 1` -/

section OrderFourNinetyEight

private instance primeFact71 : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩

private def sq498 (i : Fin 35) : ZMod 71 :=
  let k := i.1
  if k ≤ 17 then
    if k ≤ 8 then
      if k ≤ 4 then
        if k ≤ 2 then
          if k ≤ 1 then
            if k ≤ 0 then
              1
            else
              2
          else
            3
        else
          if k ≤ 3 then
            4
          else
            5
      else
        if k ≤ 6 then
          if k ≤ 5 then
            6
          else
            8
        else
          if k ≤ 7 then
            9
          else
            10
    else
      if k ≤ 13 then
        if k ≤ 11 then
          if k ≤ 10 then
            if k ≤ 9 then
              12
            else
              15
          else
            16
        else
          if k ≤ 12 then
            18
          else
            19
      else
        if k ≤ 15 then
          if k ≤ 14 then
            20
          else
            24
        else
          if k ≤ 16 then
            25
          else
            27
  else
    if k ≤ 26 then
      if k ≤ 22 then
        if k ≤ 20 then
          if k ≤ 19 then
            if k ≤ 18 then
              29
            else
              30
          else
            32
        else
          if k ≤ 21 then
            36
          else
            37
      else
        if k ≤ 24 then
          if k ≤ 23 then
            38
          else
            40
        else
          if k ≤ 25 then
            43
          else
            45
    else
      if k ≤ 30 then
        if k ≤ 28 then
          if k ≤ 27 then
            48
          else
            49
        else
          if k ≤ 29 then
            50
          else
            54
      else
        if k ≤ 32 then
          if k ≤ 31 then
            57
          else
            58
        else
          if k ≤ 33 then
            60
          else
            64

private def chi498 (i : ZMod 71) : Int :=
  let k := i.val
  if k ≤ 35 then
    if k ≤ 17 then
      if k ≤ 8 then
        if k ≤ 4 then
          if k ≤ 2 then
            if k ≤ 1 then
              if k ≤ 0 then
                0
              else
                1
            else
              1
          else
            if k ≤ 3 then
              1
            else
              1
        else
          if k ≤ 6 then
            if k ≤ 5 then
              1
            else
              1
          else
            if k ≤ 7 then
              -1
            else
              1
      else
        if k ≤ 13 then
          if k ≤ 11 then
            if k ≤ 10 then
              if k ≤ 9 then
                1
              else
                1
            else
              -1
          else
            if k ≤ 12 then
              1
            else
              -1
        else
          if k ≤ 15 then
            if k ≤ 14 then
              -1
            else
              1
          else
            if k ≤ 16 then
              1
            else
              -1
    else
      if k ≤ 26 then
        if k ≤ 22 then
          if k ≤ 20 then
            if k ≤ 19 then
              if k ≤ 18 then
                1
              else
                1
            else
              1
          else
            if k ≤ 21 then
              -1
            else
              -1
        else
          if k ≤ 24 then
            if k ≤ 23 then
              -1
            else
              1
          else
            if k ≤ 25 then
              1
            else
              -1
      else
        if k ≤ 31 then
          if k ≤ 29 then
            if k ≤ 28 then
              if k ≤ 27 then
                1
              else
                -1
            else
              1
          else
            if k ≤ 30 then
              1
            else
              -1
        else
          if k ≤ 33 then
            if k ≤ 32 then
              1
            else
              -1
          else
            if k ≤ 34 then
              -1
            else
              -1
  else
    if k ≤ 53 then
      if k ≤ 44 then
        if k ≤ 40 then
          if k ≤ 38 then
            if k ≤ 37 then
              if k ≤ 36 then
                1
              else
                1
            else
              1
          else
            if k ≤ 39 then
              -1
            else
              1
        else
          if k ≤ 42 then
            if k ≤ 41 then
              -1
            else
              -1
          else
            if k ≤ 43 then
              1
            else
              -1
      else
        if k ≤ 49 then
          if k ≤ 47 then
            if k ≤ 46 then
              if k ≤ 45 then
                1
              else
                -1
            else
              -1
          else
            if k ≤ 48 then
              1
            else
              1
        else
          if k ≤ 51 then
            if k ≤ 50 then
              1
            else
              -1
          else
            if k ≤ 52 then
              -1
            else
              -1
    else
      if k ≤ 62 then
        if k ≤ 58 then
          if k ≤ 56 then
            if k ≤ 55 then
              if k ≤ 54 then
                1
              else
                -1
            else
              -1
          else
            if k ≤ 57 then
              1
            else
              1
        else
          if k ≤ 60 then
            if k ≤ 59 then
              -1
            else
              1
          else
            if k ≤ 61 then
              -1
            else
              -1
      else
        if k ≤ 66 then
          if k ≤ 64 then
            if k ≤ 63 then
              -1
            else
              1
          else
            if k ≤ 65 then
              -1
            else
              -1
        else
          if k ≤ 68 then
            if k ≤ 67 then
              -1
            else
              -1
          else
            if k ≤ 69 then
              -1
            else
              -1

private def coarseH498 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 0) else (if cc ≤ 3 then 1 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 2) else (if cc ≤ 7 then 4 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 1) else (if cc ≤ 3 then 4 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 2 else 4) else (if cc ≤ 7 then 1 else 0)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 4) else (if cc ≤ 3 then 2 else 2)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 1) else (if cc ≤ 7 then 0 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 2) else (if cc ≤ 3 then 2 else 4)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 0) else (if cc ≤ 7 then 1 else 4)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 2) else (if cc ≤ 3 then 4 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 1) else (if cc ≤ 7 then 4 else 2)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 4) else (if cc ≤ 3 then 1 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 1 else 4) else (if cc ≤ 7 then 2 else 2)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 1) else (if cc ≤ 3 then 0 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 4 else 2) else (if cc ≤ 7 then 2 else 4)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 4) else 0) else (if cc ≤ 3 then 3 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 6) else (if cc ≤ 7 then 5 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 5) else 3) else (if cc ≤ 3 then 5 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 6 else 5) else (if cc ≤ 7 then 3 else 0)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 6) else 5) else (if cc ≤ 3 then 6 else 6)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 3) else (if cc ≤ 7 then 0 else 3)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 6) else (if cc ≤ 3 then 6 else 5)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 0) else (if cc ≤ 7 then 3 else 5)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 6) else (if cc ≤ 3 then 5 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 0 else 3) else (if cc ≤ 7 then 5 else 6)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 2) else 5) else (if cc ≤ 3 then 3 else 0)) else (if cc ≤ 6 then (if cc ≤ 5 then 3 else 5) else (if cc ≤ 7 then 6 else 6)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 3) else 3) else (if cc ≤ 3 then 0 else 3)) else (if cc ≤ 6 then (if cc ≤ 5 then 5 else 6) else (if cc ≤ 7 then 6 else 5)))

private def fineY498 (r : Fin 14) (c : Fin 9) : ZMod 71 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 6 then
    if rr ≤ 3 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 20) else 19) else (if cc ≤ 3 then 36 else 41)) else (if cc ≤ 6 then (if cc ≤ 5 then 49 else 66) else (if cc ≤ 7 then 14 else 62)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 20) else 24) else (if cc ≤ 3 then 53 else 13)) else (if cc ≤ 6 then (if cc ≤ 5 then 68 else 69) else (if cc ≤ 7 then 3 else 14)))
      else
        if rr ≤ 2 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 45) else 19) else (if cc ≤ 3 then 26 else 58)) else (if cc ≤ 6 then (if cc ≤ 5 then 42 else 39) else (if cc ≤ 7 then 8 else 49)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 18) else 41) else (if cc ≤ 3 then 45 else 40)) else (if cc ≤ 6 then (if cc ≤ 5 then 8 else 28) else (if cc ≤ 7 then 67 else 21)))
    else
      if rr ≤ 5 then
        if rr ≤ 4 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 31) else 49) else (if cc ≤ 3 then 20 else 9)) else (if cc ≤ 6 then (if cc ≤ 5 then 63 else 48) else (if cc ≤ 7 then 54 else 28)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 7) else 34) else (if cc ≤ 3 then 13 else 59)) else (if cc ≤ 6 then (if cc ≤ 5 then 35 else 25) else (if cc ≤ 7 then 17 else 38)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 47) else 7) else (if cc ≤ 3 then 70 else 65)) else (if cc ≤ 6 then (if cc ≤ 5 then 19 else 20) else (if cc ≤ 7 then 50 else 12)))
  else
    if rr ≤ 10 then
      if rr ≤ 8 then
        if rr ≤ 7 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 15) else 7) else (if cc ≤ 3 then 42 else 31)) else (if cc ≤ 6 then (if cc ≤ 5 then 68 else 17) else (if cc ≤ 7 then 58 else 1)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 53) else 17) else (if cc ≤ 3 then 18 else 34)) else (if cc ≤ 6 then (if cc ≤ 5 then 50 else 46) else (if cc ≤ 7 then 24 else 5)))
      else
        if rr ≤ 9 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 51) else 32) else (if cc ≤ 3 then 6 else 29)) else (if cc ≤ 6 then (if cc ≤ 5 then 64 else 63) else (if cc ≤ 7 then 39 else 31)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 47) else 21) else (if cc ≤ 3 then 28 else 58)) else (if cc ≤ 6 then (if cc ≤ 5 then 18 else 27) else (if cc ≤ 7 then 7 else 64)))
    else
      if rr ≤ 12 then
        if rr ≤ 11 then
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 52) else 8) else (if cc ≤ 3 then 62 else 1)) else (if cc ≤ 6 then (if cc ≤ 5 then 58 else 25) else (if cc ≤ 7 then 23 else 60)))
        else
          (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 48) else 67) else (if cc ≤ 3 then 36 else 20)) else (if cc ≤ 6 then (if cc ≤ 5 then 41 else 5) else (if cc ≤ 7 then 35 else 7)))
      else
        (if cc ≤ 4 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 38) else 18) else (if cc ≤ 3 then 6 else 13)) else (if cc ≤ 6 then (if cc ≤ 5 then 62 else 15) else (if cc ≤ 7 then 10 else 47)))

private lemma sq498_nz : ∀ m : Fin 35, sq498 m ≠ 0 := by
  decide +kernel

private lemma sq498_inj : Function.Injective sq498 := by
  intro m₁ m₂; revert m₁ m₂; decide +kernel

private lemma sq498_chi : ∀ m : Fin 35, ∀ d : ZMod 71, chi498 (sq498 m * d) = chi498 d := by
  decide +kernel

private lemma seed498_ok : checkQuadSeed coarseH498 fineY498 chi498 = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 498` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_498 : 7 ≤ maxMOLS 498 :=
  le_maxMOLS_of_primeQuadSeed (h := 7) (q := 71) (s := 35) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv sq498 chi498 rfl sq498_nz sq498_inj sq498_chi
    coarseH498 fineY498 seed498_ok holeGF8 (0, 0) holeGF8_zero

end OrderFourNinetyEight

end TruthMines.MolsSmallOrderBounds
