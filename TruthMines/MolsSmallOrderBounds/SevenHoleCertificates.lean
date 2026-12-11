import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import TruthMines.MolsSmallOrderBounds.RelativeDifferenceDevelopment

/-!
# Seven-Hole Quadratic-Character RDM Certificates (`n = 134, 190, 204, 218, 260, 330, 498`)

Pure-kernel (`decide +kernel`) lower-bound certificates proving `7 ≤ maxMOLS n` at seven orders
`n = 7 * q + 1 < 500` where both Miller–Abel–Valkov–Fraser (*Symmetry* 16(12), 1678, 2024) and
Rosin (`arXiv:2611.16299`, November 2026) list `N(n) ≥ 6`:

- `n = 134 = 7 * 19 + 1` (`7 ≤ maxMOLS 134`, over `ZMod 7 × ZMod 19`)
- `n = 190 = 7 * 27 + 1` (`7 ≤ maxMOLS 190`, over `ZMod 7 × GF(27)`)
- `n = 204 = 7 * 29 + 1` (`7 ≤ maxMOLS 204`, over `ZMod 7 × ZMod 29`)
- `n = 218 = 7 * 31 + 1` (`7 ≤ maxMOLS 218`, over `ZMod 7 × ZMod 31`)
- `n = 260 = 7 * 37 + 1` (`7 ≤ maxMOLS 260`, over `ZMod 7 × ZMod 37`)
- `n = 330 = 7 * 47 + 1` (`7 ≤ maxMOLS 330`, over `ZMod 7 × ZMod 47`)
- `n = 498 = 7 * 71 + 1` (`7 ≤ maxMOLS 498`, over `ZMod 7 × ZMod 71`)

All seven constructions fill the `q` punctured holes `(ZMod 7 × {b}) ∪ {∞}` of size `8` using the
projective plane array `holeGF8 : OrthogonalArray (GF8Vec × GF8Vec) 8 9` over
`GF(8) = F_2[X]/(X^3 + X + 1)`.
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-- Additive vector representation of `GF(8) = F_2[X]/(X^3 + X + 1)`. -/
abbrev GF8Vec := ZMod 2 × ZMod 2 × ZMod 2

def gf8ToFin (v : GF8Vec) : Fin 8 :=
  ⟨v.1.val + 2 * v.2.1.val + 4 * v.2.2.val, by
    have h0 := v.1.val_lt
    have h1 := v.2.1.val_lt
    have h2 := v.2.2.val_lt
    omega⟩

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
  let a0 := x.1
  let a1 := x.2.1
  let a2 := x.2.2
  let b0 := y.1
  let b1 := y.2.1
  let b2 := y.2.2
  let p0 := a0 * b0
  let p1 := a0 * b1 + a1 * b0
  let p2 := a0 * b2 + a1 * b1 + a2 * b0
  let p3 := a1 * b2 + a2 * b1
  let p4 := a2 * b2
  (p0 + p3, p1 + p3 + p4, p2 + p4)

def gf8Slopes (s : Fin 7) (y : GF8Vec) : GF8Vec :=
  gf8Mul (finToGF8 s.succ) y

lemma gf8Slopes_ok : checkLinearSlopes gf8Equiv gf8Slopes = true := by
  decide +kernel

/-- Shared `OA(64, 8, 9)` hole-filling orthogonal array over `GF(8)`. -/
noncomputable def holeGF8 : OrthogonalArray (GF8Vec × GF8Vec) 8 9 :=
  linearSlopeOAOfCheck gf8Equiv gf8Slopes gf8Slopes_ok

lemma holeGF8_zero (c : Fin 9) : holeGF8.entry (0, 0) c = 0 :=
  linearSlopeOAOfCheck_zero_row gf8Equiv gf8Slopes gf8Slopes_ok rfl c

def zmod7Equiv : ZMod 7 ≃ Fin 7 := Equiv.refl (Fin 7)

/-! ## Order `n = 134 = 7 * 19 + 1` -/

section OrderOneThirtyFour

private instance primeFact19 : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩

private def sq134Arr : Array (ZMod 19) := #[1, 4, 5, 6, 7, 9, 11, 16, 17]

private def chi134Arr : Array Int := #[0, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1]

private def sq134 (m : Fin 9) : ZMod 19 :=
  sq134Arr.getD m.1 0

private def chi134 (d : ZMod 19) : Int :=
  chi134Arr.getD d.val 0

private def coarseH134Arr : Array (Array (ZMod 7)) :=
  #[
    #[0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 1, 2, 3, 3, 5, 6],
    #[0, 1, 0, 2, 4, 5, 6, 5, 4],
    #[0, 1, 5, 4, 0, 6, 5, 2, 6],
    #[0, 2, 1, 2, 6, 1, 4, 3, 3],
    #[0, 2, 4, 6, 5, 3, 2, 4, 0],
    #[0, 3, 4, 0, 1, 5, 1, 6, 3],
    #[0, 3, 6, 5, 2, 2, 4, 0, 5],
    #[0, 4, 2, 6, 4, 6, 3, 3, 5],
    #[0, 4, 6, 3, 5, 4, 1, 2, 1],
    #[0, 5, 3, 1, 6, 2, 0, 1, 4],
    #[0, 5, 5, 3, 3, 1, 6, 4, 2],
    #[0, 6, 2, 5, 1, 4, 5, 1, 2],
    #[0, 6, 3, 4, 3, 0, 2, 6, 1]
  ]

private def fineY134Arr : Array (Array (ZMod 19)) :=
  #[
    #[0, 6, 11, 18, 17, 16, 13, 7, 10],
    #[0, 3, 2, 10, 12, 7, 15, 5, 13],
    #[0, 3, 15, 16, 2, 7, 8, 13, 11],
    #[0, 9, 3, 10, 15, 5, 7, 14, 16],
    #[0, 14, 1, 12, 9, 4, 5, 7, 8],
    #[0, 5, 16, 7, 6, 2, 18, 1, 4],
    #[0, 10, 8, 11, 1, 12, 5, 16, 4],
    #[0, 5, 11, 10, 4, 8, 12, 2, 3],
    #[0, 14, 8, 10, 17, 18, 4, 15, 1],
    #[0, 17, 12, 9, 3, 15, 10, 5, 1],
    #[0, 15, 5, 11, 14, 4, 1, 18, 3],
    #[0, 1, 4, 18, 10, 14, 9, 3, 5],
    #[0, 16, 9, 7, 15, 17, 12, 6, 13],
    #[0, 8, 12, 7, 5, 18, 17, 10, 3]
  ]

private def coarseH134 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  (coarseH134Arr.getD r.1 #[]).getD c.1 0

private def fineY134 (r : Fin 14) (c : Fin 9) : ZMod 19 :=
  (fineY134Arr.getD r.1 #[]).getD c.1 0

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
    have h0 := v.1.val_lt
    have h1 := v.2.1.val_lt
    have h2 := v.2.2.val_lt
    omega⟩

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
  let a0 := x.1
  let a1 := x.2.1
  let a2 := x.2.2
  let b0 := y.1
  let b1 := y.2.1
  let b2 := y.2.2
  let p0 := a0 * b0
  let p1 := a0 * b1 + a1 * b0
  let p2 := a0 * b2 + a1 * b1 + a2 * b0
  let p3 := a1 * b2 + a2 * b1
  let p4 := a2 * b2
  (p0 + p3, p1 + p3 + p4, p2 + p4)

private def sq27Arr : Array GF27Vec := #[(1, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (0, 0, 1), (2, 0, 1), (0, 1, 1), (1, 1, 1), (0, 2, 1), (1, 2, 1), (2, 0, 2), (1, 1, 2), (1, 2, 2)]

private def chi27Arr : Array Int := #[0, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1]

private def gf27Scale (m : Fin 13) (y : GF27Vec) : GF27Vec :=
  gf27Mul (sq27Arr.getD m.1 (0, 0, 0)) y

private def gf27Chi (y : GF27Vec) : Int :=
  chi27Arr.getD (gf27ToFin y).1 0

private lemma gf27Scale_ok : checkScaleSystem gf27Equiv gf27Scale gf27Chi = true := by
  decide +kernel

private def coarseH190Arr : Array (Array (ZMod 7)) :=
  #[
    #[0, 5, 0, 1, 4, 2, 2, 4, 1],
    #[0, 6, 1, 4, 2, 2, 4, 1, 0],
    #[0, 0, 4, 2, 2, 4, 1, 0, 1],
    #[0, 1, 2, 2, 4, 1, 0, 1, 4],
    #[0, 2, 2, 4, 1, 0, 1, 4, 2],
    #[0, 3, 4, 1, 0, 1, 4, 2, 2],
    #[0, 4, 1, 0, 1, 4, 2, 2, 4],
    #[0, 4, 0, 3, 5, 6, 6, 5, 3],
    #[0, 5, 3, 5, 6, 6, 5, 3, 0],
    #[0, 6, 5, 6, 6, 5, 3, 0, 3],
    #[0, 0, 6, 6, 5, 3, 0, 3, 5],
    #[0, 1, 6, 5, 3, 0, 3, 5, 6],
    #[0, 2, 5, 3, 0, 3, 5, 6, 6],
    #[0, 3, 3, 0, 3, 5, 6, 6, 5]
  ]

private def fineY190Arr : Array (Array GF27Vec) :=
  #[
    #[(0, 0, 0), (2, 1, 0), (1, 2, 2), (2, 0, 2), (2, 1, 1), (1, 1, 1), (2, 1, 2), (0, 1, 2), (2, 2, 0)],
    #[(0, 0, 0), (1, 2, 0), (2, 0, 1), (1, 1, 0), (0, 0, 2), (1, 0, 2), (2, 1, 2), (0, 2, 0), (0, 1, 1)],
    #[(0, 0, 0), (0, 0, 1), (2, 0, 0), (2, 0, 1), (1, 2, 1), (1, 0, 0), (2, 1, 1), (2, 0, 2), (1, 1, 0)],
    #[(0, 0, 0), (1, 1, 0), (2, 2, 1), (1, 0, 2), (2, 0, 1), (2, 1, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1)],
    #[(0, 0, 0), (2, 1, 0), (1, 2, 1), (0, 0, 2), (1, 2, 2), (1, 0, 2), (0, 1, 0), (1, 1, 1), (1, 1, 2)],
    #[(0, 0, 0), (0, 1, 2), (2, 0, 2), (2, 2, 2), (1, 1, 1), (1, 1, 2), (0, 0, 1), (0, 2, 0), (2, 1, 1)],
    #[(0, 0, 0), (0, 1, 0), (0, 0, 2), (2, 1, 1), (1, 0, 2), (2, 1, 2), (2, 1, 0), (1, 0, 0), (0, 1, 2)],
    #[(0, 0, 0), (2, 2, 2), (2, 2, 1), (2, 1, 2), (0, 1, 2), (2, 0, 1), (2, 0, 2), (0, 2, 2), (1, 1, 2)],
    #[(0, 0, 0), (0, 1, 2), (2, 0, 0), (0, 1, 0), (2, 1, 1), (1, 2, 0), (0, 1, 1), (1, 0, 0), (2, 1, 2)],
    #[(0, 0, 0), (0, 0, 1), (2, 1, 1), (0, 1, 0), (0, 1, 1), (1, 1, 2), (1, 1, 1), (0, 2, 0), (2, 1, 2)],
    #[(0, 0, 0), (2, 1, 1), (0, 1, 0), (2, 1, 2), (1, 1, 1), (2, 2, 1), (0, 1, 1), (1, 2, 0), (2, 0, 0)],
    #[(0, 0, 0), (1, 2, 0), (2, 0, 0), (2, 1, 1), (2, 0, 2), (1, 2, 2), (0, 0, 2), (1, 0, 0), (1, 2, 1)],
    #[(0, 0, 0), (2, 2, 2), (0, 1, 0), (2, 0, 2), (2, 0, 0), (1, 1, 2), (0, 2, 0), (1, 2, 2), (1, 0, 2)],
    #[(0, 0, 0), (2, 1, 0), (0, 0, 1), (1, 2, 2), (1, 0, 2), (1, 2, 0), (2, 2, 0), (2, 1, 1), (0, 1, 0)]
  ]

private def coarseH190 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  (coarseH190Arr.getD r.1 #[]).getD c.1 0

private def fineY190 (r : Fin 14) (c : Fin 9) : GF27Vec :=
  (fineY190Arr.getD r.1 #[]).getD c.1 (0, 0, 0)

private lemma seed190_ok : checkQuadSeed coarseH190 fineY190 gf27Chi = true := by
  decide +kernel

/-- New world-record lower bound `7 ≤ maxMOLS 190` (improving `6` in Miller et al. 2024 and Rosin 2026). -/
theorem seven_le_maxMOLS_190 : 7 ≤ maxMOLS 190 :=
  le_maxMOLS_of_checkedScaleQuadSeed (h := 7) (q := 27) (s := 13) (k := 7)
    (by decide) (by decide) (by decide)
    zmod7Equiv gf27Equiv gf27Scale gf27Chi gf27Scale_ok
    coarseH190 fineY190 seed190_ok holeGF8 (0, 0) holeGF8_zero

end OrderOneNinety

/-! ## Order `n = 204 = 7 * 29 + 1` -/

section OrderTwoZeroFour

private instance primeFact29 : Fact (Nat.Prime 29) := ⟨by decide +kernel⟩

private def sq204Arr : Array (ZMod 29) := #[1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28]

private def chi204Arr : Array Int := #[0, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1]

private def sq204 (m : Fin 14) : ZMod 29 :=
  sq204Arr.getD m.1 0

private def chi204 (d : ZMod 29) : Int :=
  chi204Arr.getD d.val 0

private def coarseH204Arr : Array (Array (ZMod 7)) :=
  #[
    #[0, 5, 0, 1, 4, 2, 2, 4, 1],
    #[0, 6, 1, 4, 2, 2, 4, 1, 0],
    #[0, 0, 4, 2, 2, 4, 1, 0, 1],
    #[0, 1, 2, 2, 4, 1, 0, 1, 4],
    #[0, 2, 2, 4, 1, 0, 1, 4, 2],
    #[0, 3, 4, 1, 0, 1, 4, 2, 2],
    #[0, 4, 1, 0, 1, 4, 2, 2, 4],
    #[0, 4, 0, 3, 5, 6, 6, 5, 3],
    #[0, 5, 3, 5, 6, 6, 5, 3, 0],
    #[0, 6, 5, 6, 6, 5, 3, 0, 3],
    #[0, 0, 6, 6, 5, 3, 0, 3, 5],
    #[0, 1, 6, 5, 3, 0, 3, 5, 6],
    #[0, 2, 5, 3, 0, 3, 5, 6, 6],
    #[0, 3, 3, 0, 3, 5, 6, 6, 5]
  ]

private def fineY204Arr : Array (Array (ZMod 29)) :=
  #[
    #[0, 5, 24, 21, 12, 18, 6, 15, 3],
    #[0, 10, 9, 4, 11, 20, 21, 3, 14],
    #[0, 5, 2, 11, 9, 26, 1, 16, 7],
    #[0, 10, 2, 22, 7, 12, 8, 16, 17],
    #[0, 3, 1, 17, 22, 21, 8, 24, 4],
    #[0, 9, 16, 24, 1, 4, 7, 18, 12],
    #[0, 4, 8, 21, 10, 5, 11, 7, 6],
    #[0, 26, 27, 10, 16, 7, 6, 11, 3],
    #[0, 2, 6, 17, 1, 12, 10, 3, 25],
    #[0, 13, 10, 26, 17, 2, 28, 8, 20],
    #[0, 8, 24, 5, 17, 15, 4, 7, 22],
    #[0, 5, 26, 24, 13, 1, 8, 6, 25],
    #[0, 1, 4, 7, 15, 25, 23, 19, 11],
    #[0, 21, 27, 5, 3, 16, 18, 7, 2]
  ]

private def coarseH204 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  (coarseH204Arr.getD r.1 #[]).getD c.1 0

private def fineY204 (r : Fin 14) (c : Fin 9) : ZMod 29 :=
  (fineY204Arr.getD r.1 #[]).getD c.1 0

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

private def sq218Arr : Array (ZMod 31) := #[1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28]

private def chi218Arr : Array Int := #[0, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1]

private def sq218 (m : Fin 15) : ZMod 31 :=
  sq218Arr.getD m.1 0

private def chi218 (d : ZMod 31) : Int :=
  chi218Arr.getD d.val 0

private def coarseH218Arr : Array (Array (ZMod 7)) :=
  #[
    #[0, 5, 0, 1, 4, 2, 2, 4, 1],
    #[0, 6, 1, 4, 2, 2, 4, 1, 0],
    #[0, 0, 4, 2, 2, 4, 1, 0, 1],
    #[0, 1, 2, 2, 4, 1, 0, 1, 4],
    #[0, 2, 2, 4, 1, 0, 1, 4, 2],
    #[0, 3, 4, 1, 0, 1, 4, 2, 2],
    #[0, 4, 1, 0, 1, 4, 2, 2, 4],
    #[0, 4, 0, 3, 5, 6, 6, 5, 3],
    #[0, 5, 3, 5, 6, 6, 5, 3, 0],
    #[0, 6, 5, 6, 6, 5, 3, 0, 3],
    #[0, 0, 6, 6, 5, 3, 0, 3, 5],
    #[0, 1, 6, 5, 3, 0, 3, 5, 6],
    #[0, 2, 5, 3, 0, 3, 5, 6, 6],
    #[0, 3, 3, 0, 3, 5, 6, 6, 5]
  ]

private def fineY218Arr : Array (Array (ZMod 31)) :=
  #[
    #[0, 14, 11, 24, 10, 26, 22, 30, 19],
    #[0, 2, 24, 29, 16, 8, 26, 22, 1],
    #[0, 14, 15, 30, 22, 28, 17, 18, 3],
    #[0, 28, 11, 25, 12, 22, 15, 19, 27],
    #[0, 28, 2, 19, 11, 24, 18, 14, 9],
    #[0, 1, 7, 8, 11, 10, 20, 13, 26],
    #[0, 3, 1, 26, 25, 29, 4, 9, 28],
    #[0, 1, 4, 2, 28, 13, 10, 8, 18],
    #[0, 13, 17, 19, 20, 9, 14, 18, 30],
    #[0, 17, 12, 6, 26, 9, 10, 30, 29],
    #[0, 24, 13, 5, 12, 7, 10, 30, 28],
    #[0, 17, 28, 27, 13, 4, 3, 24, 23],
    #[0, 13, 2, 6, 25, 21, 27, 26, 14],
    #[0, 26, 16, 8, 10, 30, 29, 4, 15]
  ]

private def coarseH218 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  (coarseH218Arr.getD r.1 #[]).getD c.1 0

private def fineY218 (r : Fin 14) (c : Fin 9) : ZMod 31 :=
  (fineY218Arr.getD r.1 #[]).getD c.1 0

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

private def sq260Arr : Array (ZMod 37) := #[1, 3, 4, 7, 9, 10, 11, 12, 16, 21, 25, 26, 27, 28, 30, 33, 34, 36]

private def chi260Arr : Array Int := #[0, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1]

private def sq260 (m : Fin 18) : ZMod 37 :=
  sq260Arr.getD m.1 0

private def chi260 (d : ZMod 37) : Int :=
  chi260Arr.getD d.val 0

private def coarseH260Arr : Array (Array (ZMod 7)) :=
  #[
    #[0, 5, 0, 1, 4, 2, 2, 4, 1],
    #[0, 6, 1, 4, 2, 2, 4, 1, 0],
    #[0, 0, 4, 2, 2, 4, 1, 0, 1],
    #[0, 1, 2, 2, 4, 1, 0, 1, 4],
    #[0, 2, 2, 4, 1, 0, 1, 4, 2],
    #[0, 3, 4, 1, 0, 1, 4, 2, 2],
    #[0, 4, 1, 0, 1, 4, 2, 2, 4],
    #[0, 4, 0, 3, 5, 6, 6, 5, 3],
    #[0, 5, 3, 5, 6, 6, 5, 3, 0],
    #[0, 6, 5, 6, 6, 5, 3, 0, 3],
    #[0, 0, 6, 6, 5, 3, 0, 3, 5],
    #[0, 1, 6, 5, 3, 0, 3, 5, 6],
    #[0, 2, 5, 3, 0, 3, 5, 6, 6],
    #[0, 3, 3, 0, 3, 5, 6, 6, 5]
  ]

private def fineY260Arr : Array (Array (ZMod 37)) :=
  #[
    #[0, 15, 11, 8, 16, 25, 14, 20, 34],
    #[0, 33, 14, 19, 3, 22, 15, 18, 24],
    #[0, 34, 35, 14, 24, 12, 33, 15, 19],
    #[0, 10, 26, 34, 5, 28, 13, 11, 17],
    #[0, 33, 5, 7, 25, 18, 14, 26, 10],
    #[0, 31, 11, 34, 8, 24, 33, 30, 14],
    #[0, 31, 25, 11, 22, 24, 27, 8, 34],
    #[0, 3, 15, 16, 7, 22, 35, 24, 30],
    #[0, 26, 19, 30, 32, 21, 17, 25, 4],
    #[0, 2, 21, 7, 36, 14, 31, 26, 35],
    #[0, 2, 28, 35, 29, 24, 7, 15, 34],
    #[0, 18, 23, 32, 26, 16, 34, 33, 2],
    #[0, 24, 6, 35, 26, 33, 27, 15, 10],
    #[0, 26, 3, 14, 18, 36, 21, 10, 22]
  ]

private def coarseH260 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  (coarseH260Arr.getD r.1 #[]).getD c.1 0

private def fineY260 (r : Fin 14) (c : Fin 9) : ZMod 37 :=
  (fineY260Arr.getD r.1 #[]).getD c.1 0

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

private def sq330Arr : Array (ZMod 47) := #[1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42]

private def chi330Arr : Array Int := #[0, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1]

private def sq330 (m : Fin 23) : ZMod 47 :=
  sq330Arr.getD m.1 0

private def chi330 (d : ZMod 47) : Int :=
  chi330Arr.getD d.val 0

private def coarseH330Arr : Array (Array (ZMod 7)) :=
  #[
    #[0, 5, 0, 1, 4, 2, 2, 4, 1],
    #[0, 6, 1, 4, 2, 2, 4, 1, 0],
    #[0, 0, 4, 2, 2, 4, 1, 0, 1],
    #[0, 1, 2, 2, 4, 1, 0, 1, 4],
    #[0, 2, 2, 4, 1, 0, 1, 4, 2],
    #[0, 3, 4, 1, 0, 1, 4, 2, 2],
    #[0, 4, 1, 0, 1, 4, 2, 2, 4],
    #[0, 4, 0, 3, 5, 6, 6, 5, 3],
    #[0, 5, 3, 5, 6, 6, 5, 3, 0],
    #[0, 6, 5, 6, 6, 5, 3, 0, 3],
    #[0, 0, 6, 6, 5, 3, 0, 3, 5],
    #[0, 1, 6, 5, 3, 0, 3, 5, 6],
    #[0, 2, 5, 3, 0, 3, 5, 6, 6],
    #[0, 3, 3, 0, 3, 5, 6, 6, 5]
  ]

private def fineY330Arr : Array (Array (ZMod 47)) :=
  #[
    #[0, 5, 28, 10, 4, 26, 25, 38, 41],
    #[0, 17, 6, 14, 31, 21, 19, 26, 9],
    #[0, 4, 40, 37, 32, 33, 6, 26, 36],
    #[0, 36, 29, 45, 33, 41, 43, 37, 28],
    #[0, 14, 27, 39, 16, 2, 40, 6, 8],
    #[0, 18, 24, 42, 11, 3, 14, 27, 26],
    #[0, 43, 39, 45, 46, 3, 11, 31, 10],
    #[0, 42, 20, 17, 45, 4, 41, 18, 33],
    #[0, 21, 11, 16, 7, 45, 18, 27, 19],
    #[0, 31, 25, 10, 23, 27, 9, 2, 36],
    #[0, 45, 22, 32, 37, 17, 2, 26, 13],
    #[0, 41, 27, 20, 4, 44, 45, 19, 21],
    #[0, 5, 10, 35, 8, 31, 39, 34, 19],
    #[0, 46, 27, 2, 11, 22, 28, 44, 1]
  ]

private def coarseH330 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  (coarseH330Arr.getD r.1 #[]).getD c.1 0

private def fineY330 (r : Fin 14) (c : Fin 9) : ZMod 47 :=
  (fineY330Arr.getD r.1 #[]).getD c.1 0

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

private def sq498Arr : Array (ZMod 71) := #[1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 19, 20, 24, 25, 27, 29, 30, 32, 36, 37, 38, 40, 43, 45, 48, 49, 50, 54, 57, 58, 60, 64]

private def chi498Arr : Array Int := #[0, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1]

private def sq498 (m : Fin 35) : ZMod 71 :=
  sq498Arr.getD m.1 0

private def chi498 (d : ZMod 71) : Int :=
  chi498Arr.getD d.val 0

private def coarseH498Arr : Array (Array (ZMod 7)) :=
  #[
    #[0, 5, 0, 1, 4, 2, 2, 4, 1],
    #[0, 6, 1, 4, 2, 2, 4, 1, 0],
    #[0, 0, 4, 2, 2, 4, 1, 0, 1],
    #[0, 1, 2, 2, 4, 1, 0, 1, 4],
    #[0, 2, 2, 4, 1, 0, 1, 4, 2],
    #[0, 3, 4, 1, 0, 1, 4, 2, 2],
    #[0, 4, 1, 0, 1, 4, 2, 2, 4],
    #[0, 4, 0, 3, 5, 6, 6, 5, 3],
    #[0, 5, 3, 5, 6, 6, 5, 3, 0],
    #[0, 6, 5, 6, 6, 5, 3, 0, 3],
    #[0, 0, 6, 6, 5, 3, 0, 3, 5],
    #[0, 1, 6, 5, 3, 0, 3, 5, 6],
    #[0, 2, 5, 3, 0, 3, 5, 6, 6],
    #[0, 3, 3, 0, 3, 5, 6, 6, 5]
  ]

private def fineY498Arr : Array (Array (ZMod 71)) :=
  #[
    #[0, 20, 19, 36, 41, 49, 66, 14, 62],
    #[0, 20, 24, 53, 13, 68, 69, 3, 14],
    #[0, 45, 19, 26, 58, 42, 39, 8, 49],
    #[0, 18, 41, 45, 40, 8, 28, 67, 21],
    #[0, 31, 49, 20, 9, 63, 48, 54, 28],
    #[0, 7, 34, 13, 59, 35, 25, 17, 38],
    #[0, 47, 7, 70, 65, 19, 20, 50, 12],
    #[0, 15, 7, 42, 31, 68, 17, 58, 1],
    #[0, 53, 17, 18, 34, 50, 46, 24, 5],
    #[0, 51, 32, 6, 29, 64, 63, 39, 31],
    #[0, 47, 21, 28, 58, 18, 27, 7, 64],
    #[0, 52, 8, 62, 1, 58, 25, 23, 60],
    #[0, 48, 67, 36, 20, 41, 5, 35, 7],
    #[0, 38, 18, 6, 13, 62, 15, 10, 47]
  ]

private def coarseH498 (r : Fin 14) (c : Fin 9) : ZMod 7 :=
  (coarseH498Arr.getD r.1 #[]).getD c.1 0

private def fineY498 (r : Fin 14) (c : Fin 9) : ZMod 71 :=
  (fineY498Arr.getD r.1 #[]).getD c.1 0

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
