import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import TruthMines.MolsSmallOrderBounds.SevenHoleCertificates

/-!
# Eight-Hole Quadratic-Character RDM Certificates (`n = 249, 345`)

Pure-kernel (`decide +kernel`) lower-bound certificates proving `8 ≤ maxMOLS n` at two orders
`n = 8 * q + 1 < 500` where both Miller–Abel–Valkov–Fraser (*Symmetry* 16(12), 1678, 2024) and
Rosin (`arXiv:2611.16299`, November 2026) list `N(n) ≥ 7`:

- `n = 249 = 8 * 31 + 1` (`8 ≤ maxMOLS 249`, over `GF(2)^3 × ZMod 31`)
- `n = 345 = 8 * 43 + 1` (`8 ≤ maxMOLS 345`, over `GF(2)^3 × ZMod 43`)

Both constructions use the `16 × 10` Bose–Bush elementary-abelian coarse array over `GF(2)^3` and
fill the `q` punctured holes `(GF(2)^3 × {b}) ∪ {∞}` of size `9` using the projective plane array
`holeGF9 : OrthogonalArray (GF9Vec × GF9Vec) 9 10` over `GF(9) = F_3[X]/(X^2 + 1)`.
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-- Additive vector representation of `GF(9) = F_3[X]/(X^2 + 1)`. -/
abbrev GF9Vec := ZMod 3 × ZMod 3

def gf9ToFin (v : GF9Vec) : Fin 9 :=
  ⟨v.1.val + 3 * v.2.val, by
    have h0 := v.1.val_lt
    have h1 := v.2.val_lt
    omega⟩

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

def gf9Slopes (s : Fin 8) (y : GF9Vec) : GF9Vec :=
  gf9Mul (finToGF9 s.succ) y

lemma gf9Slopes_ok : checkLinearSlopes gf9Equiv gf9Slopes = true := by
  decide +kernel

/-- Shared `OA(81, 9, 10)` hole-filling orthogonal array over `GF(9)` (also witnessing
`8 ≤ maxMOLS 9` and providing the `TD(10, 9)` master design for `n = 478`). -/
noncomputable def holeGF9 : OrthogonalArray (GF9Vec × GF9Vec) 9 10 :=
  linearSlopeOAOfCheck gf9Equiv gf9Slopes gf9Slopes_ok

lemma holeGF9_zero (c : Fin 10) : holeGF9.entry (0, 0) c = 0 :=
  linearSlopeOAOfCheck_zero_row gf9Equiv gf9Slopes gf9Slopes_ok rfl c

/-! ## Order `n = 249 = 8 * 31 + 1` -/

section OrderTwoFortyNine

private instance primeFact31_h8 : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩

private def sq249Arr : Array (ZMod 31) := #[1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28]

private def chi249Arr : Array Int := #[0, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1]

private def sq249 (m : Fin 15) : ZMod 31 :=
  sq249Arr.getD m.1 0

private def chi249 (d : ZMod 31) : Int :=
  chi249Arr.getD d.val 0

private def coarseH249Arr : Array (Array GF8Vec) :=
  #[
    #[(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
    #[(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 0), (1, 0, 0)],
    #[(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 0), (1, 0, 0)],
    #[(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1), (0, 0, 1), (1, 1, 1), (0, 1, 0), (1, 0, 0), (1, 1, 0), (0, 0, 0)],
    #[(0, 0, 0), (0, 0, 1), (0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 0), (1, 1, 1), (0, 1, 1), (0, 1, 0)],
    #[(0, 0, 0), (1, 0, 1), (0, 1, 0), (1, 1, 1), (1, 1, 1), (0, 1, 0), (1, 0, 1), (0, 0, 0), (0, 1, 1), (1, 1, 0)],
    #[(0, 0, 0), (0, 1, 1), (0, 0, 1), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0)],
    #[(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0), (1, 1, 1), (0, 0, 0), (1, 0, 0), (0, 1, 1), (1, 0, 1), (0, 1, 0)],
    #[(0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (0, 1, 1), (0, 1, 1), (1, 0, 1), (1, 0, 1), (0, 0, 1), (0, 0, 1)],
    #[(0, 0, 0), (1, 0, 0), (1, 0, 0), (0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1)],
    #[(0, 0, 0), (0, 1, 0), (1, 1, 1), (1, 0, 1), (0, 1, 1), (0, 0, 1), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1)],
    #[(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (0, 0, 1), (1, 1, 1), (0, 0, 1)],
    #[(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1), (1, 0, 1), (1, 0, 0), (0, 1, 1), (0, 1, 0), (0, 1, 0), (0, 1, 1)],
    #[(0, 0, 0), (1, 0, 1), (1, 0, 0), (0, 0, 1), (1, 0, 0), (0, 0, 1), (0, 0, 0), (1, 0, 1), (0, 1, 0), (1, 1, 1)],
    #[(0, 0, 0), (0, 1, 1), (1, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 1, 1)],
    #[(0, 0, 0), (1, 1, 1), (1, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 1), (0, 0, 1), (1, 1, 0), (1, 0, 0), (0, 1, 1)]
  ]

private def fineY249Arr : Array (Array (ZMod 31)) :=
  #[
    #[0, 2, 8, 26, 30, 21, 12, 28, 11, 20],
    #[0, 13, 22, 3, 8, 7, 2, 27, 20, 30],
    #[0, 18, 24, 12, 14, 11, 17, 10, 8, 25],
    #[0, 8, 4, 2, 29, 25, 20, 21, 3, 30],
    #[0, 22, 12, 27, 26, 23, 13, 16, 9, 30],
    #[0, 17, 20, 26, 6, 9, 1, 24, 21, 28],
    #[0, 29, 16, 1, 5, 21, 6, 28, 4, 30],
    #[0, 18, 30, 4, 2, 28, 6, 11, 13, 9],
    #[0, 29, 11, 1, 18, 12, 17, 13, 20, 6],
    #[0, 4, 20, 5, 15, 2, 16, 19, 3, 26],
    #[0, 29, 6, 12, 22, 20, 25, 30, 16, 4],
    #[0, 12, 17, 4, 7, 21, 18, 16, 6, 20],
    #[0, 25, 1, 2, 26, 8, 13, 21, 16, 30],
    #[0, 8, 17, 4, 24, 13, 14, 2, 30, 25],
    #[0, 10, 14, 6, 7, 13, 11, 30, 4, 22],
    #[0, 30, 14, 27, 2, 10, 9, 4, 6, 7]
  ]

private def coarseH249 (r : Fin 16) (c : Fin 10) : GF8Vec :=
  (coarseH249Arr.getD r.1 #[]).getD c.1 (0, 0, 0)

private def fineY249 (r : Fin 16) (c : Fin 10) : ZMod 31 :=
  (fineY249Arr.getD r.1 #[]).getD c.1 0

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

private def sq345Arr : Array (ZMod 43) := #[1, 4, 6, 9, 10, 11, 13, 14, 15, 16, 17, 21, 23, 24, 25, 31, 35, 36, 38, 40, 41]

private def chi345Arr : Array Int := #[0, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1]

private def sq345 (m : Fin 21) : ZMod 43 :=
  sq345Arr.getD m.1 0

private def chi345 (d : ZMod 43) : Int :=
  chi345Arr.getD d.val 0

private def coarseH345Arr : Array (Array GF8Vec) :=
  #[
    #[(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
    #[(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 0), (1, 0, 0)],
    #[(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 0), (1, 0, 0)],
    #[(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1), (0, 0, 1), (1, 1, 1), (0, 1, 0), (1, 0, 0), (1, 1, 0), (0, 0, 0)],
    #[(0, 0, 0), (0, 0, 1), (0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 0), (1, 1, 1), (0, 1, 1), (0, 1, 0)],
    #[(0, 0, 0), (1, 0, 1), (0, 1, 0), (1, 1, 1), (1, 1, 1), (0, 1, 0), (1, 0, 1), (0, 0, 0), (0, 1, 1), (1, 1, 0)],
    #[(0, 0, 0), (0, 1, 1), (0, 0, 1), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0)],
    #[(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0), (1, 1, 1), (0, 0, 0), (1, 0, 0), (0, 1, 1), (1, 0, 1), (0, 1, 0)],
    #[(0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (0, 1, 1), (0, 1, 1), (1, 0, 1), (1, 0, 1), (0, 0, 1), (0, 0, 1)],
    #[(0, 0, 0), (1, 0, 0), (1, 0, 0), (0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1)],
    #[(0, 0, 0), (0, 1, 0), (1, 1, 1), (1, 0, 1), (0, 1, 1), (0, 0, 1), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1)],
    #[(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (0, 0, 1), (1, 1, 1), (0, 0, 1)],
    #[(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1), (1, 0, 1), (1, 0, 0), (0, 1, 1), (0, 1, 0), (0, 1, 0), (0, 1, 1)],
    #[(0, 0, 0), (1, 0, 1), (1, 0, 0), (0, 0, 1), (1, 0, 0), (0, 0, 1), (0, 0, 0), (1, 0, 1), (0, 1, 0), (1, 1, 1)],
    #[(0, 0, 0), (0, 1, 1), (1, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 1, 1)],
    #[(0, 0, 0), (1, 1, 1), (1, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 1), (0, 0, 1), (1, 1, 0), (1, 0, 0), (0, 1, 1)]
  ]

private def fineY345Arr : Array (Array (ZMod 43)) :=
  #[
    #[0, 38, 33, 28, 36, 14, 32, 3, 9, 11],
    #[0, 17, 2, 25, 8, 16, 40, 37, 30, 29],
    #[0, 29, 37, 20, 19, 10, 30, 35, 5, 17],
    #[0, 18, 21, 37, 13, 19, 40, 3, 4, 7],
    #[0, 27, 21, 19, 14, 6, 12, 41, 28, 5],
    #[0, 10, 11, 3, 24, 7, 35, 40, 23, 28],
    #[0, 34, 24, 16, 26, 27, 5, 14, 3, 23],
    #[0, 8, 33, 22, 26, 27, 40, 20, 10, 17],
    #[0, 3, 4, 30, 6, 13, 33, 17, 31, 19],
    #[0, 32, 26, 11, 2, 8, 9, 21, 18, 39],
    #[0, 31, 40, 14, 42, 20, 3, 12, 13, 38],
    #[0, 23, 5, 25, 21, 33, 6, 28, 20, 1],
    #[0, 4, 33, 40, 41, 35, 2, 18, 21, 38],
    #[0, 20, 17, 1, 5, 16, 36, 2, 30, 31],
    #[0, 24, 27, 21, 3, 15, 5, 17, 7, 2],
    #[0, 16, 4, 20, 31, 30, 35, 38, 21, 42]
  ]

private def coarseH345 (r : Fin 16) (c : Fin 10) : GF8Vec :=
  (coarseH345Arr.getD r.1 #[]).getD c.1 (0, 0, 0)

private def fineY345 (r : Fin 16) (c : Fin 10) : ZMod 43 :=
  (fineY345Arr.getD r.1 #[]).getD c.1 0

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
