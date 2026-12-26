module

public import TruthMines.Results.MorreyFlatRowSupport.RowTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The actual rank-one connection forced by a pair of equal sign changes on
a common chord. The chord may be contained in an arbitrarily small row domain. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- Affine coordinate attached to an atom relative to the plane with first
row `b`. Its sign pattern on K controls the choice of a merge. -/
def lineValue (b : Row) (w : ℝ) (p q z : Row) : ℝ := w * area (p-b) (q-z)

def chordPoint (a b : Row) (t : ℝ) : Row := (1-t) • a + t • b

theorem lineValue_chord (b : Row) (w : ℝ) (p q x y : Row) (t : ℝ) :
    lineValue b w p q (chordPoint x y t) =
      (1-t)*lineValue b w p q x + t*lineValue b w p q y := by
  simp only [lineValue, area, chordPoint, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem lineValue_diff (b : Row) (w : ℝ) (p q x y : Row) :
    lineValue b w p q x - lineValue b w p q y = w * area (p-b) (y-x) := by
  simp only [lineValue, area, Pi.sub_apply]
  ring

/-- The determinant zero line of an atom crosses the open chord. -/
theorem crossingParameter {b p q x y : Row} {w : ℝ}
    (hx : 0 < lineValue b w p q x) (hy : lineValue b w p q y < 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, lineValue b w p q (chordPoint x y t) = 0 := by
  let a := lineValue b w p q x
  let c := lineValue b w p q y
  change 0 < a at hx
  change c < 0 at hy
  have hac : 0 < a-c := sub_pos.mpr (hy.trans hx)
  refine ⟨a/(a-c), ⟨div_pos hx hac, (div_lt_one hac).mpr (by linarith)⟩, ?_⟩
  rw [lineValue_chord]
  change (1-a/(a-c))*a + (a/(a-c))*c = 0
  field_simp
  ring

/-- Transport to crossings with masses proportional to the two chord slopes:
the resulting matrices are rank-one connected, including coincident crossings. -/
theorem singular_transported_crossings (b p p' x y : Row) (w w' t t' M : ℝ)
    (hM : M ≠ 0) (h : w*area (p-b) (y-x) ≠ 0) (h' : w'*area (p'-b) (y-x) ≠ 0) :
    (rows (transportedFirst w (M*(w*area (p-b) (y-x))) b p) (chordPoint x y t) -
      rows (transportedFirst w' (M*(w'*area (p'-b) (y-x))) b p') (chordPoint x y t')).det = 0 := by
  have e (p : Row) (w : ℝ) (hp : w*area (p-b) (y-x) ≠ 0) :
      area (transportedFirst w (M*(w*area (p-b) (y-x))) b p - b) (y-x) = 1/M := by
    have hs : ∀ (a : ℝ), area ((b + a • (p-b))-b) (y-x) = a*area (p-b) (y-x) := by
      intro a
      simp only [area, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [transportedFirst, hs]
    field_simp; exact div_self hp
  let A := transportedFirst w (M*(w*area (p-b) (y-x))) b p
  let A' := transportedFirst w' (M*(w'*area (p'-b) (y-x))) b p'
  have eqA : area (A-b) (y-x) = area (A'-b) (y-x) := (e p w h).trans (e p' w' h').symm
  change (rows A (chordPoint x y t) - rows A' (chordPoint x y t')).det = 0
  simp only [Matrix.det_fin_two, Matrix.sub_apply, first_rows, second_rows, chordPoint,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [area, Pi.sub_apply] at eqA
  linear_combination (t-t') * eqA

end TruthMines.Results.MorreyFlatRowSupport
end
