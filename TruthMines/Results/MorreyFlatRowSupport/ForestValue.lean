module

public import TruthMines.Results.MorreyFlatRowSupport.Forest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The affine minor attached to a forest node adds under every genuine
weighted rank-one merger, before any test integrand is chosen. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

theorem rows_sub_rows (p q b z : Row) : rows p q - rows b z = rows (p-b) (q-z) := by
  ext i j
  fin_cases i <;> simp [rows]

theorem lineValue_as_shifted_det (b : Row) (w : ℝ) (p q z : Row) :
    lineValue b w p q z = w * (rows p q - rows b z).det := by
  rw [rows_sub_rows, ← area_eq_det]
  rfl

/-- Translation of both endpoints by the same actual matrix preserves the
rank-one moment formula. -/
theorem det_barycentre_translate {A B C : Mat₂} {u v : ℝ}
    (hpos : 0 < u+v) (hdet : (A-B).det = 0)
    (hbar : (u+v) • C = u • A + v • B) (Z : Mat₂) :
    (u+v)*(C-Z).det = u*(A-Z).det + v*(B-Z).det := by
  apply det_barycentre_of_rank_one hpos
  · have h : (A-Z)-(B-Z) = A-B := by abel
    simpa only [h] using hdet
  · rw [smul_sub, hbar, add_smul, smul_sub, smul_sub]
    abel

namespace ForestNode

theorem value_add_of_rankOne {P K : Set Row} {p₀ : Row} (hP : Convex ℝ P) (hK : Convex ℝ K)
    (x y : ForestNode P K p₀) (h : (rows x.p x.q - rows y.p y.q).det = 0) (z : Row) :
    (merge hP hK x y h).value z = x.value z + y.value z := by
  let A := rows x.p x.q
  let B := rows y.p y.q
  let C := rows (avg x.w y.w x.p y.p) (avg x.w y.w x.q y.q)
  have hC : (x.w+y.w) • C = x.w • A + y.w • B := by
    ext i j
    fin_cases i <;> simp [A,B,C,rows,avg,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] <;>
      field_simp <;> ring
  have hs := det_barycentre_translate (add_pos x.hw y.hw) h hC (rows p₀ z)
  simpa only [value,merge,lineValue_as_shifted_det] using hs

end ForestNode
end TruthMines.Results.MorreyFlatRowSupport
end
