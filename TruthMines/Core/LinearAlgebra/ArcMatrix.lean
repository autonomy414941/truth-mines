module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Chowdhury's matrix of determinants of an arc -/

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.ArcMatrix

open Finset Matrix

/-- A row is a subset of the labels of size one less than the ambient dimension. -/
abbrev Row (m b : ℕ) := {C : Finset (Fin m) // C.card = b}

/-- A column consists of disjoint sets of sizes `e` and `b - 1`. -/
abbrev Col (m b e : ℕ) :=
  {d : Finset (Fin m) × Finset (Fin m) //
    d.1.card = e ∧ d.2.card + 1 = b ∧ Disjoint d.1 d.2}

variable {F : Type*} [Field F] {m b e : ℕ}

/-- Every choice of `k` point representatives is a basis. -/
def IsArc {k : ℕ} (v : Matrix (Fin m) (Fin k) F) : Prop :=
  k ≤ m ∧ ∀ i : Fin k ↪ Fin m, (v.submatrix i id).det ≠ 0

/-- The labels in `C` are listed in increasing order after the distinguished label `u`. -/
def minor (v : Matrix (Fin m) (Fin (b+1)) F) (C : Row m b) (u : Fin m) : F :=
  (v.submatrix (Fin.cons u (C.val.orderEmbOfFin C.property)) id).det

/-- Chowdhury's matrix `M_G^{↑e}`, with the determinant factors in their original scale. -/
def chowdhury (v : Matrix (Fin m) (Fin (b+1)) F) (e : ℕ) :
    Matrix (Row m b) (Col m b e) F := fun C d ↦
  if d.val.2 ⊆ C.val ∧ Disjoint C.val d.val.1 then
    ∏ u ∈ d.val.1, minor v C u else 0

/-- The ordered projective Vandermonde determinant of the nodes in a row. -/
def discriminant (x y : Fin m → F) (C : Row m b) : F :=
  (projVandermonde (x ∘ C.val.orderEmbOfFin C.property)
    (y ∘ C.val.orderEmbOfFin C.property)).det

/-- Distinct projective parameters give nonzero brackets. -/
def DistinctParameters (x y : Fin m → F) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → x j * y i - x i * y j ≠ 0

theorem discriminant_ne_zero {x y : Fin m → F} (h : DistinctParameters x y)
    (C : Row m b) : discriminant x y C ≠ 0 := by
  classical
  rw [discriminant, det_projVandermonde]
  exact prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
    h ((C.val.orderEmbOfFin C.property).injective.ne (mem_Ioi.mp hj).ne)

theorem normalRationalCurve_isArc {k : ℕ} {x y : Fin m → F} (hk : k ≤ m)
    (h : DistinctParameters x y) : IsArc (rectVandermonde x y k) := by
  classical
  refine ⟨hk, fun i ↦ ?_⟩
  change (projVandermonde (x ∘ i) (y ∘ i)).det ≠ 0
  rw [det_projVandermonde]
  exact prod_ne_zero_iff.mpr fun j _ ↦ prod_ne_zero_iff.mpr fun l hl ↦
    h (i.injective.ne (mem_Ioi.mp hl).ne)

theorem minor_normalRationalCurve (x y : Fin m → F) (C : Row m b) (u : Fin m) :
    minor (rectVandermonde x y (b+1)) C u =
      discriminant x y C * ∏ c ∈ C.val, (x c * y u - x u * y c) := by
  classical
  let v : Fin (b+1) → Fin m := Fin.cons u (C.val.orderEmbOfFin C.property)
  change (projVandermonde (x ∘ v) (y ∘ v)).det = _
  rw [det_projVandermonde, Fin.prod_univ_succ, discriminant, det_projVandermonde]
  simp only [Fin.Ioi_zero_eq_map, prod_map, Fin.coe_succEmb, Fin.prod_Ioi_succ,
    Function.comp_apply, v, Fin.cons_succ, Fin.cons_zero]
  rw [mul_comm]
  congr 1
  conv_rhs => rw [← C.val.map_orderEmbOfFin_univ C.property, prod_map]
  rfl

end TruthMines.Core.LinearAlgebra.ArcMatrix
