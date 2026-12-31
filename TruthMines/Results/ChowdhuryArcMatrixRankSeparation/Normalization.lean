module

public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From node polynomials to the raw determinant matrix -/

@[expose] public section

open Finset Matrix Polynomial
open TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

variable {F : Type*} [Field F] {m b e : ℕ}

/-- A row multiplier for the chart with affine nodes `t` and denominators `s`. -/
def rowFactor (x y s : Fin m → F) (C : Row m b) (e : ℕ) : F :=
  (discriminant x y C * ∏ c ∈ C.val, s c) ^ e

theorem rowFactor_ne_zero {x y s : Fin m → F} (h : DistinctParameters x y)
    (hs : ∀ i, s i ≠ 0) (C : Row m b) (e : ℕ) : rowFactor x y s C e ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (discriminant_ne_zero h C)
    (prod_ne_zero_iff.mpr fun i _ ↦ hs i))

/-- Constant column multiplier after isolating the one node added to `S`. -/
def colFactor (s t : Fin m → F) (d : Col m b e) : F :=
  ∏ u ∈ d.val.1, (s u ^ b * ∏ c ∈ d.val.2, (t c - t u))

noncomputable def nodePolynomial (t : Fin m → F) (U : Finset (Fin m)) : F[X] :=
  ∏ u ∈ U, (X - Polynomial.C (t u))

theorem nodePolynomial_degree (t : Fin m → F) (U : Finset (Fin m)) :
    (nodePolynomial t U).natDegree ≤ U.card := by
  classical
  exact (natDegree_prod_le _ _).trans (by simp)

private theorem minor_chart {x y s t : Fin m → F}
    (hchart : ∀ i j, x i * y j - x j * y i = s i * s j * (t i - t j))
    (C : Row m b) (u : Fin m) :
    minor (rectVandermonde x y (b+1)) C u =
      (discriminant x y C * ∏ c ∈ C.val, s c) *
      (s u ^ b * ∏ c ∈ C.val, (t c - t u)) := by
  rw [minor_normalRationalCurve]
  simp_rw [hchart]
  simp only [prod_mul_distrib, prod_const, C.property]
  ring

/-- The raw entry at `S ∪ {i}`. If `i ∈ U`, the polynomial vanishes at that node. -/
theorem chowdhury_insert {x y s t : Fin m → F}
    (hchart : ∀ i j, x i * y j - x j * y i = s i * s j * (t i - t j))
    (d : Col m b e) (i : Fin m) (hi : i ∉ d.val.2) :
    let C : Row m b := ⟨insert i d.val.2, by
      rw [card_insert_of_notMem hi, d.property.2.1]⟩
    chowdhury (rectVandermonde x y (b+1)) e C d =
      rowFactor x y s C e * colFactor s t d * (nodePolynomial t d.val.1).eval (t i) := by
  classical
  intro C
  have hsub : d.val.2 ⊆ C.val := subset_insert _ _
  have hpoly : (nodePolynomial t d.val.1).eval (t i) = ∏ u ∈ d.val.1, (t i - t u) := by
    simp [nodePolynomial, eval_prod]
  rw [chowdhury, hpoly]
  by_cases hdis : Disjoint C.val d.val.1
  · simp only [hsub, hdis, and_self, ↓reduceIte]
    simp_rw [minor_chart hchart]
    have hprod (u : Fin m) : (∏ c ∈ C.val, (t c - t u)) =
        (∏ c ∈ d.val.2, (t c - t u)) * (t i - t u) := by
      rw [show C.val = insert i d.val.2 from rfl, prod_insert hi, mul_comm]
    simp_rw [hprod, ← mul_assoc (s _ ^ b) _ _]
    simp only [prod_mul_distrib, prod_const, d.property.1, rowFactor, colFactor]
    ring
  · simp only [hdis, and_false, ↓reduceIte]
    obtain ⟨u, hu, hU⟩ := not_disjoint_iff.mp hdis
    have hui : u = i := (mem_insert.mp hu).resolve_right (d.property.2.2.notMem_of_mem_left_finset hU)
    subst u
    rw [prod_eq_zero hU (sub_self _), mul_zero]

/-- Moment cancellation for all monomials through degree `e` annihilates every node polynomial. -/
theorem polynomial_moments {t : Fin m → F} {S : Finset (Fin m)} {w : Finset (Fin m) → F}
    (h : ∀ j : Fin (e+1), ∑ i ∈ Sᶜ, t i ^ j.val * w (insert i S) = 0)
    (f : F[X]) (hf : f.natDegree ≤ e) :
    ∑ i ∈ Sᶜ, w (insert i S) * f.eval (t i) = 0 := by
  classical
  simp_rw [f.eval_eq_sum_range' (Nat.lt_succ_of_le hf), ← Fin.sum_univ_eq_sum_range,
    mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simpa only [mul_zero] using
    (show (∑ i ∈ Sᶜ, w (insert i S) * (f.coeff j.val * t i ^ j.val)) =
        f.coeff j.val * 0 by
      rw [← h j, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring)

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
