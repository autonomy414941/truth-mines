module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantGeometry
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantFrame

/-! Detection of the two poles by the Cremona collinearity test. -/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

variable {K : Type*} [Field K]

private def coeff (φ : F9 →+* K) (t : K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun p => Fin.cons
    (φ (slope 0 p false) + t * φ (slope 0 p true)) (fun i => φ (weights 0 p i)))

private theorem in_basis (φ : F9 →+* K) (t : K) (i : Fin 11) :
    lift φ t i = ∑ j : Fin 6, coeff φ t i j • lift φ t ⟨j.val, by omega⟩ := by
  cases i using Fin.cases with
  | zero =>
    simp [coeff,Pi.single_apply,ite_smul]
  | succ p =>
    rw [← coordinates_eq φ t 0 p]
    apply sum_congr rfl
    intro j _
    congr 1
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have h : ∀ k : Fin 5, (label 0 k).val = k.val := by decide
      have e : (label 0 j).succ = (⟨j.val+1,by omega⟩ : Fin 11) := Fin.ext (congrArg Nat.succ (h j))
      exact congrArg (lift φ t) e

private def origin (p : Fin 10) := slope 0 p false
private def tangent (p : Fin 10) := slope 0 p true
private def residual (φ : F9 →+* K) (t : K) (p : Fin 10) := φ (origin p) + t * φ (tangent p)

private def x (j : Fin 5) := weights 0 5 j / weights 0 6 j
private def y (j : Fin 5) := weights 0 5 j / weights 0 7 j

private theorem origin_eq (p : Fin 10) : origin p = f9OfNat (Data.slopes (2 * p.val) % 9) := by
  simpa [origin] using slope_eq_f9OfNat 0 p false

private theorem tangent_eq (p : Fin 10) : tangent p = f9OfNat (Data.slopes (2 * p.val + 1) % 9) := by
  simpa [tangent] using slope_eq_f9OfNat 0 p true

private theorem x_eq (j : Fin 5) :
    x j = f9OfNat (f9Mul (weightsCode 0 5 j.val) (f9Inv (weightsCode 0 6 j.val))) := by
  simp only [x, div_eq_mul_inv, weights_eq_f9OfNat, f9OfNat_inv, f9OfNat_mul]; rfl

private theorem y_eq (j : Fin 5) :
    y j = f9OfNat (f9Mul (weightsCode 0 5 j.val) (f9Inv (weightsCode 0 7 j.val))) := by
  simp only [y, div_eq_mul_inv, weights_eq_f9OfNat, f9OfNat_inv, f9OfNat_mul]; rfl

private theorem weights_distinct : x 0 ≠ x 1 := by
  rw [x_eq, x_eq, ne_eq, f9OfNat_eq_iff]
  decide

private theorem weights_sum : ∀ j : Fin 5, y j = -1 - x j := by
  intro j
  rw [y_eq, x_eq, ← f9OfNat_one, f9OfNat_neg, f9OfNat_sub, f9OfNat_eq_iff]
  fin_cases j <;> rfl

private theorem expand_quadratic (a b c d e f t : K) :
    (a+t*b)*(c+t*d)+(a+t*b)*(e+t*f)+(c+t*d)*(e+t*f) =
    (a*c+a*e+c*e)+t*(a*d+b*c+a*f+b*e+c*f+d*e)+t^2*(b*d+b*f+d*f) := by ring

private def lead := tangent 5*tangent 6+tangent 5*tangent 7+tangent 6*tangent 7

private theorem lead_eq : lead = f9OfNat (f9Add (f9Add
    (f9Mul (Data.slopes 11 % 9) (Data.slopes 13 % 9))
    (f9Mul (Data.slopes 11 % 9) (Data.slopes 15 % 9)))
    (f9Mul (Data.slopes 13 % 9) (Data.slopes 15 % 9))) := by
  simp only [lead, tangent_eq, f9OfNat_mul, f9OfNat_add]; rfl

private theorem polynomial_eq (φ : F9 →+* K) (t : K) :
    residual φ t 5 * residual φ t 6 + residual φ t 5 * residual φ t 7 +
      residual φ t 6 * residual φ t 7 = φ lead * (t^2 - φ delta) := by
  unfold residual
  rw [expand_quadratic]
  simp only [← map_add, ← map_mul]
  have hdelta : delta = f9OfNat 4 := rfl
  have hc : origin 5 * origin 6 + origin 5 * origin 7 + origin 6 * origin 7 =
    -(lead * delta) := by
    rw [origin_eq, origin_eq, origin_eq, lead_eq, hdelta]
    simp only [f9OfNat_mul, f9OfNat_add, f9OfNat_neg, f9OfNat_eq_iff]
    rfl
  have hl : origin 5*tangent 6+tangent 5*origin 6+origin 5*tangent 7+
    tangent 5*origin 7+origin 6*tangent 7+tangent 6*origin 7 = 0 := by
    rw [origin_eq, origin_eq, origin_eq, tangent_eq, tangent_eq, tangent_eq, ← f9OfNat_zero]
    simp only [f9OfNat_mul, f9OfNat_add, f9OfNat_eq_iff]
    rfl
  rw [hc,hl, map_zero, map_neg, map_mul]
  change _ = φ lead * (t^2 - φ delta)
  dsimp only [lead]
  ring

/-- On this rational secant, any 11-arc on an NRC is at a root of the pole quadratic. -/
theorem pole_of_liesOnNRC (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s)
    (hn : LiesOnNRC (lift φ t)) : t^2 = φ delta := by
  obtain ⟨a,b,hab⟩ := frame_ratio_relation (isArc φ t ht) hn (coeff φ t) (in_basis φ t)
  have eq (j : Fin 5) : φ (y j) = a + b * φ (x j) := by
    have h := hab j.succ
    change φ (weights 0 5 j) / φ (weights 0 7 j) = a + b * (φ (weights 0 5 j) / φ (weights 0 6 j)) at h
    simpa only [x,y,map_div₀] using h
  have zy (j : Fin 5) : φ (y j) = -1 - φ (x j) := by
    rw [weights_sum,map_sub,map_neg,map_one]
  have e0 := eq 0
  have e1 := eq 1
  rw [zy] at e0 e1
  have hb : b = -1 := by
    have prod : (b+1)*(φ (x 0) - φ (x 1)) = 0 := by linear_combination e1 - e0
    have hnon := sub_ne_zero.mpr (φ.injective.ne weights_distinct)
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp prod).resolve_right hnon)
  have ha : a = -1 := by rw [hb] at e0; linear_combination -e0
  have q := hab 0
  change residual φ t 5 / residual φ t 7 =
      a + b * (residual φ t 5 / residual φ t 6) at q
  rw [ha,hb] at q
  have ne (p : Fin 10) (hp : tangent p ≠ 0) : residual φ t p ≠ 0 := by
    intro e
    apply ht (-origin p / tangent p)
    rw [map_div₀,map_neg,eq_div_iff ((map_ne_zero φ).mpr hp)]
    change φ (origin p) + t * φ (tangent p) = 0 at e
    linear_combination e
  have ht6 : tangent 6 ≠ 0 := by
    rw [tangent_eq, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff]; decide
  have ht7 : tangent 7 ≠ 0 := by
    rw [tangent_eq, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff]; decide
  have hlead : lead ≠ 0 := by
    rw [lead_eq, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff]; decide
  field_simp [ne 6 ht6, ne 7 ht7] at q
  have z : φ lead * (t^2-φ delta) = 0 := by
    rw [← polynomial_eq]
    linear_combination q
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ((map_ne_zero φ).mpr hlead))

end TruthMines.FanSubfieldObstruction.NrcSecant
