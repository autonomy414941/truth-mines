module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebra used in Bel–Robinson dominance

The signed Maxwell scalar is a sum of squares. The expanded polarized product is
an ordinary Kronecker quadratic form on alternating tensor coordinates. The
application to the actual Lorentzian tangent fibre is in `BelRobinsonDominant`.
-/

@[expose] public section

open scoped BigOperators Kronecker

namespace TruthMines.Core.Geometry.Lorentzian.BelRobinsonDominantDetail

noncomputable section

private def squareSum (x : Fin 3 → ℝ) : ℝ := ∑ i, x i ^ 2

private def spatialMaxwell (a : ℝ) (p E H : Fin 3 → ℝ) : ℝ :=
  a / 2 * (squareSum E + squareSum H) +
  H 0 * (p 0 * E 1 - p 1 * E 0) +
  H 1 * (p 0 * E 2 - p 2 * E 0) +
  H 2 * (p 1 * E 2 - p 2 * E 1)

private theorem spatialMaxwell_squares (a : ℝ) (p E H : Fin 3 → ℝ) :
    2 * a * spatialMaxwell a p E H =
      (a * H 0 + p 0 * E 1 - p 1 * E 0) ^ 2 +
      (a * H 1 + p 0 * E 2 - p 2 * E 0) ^ 2 +
      (a * H 2 + p 1 * E 2 - p 2 * E 1) ^ 2 +
      (a ^ 2 - squareSum p) * squareSum E +
      (∑ i, p i * E i) ^ 2 := by
  simp only [spatialMaxwell, squareSum, Fin.sum_univ_three]
  ring

private theorem squareSum_nonneg (x : Fin 3 → ℝ) : 0 ≤ squareSum x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

private theorem spatialMaxwell_nonneg (a : ℝ) (p E H : Fin 3 → ℝ)
    (ha : 0 ≤ a) (hc : squareSum p ≤ a ^ 2) : 0 ≤ spatialMaxwell a p E H := by
  rcases eq_or_lt_of_le ha with ha | ha
  · have hp : p = 0 := by
      funext i
      have hpoint : p i ^ 2 ≤ squareSum p := by
        apply Finset.single_le_sum (f := fun j ↦ p j ^ 2) (fun j _ ↦ sq_nonneg (p j))
        simp
      rw [← ha] at hc
      change p i = 0
      nlinarith
    simp [← ha, hp, spatialMaxwell]
  · have lhs : 0 ≤ 2 * a * spatialMaxwell a p E H := by
      rw [spatialMaxwell_squares]
      have hE := squareSum_nonneg E
      have hrest := mul_nonneg (sub_nonneg.mpr hc) hE
      positivity
    exact nonneg_of_mul_nonneg_right lhs (by positivity)

/-- Maxwell's stress evaluation in a unit-observer frame, before polarization. -/
def signedEnergy (a : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (∑ i, BelRobinson.weight i * (F 0 i * (∑ j, a j * F j i))) +
    a 0 / 4 * ∑ j, ∑ i, BelRobinson.weight j * (BelRobinson.weight i * F i j ^ 2)

private theorem signedEnergy_eq_spatialMaxwell (a : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ)
    (hF : ∀ i j, F i j = -F j i) :
    signedEnergy a F =
      spatialMaxwell (a 0) (fun i ↦ a i.succ)
        ![F 0 1, F 0 2, F 0 3] ![F 1 2, F 1 3, F 2 3] := by
  have hd (i : Fin 4) : F i i = 0 := by linarith [hF i i]
  simp only [signedEnergy, spatialMaxwell, squareSum, Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num [BelRobinson.weight, hd, hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 3 1, hF 3 2]
  ring

/-- The signed Maxwell evaluation on a unit observer and a future causal vector is nonnegative. -/
theorem signedEnergy_nonneg (a : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ)
    (hF : ∀ i j, F i j = -F j i) (ha : 0 ≤ a 0)
    (hc : (∑ i : Fin 3, a i.succ ^ 2) ≤ a 0 ^ 2) :
    0 ≤ signedEnergy a F := by
  rw [signedEnergy_eq_spatialMaxwell a F hF]
  exact spatialMaxwell_nonneg _ _ _ _ ha hc

section Matrix

variable {J K : Type*} [Fintype J] [Fintype K]

def pairing (c : J × K → ℝ) (A : Matrix J J ℝ) (B : Matrix K K ℝ) : ℝ :=
  ∑ p : J × K, ∑ q : J × K, c p * A p.1 q.1 * B p.2 q.2 * c q

private theorem pairing_kronecker (c : J × K → ℝ) (A : Matrix J J ℝ) (B : Matrix K K ℝ) :
    pairing c A B = dotProduct c (Matrix.mulVec (A ⊗ₖ B) c) := by
  unfold pairing Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  change c p * A p.1 q.1 * B p.2 q.2 * c q =
    c p * (A p.1 q.1 * B p.2 q.2 * c q)
  ring

theorem pairing_pos (c : J × K → ℝ) {A : Matrix J J ℝ} {B : Matrix K K ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ pairing c A B := by
  rw [pairing_kronecker]
  simpa using (hA.kronecker hB).dotProduct_mulVec_nonneg c

private theorem pairing_transpose (c : J × K → ℝ) (A : Matrix J J ℝ) (B : Matrix K K ℝ) :
    pairing c A.transpose B.transpose = pairing c A B := by
  unfold pairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

private theorem pairing_add_left (c : J × K → ℝ) (A A' : Matrix J J ℝ)
    (B : Matrix K K ℝ) :
    pairing c (A + A') B = pairing c A B + pairing c A' B := by
  simp only [pairing, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

private theorem pairing_add_right (c : J × K → ℝ) (A : Matrix J J ℝ)
    (B B' : Matrix K K ℝ) :
    pairing c A (B + B') = pairing c A B + pairing c A B' := by
  simp only [pairing, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

private theorem pairing_sub_left (c : J × K → ℝ) (A A' : Matrix J J ℝ)
    (B : Matrix K K ℝ) :
    pairing c (A - A') B = pairing c A B - pairing c A' B := by
  simp only [pairing, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_sub_right (c : J × K → ℝ) (A : Matrix J J ℝ)
    (B B' : Matrix K K ℝ) :
    pairing c A (B - B') = pairing c A B - pairing c A B' := by
  simp only [pairing, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_smul_left (c : J × K → ℝ) (A : Matrix J J ℝ)
    (B : Matrix K K ℝ) (a : ℝ) :
    pairing c (a • A) B = a * pairing c A B := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private theorem pairing_smul_right (c : J × K → ℝ) (A : Matrix J J ℝ)
    (B : Matrix K K ℝ) (a : ℝ) :
    pairing c A (a • B) = a * pairing c A B := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- The coefficients in the full contraction follow from the two polarized
Maxwell kernels, independently of coordinates or Weyl trace identities. -/
theorem pairing_polarization (c : J × K → ℝ) (A H : Matrix J J ℝ)
    (B G : Matrix K K ℝ) (α β : ℝ) (hH : H.transpose = H) (hG : G.transpose = G) :
    2 * pairing c ((1 / 2 : ℝ) • (A + A.transpose) - (α / 4) • H)
      ((1 / 2 : ℝ) • (B + B.transpose) - (β / 4) • G) =
    pairing c A B + pairing c A B.transpose - α / 2 * pairing c H B -
      β / 2 * pairing c A G + α * β / 8 * pairing c H G := by
  have h1 : pairing c A.transpose B = pairing c A B.transpose := by
    simpa using pairing_transpose c A B.transpose
  have h2 : pairing c A.transpose G = pairing c A G := by
    simpa only [hG] using pairing_transpose c A G
  have h3 : pairing c H B.transpose = pairing c H B := by
    simpa only [hH] using pairing_transpose c H B
  simp only [pairing_sub_left, pairing_sub_right, pairing_smul_left, pairing_smul_right,
    pairing_add_left, pairing_add_right, pairing_transpose, h1, h2, h3]
  ring

theorem pairing_rank_one (c : J × K → ℝ) (a a' : J → ℝ) (b b' : K → ℝ) :
    pairing c (Matrix.vecMulVec a a') (Matrix.vecMulVec b b') =
      (∑ p : J × K, c p * a p.1 * b p.2) *
        (∑ q : J × K, c q * a' q.1 * b' q.2) := by
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [pairing, Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

theorem pairing_sum_left {L : Type*} [Fintype L] (c : J × K → ℝ)
    (A : L → Matrix J J ℝ) (B : Matrix K K ℝ) :
    pairing c (∑ i, A i) B = ∑ i, pairing c (A i) B := by
  classical
  have aux (s : Finset L) : pairing c (∑ i ∈ s, A i) B = ∑ i ∈ s, pairing c (A i) B := by
    induction s using Finset.induction_on with
    | empty => simp [pairing]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, pairing_add_left, ih]
  exact aux Finset.univ

theorem pairing_sum_right {L : Type*} [Fintype L] (c : J × K → ℝ)
    (A : Matrix J J ℝ) (B : L → Matrix K K ℝ) :
    pairing c A (∑ i, B i) = ∑ i, pairing c A (B i) := by
  classical
  have aux (s : Finset L) : pairing c A (∑ i ∈ s, B i) = ∑ i ∈ s, pairing c A (B i) := by
    induction s using Finset.induction_on with
    | empty => simp [pairing]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, pairing_add_right, ih]
  exact aux Finset.univ

end Matrix


section Interpolation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)

def skewEval (p : ι × ι) (u v : V) : ℝ :=
  (b.coord p.1 u * b.coord p.2 v - b.coord p.1 v * b.coord p.2 u) / 2

private theorem bilinear_in_basis (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    F u v = ∑ p : ι × ι, F (b p.1) (b p.2) * (b.coord p.1 u * b.coord p.2 v) := by
  rw [Fintype.sum_prod_type]
  have hJ (i : ι) : F (b i) v = ∑ j, b.coord j v * F (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, hJ, Finset.mul_sum]
  apply Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem alternating_in_basis (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hF : ∀ u v, F u v = -F v u) (u v : V) :
    F u v = ∑ p : ι × ι, F (b p.1) (b p.2) * skewEval b p u v := by
  calc
    F u v = (F u v - F v u) / 2 := by rw [hF v u]; ring
    _ = ∑ p : ι × ι, (F (b p.1) (b p.2) * (b.coord p.1 u * b.coord p.2 v) -
      F (b p.1) (b p.2) * (b.coord p.1 v * b.coord p.2 u)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← bilinear_in_basis b F, ← bilinear_in_basis b F]
    _ = _ := by
      apply Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [skewEval]
      ring

private def firstSlice (W : CovariantFour V) (w z : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := by
  have h₀ (u v : V) : W.toLinearMap ![0, v, w, z] 0 u = W.eval u v w z := by
    change W (Function.update ![0, v, w, z] 0 u) = W ![u, v, w, z]
    congr 1
    funext i
    fin_cases i <;> simp
  have h₁ (u v : V) : W.toLinearMap ![u, 0, w, z] 1 v = W.eval u v w z := by
    change W (Function.update ![u, 0, w, z] 1 v) = W ![u, v, w, z]
    congr 1
    funext i
    fin_cases i <;> simp
  exact LinearMap.mk₂ ℝ (fun u v ↦ W.eval u v w z)
    (fun u u' v ↦ by simp only [← h₀, map_add])
    (fun r u v ↦ by simp only [← h₀, map_smul])
    (fun u v v' ↦ by simp only [← h₁, map_add])
    (fun r u v ↦ by simp only [← h₁, map_smul])

private theorem firstSlice_apply (W : CovariantFour V) (u v w z : V) :
    firstSlice W w z u v = W.eval u v w z := rfl

theorem double_alternating_in_basis (W : CovariantFour V)
    (hAlt : ∀ u v w z, W.eval u v w z = -W.eval v u w z)
    (hSwap : ∀ u v w z, W.eval u v w z = W.eval w z u v) (u v w z : V) :
    W.eval u v w z = ∑ k : (ι × ι) × (ι × ι),
      W.eval (b k.1.1) (b k.1.2) (b k.2.1) (b k.2.2) *
      skewEval b k.1 u v * skewEval b k.2 w z := by
  have hFirst (u v w z : V) : W.eval u v w z =
      ∑ p : ι × ι, W.eval (b p.1) (b p.2) w z * skewEval b p u v := by
    simpa only [firstSlice_apply] using alternating_in_basis b (firstSlice W w z)
      (fun a c ↦ by simp only [firstSlice_apply]; exact hAlt a c w z) u v
  have hSecond (u v w z : V) : W.eval u v w z =
      ∑ p : ι × ι, W.eval u v (b p.1) (b p.2) * skewEval b p w z := by
    calc
      W.eval u v w z = W.eval w z u v := hSwap u v w z
      _ = _ := by
        rw [hFirst w z u v]
        apply Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hSwap (b p.1) (b p.2) u v]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [hFirst u v w z]
  apply Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hSecond (b p.1) (b p.2) w z, Finset.sum_mul]
  apply Finset.sum_congr rfl fun q _ ↦ ?_
  ring

end Interpolation


theorem sum_rotate_left {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℝ) :
    (∑ k, ∑ i, ∑ j, f i j k) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem sum_exchange_pairs {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] (f : I → J → K → L → ℝ) :
    (∑ k, ∑ l, ∑ i, ∑ j, f i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  calc
    _ = ∑ p : K × L, ∑ q : I × J, f q.1 q.2 p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        (Fintype.sum_prod_type (fun q : I × J ↦ f q.1 q.2 k l)).symm
    _ = ∑ q : I × J, ∑ p : K × L, f q.1 q.2 p.1 p.2 := Finset.sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Fintype.sum_prod_type (fun p : K × L ↦ f i j p.1 p.2)

end

end TruthMines.Core.Geometry.Lorentzian.BelRobinsonDominantDetail
