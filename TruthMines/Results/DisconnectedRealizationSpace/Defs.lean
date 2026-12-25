module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Matrix
public import TruthMines.Results.DisconnectedRealizationSpace.Statement.Defs

/-!
# Core Definitions for Rank-3 Oriented Matroid Realization Spaces

This module defines rank-3 chirotopes via `Matrix.det`, Tsukamoto's quotient realization space
`RealizationSpace χ = {X ∈ ℝ^{3×n} : χ_X = ±χ} / GL(3, ℝ)` equipped with the quotient topology,
the positive realization space `PosRealizationSpace χ = {X ∈ ℝ^{3×n} : χ_X = χ} / GL⁺(3, ℝ)`,
the signed automorphism group `IsSignedAutomorphism`, and the relabeling quotient
`RelabelingQuotient χ`. It also proves elementary determinant, sign, and 3D cross-product
identities used throughout the 12-point disconnectedness proof.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace TruthMines.Results.DisconnectedRealizationSpace

/-- Standard dot product on `R^3`. -/
def dot3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma continuous_bracket {n : ℕ} (i j k : Fin n) :
    Continuous (fun X : Matrix (Fin 3) (Fin n) ℝ ↦ bracket X i j k) := by
  have heq : (fun X : Matrix (Fin 3) (Fin n) ℝ ↦ bracket X i j k) =
      fun X ↦ X 0 i * (X 1 j * X 2 k - X 2 j * X 1 k) -
              X 1 i * (X 0 j * X 2 k - X 2 j * X 0 k) +
              X 2 i * (X 0 j * X 1 k - X 1 j * X 0 k) := by
    funext X
    exact bracket_eq_det3 X i j k
  rw [heq]
  have hcoord : ∀ (r : Fin 3) (c : Fin n),
      Continuous (fun X : Matrix (Fin 3) (Fin n) ℝ ↦ X r c) := fun r c ↦
    (continuous_apply c).comp (continuous_apply r)
  fun_prop

lemma det3_alternating_swap13 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 w v u = -det3 u v w := by
  unfold det3; ring

lemma det3_smul_left {R : Type*} [CommRing R] (a : R) (u v w : Fin 3 → R) :
    det3 (a • u) v w = a * det3 u v w := by
  unfold det3; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_mid {R : Type*} [CommRing R] (a : R) (u v w : Fin 3 → R) :
    det3 u (a • v) w = a * det3 u v w := by
  unfold det3; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_right {R : Type*} [CommRing R] (a : R) (u v w : Fin 3 → R) :
    det3 u v (a • w) = a * det3 u v w := by
  unfold det3; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det3_zero_right {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    det3 u v 0 = 0 := by
  unfold det3; simp

lemma det3_eq_dot3_cross3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 u v w = dot3 (cross3 u v) w := by
  unfold det3 dot3 cross3
  ring

lemma cross3_smul_left {R : Type*} [CommRing R] (a : R) (u v : Fin 3 → R) :
    cross3 (a • u) v = a • cross3 u v := by
  ext r
  fin_cases r <;> simp only [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

lemma cross3_smul_right {R : Type*} [CommRing R] (a : R) (u v : Fin 3 → R) :
    cross3 u (a • v) = a • cross3 u v := by
  ext r
  fin_cases r <;> simp only [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

lemma dot3_cross3_double_cross_left {R : Type*} [CommRing R]
    (ua ub uc ud ue : Fin 3 → R) :
    dot3 (cross3 (cross3 (cross3 ua ub) (cross3 uc ud)) uc) ue =
      det3 ua ub uc * det3 uc ud ue := by
  unfold dot3 cross3 det3
  ring

lemma dot3_cross3_double_cross_right {R : Type*} [CommRing R]
    (ua ub uc ud ue : Fin 3 → R) :
    dot3 (cross3 (cross3 (cross3 ua ub) (cross3 uc ud)) ud) ue =
      det3 ua ub ud * det3 uc ud ue := by
  unfold dot3 cross3 det3
  ring

lemma cross3_double_cross_eq_zero_of_ortho {v1 v2 y : Fin 3 → ℝ}
    (h1 : dot3 v1 y = 0) (h2 : dot3 v2 y = 0) :
    cross3 y (cross3 v1 v2) = 0 := by
  have hid : ∀ r : Fin 3,
      cross3 y (cross3 v1 v2) r = dot3 v2 y * v1 r - dot3 v1 y * v2 r := by
    intro r
    fin_cases r
    · change cross3 y (cross3 v1 v2) 0 = dot3 v2 y * v1 0 - dot3 v1 y * v2 0
      unfold cross3 dot3; ring
    · change cross3 y (cross3 v1 v2) 1 = dot3 v2 y * v1 1 - dot3 v1 y * v2 1
      unfold cross3 dot3; ring
    · change cross3 y (cross3 v1 v2) 2 = dot3 v2 y * v1 2 - dot3 v1 y * v2 2
      unfold cross3 dot3; ring
  ext r
  rw [hid r, h1, h2]
  simp

lemma eq_smul_of_cross3_eq_zero {y w : Fin 3 → ℝ} (hw : w ≠ 0) (hc : cross3 y w = 0) :
    ∃ l : ℝ, y = l • w := by
  have hc0 : y 1 * w 2 - y 2 * w 1 = 0 := by
    have := congrFun hc 0; simpa [cross3] using this
  have hc1 : y 2 * w 0 - y 0 * w 2 = 0 := by
    have := congrFun hc 1; simpa [cross3] using this
  have hc2 : y 0 * w 1 - y 1 * w 0 = 0 := by
    have := congrFun hc 2; simpa [cross3] using this
  have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    ext r
    fin_cases r
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  rcases hne with hr | hr | hr
  · refine ⟨y 0 / w 0, ?_⟩
    ext i
    fin_cases i
    · change y 0 = (y 0 / w 0) * w 0; field_simp [hr]
    · change y 1 = (y 0 / w 0) * w 1; field_simp [hr]; linarith
    · change y 2 = (y 0 / w 0) * w 2; field_simp [hr]; linarith
  · refine ⟨y 1 / w 1, ?_⟩
    ext i
    fin_cases i
    · change y 0 = (y 1 / w 1) * w 0; field_simp [hr]; linarith
    · change y 1 = (y 1 / w 1) * w 1; field_simp [hr]
    · change y 2 = (y 1 / w 1) * w 2; field_simp [hr]; linarith
  · refine ⟨y 2 / w 2, ?_⟩
    ext i
    fin_cases i
    · change y 0 = (y 2 / w 2) * w 0; field_simp [hr]; linarith
    · change y 1 = (y 2 / w 2) * w 1; field_simp [hr]; linarith
    · change y 2 = (y 2 / w 2) * w 2; field_simp [hr]

/-! ### Sign lemmas -/

lemma realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  unfold realSign
  split_ifs <;> linarith

lemma realSign_mul_pos {c x : ℝ} (hc : 0 < c) : realSign (c * x) = realSign x := by
  unfold realSign
  by_cases hx : 0 < x
  · have hcx : 0 < c * x := mul_pos hc hx
    simp only [hx, hcx, ↓reduceIte]
  · have hcx : ¬ 0 < c * x := fun h ↦ hx (pos_of_mul_pos_right h hc.le)
    simp only [hx, hcx, ↓reduceIte]
    by_cases hxn : x < 0
    · have hcxn : c * x < 0 := mul_neg_of_pos_of_neg hc hxn
      simp only [hxn, hcxn, ↓reduceIte]
    · have hx0 : x = 0 := by linarith
      subst hx0
      simp

lemma realSign_mul_neg {c x : ℝ} (hc : c < 0) : realSign (c * x) = -realSign x := by
  have h1 : c * x = (-c) * (-x) := by ring
  rw [h1, realSign_mul_pos (by linarith : 0 < -c), realSign_neg]

lemma realSign_eq_one_iff {x : ℝ} : realSign x = 1 ↔ 0 < x := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩

lemma realSign_eq_neg_one_iff {x : ℝ} : realSign x = -1 ↔ x < 0 := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩

lemma matrixChirotope_mul_left_pos {n : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : 0 < A.det) (X : Matrix (Fin 3) (Fin n) ℝ) :
    matrixChirotope (A * X) = matrixChirotope X := by
  funext i j k
  unfold matrixChirotope
  rw [bracket_mul_left, realSign_mul_pos hA]

lemma matrixChirotope_mul_left_neg {n : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.det < 0) (X : Matrix (Fin 3) (Fin n) ℝ) :
    matrixChirotope (A * X) = -matrixChirotope X := by
  funext i j k
  unfold matrixChirotope
  rw [bracket_mul_left, realSign_mul_neg hA]
  rfl

end TruthMines.Results.DisconnectedRealizationSpace
