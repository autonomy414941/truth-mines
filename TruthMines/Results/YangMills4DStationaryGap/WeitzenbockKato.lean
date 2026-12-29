/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.QuaternionBianchi

/-!
# Sharp `(8 / √6)` Cubic Spin Envelope and Perturbed `2 / 3` Quaternion Kato Projection

Formalizes the two finite-dimensional algebraic and Hodge-projection inequalities driving the
exact-Jacobi fundamental shift Weitzenböck argument across all chiralities:

1. **Sharp `(8 / √6)² = 32 / 3` 3-Cube Triangle Envelope (`cubicTriangleEnvelope_sq_le`)**:
   `(12 ∑_{a<b<k} f_{ab} f_{ak} f_{bk})² ≤ (32 / 3) (∑_{q=0}^5 f_q²)³`.
2. **Trace-Zero `4 × 4` Symmetric Matrix Off-Diagonal Quadratic Bound (`zeroDiagCrossSum_le`)**:
   `∑_{k=0}^3 ∑_{i≠j} u_i u_j R_{ik} R_{jk} ≤ (∑_{i=0}^3 u_i²) (∑_{q=0}^5 r_q²)` via explicit
   quaternionic `4 × 4` orthogonal conjugation (`Vᵀ V = ‖u‖² I₄`).
3. **Perturbed `(2 + M) / 3` Discrete Kato Projection (`perturbed_two_thirds_kato_quat`)**:
   Projects any 24-slot quaternion test array `(l, q) ↦ p_l Y_{l, q}` onto
   `ker(divVecQuat) ∩ ker(biaVecQuat)`, proving
   `∑_{l=0}^3 (∑_{q, m} X_{l,q,m} Y_{l,q,m})² ≤ ((2 + M) / 3) (∑_q r_q²) ‖X‖²`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open scoped BigOperators

/-! ### 1. Sharp `(8 / √6)² = 32 / 3` Cubic Triangle Envelope -/

/-- Canonical plane ordering `(01)=0, (02)=1, (03)=2, (12)=3, (13)=4, (23)=5` on `Fin 6`:
the four 3-cube triangle products are `(0,1,3)`, `(0,2,4)`, `(1,2,5)`, `(3,4,5)`. -/
def cubicTriangleEnvelope (f : Fin 6 → ℝ) : ℝ :=
  12 * (f 0 * f 1 * f 3 + f 0 * f 2 * f 4 + f 1 * f 2 * f 5 + f 3 * f 4 * f 5)

/-- **Sharp `(8 / √6)² = 32 / 3` Pointwise Triangle Envelope**:
For every `f : Fin 6 → ℝ`, `(12 ∑_{a<b<k} f_{ab} f_{ak} f_{bk})² ≤ (32 / 3) (∑_{q=0}^5 f_q²)³`. -/
theorem cubicTriangleEnvelope_sq_le (f : Fin 6 → ℝ) :
    cubicTriangleEnvelope f ^ 2 ≤ (32 / 3 : ℝ) * (∑ p : Fin 6, f p ^ 2) ^ 3 := by
  unfold cubicTriangleEnvelope
  rw [Fin.sum_univ_six]
  let A := f 1 ^ 2 + f 4 ^ 2
  let B := f 2 ^ 2 + f 3 ^ 2
  let C := f 0 ^ 2 + f 5 ^ 2
  have hCS1 : (f 1 * f 3 + f 4 * f 2) ^ 2 ≤ A * B := by
    have h : A * B - (f 1 * f 3 + f 4 * f 2) ^ 2 = (f 1 * f 2 - f 4 * f 3) ^ 2 := by
      dsimp [A, B]; ring
    linarith [sq_nonneg (f 1 * f 2 - f 4 * f 3)]
  have hCS2 : (f 1 * f 2 + f 4 * f 3) ^ 2 ≤ A * B := by
    have h : A * B - (f 1 * f 2 + f 4 * f 3) ^ 2 = (f 1 * f 3 - f 4 * f 2) ^ 2 := by
      dsimp [A, B]; ring
    linarith [sq_nonneg (f 1 * f 3 - f 4 * f 2)]
  let X := f 1 * f 3 + f 4 * f 2
  let Y := f 1 * f 2 + f 4 * f 3
  have hCS3 : (f 0 * X + f 5 * Y) ^ 2 ≤ C * (X ^ 2 + Y ^ 2) := by
    have h : C * (X ^ 2 + Y ^ 2) - (f 0 * X + f 5 * Y) ^ 2 = (f 0 * Y - f 5 * X) ^ 2 := by
      dsimp [C]; ring
    linarith [sq_nonneg (f 0 * Y - f 5 * X)]
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hABC : (f 0 * X + f 5 * Y) ^ 2 ≤ 2 * A * B * C := by
    have hXY : X ^ 2 + Y ^ 2 ≤ 2 * (A * B) := by dsimp [X, Y]; linarith
    have hmul : C * (X ^ 2 + Y ^ 2) ≤ C * (2 * (A * B)) :=
      mul_le_mul_of_nonneg_left hXY hC_nn
    linarith
  have hAMGM : 27 * (A * B * C) ≤ (A + B + C) ^ 3 := by
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsos : (A + B + C) ^ 3 - 27 * (A * B * C) =
        ((A + B + 7 * C) * (A - B) ^ 2 + (B + C + 7 * A) * (B - C) ^ 2 +
          (C + A + 7 * B) * (C - A) ^ 2) / 2 := by ring
    have hnn : 0 ≤ (A + B + C) ^ 3 - 27 * (A * B * C) := by rw [hsos]; positivity
    linarith
  have hrew : 12 * (f 0 * f 1 * f 3 + f 0 * f 2 * f 4 + f 1 * f 2 * f 5 + f 3 * f 4 * f 5) =
      12 * (f 0 * X + f 5 * Y) := by dsimp [X, Y]; ring
  have hsum : f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 + f 4 ^ 2 + f 5 ^ 2 = A + B + C := by
    dsimp [A, B, C]; ring
  rw [hrew, hsum]
  nlinarith

/-! ### 2. Trace-Zero `4 × 4` Symmetric Matrix Off-Diagonal Quadratic Bound -/

/-- Sum of the 12 unordered cross products `2 u_i u_j R_{ik} R_{jk}` (`i < j`, `k ≠ i, j`) for the
`4 × 4` symmetric zero-diagonal matrix `R` with upper entries `r 0 .. r 5`. -/
def zeroDiagCrossSum (u : Fin 4 → ℝ) (r : Fin 6 → ℝ) : ℝ :=
  2 * (u 0 * u 1 * (r 1 * r 3 + r 2 * r 4) +
       u 0 * u 2 * (r 0 * r 3 + r 2 * r 5) +
       u 0 * u 3 * (r 0 * r 4 + r 1 * r 5) +
       u 1 * u 2 * (r 0 * r 1 + r 4 * r 5) +
       u 1 * u 3 * (r 0 * r 2 + r 3 * r 5) +
       u 2 * u 3 * (r 1 * r 2 + r 3 * r 4))

private theorem zeroDiagMatVec_normSq_le (u : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    ((r 0 * u 1 + r 1 * u 2 + r 2 * u 3) ^ 2 +
     (r 0 * u 0 + r 3 * u 2 + r 4 * u 3) ^ 2 +
     (r 1 * u 0 + r 3 * u 1 + r 5 * u 3) ^ 2 +
     (r 2 * u 0 + r 4 * u 1 + r 5 * u 2) ^ 2) ≤
    (3 / 2 : ℝ) * (∑ i : Fin 4, u i ^ 2) * (∑ q : Fin 6, r q ^ 2) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_six]
  let nu2 := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2
  by_cases h0 : nu2 = 0
  · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    have hu3 : u 3 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    simp [hu0, hu1, hu2, hu3]
  · have hpos : 0 < nu2 := lt_of_le_of_ne (by dsimp [nu2]; positivity) (Ne.symm h0)
    let w0 := r 0 * u 1 + r 1 * u 2 + r 2 * u 3
    let w1 := r 0 * u 0 + r 3 * u 2 + r 4 * u 3
    let w2 := r 1 * u 0 + r 3 * u 1 + r 5 * u 3
    let w3 := r 2 * u 0 + r 4 * u 1 + r 5 * u 2
    -- Quaternionic orthogonal basis columns of V (`Vᵀ V = nu2 • I₄`):
    let Rv1_0 := r 0 * u 0 - r 1 * u 3 + r 2 * u 2
    let Rv1_1 := -r 0 * u 1 - r 3 * u 3 + r 4 * u 2
    let Rv1_2 := -r 1 * u 1 + r 3 * u 0 + r 5 * u 2
    let Rv1_3 := -r 2 * u 1 + r 4 * u 0 - r 5 * u 3
    let Rv2_0 := r 0 * u 3 + r 1 * u 0 - r 2 * u 1
    let Rv2_1 := -r 0 * u 2 + r 3 * u 0 - r 4 * u 1
    let Rv2_2 := -r 1 * u 2 + r 3 * u 3 - r 5 * u 1
    let Rv2_3 := -r 2 * u 2 + r 4 * u 3 + r 5 * u 0
    let Rv3_0 := -r 0 * u 2 + r 1 * u 1 + r 2 * u 0
    let Rv3_1 := -r 0 * u 3 + r 3 * u 1 + r 4 * u 0
    let Rv3_2 := -r 1 * u 3 - r 3 * u 2 + r 5 * u 0
    let Rv3_3 := -r 2 * u 3 - r 4 * u 2 + r 5 * u 1
    let M11 := -u 1 * Rv1_0 + u 0 * Rv1_1 - u 3 * Rv1_2 + u 2 * Rv1_3
    let M22 := -u 2 * Rv2_0 + u 3 * Rv2_1 + u 0 * Rv2_2 - u 1 * Rv2_3
    let M33 := -u 3 * Rv3_0 - u 2 * Rv3_1 + u 1 * Rv3_2 + u 0 * Rv3_3
    let M01 := u 0 * Rv1_0 + u 1 * Rv1_1 + u 2 * Rv1_2 + u 3 * Rv1_3
    let M02 := u 0 * Rv2_0 + u 1 * Rv2_1 + u 2 * Rv2_2 + u 3 * Rv2_3
    let M03 := u 0 * Rv3_0 + u 1 * Rv3_1 + u 2 * Rv3_2 + u 3 * Rv3_3
    let M12 := -u 1 * Rv2_0 + u 0 * Rv2_1 - u 3 * Rv2_2 + u 2 * Rv2_3
    let M13 := -u 1 * Rv3_0 + u 0 * Rv3_1 - u 3 * Rv3_2 + u 2 * Rv3_3
    let M23 := -u 2 * Rv3_0 + u 3 * Rv3_1 + u 0 * Rv3_2 - u 1 * Rv3_3
    have hsos :
        6 * nu2 ^ 2 * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2) -
          4 * nu2 * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) =
        (M11 - M22) ^ 2 + (M11 - M33) ^ 2 + (M22 - M33) ^ 2 +
          2 * (M01 ^ 2 + M02 ^ 2 + M03 ^ 2) +
          6 * (M12 ^ 2 + M13 ^ 2 + M23 ^ 2) := by
      dsimp [nu2, w0, w1, w2, w3, M11, M22, M33, M01, M02, M03, M12, M13, M23,
        Rv1_0, Rv1_1, Rv1_2, Rv1_3, Rv2_0, Rv2_1, Rv2_2, Rv2_3, Rv3_0, Rv3_1, Rv3_2, Rv3_3]
      ring
    have hnn : 0 ≤ 6 * nu2 ^ 2 * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2) -
        4 * nu2 * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by
      rw [hsos]; positivity
    have hmul : (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * (4 * nu2) ≤
        ((3 / 2 : ℝ) * nu2 * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2)) *
          (4 * nu2) := by linarith
    exact le_of_mul_le_mul_right hmul (by positivity)

/-- **Sharp Off-Diagonal Trace-Zero `4 × 4` Bound**:
For all real vectors `u : Fin 4 → ℝ` and `r : Fin 6 → ℝ`,
`zeroDiagCrossSum u r ≤ (∑_{i=0}^3 u_i²) (∑_{q=0}^5 r_q²)`. -/
theorem zeroDiagCrossSum_le (u : Fin 4 → ℝ) (r : Fin 6 → ℝ) :
    zeroDiagCrossSum u r ≤ (∑ i : Fin 4, u i ^ 2) * (∑ q : Fin 6, r q ^ 2) := by
  have hrow : zeroDiagCrossSum u r ≤
      (2 / 3 : ℝ) *
        ((r 0 * u 1 + r 1 * u 2 + r 2 * u 3) ^ 2 +
         (r 0 * u 0 + r 3 * u 2 + r 4 * u 3) ^ 2 +
         (r 1 * u 0 + r 3 * u 1 + r 5 * u 3) ^ 2 +
         (r 2 * u 0 + r 4 * u 1 + r 5 * u 2) ^ 2) := by
    have hdiff :
        (2 / 3 : ℝ) *
          ((r 0 * u 1 + r 1 * u 2 + r 2 * u 3) ^ 2 +
           (r 0 * u 0 + r 3 * u 2 + r 4 * u 3) ^ 2 +
           (r 1 * u 0 + r 3 * u 1 + r 5 * u 3) ^ 2 +
           (r 2 * u 0 + r 4 * u 1 + r 5 * u 2) ^ 2) - zeroDiagCrossSum u r =
        ((r 0 * u 1 - r 1 * u 2) ^ 2 + (r 0 * u 1 - r 2 * u 3) ^ 2 + (r 1 * u 2 - r 2 * u 3) ^ 2 +
         (r 0 * u 0 - r 3 * u 2) ^ 2 + (r 0 * u 0 - r 4 * u 3) ^ 2 + (r 3 * u 2 - r 4 * u 3) ^ 2 +
         (r 1 * u 0 - r 3 * u 1) ^ 2 + (r 1 * u 0 - r 5 * u 3) ^ 2 + (r 3 * u 1 - r 5 * u 3) ^ 2 +
         (r 2 * u 0 - r 4 * u 1) ^ 2 + (r 2 * u 0 - r 5 * u 2) ^ 2 + (r 4 * u 1 - r 5 * u 2) ^ 2) / 3 := by
      unfold zeroDiagCrossSum
      ring
    have hnn : 0 ≤ (2 / 3 : ℝ) *
        ((r 0 * u 1 + r 1 * u 2 + r 2 * u 3) ^ 2 +
         (r 0 * u 0 + r 3 * u 2 + r 4 * u 3) ^ 2 +
         (r 1 * u 0 + r 3 * u 1 + r 5 * u 3) ^ 2 +
         (r 2 * u 0 + r 4 * u 1 + r 5 * u 2) ^ 2) - zeroDiagCrossSum u r := by
      rw [hdiff]; positivity
    linarith
  have hmat := zeroDiagMatVec_normSq_le u r
  linarith

/-! ### 3. Perturbed `(2 + M) / 3` Quaternion Kato Projection -/

/-- 4-component divergence constraint on a 24-slot quaternion derivative array `D : Fin 4 → Fin 6 → Fin 4 → ℝ`. -/
def divVecQuat (D : Fin 4 → Fin 6 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => fun m => D 1 0 m + D 2 1 m + D 3 2 m
  | 1 => fun m => -D 0 0 m + D 2 3 m + D 3 4 m
  | 2 => fun m => -D 0 1 m - D 1 3 m + D 3 5 m
  | 3 => fun m => -D 0 2 m - D 1 4 m - D 2 5 m

/-- 4-component Jacobi/Bianchi constraint on a 24-slot quaternion derivative array `D : Fin 4 → Fin 6 → Fin 4 → ℝ`. -/
def biaVecQuat (D : Fin 4 → Fin 6 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => fun m => D 2 0 m - D 1 1 m + D 0 3 m
  | 1 => fun m => D 3 0 m - D 1 2 m + D 0 4 m
  | 2 => fun m => D 3 1 m - D 2 2 m + D 0 5 m
  | 3 => fun m => D 3 3 m - D 2 4 m + D 1 5 m

/-- Adjoint `Cᵀ` mapping `(gDiv, gBia)` back into the 24-slot quaternion array `Fin 4 → Fin 6 → Fin 4 → ℝ`. -/
def constraintAdjQuat (gDiv gBia : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 6 → Fin 4 → ℝ
  | 0, 0 => fun m => -gDiv 1 m
  | 0, 1 => fun m => -gDiv 2 m
  | 0, 2 => fun m => -gDiv 3 m
  | 0, 3 => fun m => gBia 0 m
  | 0, 4 => fun m => gBia 1 m
  | 0, 5 => fun m => gBia 2 m
  | 1, 0 => fun m => gDiv 0 m
  | 1, 1 => fun m => -gBia 0 m
  | 1, 2 => fun m => -gBia 1 m
  | 1, 3 => fun m => -gDiv 2 m
  | 1, 4 => fun m => -gDiv 3 m
  | 1, 5 => fun m => gBia 3 m
  | 2, 0 => fun m => gBia 0 m
  | 2, 1 => fun m => gDiv 0 m
  | 2, 2 => fun m => -gBia 2 m
  | 2, 3 => fun m => gDiv 1 m
  | 2, 4 => fun m => -gBia 3 m
  | 2, 5 => fun m => -gDiv 3 m
  | 3, 0 => fun m => gBia 1 m
  | 3, 1 => fun m => gBia 2 m
  | 3, 2 => fun m => gDiv 0 m
  | 3, 3 => fun m => gBia 3 m
  | 3, 4 => fun m => gDiv 1 m
  | 3, 5 => fun m => gDiv 2 m

/-- Orthogonal kernel decomposition `‖T - (1/3) Cᵀ(C T)‖² + (1/3)(‖divVecQuat T‖² + ‖biaVecQuat T‖²) = ‖T‖²`. -/
theorem normSq_ker_decompQuat (T : Fin 4 → Fin 6 → Fin 4 → ℝ) :
    (∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4,
        (T l q m - constraintAdjQuat (divVecQuat T) (biaVecQuat T) l q m / 3) ^ 2) +
      ((∑ μ : Fin 4, ∑ m : Fin 4, divVecQuat T μ m ^ 2) +
        (∑ t : Fin 4, ∑ m : Fin 4, biaVecQuat T t m ^ 2)) / 3 =
    ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, T l q m ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six]
  dsimp [constraintAdjQuat, divVecQuat, biaVecQuat]
  ring

/-- Inner product in `ℝ⁴` of slots `(l₁, q₁)` and `(l₂, q₂)` of `Y`. -/
def slotDotQuat (Y : Fin 4 → Fin 6 → Fin 4 → ℝ) (l₁ : Fin 4) (q₁ : Fin 6)
    (l₂ : Fin 4) (q₂ : Fin 6) : ℝ :=
  ∑ m : Fin 4, Y l₁ q₁ m * Y l₂ q₂ m

/-- The 12 cross-inner-product defect bounds `|⟨Y_{i, ik}, Y_{j, jk}⟩ - ⟨Y_{i, jk}, Y_{j, ik}⟩| ≤ M r_{ik} r_{jk}`. -/
def HasBoundedCrossTwist (Y : Fin 4 → Fin 6 → Fin 4 → ℝ) (r : Fin 6 → ℝ) (M : ℝ) : Prop :=
  |slotDotQuat Y 0 1 1 3 - slotDotQuat Y 0 3 1 1| ≤ M * (r 1 * r 3) ∧
  |slotDotQuat Y 0 2 1 4 - slotDotQuat Y 0 4 1 2| ≤ M * (r 2 * r 4) ∧
  |slotDotQuat Y 0 0 2 3 - slotDotQuat Y 0 3 2 0| ≤ M * (r 0 * r 3) ∧
  |slotDotQuat Y 0 2 2 5 - slotDotQuat Y 0 5 2 2| ≤ M * (r 2 * r 5) ∧
  |slotDotQuat Y 0 0 3 4 - slotDotQuat Y 0 4 3 0| ≤ M * (r 0 * r 4) ∧
  |slotDotQuat Y 0 1 3 5 - slotDotQuat Y 0 5 3 1| ≤ M * (r 1 * r 5) ∧
  |slotDotQuat Y 1 0 2 1 - slotDotQuat Y 1 1 2 0| ≤ M * (r 0 * r 1) ∧
  |slotDotQuat Y 1 4 2 5 - slotDotQuat Y 1 5 2 4| ≤ M * (r 4 * r 5) ∧
  |slotDotQuat Y 1 0 3 2 - slotDotQuat Y 1 2 3 0| ≤ M * (r 0 * r 2) ∧
  |slotDotQuat Y 1 3 3 5 - slotDotQuat Y 1 5 3 3| ≤ M * (r 3 * r 5) ∧
  |slotDotQuat Y 2 1 3 2 - slotDotQuat Y 2 2 3 1| ≤ M * (r 1 * r 2) ∧
  |slotDotQuat Y 2 3 3 4 - slotDotQuat Y 2 4 3 3| ≤ M * (r 3 * r 4)

private theorem div_add_bia_normSq_ge (p : Fin 4 → ℝ) (Y : Fin 4 → Fin 6 → Fin 4 → ℝ)
    (r : Fin 6 → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hnorm : ∀ (l : Fin 4) (q : Fin 6), ∑ m : Fin 4, Y l q m ^ 2 = r q ^ 2)
    (htwist : HasBoundedCrossTwist Y r M) :
    let T : Fin 4 → Fin 6 → Fin 4 → ℝ := fun l q m => p l * Y l q m
    (1 - M) * (∑ l : Fin 4, p l ^ 2) * (∑ q : Fin 6, r q ^ 2) ≤
      (∑ μ : Fin 4, ∑ m : Fin 4, divVecQuat T μ m ^ 2) +
        (∑ t : Fin 4, ∑ m : Fin 4, biaVecQuat T t m ^ 2) := by
  intro T
  rcases htwist with ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12⟩
  have hexp :
      (∑ μ : Fin 4, ∑ m : Fin 4, divVecQuat T μ m ^ 2) +
        (∑ t : Fin 4, ∑ m : Fin 4, biaVecQuat T t m ^ 2) =
      (∑ l : Fin 4, ∑ q : Fin 6, p l ^ 2 * (∑ m : Fin 4, Y l q m ^ 2)) +
      2 * (p 0 * p 1 * (slotDotQuat Y 0 1 1 3 - slotDotQuat Y 0 3 1 1) +
           p 0 * p 1 * (slotDotQuat Y 0 2 1 4 - slotDotQuat Y 0 4 1 2) -
           p 0 * p 2 * (slotDotQuat Y 0 0 2 3 - slotDotQuat Y 0 3 2 0) +
           p 0 * p 2 * (slotDotQuat Y 0 2 2 5 - slotDotQuat Y 0 5 2 2) -
           p 0 * p 3 * (slotDotQuat Y 0 0 3 4 - slotDotQuat Y 0 4 3 0) -
           p 0 * p 3 * (slotDotQuat Y 0 1 3 5 - slotDotQuat Y 0 5 3 1) +
           p 1 * p 2 * (slotDotQuat Y 1 0 2 1 - slotDotQuat Y 1 1 2 0) +
           p 1 * p 2 * (slotDotQuat Y 1 4 2 5 - slotDotQuat Y 1 5 2 4) +
           p 1 * p 3 * (slotDotQuat Y 1 0 3 2 - slotDotQuat Y 1 2 3 0) -
           p 1 * p 3 * (slotDotQuat Y 1 3 3 5 - slotDotQuat Y 1 5 3 3) +
           p 2 * p 3 * (slotDotQuat Y 2 1 3 2 - slotDotQuat Y 2 2 3 1) +
           p 2 * p 3 * (slotDotQuat Y 2 3 3 4 - slotDotQuat Y 2 4 3 3)) := by
    simp only [T, slotDotQuat, Fin.sum_univ_four, Fin.sum_univ_six]
    dsimp [divVecQuat, biaVecQuat]
    ring
  have hdiag : ∑ l : Fin 4, ∑ q : Fin 6, p l ^ 2 * (∑ m : Fin 4, Y l q m ^ 2) =
      (∑ l : Fin 4, p l ^ 2) * (∑ q : Fin 6, r q ^ 2) := by
    simp_rw [hnorm, ← Finset.mul_sum, ← Finset.sum_mul]
  let u : Fin 4 → ℝ := fun i => |p i|
  have hu_sq : ∑ i : Fin 4, u i ^ 2 = ∑ i : Fin 4, p i ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs (p i)
  have hterm : ∀ (a b d bound : ℝ), |d| ≤ bound → -( |a| * |b| * bound ) ≤ a * b * d ∧
      -( |a| * |b| * bound ) ≤ -(a * b * d) := by
    intro a b d bound hb
    have hab : |a * b * d| ≤ |a| * |b| * bound := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg a) (abs_nonneg b))
    exact ⟨(abs_le.mp hab).1, by linarith [(abs_le.mp hab).2]⟩
  have b1 := (hterm (p 0) (p 1) _ _ h01).1
  have b2 := (hterm (p 0) (p 1) _ _ h02).1
  have b3 := (hterm (p 0) (p 2) _ _ h03).2
  have b4 := (hterm (p 0) (p 2) _ _ h04).1
  have b5 := (hterm (p 0) (p 3) _ _ h05).2
  have b6 := (hterm (p 0) (p 3) _ _ h06).2
  have b7 := (hterm (p 1) (p 2) _ _ h07).1
  have b8 := (hterm (p 1) (p 2) _ _ h08).1
  have b9 := (hterm (p 1) (p 3) _ _ h09).1
  have b10 := (hterm (p 1) (p 3) _ _ h10).2
  have b11 := (hterm (p 2) (p 3) _ _ h11).1
  have b12 := (hterm (p 2) (p 3) _ _ h12).1
  have hcross_ge :
      -(M * zeroDiagCrossSum u r) ≤
      2 * (p 0 * p 1 * (slotDotQuat Y 0 1 1 3 - slotDotQuat Y 0 3 1 1) +
           p 0 * p 1 * (slotDotQuat Y 0 2 1 4 - slotDotQuat Y 0 4 1 2) -
           p 0 * p 2 * (slotDotQuat Y 0 0 2 3 - slotDotQuat Y 0 3 2 0) +
           p 0 * p 2 * (slotDotQuat Y 0 2 2 5 - slotDotQuat Y 0 5 2 2) -
           p 0 * p 3 * (slotDotQuat Y 0 0 3 4 - slotDotQuat Y 0 4 3 0) -
           p 0 * p 3 * (slotDotQuat Y 0 1 3 5 - slotDotQuat Y 0 5 3 1) +
           p 1 * p 2 * (slotDotQuat Y 1 0 2 1 - slotDotQuat Y 1 1 2 0) +
           p 1 * p 2 * (slotDotQuat Y 1 4 2 5 - slotDotQuat Y 1 5 2 4) +
           p 1 * p 3 * (slotDotQuat Y 1 0 3 2 - slotDotQuat Y 1 2 3 0) -
           p 1 * p 3 * (slotDotQuat Y 1 3 3 5 - slotDotQuat Y 1 5 3 3) +
           p 2 * p 3 * (slotDotQuat Y 2 1 3 2 - slotDotQuat Y 2 2 3 1) +
           p 2 * p 3 * (slotDotQuat Y 2 3 3 4 - slotDotQuat Y 2 4 3 3)) := by
    unfold zeroDiagCrossSum
    dsimp [u]
    linarith
  have hzd := mul_le_mul_of_nonneg_left (zeroDiagCrossSum_le u r) hM
  rw [hu_sq] at hzd
  rw [hexp, hdiag]
  linarith

/-- **Perturbed `(2 + M) / 3` Quaternion Kato Projection on `ker(divVecQuat) ∩ ker(biaVecQuat)`**:
For any `X, Y : Fin 4 → Fin 6 → Fin 4 → ℝ`, `r : Fin 6 → ℝ`, and `M ≥ 0` with `divVecQuat X = 0`,
`biaVecQuat X = 0`, `‖Y_{l,q}‖² = r_q²`, and `HasBoundedCrossTwist Y r M`,
`∑_{l=0}^3 (∑_{q, m} X_{l,q,m} Y_{l,q,m})² ≤ ((2 + M) / 3) (∑_q r_q²) ‖X‖²`. -/
theorem perturbed_two_thirds_kato_quat (X Y : Fin 4 → Fin 6 → Fin 4 → ℝ)
    (r : Fin 6 → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hdiv : divVecQuat X = 0) (hbia : biaVecQuat X = 0)
    (hnorm : ∀ (l : Fin 4) (q : Fin 6), ∑ m : Fin 4, Y l q m ^ 2 = r q ^ 2)
    (htwist : HasBoundedCrossTwist Y r M) :
    ∑ l : Fin 4, (∑ q : Fin 6, ∑ m : Fin 4, X l q m * Y l q m) ^ 2 ≤
      ((2 + M) / 3 : ℝ) * (∑ q : Fin 6, r q ^ 2) *
        (∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, X l q m ^ 2) := by
  let p : Fin 4 → ℝ := fun l => ∑ q : Fin 6, ∑ m : Fin 4, X l q m * Y l q m
  let T : Fin 4 → Fin 6 → Fin 4 → ℝ := fun l q m => p l * Y l q m
  let P : Fin 4 → Fin 6 → Fin 4 → ℝ := fun l q m =>
    T l q m - constraintAdjQuat (divVecQuat T) (biaVecQuat T) l q m / 3
  have hinner : ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, P l q m * X l q m =
      ∑ l : Fin 4, p l ^ 2 := by
    have h0 : ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4,
        constraintAdjQuat (divVecQuat T) (biaVecQuat T) l q m * X l q m = 0 := by
      have hsym : ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4,
          constraintAdjQuat (divVecQuat T) (biaVecQuat T) l q m * X l q m =
        (∑ μ : Fin 4, ∑ m : Fin 4, divVecQuat T μ m * divVecQuat X μ m) +
          (∑ t : Fin 4, ∑ m : Fin 4, biaVecQuat T t m * biaVecQuat X t m) := by
        simp only [Fin.sum_univ_four, Fin.sum_univ_six]
        dsimp [constraintAdjQuat, divVecQuat, biaVecQuat]
        ring
      rw [hsym, hdiv, hbia]; simp
    have h1 : ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, T l q m * X l q m =
        ∑ l : Fin 4, p l ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hp : ∑ q : Fin 6, ∑ m : Fin 4, (p l * Y l q m) * X l q m =
          p l * (∑ q : Fin 6, ∑ m : Fin 4, X l q m * Y l q m) := by
        simp only [Fin.sum_univ_six, Fin.sum_univ_four]; ring
      dsimp [T]; rw [hp]; dsimp [p]; ring
    have hexp : ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, P l q m * X l q m =
        (∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, T l q m * X l q m) -
          (∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4,
            constraintAdjQuat (divVecQuat T) (biaVecQuat T) l q m * X l q m) / 3 := by
      simp only [P, Fin.sum_univ_four, Fin.sum_univ_six]; ring
    rw [hexp, h1, h0]; ring
  let nP2 : ℝ := ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, P l q m ^ 2
  let nX2 : ℝ := ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, X l q m ^ 2
  let ip : ℝ := ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, P l q m * X l q m
  have hCS : ip ^ 2 ≤ nP2 * nX2 := by
    let idx : Finset (Fin 4 × Fin 6 × Fin 4) := Finset.univ
    have h1 : ip = ∑ z ∈ idx, P z.1 z.2.1 z.2.2 * X z.1 z.2.1 z.2.2 := by
      dsimp [ip, idx]; rw [← Finset.sum_product', ← Finset.sum_product']; rfl
    have h2 : nP2 = ∑ z ∈ idx, P z.1 z.2.1 z.2.2 ^ 2 := by
      dsimp [nP2, idx]; rw [← Finset.sum_product', ← Finset.sum_product']; rfl
    have h3 : nX2 = ∑ z ∈ idx, X z.1 z.2.1 z.2.2 ^ 2 := by
      dsimp [nX2, idx]; rw [← Finset.sum_product', ← Finset.sum_product']; rfl
    rw [h1, h2, h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq idx
      (fun z => P z.1 z.2.1 z.2.2) (fun z => X z.1 z.2.1 z.2.2)
  have hdec := normSq_ker_decompQuat T
  have hTnorm : ∑ l : Fin 4, ∑ q : Fin 6, ∑ m : Fin 4, T l q m ^ 2 =
      (∑ l : Fin 4, p l ^ 2) * (∑ q : Fin 6, r q ^ 2) := by
    have h1 : ∀ (l : Fin 4) (q : Fin 6), ∑ m : Fin 4, T l q m ^ 2 = p l ^ 2 * r q ^ 2 := by
      intro l q
      dsimp [T]
      have hmul : ∑ m : Fin 4, (p l * Y l q m) ^ 2 = p l ^ 2 * ∑ m : Fin 4, Y l q m ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
      rw [hmul, hnorm]
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
  have hdb := div_add_bia_normSq_ge p Y r M hM hnorm htwist
  have hnP_le : nP2 ≤ ((2 + M) / 3 : ℝ) * (∑ l : Fin 4, p l ^ 2) * (∑ q : Fin 6, r q ^ 2) := by
    dsimp [nP2, P, T] at hdec hdb hTnorm ⊢
    linarith
  change ip = ∑ l : Fin 4, p l ^ 2 at hinner
  rw [hinner] at hCS
  have hnp_nn : 0 ≤ ∑ l : Fin 4, p l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg (p l)
  have hnX_nn : 0 ≤ nX2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hnp0 : ∑ l : Fin 4, p l ^ 2 = 0
  · change ∑ l : Fin 4, p l ^ 2 ≤ _
    rw [hnp0]
    have hr_nn : 0 ≤ ∑ q : Fin 6, r q ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg (r q)
    dsimp [nX2] at hnX_nn
    positivity
  · have hnp_pos : 0 < ∑ l : Fin 4, p l ^ 2 := lt_of_le_of_ne hnp_nn (Ne.symm hnp0)
    have hCS' : (∑ l : Fin 4, p l ^ 2) * (∑ l : Fin 4, p l ^ 2) ≤
        (∑ l : Fin 4, p l ^ 2) * (((2 + M) / 3 : ℝ) * (∑ q : Fin 6, r q ^ 2) * nX2) := by
      calc (∑ l : Fin 4, p l ^ 2) * (∑ l : Fin 4, p l ^ 2)
          = (∑ l : Fin 4, p l ^ 2) ^ 2 := (sq _).symm
        _ ≤ nP2 * nX2 := hCS
        _ ≤ (((2 + M) / 3 : ℝ) * (∑ l : Fin 4, p l ^ 2) * (∑ q : Fin 6, r q ^ 2)) * nX2 :=
            mul_le_mul_of_nonneg_right hnP_le hnX_nn
        _ = (∑ l : Fin 4, p l ^ 2) * (((2 + M) / 3 : ℝ) * (∑ q : Fin 6, r q ^ 2) * nX2) := by
            ring
    exact le_of_mul_le_mul_left hCS' hnp_pos

end TruthMines.Results.YangMills4DStationaryGap
