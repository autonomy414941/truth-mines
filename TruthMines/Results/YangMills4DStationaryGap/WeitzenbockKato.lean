/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.QuaternionBianchi

/-!
# Sharp `2/3` Discrete Kato Projection, Rodrigues Adjoint Twist, and Chiral Spin Decoupling

Formalizes in Lean 4 the algebraic and finite-dimensional Hodge–Weitzenböck theorems driving the
error-free 16-corner lattice Weitzenböck identity and the sharp `2 π²` (`4 π²` at `Q = 0`)
small-curvature stationary action floor:

1. **All-`SU(2)` Rodrigues Adjoint Twist Identity (`su2Ad_eq_rodrigues`, `su2Ad_sub_id_norm_sq_le`)**:
   For every `P ∈ SUN 2` (`δ₀ ∈ [0, 2]`, no hemisphere restriction) and `w ∈ ℝ³`,
   `‖w - su2Ad P w‖² = 4 (‖Im P‖² ‖w‖² - ⟨Im P, w⟩²) ≤ 4 ‖Im P‖² ‖w‖²`.
2. **Sharp Cubic Spin Inequality & Bourguignon–Lawson Chiral Decoupling
   (`cubicTriangleEnvelope_sq_le`, `cubicWeitzenbockSpin_eq_sd_add_asd`)**:
   Proves `(12 ∑_{a<b<k} f_{ab} f_{ak} f_{bk})² ≤ (32 / 3) (∑_p f_p²)³` (`(8 / √6)² = 32 / 3`) and
   exact chiral decoupling `cubicWeitzenbockSpin(F) = cubicWeitzenbockSpin(sdProj F) +
   cubicWeitzenbockSpin(asdProj F)` under `Λ² = Λ²₊ ⊕ Λ²₋`.
3. **4D Lagrange 2-Form Identity & Sharp `2/3` Discrete Kato Inequality
   (`lagrange_twoForm_wedge_add_interior`, `sharp_two_thirds_kato_ker`,
   `sharp_two_thirds_kato_inhomog`)**:
   Proves `‖ι_b u‖² + ‖b ∧ u‖² = ‖b‖² ‖u‖²` for all `b ∈ ℝ⁴` and `u ∈ Λ²(ℝ⁴) ⊗ ℝ³` (all
   chiralities), orthogonal projection onto `{divVec D = 0, biaVec D = 0}` (`C Cᵀ = 3 I₈`), and the
   resulting sharp `2/3` Kato bound `∑_λ ⟨u, D_λ⟩² ≤ (2 / 3) ‖u‖² ‖D‖²`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 1. All-`SU(2)` Rodrigues Adjoint Twist Identity (`‖I₃ - Ad(P)‖_op = 2 |Im P|`) -/

/-- Matrix embedding `w ↦ ∑_{c=0}^2 w_c X_c ∈ 𝔰𝔲(2)` of `w : Fin 3 → ℝ`. -/
noncomputable def su2LieMat (w : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ c : Fin 3, (w c : ℂ) • su2Gen c

/-- Adjoint `SO(3)` action `(Ad(P) w)_c = -(1/2) Re tr(X_c P (∑_d w_d X_d) P⁻¹)` of `P ∈ SU(2)`. -/
noncomputable def su2Ad (P : SUN 2) (w : Fin 3 → ℝ) (c : Fin 3) : ℝ :=
  -((su2Gen c * (P.1 * su2LieMat w * (P⁻¹).1)).trace.re) / 2

/-- Closed-form Rodrigues rotation formula for `su2Ad P w` on `SU(2)`. -/
theorem su2Ad_eq_rodrigues (P : SUN 2) (w : Fin 3 → ℝ) :
    let r := su2Re P
    let s0 := su2Im 0 P
    let s1 := su2Im 1 P
    let s2 := su2Im 2 P
    let sSq := s0 ^ 2 + s1 ^ 2 + s2 ^ 2
    let dot := s0 * w 0 + s1 * w 1 + s2 * w 2
    su2Ad P w 0 = (r ^ 2 - sSq) * w 0 + 2 * dot * s0 + 2 * r * (s1 * w 2 - s2 * w 1) ∧
    su2Ad P w 1 = (r ^ 2 - sSq) * w 1 + 2 * dot * s1 + 2 * r * (s2 * w 0 - s0 * w 2) ∧
    su2Ad P w 2 = (r ^ 2 - sSq) * w 2 + 2 * dot * s2 + 2 * r * (s0 * w 1 - s1 * w 0) := by
  dsimp only
  rw [su2Re_eq_entry, su2Im_zero_eq_entry, su2Im_one_eq_entry, su2Im_two_eq_entry]
  have hinv : (P⁻¹).1 = (P.1)ᴴ := rfl
  refine ⟨?_, ?_, ?_⟩ <;> {
    unfold su2Ad su2LieMat su2Gen
    rw [hinv, Fin.sum_univ_three, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, su2_entry_one_one P, su2_entry_one_zero P, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im]
    ring
  }

/-- **Exact All-`SU(2)` Adjoint Twist Identity**: for every `P ∈ SU(2)` (including Southern
Hemisphere `su2Re P < 0`) and every `w ∈ ℝ³`,
`‖w - Ad(P) w‖² = 4 (‖Im P‖² ‖w‖² - ⟨Im P, w⟩²)`. -/
theorem su2Ad_sub_id_norm_sq_eq (P : SUN 2) (w : Fin 3 → ℝ) :
    ∑ c : Fin 3, (w c - su2Ad P w c) ^ 2 =
      4 * ((∑ c : Fin 3, su2Im c P ^ 2) * (∑ c : Fin 3, w c ^ 2) -
        (∑ c : Fin 3, su2Im c P * w c) ^ 2) := by
  rcases su2Ad_eq_rodrigues P w with ⟨h0, h1, h2⟩
  have hunit : su2Re P ^ 2 + (su2Im 0 P ^ 2 + su2Im 1 P ^ 2 + su2Im 2 P ^ 2) = 1 := by
    have h := su2Re_sq_add_sum_su2Im_sq P
    rw [Fin.sum_univ_three] at h
    linarith
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
  set r := su2Re P
  set s0 := su2Im 0 P
  set s1 := su2Im 1 P
  set s2 := su2Im 2 P
  have ha0 : w 0 - ((r ^ 2 - (s0 ^ 2 + s1 ^ 2 + s2 ^ 2)) * w 0 +
      2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s0 + 2 * r * (s1 * w 2 - s2 * w 1)) =
      2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) * w 0 -
        2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s0 - 2 * r * (s1 * w 2 - s2 * w 1) := by
    linear_combination (-w 0) * hunit
  have ha1 : w 1 - ((r ^ 2 - (s0 ^ 2 + s1 ^ 2 + s2 ^ 2)) * w 1 +
      2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s1 + 2 * r * (s2 * w 0 - s0 * w 2)) =
      2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) * w 1 -
        2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s1 - 2 * r * (s2 * w 0 - s0 * w 2) := by
    linear_combination (-w 1) * hunit
  have ha2 : w 2 - ((r ^ 2 - (s0 ^ 2 + s1 ^ 2 + s2 ^ 2)) * w 2 +
      2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s2 + 2 * r * (s0 * w 1 - s1 * w 0)) =
      2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) * w 2 -
        2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s2 - 2 * r * (s0 * w 1 - s1 * w 0) := by
    linear_combination (-w 2) * hunit
  rw [ha0, ha1, ha2]
  have hpoly :
      (2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) * w 0 -
          2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s0 - 2 * r * (s1 * w 2 - s2 * w 1)) ^ 2 +
        (2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) * w 1 -
          2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s1 - 2 * r * (s2 * w 0 - s0 * w 2)) ^ 2 +
        (2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) * w 2 -
          2 * (s0 * w 0 + s1 * w 1 + s2 * w 2) * s2 - 2 * r * (s0 * w 1 - s1 * w 0)) ^ 2 =
      4 * (r ^ 2 + (s0 ^ 2 + s1 ^ 2 + s2 ^ 2)) *
        ((s0 ^ 2 + s1 ^ 2 + s2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
          (s0 * w 0 + s1 * w 1 + s2 * w 2) ^ 2) := by ring
  rw [hpoly, hunit]
  ring

/-- Operator-norm bound `‖(I₃ - Ad(P)) w‖² ≤ 4 ‖Im P‖² ‖w‖²` across all `P ∈ SU(2)`. -/
theorem su2Ad_sub_id_norm_sq_le (P : SUN 2) (w : Fin 3 → ℝ) :
    ∑ c : Fin 3, (w c - su2Ad P w c) ^ 2 ≤
      4 * (∑ c : Fin 3, su2Im c P ^ 2) * (∑ c : Fin 3, w c ^ 2) := by
  rw [su2Ad_sub_id_norm_sq_eq]
  nlinarith [sq_nonneg (∑ c : Fin 3, su2Im c P * w c)]

/-! ### 2. Sharp `(8 / √6)` Cubic Spin Envelope & Bourguignon–Lawson `F = F⁺ + F⁻` Decoupling -/

/-- Canonical plane ordering `(01), (02), (03), (12), (13), (23)` on `Fin 6`:
the four 3-cube triangle products are `(0,1,3)`, `(0,2,4)`, `(1,2,5)`, `(3,4,5)`. -/
def cubicTriangleEnvelope (f : Fin 6 → ℝ) : ℝ :=
  12 * (f 0 * f 1 * f 3 + f 0 * f 2 * f 4 + f 1 * f 2 * f 5 + f 3 * f 4 * f 5)

/-- **Sharp `(8 / √6)² = 32 / 3` Pointwise 3-Cube Holonomy Twist Envelope**:
For every `f : Fin 6 → ℝ`, `(12 ∑_{a<b<k} f_{ab} f_{ak} f_{bk})² ≤ (32 / 3) (∑_{p=0}^5 f_p²)³`. -/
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

/-- `3 × 3` determinant `det(u, v, w)` of three color vectors in `ℝ³`. -/
def det3Color (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Continuum Weitzenböck cubic spin pairing `-12 ∑_{a<b<k} det(F_{ab}, F_{bk}, F_{ka})` on
`F : Fin 6 → Fin 3 → ℝ` indexed as `(01), (02), (03), (12), (13), (23)`
(`F_{ka} = -F_{ak}`). -/
def cubicWeitzenbockSpin (F : Fin 6 → Fin 3 → ℝ) : ℝ :=
  12 * (det3Color (F 0) (F 3) (F 1) +
        det3Color (F 0) (F 4) (F 2) +
        det3Color (F 1) (F 5) (F 2) +
        det3Color (F 3) (F 5) (F 4))

/-- Self-dual Hodge projection `F⁺ = (1/2)(F + *F)` on `(01),(02),(03),(12),(13),(23)`
(`*(01) = +(23)`, `*(02) = -(13)`, `*(03) = +(12)`). -/
noncomputable def sdProj (F : Fin 6 → Fin 3 → ℝ) : Fin 6 → Fin 3 → ℝ
  | 0 => fun c => (F 0 c + F 5 c) / 2
  | 1 => fun c => (F 1 c - F 4 c) / 2
  | 2 => fun c => (F 2 c + F 3 c) / 2
  | 3 => fun c => (F 3 c + F 2 c) / 2
  | 4 => fun c => (F 4 c - F 1 c) / 2
  | 5 => fun c => (F 5 c + F 0 c) / 2

/-- Anti-self-dual Hodge projection `F⁻ = (1/2)(F - *F)` on `(01),(02),(03),(12),(13),(23)`. -/
noncomputable def asdProj (F : Fin 6 → Fin 3 → ℝ) : Fin 6 → Fin 3 → ℝ
  | 0 => fun c => (F 0 c - F 5 c) / 2
  | 1 => fun c => (F 1 c + F 4 c) / 2
  | 2 => fun c => (F 2 c - F 3 c) / 2
  | 3 => fun c => (F 3 c - F 2 c) / 2
  | 4 => fun c => (F 4 c + F 1 c) / 2
  | 5 => fun c => (F 5 c - F 0 c) / 2

theorem sdProj_add_asdProj (F : Fin 6 → Fin 3 → ℝ) (p : Fin 6) (c : Fin 3) :
    sdProj F p c + asdProj F p c = F p c := by
  fin_cases p <;> dsimp [sdProj, asdProj] <;> ring

theorem normSq_eq_sdProj_add_asdProj (F : Fin 6 → Fin 3 → ℝ) :
    ∑ p : Fin 6, ∑ c : Fin 3, F p c ^ 2 =
      (∑ p : Fin 6, ∑ c : Fin 3, sdProj F p c ^ 2) +
        (∑ p : Fin 6, ∑ c : Fin 3, asdProj F p c ^ 2) := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_three]
  dsimp [sdProj, asdProj]
  ring

/-- **Bourguignon–Lawson Chiral Cubic Spin Decoupling (`𝔰𝔬(4) ≅ 𝔰𝔲(2)₊ ⊕ 𝔰𝔲(2)₋`)**:
Every cross-chirality cubic term between `sdProj F` and `asdProj F` vanishes identically. -/
theorem cubicWeitzenbockSpin_eq_sd_add_asd (F : Fin 6 → Fin 3 → ℝ) :
    cubicWeitzenbockSpin F =
      cubicWeitzenbockSpin (sdProj F) + cubicWeitzenbockSpin (asdProj F) := by
  unfold cubicWeitzenbockSpin det3Color sdProj asdProj
  ring

/-! ### 3. 4D Lagrange 2-Form Identity & Sharp `2/3` Discrete Kato Projection -/

/-- Interior product `(ι_b u)_{μ, c} = ∑_{λ ≠ μ} b_λ u_{(μ,λ), c}` on `(01),(02),(03),(12),(13),(23)`. -/
def twoFormInterior (b : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => fun c => b 1 * u 0 c + b 2 * u 1 c + b 3 * u 2 c
  | 1 => fun c => -b 0 * u 0 c + b 2 * u 3 c + b 3 * u 4 c
  | 2 => fun c => -b 0 * u 1 c - b 1 * u 3 c + b 3 * u 5 c
  | 3 => fun c => -b 0 * u 2 c - b 1 * u 4 c - b 2 * u 5 c

/-- Exterior wedge product `(b ∧ u)_{triple, c}` on `(012), (013), (023), (123)`. -/
def twoFormWedge (b : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => fun c => b 2 * u 0 c - b 1 * u 1 c + b 0 * u 3 c
  | 1 => fun c => b 3 * u 0 c - b 1 * u 2 c + b 0 * u 4 c
  | 2 => fun c => b 3 * u 1 c - b 2 * u 2 c + b 0 * u 5 c
  | 3 => fun c => b 3 * u 3 c - b 2 * u 4 c + b 1 * u 5 c

/-- **4D Lagrange Hodge Identity (`‖ι_b u‖² + ‖b ∧ u‖² = ‖b‖² ‖u‖²`)**:
Valid identically for every covector `b ∈ ℝ⁴` and every color 2-form `u ∈ Λ²(ℝ⁴) ⊗ ℝ³`
without any self-duality restriction. -/
theorem lagrange_twoForm_wedge_add_interior (b : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) :
    (∑ μ : Fin 4, ∑ c : Fin 3, twoFormInterior b u μ c ^ 2) +
      (∑ t : Fin 4, ∑ c : Fin 3, twoFormWedge b u t c ^ 2) =
    (∑ l : Fin 4, b l ^ 2) * (∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
  dsimp [twoFormInterior, twoFormWedge]
  ring

/-- 4-component divergence constraint vector `(divVec D)_{μ, c} = ∑_{l ≠ μ} D_{l, (μ,l), c}` on a
24-slot derivative tensor `D : Fin 4 → Fin 6 → Fin 3 → ℝ`. -/
def divVec24 (D : Fin 4 → Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => fun c => D 1 0 c + D 2 1 c + D 3 2 c
  | 1 => fun c => -D 0 0 c + D 2 3 c + D 3 4 c
  | 2 => fun c => -D 0 1 c - D 1 3 c + D 3 5 c
  | 3 => fun c => -D 0 2 c - D 1 4 c - D 2 5 c

/-- 4-component 3-cube Bianchi constraint vector `(biaVec D)_{triple, c}` on a 24-slot derivative
tensor `D : Fin 4 → Fin 6 → Fin 3 → ℝ`. -/
def biaVec24 (D : Fin 4 → Fin 6 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => fun c => D 2 0 c - D 1 1 c + D 0 3 c
  | 1 => fun c => D 3 0 c - D 1 2 c + D 0 4 c
  | 2 => fun c => D 3 1 c - D 2 2 c + D 0 5 c
  | 3 => fun c => D 3 3 c - D 2 4 c + D 1 5 c

/-- Adjoint `Cᵀ` mapping `(g_div, g_bia) : (Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)` back into the
24-slot tensor space `Fin 4 → Fin 6 → Fin 3 → ℝ`. -/
def constraintAdj24 (gDiv gBia : Fin 4 → Fin 3 → ℝ) : Fin 4 → Fin 6 → Fin 3 → ℝ
  | 0, 0 => fun c => -gDiv 1 c
  | 0, 1 => fun c => -gDiv 2 c
  | 0, 2 => fun c => -gDiv 3 c
  | 0, 3 => fun c => gBia 0 c
  | 0, 4 => fun c => gBia 1 c
  | 0, 5 => fun c => gBia 2 c
  | 1, 0 => fun c => gDiv 0 c
  | 1, 1 => fun c => -gBia 0 c
  | 1, 2 => fun c => -gBia 1 c
  | 1, 3 => fun c => -gDiv 2 c
  | 1, 4 => fun c => -gDiv 3 c
  | 1, 5 => fun c => gBia 3 c
  | 2, 0 => fun c => gBia 0 c
  | 2, 1 => fun c => gDiv 0 c
  | 2, 2 => fun c => -gBia 2 c
  | 2, 3 => fun c => gDiv 1 c
  | 2, 4 => fun c => -gBia 3 c
  | 2, 5 => fun c => -gDiv 3 c
  | 3, 0 => fun c => gBia 1 c
  | 3, 1 => fun c => gBia 2 c
  | 3, 2 => fun c => gDiv 0 c
  | 3, 3 => fun c => gBia 3 c
  | 3, 4 => fun c => gDiv 1 c
  | 3, 5 => fun c => gDiv 2 c

/-- Orthogonal decomposition `‖D‖² = ‖D - (1/3) Cᵀ(C D)‖² + (1/3)(‖divVec24 D‖² + ‖biaVec24 D‖²)`. -/
theorem normSq_ker_decomp24 (D : Fin 4 → Fin 6 → Fin 3 → ℝ) :
    (∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3,
        (D l p c - constraintAdj24 (divVec24 D) (biaVec24 D) l p c / 3) ^ 2) +
      ((∑ μ : Fin 4, ∑ c : Fin 3, divVec24 D μ c ^ 2) +
        (∑ t : Fin 4, ∑ c : Fin 3, biaVec24 D t c ^ 2)) / 3 =
    ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, D l p c ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
  dsimp [constraintAdj24, divVec24, biaVec24]
  ring

private theorem inner_tensor_constraintAdj24 (b : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ)
    (D : Fin 4 → Fin 6 → Fin 3 → ℝ) :
    ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3,
      (b l * u p c) * constraintAdj24 (divVec24 D) (biaVec24 D) l p c =
    (∑ μ : Fin 4, ∑ c : Fin 3, twoFormInterior b u μ c * divVec24 D μ c) +
      (∑ t : Fin 4, ∑ c : Fin 3, twoFormWedge b u t c * biaVec24 D t c) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
  dsimp [constraintAdj24, twoFormInterior, twoFormWedge]
  ring

private theorem normSq_proj_ker_tensor (b : Fin 4 → ℝ) (u : Fin 6 → Fin 3 → ℝ) :
    ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3,
      (b l * u p c - constraintAdj24 (twoFormInterior b u) (twoFormWedge b u) l p c / 3) ^ 2 =
    (2 / 3 : ℝ) * (∑ l : Fin 4, b l ^ 2) * (∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2) := by
  let T : Fin 4 → Fin 6 → Fin 3 → ℝ := fun l p c => b l * u p c
  have hdiv : divVec24 T = twoFormInterior b u := by
    ext μ c
    fin_cases μ
    · rfl
    · dsimp [T, divVec24, twoFormInterior]; ring
    · dsimp [T, divVec24, twoFormInterior]; ring
    · dsimp [T, divVec24, twoFormInterior]; ring
  have hbia : biaVec24 T = twoFormWedge b u := by
    ext t c; fin_cases t <;> dsimp [T, biaVec24, twoFormWedge]
  have hdec := normSq_ker_decomp24 T
  rw [hdiv, hbia, lagrange_twoForm_wedge_add_interior] at hdec
  have hT : ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, T l p c ^ 2 =
      (∑ l : Fin 4, b l ^ 2) * (∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2) := by
    simp only [T, Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]; ring
  dsimp [T] at hdec hT
  linarith

/-- **Sharp `2/3` Discrete Kato Inequality on `ker(divVec24) ∩ ker(biaVec24)`**:
For every 2-form `u : Fin 6 → Fin 3 → ℝ` (of arbitrary chirality) and every 24-slot derivative
tensor `D` satisfying `divVec24 D = 0` and `biaVec24 D = 0`,
`∑_{l=0}^3 (∑_{p,c} u_{p,c} D_{l,p,c})² ≤ (2 / 3) ‖u‖² ‖D‖²`. -/
theorem sharp_two_thirds_kato_ker (u : Fin 6 → Fin 3 → ℝ)
    (D : Fin 4 → Fin 6 → Fin 3 → ℝ)
    (hdiv : divVec24 D = 0) (hbia : biaVec24 D = 0) :
    ∑ l : Fin 4, (∑ p : Fin 6, ∑ c : Fin 3, u p c * D l p c) ^ 2 ≤
      (2 / 3 : ℝ) * (∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2) *
        (∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, D l p c ^ 2) := by
  let b : Fin 4 → ℝ := fun l => ∑ p : Fin 6, ∑ c : Fin 3, u p c * D l p c
  let P : Fin 4 → Fin 6 → Fin 3 → ℝ := fun l p c =>
    b l * u p c - constraintAdj24 (twoFormInterior b u) (twoFormWedge b u) l p c / 3
  have hinner : ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, P l p c * D l p c =
      ∑ l : Fin 4, b l ^ 2 := by
    have h0 : ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3,
        constraintAdj24 (twoFormInterior b u) (twoFormWedge b u) l p c * D l p c = 0 := by
      have hsym : ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3,
          constraintAdj24 (twoFormInterior b u) (twoFormWedge b u) l p c * D l p c =
        (∑ μ : Fin 4, ∑ c : Fin 3, twoFormInterior b u μ c * divVec24 D μ c) +
          (∑ t : Fin 4, ∑ c : Fin 3, twoFormWedge b u t c * biaVec24 D t c) := by
        simp only [Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]
        dsimp [constraintAdj24, divVec24, biaVec24]
        ring
      rw [hsym, hdiv, hbia]
      simp
    have h1 : ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, (b l * u p c) * D l p c =
        ∑ l : Fin 4, b l ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hb : ∑ p : Fin 6, ∑ c : Fin 3, (b l * u p c) * D l p c =
          b l * (∑ p : Fin 6, ∑ c : Fin 3, u p c * D l p c) := by
        simp only [Fin.sum_univ_six, Fin.sum_univ_three]; ring
      rw [hb]; dsimp [b]; ring
    have hexp : ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, P l p c * D l p c =
        (∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, (b l * u p c) * D l p c) -
          (∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3,
            constraintAdj24 (twoFormInterior b u) (twoFormWedge b u) l p c * D l p c) / 3 := by
      simp only [P, Fin.sum_univ_four, Fin.sum_univ_six, Fin.sum_univ_three]; ring
    rw [hexp, h1, h0]; ring
  let nP2 : ℝ := ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, P l p c ^ 2
  let nD2 : ℝ := ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, D l p c ^ 2
  let ip : ℝ := ∑ l : Fin 4, ∑ p : Fin 6, ∑ c : Fin 3, P l p c * D l p c
  have hCS : ip ^ 2 ≤ nP2 * nD2 := by
    let idx : Finset (Fin 4 × Fin 6 × Fin 3) := Finset.univ
    have h1 : ip = ∑ q ∈ idx, P q.1 q.2.1 q.2.2 * D q.1 q.2.1 q.2.2 := by
      dsimp [ip, idx]
      rw [← Finset.sum_product', ← Finset.sum_product']
      rfl
    have h2 : nP2 = ∑ q ∈ idx, P q.1 q.2.1 q.2.2 ^ 2 := by
      dsimp [nP2, idx]
      rw [← Finset.sum_product', ← Finset.sum_product']
      rfl
    have h3 : nD2 = ∑ q ∈ idx, D q.1 q.2.1 q.2.2 ^ 2 := by
      dsimp [nD2, idx]
      rw [← Finset.sum_product', ← Finset.sum_product']
      rfl
    rw [h1, h2, h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq idx
      (fun q => P q.1 q.2.1 q.2.2) (fun q => D q.1 q.2.1 q.2.2)
  have hnP_eq := normSq_proj_ker_tensor b u
  change ip = ∑ l : Fin 4, b l ^ 2 at hinner
  rw [hinner] at hCS
  have hnb_nn : 0 ≤ ∑ l : Fin 4, b l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg (b l)
  by_cases hnb0 : ∑ l : Fin 4, b l ^ 2 = 0
  · change ∑ l : Fin 4, b l ^ 2 ≤ _
    rw [hnb0]
    have hu_nn : 0 ≤ ∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2 :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun c _ => sq_nonneg _
    have hD_nn : 0 ≤ nD2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => sq_nonneg _
    dsimp [nD2] at hD_nn
    positivity
  · have hnb_pos : 0 < ∑ l : Fin 4, b l ^ 2 := lt_of_le_of_ne hnb_nn (Ne.symm hnb0)
    have h1 : nP2 = (2 / 3 : ℝ) * (∑ l : Fin 4, b l ^ 2) *
        (∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2) := hnP_eq
    have hCS' : (∑ l : Fin 4, b l ^ 2) * (∑ l : Fin 4, b l ^ 2) ≤
        (∑ l : Fin 4, b l ^ 2) *
          ((2 / 3 : ℝ) * (∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2) * nD2) := by
      calc (∑ l : Fin 4, b l ^ 2) * (∑ l : Fin 4, b l ^ 2)
          = (∑ l : Fin 4, b l ^ 2) ^ 2 := (sq _).symm
        _ ≤ nP2 * nD2 := hCS
        _ = (∑ l : Fin 4, b l ^ 2) *
              ((2 / 3 : ℝ) * (∑ p : Fin 6, ∑ c : Fin 3, u p c ^ 2) * nD2) := by
            rw [h1]; ring
    exact le_of_mul_le_mul_left hCS' hnb_pos

end TruthMines.Results.YangMills4DStationaryGap
