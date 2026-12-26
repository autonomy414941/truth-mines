/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.ChiralKato
public import TruthMines.Results.YangMills4DStationaryGap.WeitzenbockKato

/-!
# `SU(2)` Rodrigues Adjoint Representation and the Exact 8-Corner 3-Cube Weitzenböck Identity on `ℤ⁴`

Formalizes the exact non-Abelian 3-cube discrete Weitzenböck identity for `SU(2)` lattice gauge
fields on `ℤ⁴` without small-curvature or nonzero-staple hypotheses:
1. Explicit `SO(3)` Rodrigues adjoint action `su2RodAd : SUN 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)` satisfying
   `su2ImVec_conj_eq_su2RodAd`, inner-product invariance `su2RodAd_dot`, cross-product equivariance
   `su2RodAd_cross`, determinant invariance `su2RodAd_det`, and homomorphism laws `su2RodAd_mul`,
   `su2RodAd_inv_apply`;
2. Exact 4-corner 2D lattice square Rodrigues elimination identity
   `cube3_four_corner_square_identity`;
3. Exact 8-corner elementary 3-cube non-Abelian Weitzenböck identity `cube3_weitzenbock_identity`
   relating longitudinal cross-products `∑_cyc A · B` and transverse covariant differences
   `(1/8) ∑_cyc ‖ΔA‖²` to `(1/8) ‖ΔΣ‖²`, the cubic spin determinant
   `-c_C det(A, B, C) / (1 + c_C²)`, and the bounded quartic remainder
   `(C × ΔA) · (C × ΔB) / (4 (1 + c_C²))`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 1. Euclidean `ℝ³` Operations and Exact `SU(2) → SO(3)` Rodrigues Adjoint Action -/

/-- Euclidean dot product on `Fin 3 → ℝ`. -/
def vecDot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard right-handed cross product on `Fin 3 → ℝ`. -/
def vecCross (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Scalar triple product `det(u, v, w) = u · (v × w)` on `Fin 3 → ℝ`. -/
def vecDet (u v w : Fin 3 → ℝ) : ℝ :=
  vecDot u (vecCross v w)

/-- Vector negation on `Fin 3 → ℝ`. -/
def vecNeg (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun c => -u c

/-- Vector subtraction on `Fin 3 → ℝ`. -/
def vecSub (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun c => u c - v c

/-- Vector addition on `Fin 3 → ℝ`. -/
def vecAdd (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun c => u c + v c

/-- Imaginary quaternion 3-vector `(su2Im 0 M, su2Im 1 M, su2Im 2 M)` of `M ∈ SU(2)`. -/
noncomputable def su2ImVec (M : SUN 2) : Fin 3 → ℝ :=
  fun c => su2Im c M

theorem vecDet_cyc1 (u v w : Fin 3 → ℝ) : vecDet v w u = vecDet u v w := by
  dsimp [vecDet, vecDot, vecCross]; ring

theorem vecDet_cyc2 (u v w : Fin 3 → ℝ) : vecDet w u v = vecDet u v w := by
  dsimp [vecDet, vecDot, vecCross]; ring

theorem vecCross_lagrange (u v : Fin 3 → ℝ) :
    vecDot (vecCross u v) (vecCross u v) + (vecDot u v) ^ 2 =
      vecDot u u * vecDot v v := by
  dsimp [vecDot, vecCross]; ring

/-- Closed-form `SO(3)` Rodrigues adjoint action of `(w, C) ∈ S³ ⊂ ℝ × ℝ³` on `v ∈ ℝ³`. -/
def rodriguesAd (w : ℝ) (C v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun c => (1 - 2 * vecDot C C) * v c + 2 * vecDot C v * C c + 2 * w * vecCross C v c

/-- Adjoint `SO(3)` representation `Ad(M) : ℝ³ → ℝ³` of `M ∈ SU(2)`. -/
noncomputable def su2RodAd (M : SUN 2) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rodriguesAd (su2Re M) (su2ImVec M) v

private theorem su2_sphere_vecDot (M : SUN 2) :
    (su2Re M) ^ 2 = 1 - (su2Im 0 M) ^ 2 - (su2Im 1 M) ^ 2 - (su2Im 2 M) ^ 2 := by
  have h := su2Re_sq_add_sum_su2Im_sq M
  rw [Fin.sum_univ_three] at h
  linarith

/-- Exact agreement between closed-form `su2RodAd` and trace-defined `su2Ad` from `WeitzenbockKato`. -/
theorem su2RodAd_eq_su2Ad (P : SUN 2) (w : Fin 3 → ℝ) : su2RodAd P w = su2Ad P w := by
  rcases su2Ad_eq_rodrigues P w with ⟨h0, h1, h2⟩
  have hs := su2_sphere_vecDot P
  funext c
  fin_cases c
  · change su2RodAd P w 0 = su2Ad P w 0
    rw [h0]; unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross; dsimp only; linarith [mul_comm (w 0) (su2Re P ^ 2), congrArg (· * w 0) hs]
  · change su2RodAd P w 1 = su2Ad P w 1
    rw [h1]; unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross; dsimp only; linarith [congrArg (· * w 1) hs]
  · change su2RodAd P w 2 = su2Ad P w 2
    rw [h2]; unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross; dsimp only; linarith [congrArg (· * w 2) hs]

/-- **Exact `SU(2)` Rodrigues Formula**: `Im(M P M⁻¹) = Ad(M)(Im P)` for all `M, P ∈ SU(2)`. -/
theorem su2ImVec_conj_eq_su2RodAd (M P : SUN 2) :
    su2ImVec (M * P * M⁻¹) = su2RodAd M (su2ImVec P) := by
  funext c
  have hM := su2_normSq_entries M
  have hM_re : (M.1 0 0).re ^ 2 =
      1 - (M.1 0 0).im ^ 2 - (M.1 0 1).re ^ 2 - (M.1 0 1).im ^ 2 := by linarith
  have hMinv : (M⁻¹).1 = (M.1)ᴴ := rfl
  fin_cases c
  · change su2Im 0 (M * P * M⁻¹) = su2RodAd M (su2ImVec P) 0
    unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross
    dsimp only
    rw [su2Im_zero_eq_entry (M * P * M⁻¹), su2Re_eq_entry M,
      su2Im_zero_eq_entry M, su2Im_one_eq_entry M, su2Im_two_eq_entry M,
      su2Im_zero_eq_entry P, su2Im_one_eq_entry P, su2Im_two_eq_entry P]
    change ((M.1 * P.1 * (M⁻¹).1) 0 0).im = _
    rw [hMinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      su2_entry_one_one P, su2_entry_one_zero P,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring_nf
    rw [hM_re]
    ring
  · change su2Im 1 (M * P * M⁻¹) = su2RodAd M (su2ImVec P) 1
    unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross
    dsimp only
    rw [su2Im_one_eq_entry (M * P * M⁻¹), su2Re_eq_entry M,
      su2Im_zero_eq_entry M, su2Im_one_eq_entry M, su2Im_two_eq_entry M,
      su2Im_zero_eq_entry P, su2Im_one_eq_entry P, su2Im_two_eq_entry P]
    change ((M.1 * P.1 * (M⁻¹).1) 0 1).re = _
    rw [hMinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      su2_entry_one_one M, su2_entry_one_zero M, su2_entry_one_one P, su2_entry_one_zero P,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring_nf
    rw [hM_re]
    ring
  · change su2Im 2 (M * P * M⁻¹) = su2RodAd M (su2ImVec P) 2
    unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross
    dsimp only
    rw [su2Im_two_eq_entry (M * P * M⁻¹), su2Re_eq_entry M,
      su2Im_zero_eq_entry M, su2Im_one_eq_entry M, su2Im_two_eq_entry M,
      su2Im_zero_eq_entry P, su2Im_one_eq_entry P, su2Im_two_eq_entry P]
    change ((M.1 * P.1 * (M⁻¹).1) 0 1).im = _
    rw [hMinv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      su2_entry_one_one M, su2_entry_one_zero M, su2_entry_one_one P, su2_entry_one_zero P,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring_nf
    rw [hM_re]
    ring

@[simp] theorem su2ImVec_inv (M : SUN 2) : su2ImVec M⁻¹ = vecNeg (su2ImVec M) := by
  funext c; simp [su2ImVec, vecNeg]

@[simp] theorem su2RodAd_one (v : Fin 3 → ℝ) : su2RodAd (1 : SUN 2) v = v := by
  have hRe : su2Re (1 : SUN 2) = 1 := by unfold su2Re; simp
  have hIm : ∀ k, su2Im k (1 : SUN 2) = 0 := fun k => by
    fin_cases k <;> simp [su2Im, su2Gen]
  funext c
  fin_cases c <;> {
    simp only [Fin.isValue, su2RodAd, rodriguesAd, su2ImVec, hRe, hIm, vecDot, vecCross]
    ring
  }

theorem su2RodAd_neg (M : SUN 2) (v : Fin 3 → ℝ) : su2RodAd M (vecNeg v) = vecNeg (su2RodAd M v) := by
  funext c
  fin_cases c <;> {
    simp only [Fin.isValue, su2RodAd, rodriguesAd, vecNeg, vecDot, vecCross]
    ring
  }

theorem su2RodAd_sub (M : SUN 2) (u v : Fin 3 → ℝ) :
    su2RodAd M (vecSub u v) = vecSub (su2RodAd M u) (su2RodAd M v) := by
  funext c
  fin_cases c <;> {
    simp only [Fin.isValue, su2RodAd, rodriguesAd, vecSub, vecDot, vecCross]
    ring
  }

theorem su2RodAd_dot (M : SUN 2) (u v : Fin 3 → ℝ) :
    vecDot (su2RodAd M u) (su2RodAd M v) = vecDot u v := by
  have hs := su2_sphere_vecDot M
  unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross
  dsimp only
  ring_nf
  rw [hs]
  ring

theorem su2RodAd_cross (M : SUN 2) (u v : Fin 3 → ℝ) :
    su2RodAd M (vecCross u v) = vecCross (su2RodAd M u) (su2RodAd M v) := by
  have hs := su2_sphere_vecDot M
  funext c
  fin_cases c
  · change su2RodAd M (vecCross u v) 0 = vecCross (su2RodAd M u) (su2RodAd M v) 0
    unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross; dsimp only; ring_nf; rw [hs]; ring
  · change su2RodAd M (vecCross u v) 1 = vecCross (su2RodAd M u) (su2RodAd M v) 1
    unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross; dsimp only; ring_nf; rw [hs]; ring
  · change su2RodAd M (vecCross u v) 2 = vecCross (su2RodAd M u) (su2RodAd M v) 2
    unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross; dsimp only; ring_nf; rw [hs]; ring

theorem su2RodAd_det (M : SUN 2) (u v w : Fin 3 → ℝ) :
    vecDet (su2RodAd M u) (su2RodAd M v) (su2RodAd M w) = vecDet u v w := by
  unfold vecDet
  rw [← su2RodAd_cross, su2RodAd_dot]

theorem su2RodAd_inv_eq_rodrigues (M : SUN 2) (v : Fin 3 → ℝ) :
    su2RodAd M⁻¹ v = rodriguesAd (su2Re M) (vecNeg (su2ImVec M)) v := by
  unfold su2RodAd
  rw [su2Re_inv, su2ImVec_inv]

theorem su2RodAd_inv_apply (M : SUN 2) (v : Fin 3 → ℝ) :
    su2RodAd M⁻¹ (su2RodAd M v) = v := by
  have hs := su2_sphere_vecDot M
  funext c
  fin_cases c
  · change su2RodAd M⁻¹ (su2RodAd M v) 0 = v 0
    rw [su2RodAd_inv_eq_rodrigues]
    unfold su2RodAd rodriguesAd su2ImVec vecNeg vecDot vecCross; dsimp only; ring_nf; rw [hs]; ring
  · change su2RodAd M⁻¹ (su2RodAd M v) 1 = v 1
    rw [su2RodAd_inv_eq_rodrigues]
    unfold su2RodAd rodriguesAd su2ImVec vecNeg vecDot vecCross; dsimp only; ring_nf; rw [hs]; ring
  · change su2RodAd M⁻¹ (su2RodAd M v) 2 = v 2
    rw [su2RodAd_inv_eq_rodrigues]
    unfold su2RodAd rodriguesAd su2ImVec vecNeg vecDot vecCross; dsimp only; ring_nf; rw [hs]; ring

theorem su2RodAd_apply_inv (M : SUN 2) (v : Fin 3 → ℝ) :
    su2RodAd M (su2RodAd M⁻¹ v) = v := by
  simpa using su2RodAd_inv_apply M⁻¹ v

theorem su2RodAd_mul (M₁ M₂ : SUN 2) (v : Fin 3 → ℝ) :
    su2RodAd (M₁ * M₂) v = su2RodAd M₁ (su2RodAd M₂ v) := by
  have hbasis : ∀ c : Fin 3, su2ImVec (su2RotSUN c (Real.pi / 2)) =
      fun k => if k = c then 1 else 0 := by
    intro c
    funext k
    fin_cases c <;> fin_cases k <;>
      simp [su2ImVec, su2Im, su2RotSUN, su2RotMat, su2Gen, Matrix.trace_fin_two]
  have hlin : ∀ (M : SUN 2) (u : Fin 3 → ℝ),
      su2RodAd M u = fun k =>
        u 0 * su2RodAd M (su2ImVec (su2RotSUN 0 (Real.pi / 2))) k +
        u 1 * su2RodAd M (su2ImVec (su2RotSUN 1 (Real.pi / 2))) k +
        u 2 * su2RodAd M (su2ImVec (su2RotSUN 2 (Real.pi / 2))) k := by
    intro M u
    rw [hbasis 0, hbasis 1, hbasis 2]
    funext k
    fin_cases k <;> {
      simp only [Fin.isValue, su2RodAd, rodriguesAd, vecDot, vecCross]
      simp
      ring
    }
  have hgen : ∀ c : Fin 3,
      su2RodAd (M₁ * M₂) (su2ImVec (su2RotSUN c (Real.pi / 2))) =
        su2RodAd M₁ (su2RodAd M₂ (su2ImVec (su2RotSUN c (Real.pi / 2)))) := by
    intro c
    let P := su2RotSUN c (Real.pi / 2)
    change su2RodAd (M₁ * M₂) (su2ImVec P) = su2RodAd M₁ (su2RodAd M₂ (su2ImVec P))
    rw [← su2ImVec_conj_eq_su2RodAd, ← su2ImVec_conj_eq_su2RodAd, ← su2ImVec_conj_eq_su2RodAd]
    congr 1
    group
  rw [hlin (M₁ * M₂) v, hgen 0, hgen 1, hgen 2]
  conv_rhs => rw [hlin M₂ v]
  let w0 := su2RodAd M₂ (su2ImVec (su2RotSUN 0 (Real.pi / 2)))
  let w1 := su2RodAd M₂ (su2ImVec (su2RotSUN 1 (Real.pi / 2)))
  let w2 := su2RodAd M₂ (su2ImVec (su2RotSUN 2 (Real.pi / 2)))
  change (fun k => v 0 * su2RodAd M₁ w0 k + v 1 * su2RodAd M₁ w1 k + v 2 * su2RodAd M₁ w2 k) =
    su2RodAd M₁ (fun k => v 0 * w0 k + v 1 * w1 k + v 2 * w2 k)
  funext k
  fin_cases k <;> {
    simp only [Fin.isValue, su2RodAd, rodriguesAd, vecDot, vecCross]
    ring
  }

/-! ### 2. Exact 4-Corner Square Rodrigues Elimination Identity -/

private theorem vecCross_neg_left (C u : Fin 3 → ℝ) :
    vecCross (vecNeg C) u = vecNeg (vecCross C u) := by
  funext c; fin_cases c <;> { simp only [Fin.isValue, vecCross, vecNeg]; ring }

private theorem vecDot_neg_neg (u v : Fin 3 → ℝ) :
    vecDot (vecNeg u) (vecNeg v) = vecDot u v := by
  dsimp [vecDot, vecNeg]; ring

private theorem su2RodAd_self (P₀ : SUN 2) :
    su2RodAd P₀ (su2ImVec P₀) = su2ImVec P₀ := by
  funext c
  fin_cases c <;> [change _ 0 = _ 0; change _ 1 = _ 1; change _ 2 = _ 2] <;> {
    unfold su2RodAd rodriguesAd su2ImVec vecDot vecCross
    dsimp only
    ring
  }

/-- Reduced 4-corner `(c, a)`-square polynomial identity at base `(0, 0)`:
`(1 + c_C²) ∑ ΔA · ΔB = 4 (1 + c_C²) ∑ A · B + 4 c_C ∑ det(A, B, C) - ∑ (C × ΔA)·(C × ΔB)`. -/
theorem caSquare_reduced_polynomial (P₀ : SUN 2) (A₀ A₁ B₀ B₁ : Fin 3 → ℝ) :
    let cC := su2Re P₀
    let C₀ := su2ImVec P₀
    let Av : Fin 4 → Fin 3 → ℝ
      | 0 => A₀ | 1 => A₁ | 2 => vecNeg A₀ | 3 => vecNeg (su2RodAd P₀⁻¹ A₁)
    let At : Fin 4 → Fin 3 → ℝ
      | 0 => A₁ | 1 => A₀ | 2 => vecNeg (su2RodAd P₀⁻¹ A₁) | 3 => vecNeg A₀
    let Bv : Fin 4 → Fin 3 → ℝ
      | 0 => B₀ | 1 => vecNeg B₀ | 2 => B₁ | 3 => vecNeg B₁
    let Bt : Fin 4 → Fin 3 → ℝ
      | 0 => B₁ | 1 => vecNeg (su2RodAd P₀ B₁) | 2 => B₀ | 3 => vecNeg (su2RodAd P₀⁻¹ B₀)
    let Cv : Fin 4 → Fin 3 → ℝ
      | 0 => C₀ | 1 => vecNeg C₀ | 2 => vecNeg C₀ | 3 => C₀
    (1 + cC ^ 2) * (∑ s : Fin 4, vecDot (vecSub (At s) (Av s)) (vecSub (Bt s) (Bv s))) =
      4 * (1 + cC ^ 2) * (∑ s : Fin 4, vecDot (Av s) (Bv s)) +
        4 * cC * (∑ s : Fin 4, vecDet (Av s) (Bv s) (Cv s)) -
        (∑ s : Fin 4, vecDot (vecCross (Cv s) (vecSub (At s) (Av s)))
          (vecCross (Cv s) (vecSub (Bt s) (Bv s)))) := by
  intro cC C₀ Av At Bv Bt Cv
  -- Apply `su2RodAd P₀` at corner 3 (`s = 3`) so `P₀` never appears quadratically in `A₁ · B₀`!
  have h3_dAdB : vecDot (vecSub (At 3) (Av 3)) (vecSub (Bt 3) (Bv 3)) =
      vecDot (vecSub (vecNeg (su2RodAd P₀ A₀)) (vecNeg A₁))
        (vecSub (vecNeg B₀) (vecNeg (su2RodAd P₀ B₁))) := by
    rw [← su2RodAd_dot P₀ (vecSub (At 3) (Av 3)) (vecSub (Bt 3) (Bv 3))]
    dsimp [At, Av, Bt, Bv]
    rw [su2RodAd_sub, su2RodAd_sub, su2RodAd_neg, su2RodAd_neg, su2RodAd_neg, su2RodAd_neg,
      su2RodAd_apply_inv, su2RodAd_apply_inv]
  have h3_AB : vecDot (Av 3) (Bv 3) = vecDot (vecNeg A₁) (vecNeg (su2RodAd P₀ B₁)) := by
    rw [← su2RodAd_dot P₀ (Av 3) (Bv 3)]
    dsimp [Av, Bv]
    rw [su2RodAd_neg, su2RodAd_neg, su2RodAd_apply_inv]
  have h3_det : vecDet (Av 3) (Bv 3) (Cv 3) =
      vecDet (vecNeg A₁) (vecNeg (su2RodAd P₀ B₁)) C₀ := by
    rw [← su2RodAd_det P₀ (Av 3) (Bv 3) (Cv 3)]
    dsimp [Av, Bv, Cv, C₀]
    rw [su2RodAd_neg, su2RodAd_neg, su2RodAd_apply_inv, su2RodAd_self]
  have h3_cross : vecDot (vecCross (Cv 3) (vecSub (At 3) (Av 3)))
      (vecCross (Cv 3) (vecSub (Bt 3) (Bv 3))) =
      vecDot (vecCross C₀ (vecSub (vecNeg (su2RodAd P₀ A₀)) (vecNeg A₁)))
        (vecCross C₀ (vecSub (vecNeg B₀) (vecNeg (su2RodAd P₀ B₁)))) := by
    rw [← su2RodAd_dot P₀ (vecCross (Cv 3) _) (vecCross (Cv 3) _),
      su2RodAd_cross, su2RodAd_cross]
    dsimp [At, Av, Bt, Bv, Cv, C₀]
    rw [su2RodAd_sub, su2RodAd_sub, su2RodAd_neg, su2RodAd_neg, su2RodAd_neg, su2RodAd_neg,
      su2RodAd_apply_inv, su2RodAd_apply_inv, su2RodAd_self]
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    h3_dAdB, h3_AB, h3_det, h3_cross]
  have hs0 : cC ^ 2 + vecDot C₀ C₀ - 1 = 0 := by
    dsimp [cC, C₀, su2ImVec, vecDot]
    linarith [su2_sphere_vecDot P₀]
  let Q : ℝ := -2 * (
    vecDot (vecCross C₀ A₀) (vecCross C₀ B₀) - cC * vecDet A₀ B₀ C₀ -
    vecDot (vecCross C₀ A₁) (vecCross C₀ B₀) - cC * vecDet A₁ B₀ C₀ +
    3 * vecDot (vecCross C₀ A₁) (vecCross C₀ B₁) - cC * vecDet A₁ B₁ C₀ +
    (2 * (cC ^ 2 + vecDot C₀ C₀) + 1) * vecDot (vecCross C₀ A₀) (vecCross C₀ B₁) -
      cC * vecDet A₀ B₁ C₀)
  dsimp only [Av, At, Bv, Bt, Cv]
  simp_rw [su2RodAd_inv_eq_rodrigues]
  suffices hdiff :
      ((1 + cC ^ 2) *
        (vecDot (vecSub A₁ A₀) (vecSub B₁ B₀) +
          vecDot (vecSub A₀ A₁) (vecSub (vecNeg (su2RodAd P₀ B₁)) (vecNeg B₀)) +
          vecDot (vecSub (vecNeg (rodriguesAd (su2Re P₀) (vecNeg (su2ImVec P₀)) A₁)) (vecNeg A₀))
            (vecSub B₀ B₁) +
          vecDot (vecSub (vecNeg (su2RodAd P₀ A₀)) (vecNeg A₁))
            (vecSub (vecNeg B₀) (vecNeg (su2RodAd P₀ B₁))))) -
      (4 * (1 + cC ^ 2) *
        (vecDot A₀ B₀ + vecDot A₁ (vecNeg B₀) + vecDot (vecNeg A₀) B₁ +
          vecDot (vecNeg A₁) (vecNeg (su2RodAd P₀ B₁))) +
        4 * cC *
          (vecDet A₀ B₀ C₀ + vecDet A₁ (vecNeg B₀) (vecNeg C₀) +
            vecDet (vecNeg A₀) B₁ (vecNeg C₀) + vecDet (vecNeg A₁) (vecNeg (su2RodAd P₀ B₁)) C₀) -
        (vecDot (vecCross C₀ (vecSub A₁ A₀)) (vecCross C₀ (vecSub B₁ B₀)) +
          vecDot (vecCross (vecNeg C₀) (vecSub A₀ A₁))
            (vecCross (vecNeg C₀) (vecSub (vecNeg (su2RodAd P₀ B₁)) (vecNeg B₀))) +
          vecDot (vecCross (vecNeg C₀)
              (vecSub (vecNeg (rodriguesAd (su2Re P₀) (vecNeg (su2ImVec P₀)) A₁)) (vecNeg A₀)))
            (vecCross (vecNeg C₀) (vecSub B₀ B₁)) +
          vecDot (vecCross C₀ (vecSub (vecNeg (su2RodAd P₀ A₀)) (vecNeg A₁)))
            (vecCross C₀ (vecSub (vecNeg B₀) (vecNeg (su2RodAd P₀ B₁)))))) =
      (cC ^ 2 + vecDot C₀ C₀ - 1) * Q by
    rw [hs0, zero_mul] at hdiff
    linarith
  dsimp only [Q, cC, C₀, su2RodAd, rodriguesAd, su2ImVec, vecDet, vecDot, vecCross, vecSub, vecNeg]
  ring

/-- Abstract 4-corner `(d, a)`-square non-Abelian identity parameterized solely by the 4 square
edge transports `ua0, ua1, ud0, ud1 : SUN 2` and the 4 base plaquettes `Pab0, Pab1, Pbd0, Pbd2`. -/
private theorem abstract_four_corner_square_identity
    (ua0 ua1 ud0 ud1 Pab0 Pab1 Pbd0 Pbd2 : SUN 2) :
    let Pab : Fin 4 → SUN 2
      | 0 => Pab0
      | 1 => Pab1
      | 2 => ua0⁻¹ * Pab0⁻¹ * ua0
      | 3 => ua1⁻¹ * Pab1⁻¹ * ua1
    let Pbd : Fin 4 → SUN 2
      | 0 => Pbd0
      | 1 => ud0⁻¹ * Pbd0⁻¹ * ud0
      | 2 => Pbd2
      | 3 => ud1⁻¹ * Pbd2⁻¹ * ud1
    let P₀ : SUN 2 := ud0 * ua1 * ud1⁻¹ * ua0⁻¹
    let Pda : Fin 4 → SUN 2
      | 0 => P₀
      | 1 => ud0⁻¹ * P₀⁻¹ * ud0
      | 2 => ua0⁻¹ * P₀⁻¹ * ua0
      | 3 => (ua0 * ud1)⁻¹ * P₀ * (ua0 * ud1)
    let Ld : Fin 4 → SUN 2 | 0 => ud0 | 1 => ud0⁻¹ | 2 => ud1 | 3 => ud1⁻¹
    let La : Fin 4 → SUN 2 | 0 => ua0 | 1 => ua1 | 2 => ua0⁻¹ | 3 => ua1⁻¹
    let flipD : Fin 4 → Fin 4 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
    let flipA : Fin 4 → Fin 4 | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
    let dA := fun s => vecSub (su2RodAd (Ld s) (su2ImVec (Pab (flipD s)))) (su2ImVec (Pab s))
    let dB := fun s => vecSub (su2RodAd (La s) (su2ImVec (Pbd (flipA s)))) (su2ImVec (Pbd s))
    ∑ s : Fin 4, vecDot (su2ImVec (Pab s)) (su2ImVec (Pbd s)) =
      (1 / 4) * (∑ s : Fin 4, vecDot (dA s) (dB s)) -
        (∑ s : Fin 4, su2Re (Pda s) *
          vecDet (su2ImVec (Pab s)) (su2ImVec (Pbd s)) (su2ImVec (Pda s)) /
            (1 + (su2Re (Pda s)) ^ 2)) +
        (∑ s : Fin 4, vecDot (vecCross (su2ImVec (Pda s)) (dA s))
          (vecCross (su2ImVec (Pda s)) (dB s)) / (4 * (1 + (su2Re (Pda s)) ^ 2))) := by
  intro Pab Pbd P₀ Pda Ld La flipD flipA dA dB
  let A₀ := su2ImVec Pab0
  let A₁ := su2RodAd ud0 (su2ImVec Pab1)
  let B₀ := su2ImVec Pbd0
  let B₁ := su2RodAd ua0 (su2ImVec Pbd2)
  let C₀ := su2ImVec P₀
  let cC := su2Re P₀
  have hc_eq : ∀ s : Fin 4, su2Re (Pda s) = cC := by
    intro s; fin_cases s
    · rfl
    · change su2Re (ud0⁻¹ * P₀⁻¹ * ud0) = su2Re P₀
      have h : ud0⁻¹ * P₀⁻¹ * ud0 = ud0⁻¹ * P₀⁻¹ * (ud0⁻¹)⁻¹ := by group
      rw [h, su2Re_conj, su2Re_inv]
    · change su2Re (ua0⁻¹ * P₀⁻¹ * ua0) = su2Re P₀
      have h : ua0⁻¹ * P₀⁻¹ * ua0 = ua0⁻¹ * P₀⁻¹ * (ua0⁻¹)⁻¹ := by group
      rw [h, su2Re_conj, su2Re_inv]
    · change su2Re ((ua0 * ud1)⁻¹ * P₀ * (ua0 * ud1)) = su2Re P₀
      have h : (ua0 * ud1)⁻¹ * P₀ * (ua0 * ud1) =
          (ua0 * ud1)⁻¹ * P₀ * ((ua0 * ud1)⁻¹)⁻¹ := by group
      rw [h, su2Re_conj]
  let g : Fin 4 → SUN 2 | 0 => 1 | 1 => ud0 | 2 => ua0 | 3 => ua0 * ud1
  let Av : Fin 4 → Fin 3 → ℝ
    | 0 => A₀ | 1 => A₁ | 2 => vecNeg A₀ | 3 => vecNeg (su2RodAd P₀⁻¹ A₁)
  let At : Fin 4 → Fin 3 → ℝ
    | 0 => A₁ | 1 => A₀ | 2 => vecNeg (su2RodAd P₀⁻¹ A₁) | 3 => vecNeg A₀
  let Bv : Fin 4 → Fin 3 → ℝ
    | 0 => B₀ | 1 => vecNeg B₀ | 2 => B₁ | 3 => vecNeg B₁
  let Bt : Fin 4 → Fin 3 → ℝ
    | 0 => B₁ | 1 => vecNeg (su2RodAd P₀ B₁) | 2 => B₀ | 3 => vecNeg (su2RodAd P₀⁻¹ B₀)
  let Cv : Fin 4 → Fin 3 → ℝ
    | 0 => C₀ | 1 => vecNeg C₀ | 2 => vecNeg C₀ | 3 => C₀
  have hconj_inv : ∀ (u Q : SUN 2), su2ImVec (u⁻¹ * Q⁻¹ * u) = su2RodAd u⁻¹ (vecNeg (su2ImVec Q)) := by
    intro u Q
    have h : u⁻¹ * Q⁻¹ * u = u⁻¹ * Q⁻¹ * (u⁻¹)⁻¹ := by group
    rw [h, su2ImVec_conj_eq_su2RodAd, su2ImVec_inv]
  have hAv : ∀ s : Fin 4, su2RodAd (g s) (su2ImVec (Pab s)) = Av s := by
    intro s; fin_cases s
    · change su2RodAd 1 (su2ImVec Pab0) = A₀; exact su2RodAd_one _
    · rfl
    · change su2RodAd ua0 (su2ImVec (ua0⁻¹ * Pab0⁻¹ * ua0)) = vecNeg A₀
      rw [hconj_inv, su2RodAd_apply_inv]
    · change su2RodAd (ua0 * ud1) (su2ImVec (ua1⁻¹ * Pab1⁻¹ * ua1)) = vecNeg (su2RodAd P₀⁻¹ A₁)
      rw [hconj_inv, ← su2RodAd_mul, su2RodAd_neg]
      dsimp [A₁]
      rw [← su2RodAd_mul]
      have hgrp : (ua0 * ud1) * ua1⁻¹ = P₀⁻¹ * ud0 := by dsimp [P₀]; group
      rw [hgrp]
  have hAt : ∀ s : Fin 4, su2RodAd (g s) (su2RodAd (Ld s) (su2ImVec (Pab (flipD s)))) = At s := by
    intro s; fin_cases s
    · change su2RodAd 1 (su2RodAd ud0 (su2ImVec Pab1)) = A₁; exact su2RodAd_one _
    · change su2RodAd ud0 (su2RodAd ud0⁻¹ (su2ImVec Pab0)) = A₀; exact su2RodAd_apply_inv _ _
    · change su2RodAd ua0 (su2RodAd ud1 (su2ImVec (Pab 3))) = Av 3
      rw [← su2RodAd_mul]; exact hAv 3
    · change su2RodAd (ua0 * ud1) (su2RodAd ud1⁻¹ (su2ImVec (Pab 2))) = Av 2
      rw [← su2RodAd_mul]
      have hgrp : (ua0 * ud1) * ud1⁻¹ = ua0 := by group
      rw [hgrp]; exact hAv 2
  have hBv : ∀ s : Fin 4, su2RodAd (g s) (su2ImVec (Pbd s)) = Bv s := by
    intro s; fin_cases s
    · change su2RodAd 1 (su2ImVec Pbd0) = B₀; exact su2RodAd_one _
    · change su2RodAd ud0 (su2ImVec (ud0⁻¹ * Pbd0⁻¹ * ud0)) = vecNeg B₀
      rw [hconj_inv, su2RodAd_apply_inv]
    · rfl
    · change su2RodAd (ua0 * ud1) (su2ImVec (ud1⁻¹ * Pbd2⁻¹ * ud1)) = vecNeg B₁
      rw [hconj_inv, ← su2RodAd_mul, su2RodAd_neg]
      have hgrp : (ua0 * ud1) * ud1⁻¹ = ua0 := by group
      rw [hgrp]
  have hBt : ∀ s : Fin 4, su2RodAd (g s) (su2RodAd (La s) (su2ImVec (Pbd (flipA s)))) = Bt s := by
    intro s; fin_cases s
    · change su2RodAd 1 (su2RodAd ua0 (su2ImVec Pbd2)) = B₁; exact su2RodAd_one _
    · change su2RodAd ud0 (su2RodAd ua1 (su2ImVec (ud1⁻¹ * Pbd2⁻¹ * ud1))) = vecNeg (su2RodAd P₀ B₁)
      rw [hconj_inv, ← su2RodAd_mul, ← su2RodAd_mul, su2RodAd_neg]
      dsimp [B₁]
      rw [← su2RodAd_mul]
      have hgrp : ud0 * ua1 * ud1⁻¹ = P₀ * ua0 := by dsimp [P₀]; group
      rw [hgrp]
    · change su2RodAd ua0 (su2RodAd ua0⁻¹ (su2ImVec Pbd0)) = B₀; exact su2RodAd_apply_inv _ _
    · change su2RodAd (ua0 * ud1) (su2RodAd ua1⁻¹ (su2ImVec (ud0⁻¹ * Pbd0⁻¹ * ud0))) =
        vecNeg (su2RodAd P₀⁻¹ B₀)
      rw [hconj_inv, ← su2RodAd_mul, ← su2RodAd_mul, su2RodAd_neg]
      have hgrp : (ua0 * ud1) * ua1⁻¹ * ud0⁻¹ = P₀⁻¹ := by dsimp [P₀]; group
      rw [hgrp]
  have hCv : ∀ s : Fin 4, su2RodAd (g s) (su2ImVec (Pda s)) = Cv s := by
    intro s; fin_cases s
    · change su2RodAd 1 (su2ImVec P₀) = C₀; exact su2RodAd_one _
    · change su2RodAd ud0 (su2ImVec (ud0⁻¹ * P₀⁻¹ * ud0)) = vecNeg C₀
      rw [hconj_inv, su2RodAd_apply_inv]
    · change su2RodAd ua0 (su2ImVec (ua0⁻¹ * P₀⁻¹ * ua0)) = vecNeg C₀
      rw [hconj_inv, su2RodAd_apply_inv]
    · change su2RodAd (ua0 * ud1) (su2ImVec ((ua0 * ud1)⁻¹ * P₀ * (ua0 * ud1))) = C₀
      have h : (ua0 * ud1)⁻¹ * P₀ * (ua0 * ud1) =
          (ua0 * ud1)⁻¹ * P₀ * ((ua0 * ud1)⁻¹)⁻¹ := by group
      rw [h, su2ImVec_conj_eq_su2RodAd, su2RodAd_apply_inv]
  have hdA : ∀ s : Fin 4, su2RodAd (g s) (dA s) = vecSub (At s) (Av s) := fun s => by
    dsimp [dA]; rw [su2RodAd_sub, hAt s, hAv s]
  have hdB : ∀ s : Fin 4, su2RodAd (g s) (dB s) = vecSub (Bt s) (Bv s) := fun s => by
    dsimp [dB]; rw [su2RodAd_sub, hBt s, hBv s]
  have h1 : ∀ s : Fin 4, vecDot (su2ImVec (Pab s)) (su2ImVec (Pbd s)) = vecDot (Av s) (Bv s) :=
    fun s => by rw [← su2RodAd_dot (g s), hAv s, hBv s]
  have h2 : ∀ s : Fin 4, vecDot (dA s) (dB s) =
      vecDot (vecSub (At s) (Av s)) (vecSub (Bt s) (Bv s)) :=
    fun s => by rw [← su2RodAd_dot (g s), hdA s, hdB s]
  have h3 : ∀ s : Fin 4,
      vecDet (su2ImVec (Pab s)) (su2ImVec (Pbd s)) (su2ImVec (Pda s)) =
        vecDet (Av s) (Bv s) (Cv s) :=
    fun s => by rw [← su2RodAd_det (g s), hAv s, hBv s, hCv s]
  have h4 : ∀ s : Fin 4,
      vecDot (vecCross (su2ImVec (Pda s)) (dA s)) (vecCross (su2ImVec (Pda s)) (dB s)) =
        vecDot (vecCross (Cv s) (vecSub (At s) (Av s)))
          (vecCross (Cv s) (vecSub (Bt s) (Bv s))) := fun s => by
    rw [← su2RodAd_dot (g s), su2RodAd_cross, su2RodAd_cross, hCv s, hdA s, hdB s]
  simp_rw [hc_eq, h1, h2, h3, h4, ← Finset.sum_div, ← Finset.mul_sum]
  have hpos : (1 + cC ^ 2 : ℝ) ≠ 0 := by positivity
  have hpoly := caSquare_reduced_polynomial P₀ A₀ A₁ B₀ B₁
  dsimp only [cC, C₀, A₀, A₁, B₀, B₁, Av, At, Bv, Bt, Cv] at hpoly ⊢
  field_simp [hpos]
  linarith

/-! ### 3. Exact 8-Corner Elementary 3-Cube Non-Abelian Weitzenböck Identity on `ℤ⁴` -/

/-- Corner site `x₀ + i₀ e_μ + i₁ e_ν + i₂ e_ρ` of a 3-cube `(x₀, μ, ν, ρ)` on `ℤ⁴`. -/
def cube3CornerSite (x₀ : SiteZ4) (μ ν ρ : Fin 4) (ε : Fin 2 × Fin 2 × Fin 2) : SiteZ4 :=
  fun α => x₀ α +
    (if α = μ then (ε.1.1 : ℤ) else 0) +
    (if α = ν then (ε.2.1.1 : ℤ) else 0) +
    (if α = ρ then (ε.2.2.1 : ℤ) else 0)

/-- Toggle `0 ↔ 1` on `Fin 2`. -/
def flipBit2 : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

@[simp] theorem flipBit2_involutive (b : Fin 2) : flipBit2 (flipBit2 b) = b := by
  fin_cases b <;> rfl

/-- Flip the `a`-th coordinate bit (`a ∈ Fin 3`) of a 3-cube corner `ε : Fin 2 × Fin 2 × Fin 2`. -/
def flipCorner3 : Fin 3 → (Fin 2 × Fin 2 × Fin 2) → (Fin 2 × Fin 2 × Fin 2)
  | 0, (b₀, b₁, b₂) => (flipBit2 b₀, b₁, b₂)
  | 1, (b₀, b₁, b₂) => (b₀, flipBit2 b₁, b₂)
  | 2, (b₀, b₁, b₂) => (b₀, b₁, flipBit2 b₂)

@[simp] theorem flipCorner3_involutive (a : Fin 3) (ε : Fin 2 × Fin 2 × Fin 2) :
    flipCorner3 a (flipCorner3 a ε) = ε := by
  rcases ε with ⟨b₀, b₁, b₂⟩
  fin_cases a <;> simp [flipCorner3]

theorem flipCorner3_comm (a b : Fin 3) (ε : Fin 2 × Fin 2 × Fin 2) :
    flipCorner3 a (flipCorner3 b ε) = flipCorner3 b (flipCorner3 a ε) := by
  rcases ε with ⟨b₀, b₁, b₂⟩
  fin_cases a <;> fin_cases b <;> rfl

/-- Axis selector `0 ↦ μ, 1 ↦ ν, 2 ↦ ρ` on a 3-cube `(x₀, μ, ν, ρ)`. -/
def cube3Axis (μ ν ρ : Fin 4) : Fin 3 → Fin 4
  | 0 => μ
  | 1 => ν
  | 2 => ρ

/-- Bit selector `0 ↦ ε.1, 1 ↦ ε.2.1, 2 ↦ ε.2.2` on `Fin 2 × Fin 2 × Fin 2`. -/
def corner3Bit (ε : Fin 2 × Fin 2 × Fin 2) : Fin 3 → Fin 2
  | 0 => ε.1
  | 1 => ε.2.1
  | 2 => ε.2.2

/-- Inward-pointing edge transport along local axis `a ∈ Fin 3` from corner `ε` to `flipCorner3 a ε`. -/
def cube3InwardLink {G : Type*} [Group G] (U : LinkField G) (x₀ : SiteZ4) (μ ν ρ : Fin 4)
    (ε : Fin 2 × Fin 2 × Fin 2) (a : Fin 3) : G :=
  if corner3Bit ε a = 0 then
    U (cube3CornerSite x₀ μ ν ρ ε, cube3Axis μ ν ρ a)
  else
    (U (cube3CornerSite x₀ μ ν ρ (flipCorner3 a ε), cube3Axis μ ν ρ a))⁻¹

theorem cube3InwardLink_flip {G : Type*} [Group G] (U : LinkField G) (x₀ : SiteZ4)
    (μ ν ρ : Fin 4) (ε : Fin 2 × Fin 2 × Fin 2) (a : Fin 3) :
    cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε) a =
      (cube3InwardLink U x₀ μ ν ρ ε a)⁻¹ := by
  rcases ε with ⟨b₀, b₁, b₂⟩
  fin_cases a <;> [fin_cases b₀; fin_cases b₁; fin_cases b₂] <;>
    simp [cube3InwardLink, flipCorner3, corner3Bit, flipBit2]

/-- Inward plaquette holonomy based at corner `ε` taking inward local ray `a` then `b`. -/
def cube3InwardPlaq {G : Type*} [Group G] (U : LinkField G) (x₀ : SiteZ4) (μ ν ρ : Fin 4)
    (ε : Fin 2 × Fin 2 × Fin 2) (a b : Fin 3) : G :=
  cube3InwardLink U x₀ μ ν ρ ε a *
    cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε) b *
    (cube3InwardLink U x₀ μ ν ρ (flipCorner3 b ε) a)⁻¹ *
    (cube3InwardLink U x₀ μ ν ρ ε b)⁻¹

theorem cube3InwardPlaq_flip_first {G : Type*} [Group G] (U : LinkField G) (x₀ : SiteZ4)
    (μ ν ρ : Fin 4) (ε : Fin 2 × Fin 2 × Fin 2) (a b : Fin 3) :
    cube3InwardPlaq U x₀ μ ν ρ (flipCorner3 a ε) a b =
      (cube3InwardLink U x₀ μ ν ρ ε a)⁻¹ *
        (cube3InwardPlaq U x₀ μ ν ρ ε a b)⁻¹ *
        cube3InwardLink U x₀ μ ν ρ ε a := by
  unfold cube3InwardPlaq
  rw [flipCorner3_involutive, flipCorner3_comm b a ε,
    cube3InwardLink_flip U x₀ μ ν ρ ε a,
    cube3InwardLink_flip U x₀ μ ν ρ (flipCorner3 b ε) a]
  group

theorem cube3InwardPlaq_flip_second {G : Type*} [Group G] (U : LinkField G) (x₀ : SiteZ4)
    (μ ν ρ : Fin 4) (ε : Fin 2 × Fin 2 × Fin 2) (a b : Fin 3) :
    cube3InwardPlaq U x₀ μ ν ρ (flipCorner3 b ε) a b =
      (cube3InwardLink U x₀ μ ν ρ ε b)⁻¹ *
        (cube3InwardPlaq U x₀ μ ν ρ ε a b)⁻¹ *
        cube3InwardLink U x₀ μ ν ρ ε b := by
  unfold cube3InwardPlaq
  rw [flipCorner3_involutive, flipCorner3_comm a b ε,
    cube3InwardLink_flip U x₀ μ ν ρ ε b,
    cube3InwardLink_flip U x₀ μ ν ρ (flipCorner3 a ε) b]
  group

theorem cube3InwardPlaq_flip_both {G : Type*} [Group G] (U : LinkField G) (x₀ : SiteZ4)
    (μ ν ρ : Fin 4) (ε : Fin 2 × Fin 2 × Fin 2) (a b : Fin 3) :
    cube3InwardPlaq U x₀ μ ν ρ (flipCorner3 b (flipCorner3 a ε)) a b =
      (cube3InwardLink U x₀ μ ν ρ ε a * cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε) b)⁻¹ *
        cube3InwardPlaq U x₀ μ ν ρ ε a b *
        (cube3InwardLink U x₀ μ ν ρ ε a * cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε) b) := by
  have hf1 : cube3InwardLink U x₀ μ ν ρ (flipCorner3 b (flipCorner3 a ε)) a =
      (cube3InwardLink U x₀ μ ν ρ (flipCorner3 b ε) a)⁻¹ := by
    rw [flipCorner3_comm b a ε, cube3InwardLink_flip]
  have hf2 : cube3InwardLink U x₀ μ ν ρ (flipCorner3 a (flipCorner3 b (flipCorner3 a ε))) b =
      (cube3InwardLink U x₀ μ ν ρ ε b)⁻¹ := by
    rw [flipCorner3_comm a b (flipCorner3 a ε), flipCorner3_involutive, cube3InwardLink_flip]
  have hf3 : cube3InwardLink U x₀ μ ν ρ (flipCorner3 b (flipCorner3 b (flipCorner3 a ε))) a =
      (cube3InwardLink U x₀ μ ν ρ ε a)⁻¹ := by
    rw [flipCorner3_involutive, cube3InwardLink_flip]
  have hf4 : cube3InwardLink U x₀ μ ν ρ (flipCorner3 b (flipCorner3 a ε)) b =
      (cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε) b)⁻¹ :=
    cube3InwardLink_flip U x₀ μ ν ρ (flipCorner3 a ε) b
  unfold cube3InwardPlaq
  rw [hf1, hf2, hf3, hf4]
  group

/-- Parallel-transported transverse difference `ΔF_{a,b}(ε) = Ad(L(ε, d)) F_{a,b}(flip_d ε) - F_{a,b}(ε)`
across inward transverse axis `d` on the 3-cube `(x₀, μ, ν, ρ)`. -/
noncomputable def cube3TransDelta (U : LinkField (SUN 2)) (x₀ : SiteZ4) (μ ν ρ : Fin 4)
    (ε : Fin 2 × Fin 2 × Fin 2) (a b d : Fin 3) : Fin 3 → ℝ :=
  vecSub
    (su2RodAd (cube3InwardLink U x₀ μ ν ρ ε d)
      (su2ImVec (cube3InwardPlaq U x₀ μ ν ρ (flipCorner3 d ε) a b)))
    (su2ImVec (cube3InwardPlaq U x₀ μ ν ρ ε a b))

/-- Exact 4-corner `(d, a)`-square identity on a 3-cube `(x₀, μ, ν, ρ)`. -/
theorem cube3_four_corner_square_identity (U : LinkField (SUN 2)) (x₀ : SiteZ4) (μ ν ρ : Fin 4)
    (ε₀ : Fin 2 × Fin 2 × Fin 2) (a b d : Fin 3) :
    let crn : Fin 4 → Fin 2 × Fin 2 × Fin 2
      | 0 => ε₀
      | 1 => flipCorner3 d ε₀
      | 2 => flipCorner3 a ε₀
      | 3 => flipCorner3 d (flipCorner3 a ε₀)
    let P_ab := fun s => cube3InwardPlaq U x₀ μ ν ρ (crn s) a b
    let P_bd := fun s => cube3InwardPlaq U x₀ μ ν ρ (crn s) b d
    let P_da := fun s => cube3InwardPlaq U x₀ μ ν ρ (crn s) d a
    let dA := fun s => cube3TransDelta U x₀ μ ν ρ (crn s) a b d
    let dB := fun s => cube3TransDelta U x₀ μ ν ρ (crn s) b d a
    ∑ s : Fin 4, vecDot (su2ImVec (P_ab s)) (su2ImVec (P_bd s)) =
      (1 / 4) * (∑ s : Fin 4, vecDot (dA s) (dB s)) -
        (∑ s : Fin 4, su2Re (P_da s) *
          vecDet (su2ImVec (P_ab s)) (su2ImVec (P_bd s)) (su2ImVec (P_da s)) /
            (1 + (su2Re (P_da s)) ^ 2)) +
        (∑ s : Fin 4, vecDot (vecCross (su2ImVec (P_da s)) (dA s))
          (vecCross (su2ImVec (P_da s)) (dB s)) / (4 * (1 + (su2Re (P_da s)) ^ 2))) := by
  intro crn P_ab P_bd P_da dA dB
  have habs := abstract_four_corner_square_identity
    (cube3InwardLink U x₀ μ ν ρ ε₀ a)
    (cube3InwardLink U x₀ μ ν ρ (flipCorner3 d ε₀) a)
    (cube3InwardLink U x₀ μ ν ρ ε₀ d)
    (cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε₀) d)
    (cube3InwardPlaq U x₀ μ ν ρ ε₀ a b)
    (cube3InwardPlaq U x₀ μ ν ρ (flipCorner3 d ε₀) a b)
    (cube3InwardPlaq U x₀ μ ν ρ ε₀ b d)
    (cube3InwardPlaq U x₀ μ ν ρ (flipCorner3 a ε₀) b d)
  -- Match each of the 4 corners `s ∈ Fin 4` between `cube3` and `abstract`:
  have hP0 : cube3InwardPlaq U x₀ μ ν ρ ε₀ d a =
      cube3InwardLink U x₀ μ ν ρ ε₀ d *
        cube3InwardLink U x₀ μ ν ρ (flipCorner3 d ε₀) a *
        (cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε₀) d)⁻¹ *
        (cube3InwardLink U x₀ μ ν ρ ε₀ a)⁻¹ := rfl
  have hPab2 := cube3InwardPlaq_flip_first U x₀ μ ν ρ ε₀ a b
  have hPab3 := cube3InwardPlaq_flip_first U x₀ μ ν ρ (flipCorner3 d ε₀) a b
  rw [flipCorner3_comm a d ε₀] at hPab3
  have hPbd1 := cube3InwardPlaq_flip_second U x₀ μ ν ρ ε₀ b d
  have hPbd3 := cube3InwardPlaq_flip_second U x₀ μ ν ρ (flipCorner3 a ε₀) b d
  have hPda1 := cube3InwardPlaq_flip_first U x₀ μ ν ρ ε₀ d a
  have hPda2 := cube3InwardPlaq_flip_second U x₀ μ ν ρ ε₀ d a
  have hPda3 := cube3InwardPlaq_flip_both U x₀ μ ν ρ ε₀ d a
  rw [flipCorner3_comm a d ε₀] at hPda3
  have hPda3' : cube3InwardPlaq U x₀ μ ν ρ (flipCorner3 d (flipCorner3 a ε₀)) d a =
      (cube3InwardLink U x₀ μ ν ρ ε₀ a *
        cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε₀) d)⁻¹ *
        cube3InwardPlaq U x₀ μ ν ρ ε₀ d a *
        (cube3InwardLink U x₀ μ ν ρ ε₀ a *
          cube3InwardLink U x₀ μ ν ρ (flipCorner3 a ε₀) d) := by
    rw [hPda3, hP0]
    group
  have hLd1 := cube3InwardLink_flip U x₀ μ ν ρ ε₀ d
  have hLd3 := cube3InwardLink_flip U x₀ μ ν ρ (flipCorner3 a ε₀) d
  have hLa2 := cube3InwardLink_flip U x₀ μ ν ρ ε₀ a
  have hLa3 := cube3InwardLink_flip U x₀ μ ν ρ (flipCorner3 d ε₀) a
  rw [flipCorner3_comm a d ε₀] at hLa3
  have hfl_d1 := flipCorner3_involutive d ε₀
  have hfl_d3 := flipCorner3_involutive d (flipCorner3 a ε₀)
  have hfl_a1 := flipCorner3_comm a d ε₀
  have hfl_a2 := flipCorner3_involutive a ε₀
  have hfl_a3 : flipCorner3 a (flipCorner3 d (flipCorner3 a ε₀)) = flipCorner3 d ε₀ := by
    rw [flipCorner3_comm a d, flipCorner3_involutive]
  dsimp only at habs
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four] at habs ⊢
  dsimp only [P_ab, P_bd, P_da, dA, dB, crn, cube3TransDelta]
  rw [hfl_d1, hfl_d3, hfl_a1, hfl_a2, hfl_a3,
    hLd1, hLd3, hLa2, hLa3, hPab2, hPab3, hPbd1, hPbd3, hPda1, hPda2, hPda3']
  exact habs

/-- **Exact 8-Corner Non-Abelian 3-Cube Weitzenböck Identity on `ℤ⁴` (`003036Z` Eq. (2))**:
For every `SU(2)` link configuration `U` and every 3-cube `(x₀, μ, ν, ρ)` on `ℤ⁴`, summing over
all 8 corners `ε ∈ (Fin 2)³` with inward-oriented faces `A = F₀₁, B = F₁₂, C = F₂₀` and
transverse covariant differences `ΔA, ΔB, ΔC` (`ΔΣ = ΔA + ΔB + ΔC`) gives the exact identity
without small-plaquette or stationarity assumptions. -/
theorem cube3_weitzenbock_identity (U : LinkField (SUN 2)) (x₀ : SiteZ4) (μ ν ρ : Fin 4) :
    let A := fun ε => su2ImVec (cube3InwardPlaq U x₀ μ ν ρ ε 0 1)
    let B := fun ε => su2ImVec (cube3InwardPlaq U x₀ μ ν ρ ε 1 2)
    let C := fun ε => su2ImVec (cube3InwardPlaq U x₀ μ ν ρ ε 2 0)
    let cA := fun ε => su2Re (cube3InwardPlaq U x₀ μ ν ρ ε 0 1)
    let cB := fun ε => su2Re (cube3InwardPlaq U x₀ μ ν ρ ε 1 2)
    let cC := fun ε => su2Re (cube3InwardPlaq U x₀ μ ν ρ ε 2 0)
    let dA := fun ε => cube3TransDelta U x₀ μ ν ρ ε 0 1 2
    let dB := fun ε => cube3TransDelta U x₀ μ ν ρ ε 1 2 0
    let dC := fun ε => cube3TransDelta U x₀ μ ν ρ ε 2 0 1
    let dSig := fun ε => vecAdd (vecAdd (dA ε) (dB ε)) (dC ε)
    (∑ ε : Fin 2 × Fin 2 × Fin 2, (vecDot (A ε) (B ε) + vecDot (B ε) (C ε) + vecDot (C ε) (A ε))) +
      (1 / 8) * (∑ ε : Fin 2 × Fin 2 × Fin 2,
        (vecDot (dA ε) (dA ε) + vecDot (dB ε) (dB ε) + vecDot (dC ε) (dC ε))) =
    (1 / 8) * (∑ ε : Fin 2 × Fin 2 × Fin 2, vecDot (dSig ε) (dSig ε)) +
      (∑ ε : Fin 2 × Fin 2 × Fin 2,
        (-cC ε * vecDet (A ε) (B ε) (C ε) / (1 + (cC ε) ^ 2) -
         cA ε * vecDet (A ε) (B ε) (C ε) / (1 + (cA ε) ^ 2) -
         cB ε * vecDet (A ε) (B ε) (C ε) / (1 + (cB ε) ^ 2))) +
      (∑ ε : Fin 2 × Fin 2 × Fin 2,
        (vecDot (vecCross (C ε) (dA ε)) (vecCross (C ε) (dB ε)) / (4 * (1 + (cC ε) ^ 2)) +
         vecDot (vecCross (A ε) (dB ε)) (vecCross (A ε) (dC ε)) / (4 * (1 + (cA ε) ^ 2)) +
         vecDot (vecCross (B ε) (dC ε)) (vecCross (B ε) (dA ε)) / (4 * (1 + (cB ε) ^ 2)))) := by
  intro A B C cA cB cC dA dB dC dSig
  have hsq_C0 := cube3_four_corner_square_identity U x₀ μ ν ρ (0, 0, 0) 0 1 2
  have hsq_C1 := cube3_four_corner_square_identity U x₀ μ ν ρ (0, 1, 0) 0 1 2
  have hsq_A0 := cube3_four_corner_square_identity U x₀ μ ν ρ (0, 0, 0) 1 2 0
  have hsq_A1 := cube3_four_corner_square_identity U x₀ μ ν ρ (0, 0, 1) 1 2 0
  have hsq_B0 := cube3_four_corner_square_identity U x₀ μ ν ρ (0, 0, 0) 2 0 1
  have hsq_B1 := cube3_four_corner_square_identity U x₀ μ ν ρ (1, 0, 0) 2 0 1
  dsimp only at hsq_C0 hsq_C1 hsq_A0 hsq_A1 hsq_B0 hsq_B1
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four] at hsq_C0 hsq_C1 hsq_A0 hsq_A1 hsq_B0 hsq_B1
  dsimp only [flipCorner3, flipBit2] at hsq_C0 hsq_C1 hsq_A0 hsq_A1 hsq_B0 hsq_B1
  simp_rw [vecDet_cyc1] at hsq_A0 hsq_A1
  simp_rw [vecDet_cyc2] at hsq_B0 hsq_B1
  have hnorm_dSig : ∀ ε : Fin 2 × Fin 2 × Fin 2,
      vecDot (dSig ε) (dSig ε) =
        (vecDot (dA ε) (dA ε) + vecDot (dB ε) (dB ε) + vecDot (dC ε) (dC ε)) +
          2 * (vecDot (dA ε) (dB ε) + vecDot (dB ε) (dC ε) + vecDot (dC ε) (dA ε)) := fun ε => by
    dsimp [dSig, vecAdd, vecDot]; ring
  simp_rw [hnorm_dSig, Fintype.sum_prod_type, Fin.sum_univ_two]
  dsimp only [A, B, C, cA, cB, cC, dA, dB, dC]
  linear_combination hsq_C0 + hsq_C1 + hsq_A0 + hsq_A1 + hsq_B0 + hsq_B1

end TruthMines.Results.YangMills4DStationaryGap
