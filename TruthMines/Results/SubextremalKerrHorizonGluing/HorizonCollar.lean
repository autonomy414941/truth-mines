module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarSymmetry

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 3. Subextremal Kerr Event-Horizon Collar End (`v = v₃`, `0 < M_f`, `|a_f| < M_f`) -/

lemma isOpen_kerrPositiveRadiusDomain4 : IsOpen kerrPositiveRadiusDomain4 :=
  isOpen_lt continuous_const (coordCLM4 1).continuous

lemma convex_kerrPositiveRadiusDomain4 : Convex ℝ kerrPositiveRadiusDomain4 := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  change 0 < c₁ * x 1 + c₂ * y 1
  have hx1 : 0 < x 1 := hx
  have hy1 : 0 < y 1 := hy
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · rw [zero_add] at hsum; subst hsum; simp [hy1]
  · exact add_pos_of_pos_of_nonneg (mul_pos hc₁_pos hx1) (mul_nonneg hc₂ hy1.le)

/-- Universal angular positive-definiteness of `kerrIngoingPolarMetric4 isNorth M a z` on `{z 1 > 0}`
for all `M ≥ 0` and all `a ∈ ℝ` (covering flat Minkowski `M = a = 0`, Schwarzschild `a = 0`,
subextremal/extremal event horizons `r = r_+`, and exterior spheres `r > r_+`). -/
lemma kerrIngoingPolarMetric4_angular_pos (isNorth : Bool) {M : ℝ} (hM : 0 ≤ M) (a : ℝ)
    {z : Vec4} (hr : 0 < z 1) {V₂ V₃ : Vec4}
    (hV₂0 : V₂ 0 = 0) (hV₂1 : V₂ 1 = 0) (hV₃0 : V₃ 0 = 0) (hV₃1 : V₃ 1 = 0) :
    ((V₂ 2) ^ 2 + (V₂ 3) ^ 2 ≠ 0 →
      0 < bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₂ V₂) ∧
    (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2 ≠ 0 →
      0 < bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₂ V₂ *
            bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₃ V₃ -
          (bilinForm4 (kerrIngoingPolarMetric4 isNorth M a z) V₂ V₃) ^ 2) := by
  let r := z 1
  let X := z 2
  let Y := z 3
  let ρ2 := X ^ 2 + Y ^ 2
  let p := 1 + ρ2
  let y := stereoY isNorth X Y
  let D := kerrIngoingPolarData4 M a
  let Q := if isNorth then D.Qpos r y else D.Qneg r y
  have hp_pos : 0 < p := one_add_sq_add_sq_pos X Y
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hSig_pos : 0 < kerrSigma a r y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr, sq_nonneg (a * y)]
  have hy_le : |y| ≤ 1 := abs_stereoY_le_one isNorth X Y
  have h1my2 : 0 ≤ 1 - y ^ 2 := by
    have hsq : y ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
    linarith
  have hH22_pos : 0 < D.H22 r y := hSig_pos
  have hH33_pos : 0 < D.H33 r y := by
    dsimp [D, kerrIngoingPolarData4]
    have hnum_id : (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2) =
        (r ^ 2 + a ^ 2) * kerrSigma a r y + 2 * M * r * a ^ 2 * (1 - y ^ 2) := by
      unfold kerrDelta kerrSigma; ring
    rw [hnum_id]
    have hra : 0 < r ^ 2 + a ^ 2 := by nlinarith [sq_pos_of_pos hr, sq_nonneg a]
    have hterm2 : 0 ≤ 2 * M * r * a ^ 2 * (1 - y ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hr.le) (sq_nonneg a)) h1my2
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hra hSig_pos) hterm2) hSig_pos
  have hQ_rel : (2 * ρ2 / p) * Q = D.H22 r y - D.H33 r y := by
    have h1 : 1 - poleSign isNorth * y = 2 * ρ2 / p :=
      one_sub_poleSign_mul_stereoY isNorth X Y
    cases isNorth
    · have hp_s : 1 + y = 2 * ρ2 / p := by simpa [poleSign] using h1
      dsimp [Q]; rw [← hp_s]; exact (D.hQneg r y).symm
    · have hp_n : 1 - y = 2 * ρ2 / p := by simpa [poleSign] using h1
      dsimp [Q]; rw [← hp_n]; exact (D.hQpos r y).symm
  let g_K : Matrix (Fin 4) (Fin 4) ℝ := kerrIngoingPolarMetric4 isNorth M a z
  have hg22 : g_K 2 2 = (4 / p ^ 2) * (D.H33 r y + (2 * X ^ 2 / p) * Q) := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, D, r, X, Y, p, ρ2, y, Q,
      Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hF02 : D.F02 r y = 0 := rfl
    have hH23 : D.H23 r y = 0 := rfl
    rw [hH23]; ring
  have hg23 : g_K 2 3 = (4 / p ^ 2) * ((2 * X * Y / p) * Q) := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, D, r, X, Y, p, ρ2, y, Q,
      Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have hH23 : D.H23 r y = 0 := rfl
    rw [hH23]; field_simp [hp_ne]; ring
  have hg33 : g_K 3 3 = (4 / p ^ 2) * (D.H33 r y + (2 * Y ^ 2 / p) * Q) := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, D, r, X, Y, p, ρ2, y, Q,
      Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hH23 : D.H23 r y = 0 := rfl
    rw [hH23]; ring
  have hg32 : g_K 3 2 = g_K 2 3 := by
    simp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4,
      Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  have hbilin : ∀ U V : Vec4, U 0 = 0 → U 1 = 0 → V 0 = 0 → V 1 = 0 →
      bilinForm4 g_K U V =
        g_K 2 2 * U 2 * V 2 + g_K 2 3 * (U 2 * V 3 + U 3 * V 2) + g_K 3 3 * U 3 * V 3 := by
    intro U V hU0 hU1 hV0 hV1
    dsimp only [bilinForm4]
    simp only [Fin.sum_univ_four, hU0, hU1, hV0, hV1, hg32]
    ring
  have hdet2 : g_K 2 2 * g_K 3 3 - (g_K 2 3) ^ 2 =
      (16 / p ^ 4) * D.H33 r y * D.H22 r y := by
    rw [hg22, hg23, hg33]
    have hsum_Q : D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q = D.H22 r y := by
      dsimp [ρ2] at hQ_rel; linarith
    calc (4 / p ^ 2) * (D.H33 r y + 2 * X ^ 2 / p * Q) *
            ((4 / p ^ 2) * (D.H33 r y + 2 * Y ^ 2 / p * Q)) -
            ((4 / p ^ 2) * (2 * X * Y / p * Q)) ^ 2
        = (16 / p ^ 4) * D.H33 r y * (D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q) := by ring
      _ = (16 / p ^ 4) * D.H33 r y * D.H22 r y := by rw [hsum_Q]
  refine ⟨fun hV₂_ne => ?_, fun hdetV_ne => ?_⟩
  · have hV₂_pos : 0 < (V₂ 2) ^ 2 + (V₂ 3) ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hV₂_ne)
    rw [hbilin V₂ V₂ hV₂0 hV₂1 hV₂0 hV₂1, hg22, hg23, hg33]
    have hquad_id :
        (4 / p ^ 2) * (D.H33 r y + 2 * X ^ 2 / p * Q) * V₂ 2 * V₂ 2 +
          (4 / p ^ 2) * (2 * X * Y / p * Q) * (V₂ 2 * V₂ 3 + V₂ 3 * V₂ 2) +
          (4 / p ^ 2) * (D.H33 r y + 2 * Y ^ 2 / p * Q) * V₂ 3 * V₂ 3 =
        (4 / p ^ 2) *
          (D.H33 r y * ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) +
            (2 / p) * Q * (V₂ 2 * X + V₂ 3 * Y) ^ 2) := by ring
    rw [hquad_id]
    refine mul_pos (div_pos (by norm_num) (pow_pos hp_pos 2)) ?_
    by_cases hQ_nonneg : 0 ≤ Q
    · have h1 : 0 ≤ (2 / p) * Q * (V₂ 2 * X + V₂ 3 * Y) ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hp_pos.le) hQ_nonneg) (sq_nonneg _)
      exact add_pos_of_pos_of_nonneg (mul_pos hH33_pos hV₂_pos) h1
    · have hQ_neg : Q < 0 := not_le.mp hQ_nonneg
      have hlag : (V₂ 2 * X + V₂ 3 * Y) ^ 2 ≤ ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2 := by
        have hdiff : ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2 - (V₂ 2 * X + V₂ 3 * Y) ^ 2 =
            (V₂ 2 * Y - V₂ 3 * X) ^ 2 := by dsimp [ρ2]; ring
        linarith [sq_nonneg (V₂ 2 * Y - V₂ 3 * X)]
      have h2Q_neg : (2 / p) * Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hp_pos.le) hQ_neg.le
      have hmul_le : (2 / p) * Q * (((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2) ≤
          (2 / p) * Q * (V₂ 2 * X + V₂ 3 * Y) ^ 2 :=
        mul_le_mul_of_nonpos_left hlag h2Q_neg
      have hrew : (2 / p) * Q * (((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2) =
          (D.H22 r y - D.H33 r y) * ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) := by
        have h1 : (2 / p) * Q * (((V₂ 2) ^ 2 + (V₂ 3) ^ 2) * ρ2) =
            ((2 * ρ2 / p) * Q) * ((V₂ 2) ^ 2 + (V₂ 3) ^ 2) := by
          field_simp [hp_ne]
        rw [h1, hQ_rel]
      rw [hrew] at hmul_le
      linarith [mul_pos hH22_pos hV₂_pos]
  · have hb22 := hbilin V₂ V₂ hV₂0 hV₂1 hV₂0 hV₂1
    have hb33 := hbilin V₃ V₃ hV₃0 hV₃1 hV₃0 hV₃1
    have hb23 := hbilin V₂ V₃ hV₂0 hV₂1 hV₃0 hV₃1
    dsimp only [g_K] at hb22 hb33 hb23 hdet2 ⊢
    rw [hb22, hb33, hb23]
    have hdet_fac :
        (kerrIngoingPolarMetric4 isNorth M a z 2 2 * V₂ 2 * V₂ 2 +
            kerrIngoingPolarMetric4 isNorth M a z 2 3 * (V₂ 2 * V₂ 3 + V₂ 3 * V₂ 2) +
            kerrIngoingPolarMetric4 isNorth M a z 3 3 * V₂ 3 * V₂ 3) *
          (kerrIngoingPolarMetric4 isNorth M a z 2 2 * V₃ 2 * V₃ 2 +
            kerrIngoingPolarMetric4 isNorth M a z 2 3 * (V₃ 2 * V₃ 3 + V₃ 3 * V₃ 2) +
            kerrIngoingPolarMetric4 isNorth M a z 3 3 * V₃ 3 * V₃ 3) -
        (kerrIngoingPolarMetric4 isNorth M a z 2 2 * V₂ 2 * V₃ 2 +
            kerrIngoingPolarMetric4 isNorth M a z 2 3 * (V₂ 2 * V₃ 3 + V₂ 3 * V₃ 2) +
            kerrIngoingPolarMetric4 isNorth M a z 3 3 * V₂ 3 * V₃ 3) ^ 2 =
        (V₂ 2 * V₃ 3 - V₂ 3 * V₃ 2) ^ 2 *
          (kerrIngoingPolarMetric4 isNorth M a z 2 2 * kerrIngoingPolarMetric4 isNorth M a z 3 3 -
            (kerrIngoingPolarMetric4 isNorth M a z 2 3) ^ 2) := by ring
    rw [hdet_fac, hdet2]
    exact mul_pos (sq_pos_of_ne_zero hdetV_ne)
      (mul_pos (mul_pos (div_pos (by norm_num) (pow_pos hp_pos 4)) hH33_pos) hH22_pos)

/-- Co-rotating horizon slice embedding `Φ₀(u, v, X, Y) = (v, r_+(M_f, a_f), X cos θ - Y sin θ, X sin θ + Y cos θ)`
with `θ = Ω_ℋ(M_f, a_f) (v - v₃)` (identical in North and South stereographic charts!). -/
def horizonSlicePhi0 (M_f a_f v₃ : ℝ) (w : Vec4) : Vec4 :=
  let θ := kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
  mkVec4 (w 1) (kerrOuterHorizonRadius M_f a_f)
    (w 2 * Real.cos θ - w 3 * Real.sin θ)
    (w 2 * Real.sin θ + w 3 * Real.cos θ)

@[simp] lemma horizonSlicePhi0_projH4 (M_f a_f v₃ : ℝ) (w : Vec4) :
    horizonSlicePhi0 M_f a_f v₃ (projH4 w) = horizonSlicePhi0 M_f a_f v₃ w := by
  ext i; fin_cases i <;> simp [horizonSlicePhi0]

lemma contDiff_horizonSlicePhi0 {n : WithTop ℕ∞} (M_f a_f v₃ : ℝ) :
    ContDiff ℝ n (horizonSlicePhi0 M_f a_f v₃) := by
  let θ : Vec4 → ℝ := fun w => kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
  have hθ : ContDiff ℝ n θ :=
    contDiff_const.mul ((coordCLM4 1).contDiff.sub contDiff_const)
  have hc0 : ContDiff ℝ n (fun w : Vec4 => w 1) := (coordCLM4 1).contDiff
  have hc1 : ContDiff ℝ n (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) := contDiff_const
  have hc2 : ContDiff ℝ n (fun w : Vec4 => w 2 * Real.cos (θ w) - w 3 * Real.sin (θ w)) :=
    ((coordCLM4 2).contDiff.mul (Real.contDiff_cos.comp hθ)).sub
      ((coordCLM4 3).contDiff.mul (Real.contDiff_sin.comp hθ))
  have hc3 : ContDiff ℝ n (fun w : Vec4 => w 2 * Real.sin (θ w) + w 3 * Real.cos (θ w)) :=
    ((coordCLM4 2).contDiff.mul (Real.contDiff_sin.comp hθ)).add
      ((coordCLM4 3).contDiff.mul (Real.contDiff_cos.comp hθ))
  have hfn : horizonSlicePhi0 M_f a_f v₃ = fun w =>
      (w 1) • basisVec4 0 +
        (kerrOuterHorizonRadius M_f a_f) • basisVec4 1 +
        (w 2 * Real.cos (θ w) - w 3 * Real.sin (θ w)) • basisVec4 2 +
        (w 2 * Real.sin (θ w) + w 3 * Real.cos (θ w)) • basisVec4 3 := by
    ext w i; fin_cases i <;> simp [horizonSlicePhi0, θ, basisVec4_apply]
  rw [hfn]
  exact (((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add
    (hc2.smul contDiff_const)).add (hc3.smul contDiff_const)

lemma horizonSlicePhi0_sq_sum (M_f a_f v₃ : ℝ) (w : Vec4) :
    (horizonSlicePhi0 M_f a_f v₃ w 2) ^ 2 + (horizonSlicePhi0 M_f a_f v₃ w 3) ^ 2 =
      (w 2) ^ 2 + (w 3) ^ 2 := by
  let θ := kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
  dsimp [horizonSlicePhi0]
  linear_combination ((w 2) ^ 2 + (w 3) ^ 2) * Real.cos_sq_add_sin_sq θ

lemma horizonSlicePhi0_halfTurnPolar4 (M_f a_f v₃ : ℝ) (w : Vec4) :
    halfTurnPolar4 (horizonSlicePhi0 M_f a_f v₃ w) =
      horizonSlicePhi0 M_f a_f v₃ (halfTurnPolar4 w) := by
  ext i; fin_cases i <;> simp [horizonSlicePhi0, halfTurnPolar4] <;> ring

lemma horizonSlicePhi0_stereoTransition4 (M_f a_f v₃ : ℝ) {w : Vec4}
    (hw : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0) :
    stereoTransition4 (horizonSlicePhi0 M_f a_f v₃ w) =
      horizonSlicePhi0 M_f a_f v₃ (stereoTransition4 w) := by
  have hΦ_sq : (horizonSlicePhi0 M_f a_f v₃ w 2) ^ 2 +
      (horizonSlicePhi0 M_f a_f v₃ w 3) ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 :=
    horizonSlicePhi0_sq_sum M_f a_f v₃ w
  ext i; fin_cases i
  · simp [stereoTransition4, horizonSlicePhi0]
  · simp [stereoTransition4, horizonSlicePhi0]
  · simp only [stereoTransition4, hΦ_sq]
    dsimp [horizonSlicePhi0]
    field_simp [hw]
  · simp only [stereoTransition4, hΦ_sq]
    dsimp [horizonSlicePhi0]
    field_simp [hw]

lemma sliceTangentVec4_horizonSlicePhi0 (M_f a_f v₃ : ℝ) (w : Vec4) :
    let p := projH4 w
    let θ := kerrHorizonAngularVelocity M_f a_f * (w 1 - v₃)
    sliceTangentVec4 (horizonSlicePhi0 M_f a_f v₃) 1 w =
      horizonKillingPolarVec4 M_f a_f (horizonSlicePhi0 M_f a_f v₃ p) ∧
    sliceTangentVec4 (horizonSlicePhi0 M_f a_f v₃) 2 w =
      mkVec4 0 0 (Real.cos θ) (Real.sin θ) ∧
    sliceTangentVec4 (horizonSlicePhi0 M_f a_f v₃) 3 w =
      mkVec4 0 0 (-Real.sin θ) (Real.cos θ) := by
  intro p θ
  let Ω := kerrHorizonAngularVelocity M_f a_f
  have hp1 : p 1 = w 1 := by simp [p]
  have hd_Φ : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => horizonSlicePhi0 M_f a_f v₃ u α) p :=
    fun α => (((coordCLM4 α).contDiff.comp (contDiff_horizonSlicePhi0 M_f a_f v₃)).differentiable
      one_ne_zero p)
  refine ⟨?_, ?_, ?_⟩
  · ext α; fin_cases α
    · change pderiv4 1 (fun u : Vec4 => u 1) p = 1
      simpa using pderiv4_coord 1 1 p
    · change pderiv4 1 (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) p = 0
      exact pderiv4_const 1 _ p
    · change pderiv4 1 (fun u => horizonSlicePhi0 M_f a_f v₃ u 2) p =
        horizonKillingPolarVec4 M_f a_f (horizonSlicePhi0 M_f a_f v₃ p) 2
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 2) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 1) 2) =
          fun t : ℝ => p 2 * Real.cos (Ω * (p 1 - v₃ + id t)) -
            p 3 * Real.sin (Ω * (p 1 - v₃ + id t)) := by
        ext t; simp [horizonSlicePhi0, Ω, id, basisVec4_apply]; ring_nf
      rw [hline]
      have harg : HasDerivAt (fun t : ℝ => Ω * (p 1 - v₃ + id t)) Ω 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₃)).const_mul Ω).congr_deriv (by ring)
      have hc := ((harg.cos.const_mul (p 2)).sub (harg.sin.const_mul (p 3)))
      exact hc.congr_deriv (by
        dsimp [horizonKillingPolarVec4, horizonSlicePhi0, Ω, id]
        rw [add_zero]; ring)
    · change pderiv4 1 (fun u => horizonSlicePhi0 M_f a_f v₃ u 3) p =
        horizonKillingPolarVec4 M_f a_f (horizonSlicePhi0 M_f a_f v₃ p) 3
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 3) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 1) 3) =
          fun t : ℝ => p 2 * Real.sin (Ω * (p 1 - v₃ + id t)) +
            p 3 * Real.cos (Ω * (p 1 - v₃ + id t)) := by
        ext t; simp [horizonSlicePhi0, Ω, id, basisVec4_apply]; ring_nf
      rw [hline]
      have harg : HasDerivAt (fun t : ℝ => Ω * (p 1 - v₃ + id t)) Ω 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₃)).const_mul Ω).congr_deriv (by ring)
      have hc := ((harg.sin.const_mul (p 2)).add (harg.cos.const_mul (p 3)))
      exact hc.congr_deriv (by
        dsimp [horizonKillingPolarVec4, horizonSlicePhi0, Ω, id]
        rw [add_zero]; ring)
  · ext α; fin_cases α
    · change pderiv4 2 (fun u : Vec4 => u 1) p = 0
      simpa using pderiv4_coord 2 1 p
    · change pderiv4 2 (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) p = 0
      exact pderiv4_const 2 _ p
    · change pderiv4 2 (fun u => horizonSlicePhi0 M_f a_f v₃ u 2) p = Real.cos θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 2) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 2) 2) =
          fun t : ℝ => (p 2 + id t) * Real.cos θ - p 3 * Real.sin θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact (((((hasDerivAt_id (0 : ℝ)).const_add (p 2)).mul_const (Real.cos θ)).sub_const
        (p 3 * Real.sin θ))).congr_deriv (by simp)
    · change pderiv4 2 (fun u => horizonSlicePhi0 M_f a_f v₃ u 3) p = Real.sin θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 3) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 2) 3) =
          fun t : ℝ => (p 2 + id t) * Real.sin θ + p 3 * Real.cos θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact (((((hasDerivAt_id (0 : ℝ)).const_add (p 2)).mul_const (Real.sin θ)).add_const
        (p 3 * Real.cos θ))).congr_deriv (by simp)
  · ext α; fin_cases α
    · change pderiv4 3 (fun u : Vec4 => u 1) p = 0
      simpa using pderiv4_coord 3 1 p
    · change pderiv4 3 (fun _ : Vec4 => kerrOuterHorizonRadius M_f a_f) p = 0
      exact pderiv4_const 3 _ p
    · change pderiv4 3 (fun u => horizonSlicePhi0 M_f a_f v₃ u 2) p = -Real.sin θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 2) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 3) 2) =
          fun t : ℝ => p 2 * Real.cos θ - (p 3 + id t) * Real.sin θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact ((hasDerivAt_const (0 : ℝ) (p 2 * Real.cos θ)).sub
        (((hasDerivAt_id (0 : ℝ)).const_add (p 3)).mul_const (Real.sin θ))).congr_deriv (by simp)
    · change pderiv4 3 (fun u => horizonSlicePhi0 M_f a_f v₃ u 3) p = Real.cos θ
      refine pderiv4_eq_of_hasDerivAt (hd_Φ 3) ?_
      have hline : (fun t : ℝ => horizonSlicePhi0 M_f a_f v₃ (p + t • basisVec4 3) 3) =
          fun t : ℝ => p 2 * Real.sin θ + (p 3 + id t) * Real.cos θ := by
        ext t; dsimp [horizonSlicePhi0, θ, id]
        simp [basisVec4_apply, hp1]
      rw [hline]
      exact ((hasDerivAt_const (0 : ℝ) (p 2 * Real.sin θ)).add
        (((hasDerivAt_id (0 : ℝ)).const_add (p 3)).mul_const (Real.cos θ))).congr_deriv (by simp)


/-- **Subextremal Kerr Event-Horizon `OutgoingNullSliceData4`**:
For any `0 < M_f`, `|a_f| ≤ M_f` (including `a_f = 0`), any `v_lo < v₃ < v_hi`, and either
stereographic chart `isNorth : Bool`, `horizonSlicePhi0 M_f a_f v₃` satisfies
`OutgoingNullSliceData4` with constant generator non-affinity `κ = kerrSurfaceGravity M_f a_f`. -/
theorem horizonOutgoingSliceData4 {v_lo v_hi v₃ M_f a_f : ℝ}
    (hv₃ : v₃ ∈ Ioo v_lo v_hi) (hM : 0 < M_f) (ha : |a_f| ≤ M_f) (isNorth : Bool) :
    OutgoingNullSliceData4 v_lo v_hi v₃ (kerrSurfaceGravity M_f a_f)
      kerrPositiveRadiusDomain4 (kerrIngoingPolarMetric4 isNorth M_f a_f)
      (horizonSlicePhi0 M_f a_f v₃) := by
  let g_K : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := kerrIngoingPolarMetric4 isNorth M_f a_f
  let Φ₀ := horizonSlicePhi0 M_f a_f v₃
  set rPlus := kerrOuterHorizonRadius M_f a_f with hrP_def
  have hrP_pos : 0 < rPlus := kerrOuterHorizonRadius_pos hM
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M_f a_f
  have hΦ₀_pos : ∀ v : Vec4, (Φ₀ v) ∈ kerrPositiveRadiusDomain4 := fun v => by
    show 0 < (Φ₀ v) 1
    simp only [Φ₀, horizonSlicePhi0, mkVec4_one, ← hrP_def]
    exact hrP_pos
  have hmaps : MapsTo Φ₀ (cylH4 v_lo v_hi) kerrPositiveRadiusDomain4 := fun u _ => hΦ₀_pos u
  have hcov_pair : ∀ (u : Vec4) (W : Vec4),
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) W =
        W 1 * (kerrSigma a_f rPlus
          (stereoY isNorth (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) / (2 * M_f * rPlus)) := by
    intro u W
    let z := Φ₀ (projH4 u)
    have hz_eq : z = mkVec4 (u 1) rPlus (z 2) (z 3) := by
      ext i; fin_cases i <;> simp [z, Φ₀, horizonSlicePhi0, ← hrP_def]
    obtain ⟨hV1, _, _⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
    have hsym : (g_K z).IsSymm := (hvac.lorentzian z (hΦ₀_pos (projH4 u))).isSymm
    dsimp [slicePair4]; rw [hV1]
    dsimp only [bilinForm4]
    trans ∑ α : Fin 4, W α * (∑ β : Fin 4, g_K z α β * horizonKillingPolarVec4 M_f a_f z β)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hs : g_K z β α = g_K z α β := hsym.apply α β
      dsimp [z] at hs ⊢; rw [hs]; ring
    · have hcov : ∀ α : Fin 4,
          (∑ β : Fin 4, g_K z α β * horizonKillingPolarVec4 M_f a_f z β) =
            if α = 1 then kerrSigma a_f rPlus (stereoY isNorth (z 2) (z 3)) / (2 * M_f * rPlus)
            else 0 := fun α => by
        have h := kerrHorizonKilling_covector_on_horizon isNorth hM ha (u 1) (z 2) (z 3) α
        dsimp only [← hrP_def] at h
        rwa [← hz_eq] at h
      simp [hcov, z]
  refine
    { v₀_mem := hv₃
      isOpen_UK := isOpen_kerrPositiveRadiusDomain4
      convex_UK := convex_kerrPositiveRadiusDomain4
      gK_cd := fun s α β => (hvac.smooth α β).of_le
        (WithTop.coe_le_coe.mpr le_top)
      gK_symm := fun z hz => (hvac.lorentzian z hz).isSymm
      gK_det := fun z hz => (hvac.lorentzian z hz).det_neg.ne
      gK_ric := hvac.ricci_zero
      Φ₀_proj := horizonSlicePhi0_projH4 M_f a_f v₃
      Φ₀_cd := fun s => (contDiff_horizonSlicePhi0 M_f a_f v₃).contDiffOn
      Φ₀_maps := hmaps
      null_11 := fun u _ => by
        obtain ⟨hV1, _, _⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        rw [hcov_pair u _, hV1]; simp [horizonKillingPolarVec4]
      null_12 := fun u _ => by
        obtain ⟨_, hV2, _⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        rw [hcov_pair u _, hV2]; simp
      null_13 := fun u _ => by
        obtain ⟨_, _, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        rw [hcov_pair u _, hV3]; simp
      g22_pos := fun u _ => by
        obtain ⟨_, hV2, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        let θ := kerrHorizonAngularVelocity M_f a_f * (u 1 - v₃)
        have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hz1 : 0 < (Φ₀ (projH4 u)) 1 := hΦ₀_pos (projH4 u)
        exact (kerrIngoingPolarMetric4_angular_pos isNorth hM.le a_f hz1
          (V₂ := sliceTangentVec4 Φ₀ 2 u) (V₃ := sliceTangentVec4 Φ₀ 3 u)
          (by rw [hV2]; simp) (by rw [hV2]; simp)
          (by rw [hV3]; simp) (by rw [hV3]; simp)).1
          (by rw [hV2]; dsimp; rw [hcs]; norm_num)
      det0_pos := fun u _ => by
        obtain ⟨_, hV2, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        let θ := kerrHorizonAngularVelocity M_f a_f * (u 1 - v₃)
        have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hz1 : 0 < (Φ₀ (projH4 u)) 1 := hΦ₀_pos (projH4 u)
        exact (kerrIngoingPolarMetric4_angular_pos isNorth hM.le a_f hz1
          (V₂ := sliceTangentVec4 Φ₀ 2 u) (V₃ := sliceTangentVec4 Φ₀ 3 u)
          (by rw [hV2]; simp) (by rw [hV2]; simp)
          (by rw [hV3]; simp) (by rw [hV3]; simp)).2
          (by rw [hV2, hV3]; dsimp; nlinarith [hcs])
      cr_pos := fun u _ => by
        have hsym : (g_K (Φ₀ (projH4 u))).IsSymm :=
          (hvac.lorentzian _ (hΦ₀_pos (projH4 u))).isSymm
        rw [slicePair4_symm hsym, hcov_pair u (basisVec4 1)]
        have hb1 : (basisVec4 1 : Vec4) 1 = 1 := by simp [basisVec4_apply]
        rw [hb1, one_mul]
        have hSig : 0 < kerrSigma a_f rPlus
            (stereoY isNorth (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) := by
          unfold kerrSigma; nlinarith [sq_pos_of_pos hrP_pos,
            sq_nonneg (a_f * stereoY isNorth (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))]
        exact div_pos hSig (mul_pos (mul_pos (by norm_num) hM) hrP_pos)
      orient_pos := fun u _ => by
        obtain ⟨hV1, hV2, hV3⟩ := sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u
        let θ := kerrHorizonAngularVelocity M_f a_f * (u 1 - v₃)
        dsimp only
        rw [hV1, hV2, hV3]
        simp only [horizonKillingPolarVec4, mkVec4_zero, mkVec4_two, mkVec4_three]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      covAccel := fun p _ hp0 => by
        have hpp : projH4 p = p := projH4_eq_self hp0
        let z := Φ₀ p
        have hz_eq : z = mkVec4 (p 1) rPlus (z 2) (z 3) := by
          ext i; fin_cases i <;> simp [z, Φ₀, horizonSlicePhi0, ← hrP_def]
        let ξ := horizonKillingPolarVec4 M_f a_f
        have hξ_cd : ContDiff ℝ (⊤ : ℕ∞) ξ := by
          let Ω := kerrHorizonAngularVelocity M_f a_f
          have hfn : ξ = fun w =>
              (1 : ℝ) • basisVec4 0 + (-Ω * w 3) • basisVec4 2 + (Ω * w 2) • basisVec4 3 := by
            ext w i; fin_cases i <;> simp [ξ, horizonKillingPolarVec4, Ω, basisVec4_apply]
          rw [hfn]
          exact ((contDiff_const.add
            ((contDiff_const.mul (coordCLM4 3).contDiff).smul contDiff_const)).add
            ((contDiff_const.mul (coordCLM4 2).contDiff).smul contDiff_const))
        have hV1_p : sliceTangentVec4 Φ₀ 1 p = ξ z := by
          have h1 := (sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ p).1
          rwa [hpp] at h1
        have hacc_eq : covAccel1Vec4 g_K Φ₀ p = covDerivVec4 g_K ξ ξ z := by
          ext σ
          have hV1_all : (fun u => sliceTangentVec4 Φ₀ 1 u σ) =
              fun u => ξ (Φ₀ (projH4 u)) σ := by
            ext u; exact congr_fun (congr_arg WithLp.ofLp
              (sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ u).1) σ
          have hd_ξσ : DifferentiableAt ℝ (fun w => ξ w σ) (Φ₀ (projH4 p)) :=
            (((coordCLM4 σ).contDiff.comp hξ_cd).differentiable (by simp) _)
          have hd_Φp : DifferentiableAt ℝ (fun u => Φ₀ (projH4 u)) p :=
            (((contDiff_horizonSlicePhi0 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) M_f a_f v₃).differentiable
              (by simp) _).comp p projH4CLM.differentiableAt)
          have hp_V1 : pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
              ∑ μ : Fin 4, ξ z μ * pderiv4 μ (fun w => ξ w σ) z := by
            rw [hV1_all, pderiv4_comp_vec4 (f := fun w => ξ w σ)
              (Φ := fun u => Φ₀ (projH4 u)) hd_ξσ hd_Φp 1]
            simp only [hpp]
            refine Finset.sum_congr rfl fun μ _ => ?_
            have hJ1 : jacobianMat4 (fun u => Φ₀ (projH4 u)) p μ 1 = ξ z μ := by
              have hfn : (fun u => Φ₀ (projH4 u) μ) = fun u => Φ₀ u μ :=
                funext fun u => congr_fun (congr_arg WithLp.ofLp (horizonSlicePhi0_projH4 M_f a_f v₃ u)) μ
              dsimp [jacobianMat4]; rw [hfn]
              conv_lhs => rw [← hpp]
              change sliceTangentVec4 Φ₀ 1 p μ = ξ z μ
              rw [hV1_p]
            rw [hJ1, mul_comm]
          dsimp [covAccel1Vec4, covDerivVec4]
          simp only [hpp, hV1_p, hp_V1]
          dsimp [z]
        rw [hacc_eq, hV1_p, hz_eq]
        exact covDerivVec4_horizonKillingPolarVec4_on_horizon isNorth hM ha (p 1) (z 2) (z 3) }

/-- **Master Subextremal Kerr Event-Horizon Collar End Theorem**:
Bundles `halfTurnPolar4` invariance, `stereoTransition4` North-South compatibility, full two-chart
`C^k` spacetime metric two-jet matching `MatchesMetricTwoJetAlong4`, and
`MapsEndToSubextremalKerrHorizon4` for the subextremal Kerr event-horizon collar end at `v = v₃`. -/
theorem horizonCollarEnd_spec {k : ℕ} (hk : 3 ≤ k)
    {v_lo v_hi v_lo' v_hi' v₃ δ M_f a_f : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₃ - δ) (hhi : v₃ + δ ≤ v_hi)
    (hlo' : v_lo' ≤ v₃ - δ) (hhi' : v₃ + δ ≤ v_hi')
    (hM : 0 < M_f) (ha : |a_f| ≤ M_f)
    {w1_init w2_init : Bool → Vec4 → ℝ}
    (hw1 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) (w1_init b) (cylH4 v_lo v_hi))
    (hw2 : ∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (w2_init b) (cylH4 v_lo v_hi))
    (hw1_ht : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₃ →
      w1_init b (halfTurnPolar4 w) = w1_init b w)
    (hw2_ht : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₃ →
      w2_init b (halfTurnPolar4 w) = w2_init b w)
    (hw1_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₃ →
      w1_init true w = w1_init false (stereoTransition4 w))
    (hw2_st : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₃ →
      w2_init true w = w2_init false (stereoTransition4 w)) :
    let hv₃ : v₃ ∈ Ioo v_lo v_hi := ⟨by linarith, by linarith⟩
    let hS := fun b => horizonOutgoingSliceData4 hv₃ hM ha b
    let Φ₃ := fun b => doubleNullCubicCollarPhi4 (hS b) (hw1 b) (w2_init b)
    let J₃ := fun b => doubleNullCubicCollarJet4 (hS b) (hw1 b) (w2_init b)
    (∀ b : Bool,
      ContDiffOn ℝ (((k + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) (Φ₃ b) (cylH4 v_lo v_hi) ∧
      JetDataContDiffOn4 (k + 4) v_lo v_hi (J₃ b) ∧
      JetDataProjInvOn4 (cylH4 v_lo v_hi) (J₃ b)) ∧
    (∀ b : Bool,
      (∀ w ∈ cylH4 v_lo v_hi,
        (J₃ b).Ω₀ (halfTurnPolar4 w) = (J₃ b).Ω₀ w ∧
        (J₃ b).g22 (halfTurnPolar4 w) = (J₃ b).g22 w ∧
        (J₃ b).g23 (halfTurnPolar4 w) = (J₃ b).g23 w ∧
        (J₃ b).g33 (halfTurnPolar4 w) = (J₃ b).g33 w) ∧
      (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₃ →
        -(J₃ b).b12 (halfTurnPolar4 w) = (J₃ b).b12 w ∧
        -(J₃ b).b13 (halfTurnPolar4 w) = (J₃ b).b13 w ∧
        (J₃ b).k22 (halfTurnPolar4 w) = (J₃ b).k22 w ∧
        (J₃ b).k23 (halfTurnPolar4 w) = (J₃ b).k23 w ∧
        (J₃ b).k33 (halfTurnPolar4 w) = (J₃ b).k33 w ∧
        (J₃ b).w1 (halfTurnPolar4 w) = (J₃ b).w1 w ∧
        (J₃ b).h22 (halfTurnPolar4 w) = (J₃ b).h22 w ∧
        (J₃ b).h23 (halfTurnPolar4 w) = (J₃ b).h23 w ∧
        (J₃ b).w2 (halfTurnPolar4 w) = (J₃ b).w2 w)) ∧
    (let J' := stereoPullbackJetData4 (J₃ false);
      (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
        (J₃ true).Ω₀ w = J'.Ω₀ w ∧ (J₃ true).g22 w = J'.g22 w ∧
        (J₃ true).g23 w = J'.g23 w ∧ (J₃ true).g33 w = J'.g33 w) ∧
      (∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₃ →
        (J₃ true).b12 w = J'.b12 w ∧ (J₃ true).b13 w = J'.b13 w ∧
        (J₃ true).k22 w = J'.k22 w ∧ (J₃ true).k23 w = J'.k23 w ∧
        (J₃ true).k33 w = J'.k33 w ∧
        (J₃ true).w1 w = J'.w1 w ∧
        (J₃ true).h22 w = J'.h22 w ∧ (J₃ true).h23 w = J'.h23 w ∧
        (J₃ true).w2 w = J'.w2 w)) ∧
    MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f Φ₃ ∧
    (∀ {J_bridge : Bool → DoubleNullJetData4},
      (∀ b : Bool, JetDataContDiffOn4 3 v_lo' v_hi' (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).Ω₀ w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', 0 < (J_bridge b).g22 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi',
        0 < (J_bridge b).g22 w * (J_bridge b).g33 w - ((J_bridge b).g23 w) ^ 2) →
      (∀ b : Bool, JetDataProjInvOn4 (cylH4 v_lo' v_hi') (J_bridge b)) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_bridge b)) w μ ν = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 v_lo' v_hi', w 0 = 0 →
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 2) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 2 3) w = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_bridge b)) u 0 1) w = 0) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₃ - δ) (v₃ + δ),
        (J_bridge b).Ω₀ w = (J₃ b).Ω₀ w ∧ (J_bridge b).g22 w = (J₃ b).g22 w ∧
        (J_bridge b).g23 w = (J₃ b).g23 w ∧ (J_bridge b).g33 w = (J₃ b).g33 w) →
      (∀ (b : Bool), ∀ w ∈ cylH4 (v₃ - δ) (v₃ + δ), w 0 = 0 → w 1 = v₃ →
        (J_bridge b).b12 w = (J₃ b).b12 w ∧ (J_bridge b).b13 w = (J₃ b).b13 w ∧
        (J_bridge b).k22 w = (J₃ b).k22 w ∧ (J_bridge b).k23 w = (J₃ b).k23 w ∧
        (J_bridge b).k33 w = (J₃ b).k33 w ∧
        (J_bridge b).w1 w = (J₃ b).w1 w ∧
        (J_bridge b).h22 w = (J₃ b).h22 w ∧ (J_bridge b).h23 w = (J₃ b).h23 w ∧
        (J_bridge b).w2 w = (J₃ b).w2 w) →
      MatchesMetricTwoJetAlong4 k v₃ δ
        (fun b => jetDoubleNullMetric4 (J_bridge b))
        (fun b => kerrIngoingPolarMetric4 b M_f a_f)
        (fun b => jetDoubleNullDomain4 v_lo' v_hi' (J_bridge b))
        (fun _ => kerrPositiveRadiusDomain4)
        Φ₃) := by
  intro hv₃ hS Φ₃ J₃
  let U_T_tgt : Set Vec4 := {y ∈ kerrPositiveRadiusDomain4 | (y 2) ^ 2 + (y 3) ^ 2 ≠ 0}
  have hUT_tgt_open : IsOpen U_T_tgt :=
    isOpen_kerrPositiveRadiusDomain4.inter
      (isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  refine ⟨fun b => contDiffOn_doubleNullCubicCollar4 (hS b) (hw1 b) (hw2 b),
    fun b => doubleNullCubicCollarJet4_halfTurn_compat (hS b)
      (fun y hy => by have hy1 : 0 < y 1 := hy; show 0 < (halfTurnPolar4 y) 1; simpa [halfTurnPolar4] using hy1)
      (fun y _ => pullback_halfTurnPolar4_kerrIngoingPolarMetric4 b M_f a_f y)
      (fun w _ => horizonSlicePhi0_halfTurnPolar4 M_f a_f v₃ w)
      (hw1 b) (hw2 b) (hw1_ht b) (hw2_ht b),
    doubleNullCubicCollarJet4_stereoTransition_compat hS
      hUT_tgt_open (fun _ hy => hy.2)
      (fun y hy => by have hy1 : 0 < y 1 := hy.1; show 0 < (stereoTransition4 y) 1; simpa [stereoTransition4] using hy1)
      (fun w hw => ⟨by show 0 < (horizonSlicePhi0 M_f a_f v₃ w) 1
                       simp [horizonSlicePhi0, kerrOuterHorizonRadius_pos hM],
                    by rw [horizonSlicePhi0_sq_sum]; exact ne_of_gt (by linarith [hw.2])⟩)
      (fun y hy => pullback_stereoTransition4_kerrIngoingPolarMetric4 M_f a_f hy.2)
      (fun w hw => horizonSlicePhi0_stereoTransition4 M_f a_f v₃ (ne_of_gt (by linarith [hw.2])))
      hw1 hw2 hw1_st hw2_st,
    ?_,
    fun hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0 hini =>
      matchesMetricTwoJetAlong4_of_doubleNullCubicCollar hk hδ hlo hhi hlo' hhi' hS
        (fun z _ _ hz14 _ => (horizonSlicePhi0_stereoTransition4 M_f a_f v₃
          (ne_of_gt (by linarith))).symm)
        hw1 hw2 hJb3 hΩb hg22b hdetb hprojb hRicb hdRicb hst0 hini⟩
  -- Verify `MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f Φ₃`:
  intro b v X Y hv hXY
  let z := mkVec4 0 v X Y
  have habs := abs_lt.mp hv
  have hz_cyl : z ∈ cylH4 v_lo v_hi :=
    ⟨⟨by show v_lo < v; linarith, by show v < v_hi; linarith⟩, by simpa [z] using hXY⟩
  have hz0 : z 0 = 0 := by simp [z]
  have hosc := doubleNullCubicCollar_osculation_at (hS b) (hw1 b) (hw2 b) hz_cyl hz0
  have hΦz : Φ₃ b z = horizonSlicePhi0 M_f a_f v₃ z := hosc.1
  refine ⟨?_, ?_, ?_, fun μ => ?_⟩
  · show (Φ₃ b z) 0 = v; rw [hΦz]; simp [horizonSlicePhi0, z]
  · show (Φ₃ b z) 1 = kerrOuterHorizonRadius M_f a_f; rw [hΦz]; simp [horizonSlicePhi0]
  · intro hv_eq
    show Φ₃ b z = mkVec4 v₃ (kerrOuterHorizonRadius M_f a_f) X Y
    rw [hΦz]; subst hv_eq
    ext i; fin_cases i <;> simp [horizonSlicePhi0, z]
  · show jacobianMat4 (Φ₃ b) z μ 1 = horizonKillingPolarVec4 M_f a_f (Φ₃ b z) μ
    dsimp [jacobianMat4]
    rw [hosc.2.2.1 1 (by decide) μ,
      (sliceTangentVec4_horizonSlicePhi0 M_f a_f v₃ z).1,
      projH4_eq_self hz0, ← hΦz]

/-! ### 2. Curvature of the cubic collar -/

/-- For any `C²` double-null jet `J` on `cylH4 v_lo v_hi`, `ricci4 (jetDoubleNullMetric4 J) z 1 1`
at `{z 0 = 0}` depends exclusively on the Stage-0 tangential fields `(Ω₀, g22, g23, g33)`
(`J.toStage0`). -/
theorem ricci4_toStage0_one_one_eq {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 1 =
      ricci4 (jetDoubleNullMetric4 J) z 1 1 := by
  have h10 := (ricci4_jet_toStage1_sub_toStage0 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0).1
  have h21 := ricci4_jet_toStage2_sub_toStage1 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0
    (μ := 1) (ν := 1) (by decide) (by decide)
  have h21_zero : stage2RicOp J J.k22 J.k23 J.k33 z 1 1 = 0 := by
    simp [stage2RicOp]
  rw [h21_zero] at h21
  have h32 := (ricci4_jet_toStage3_sub_toStage2 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0).1
    (μ := 1) (ν := 1) (by decide) (by decide)
  have hJ3 := ricci4_jet_sub_toStage3 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0 1 1
  simp only [Fin.isValue, Fin.reduceEq, and_self, or_self, ↓reduceIte] at hJ3
  linarith

/-- Along `{u = 0}`, the cubic collar jet `J = doubleNullCubicCollarJet4 hS hw1 w2_init` built from
any vacuum `OutgoingNullSliceData4` satisfies `ricci4 (jetDoubleNullMetric4 J) z μ ν = 0` for all
`μ, ν : Fin 4` (and in particular `ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 1 = 0`). -/
theorem doubleNullCubicCollarJet4_ricci_zero_on_H {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((3 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((3 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    ricci4 (jetDoubleNullMetric4 (doubleNullCubicCollarJet4 hS hw1 w2_init)) z μ ν = 0 := by
  let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
  let J := doubleNullCubicCollarJet4 hS hw1 w2_init
  obtain ⟨hΦ_cd7, hJ_cd7, _⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hJ_2 : JetDataContDiffOn4 2 v_lo v_hi J := hJ_cd7.of_le (by omega)
  have hΩ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w := fun w _ =>
    collarOmega0_pos v₀ κ (projH4 w)
  have hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w := fun w hw =>
    hS.g22_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hdet_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2 :=
    fun w hw => hS.det0_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  obtain ⟨hΦz, _, _, hdetΦz, hosc0, hosc1, hosc2, _⟩ :=
    doubleNullCubicCollar_osculation_at hS hw1 hw2 hz hz0
  -- Open neighborhood of `z` on which `Φ w ∈ U_K` and `det DΦ(w) > 0`:
  have h3_le_7 : (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((3 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hΦ_3 : ContDiffOn ℝ 3 Φ (cylH4 v_lo v_hi) := hΦ_cd7.of_le h3_le_7
  let Ω_Φ := {w ∈ cylH4 v_lo v_hi | Φ w ∈ U_K}
  have hΩ_Φ_open : IsOpen Ω_Φ :=
    isOpen_inter_preimage_of_continuousOn hopen_cyl hS.isOpen_UK hΦ_3.continuousOn
  have hz_Ω : z ∈ Ω_Φ := ⟨hz, by dsimp only [Φ]; rw [hΦz]; exact hS.Φ₀_maps hz⟩
  let h_t := pullbackSym2_4 Φ g_K
  have hht_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h_t w a b) Ω_Φ := fun a b =>
    contDiffOn_pullbackSym2_4_nat 2 hΩ_Φ_open
      ((hΦ_cd7.of_le h3_le_7).mono fun _ hw => hw.1)
      (fun _ hw => hw.2) (fun α β => hS.gK_cd 2 α β) a b
  have hM_cd2 : ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun w => jetDoubleNullMetric4 J w a b) (cylH4 v_lo v_hi) :=
    fun a b => contDiffOn_jetDoubleNullMetric4 hJ_2 a b
  -- Since `(h_t - M)` and its first two `u`-derivatives vanish along `{w ∈ Ω_Φ | w 0 = 0}`, all
  -- coordinate partial derivatives up to order 2 at `z` agree!
  have hjet2 : MetricJet2EqAt4 (jetDoubleNullMetric4 J) h_t z := by
    have h0_all : ∀ (a b : Fin 4), ∀ w ∈ Ω_Φ, w 0 = 0 →
        jetDoubleNullMetric4 J w a b = h_t w a b := fun a b w hw hw0 =>
      ((doubleNullCubicCollar_osculation_at hS hw1 hw2 hw.1 hw0).2.2.2.2.1 a b).symm
    have h1_u_all : ∀ (a b : Fin 4), ∀ w ∈ Ω_Φ, w 0 = 0 →
        pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b) w =
          pderiv4 0 (fun u => h_t u a b) w := fun a b w hw hw0 =>
      ((doubleNullCubicCollar_osculation_at hS hw1 hw2 hw.1 hw0).2.2.2.2.2.1 a b).symm
    have h2_uu_all : ∀ (a b : Fin 4),
        pderiv4 0 (pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b)) z =
          pderiv4 0 (pderiv4 0 (fun u => h_t u a b)) z := fun a b => (hosc2 a b).symm
    refine ⟨Matrix.ext fun a b => h0_all a b z hz_Ω hz0, ?_, ?_⟩
    · intro k a b
      by_cases hk0 : k = 0
      · subst hk0; exact h1_u_all a b z hz_Ω hz0
      · exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h0_all a b) hz_Ω hz0
          (((hM_cd2 a b).mono fun _ hw => hw.1).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω) |>.differentiableAt (by decide))
          ((hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω) |>.differentiableAt (by decide))
          hk0
    · intro k l a b
      by_cases hl0 : l = 0
      · subst hl0
        by_cases hk0 : k = 0
        · subst hk0; exact h2_uu_all a b
        · have hd1 : DifferentiableAt ℝ (pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hopen_cyl (hM_cd2 a b) |>.contDiffAt
              (hopen_cyl.mem_nhds hz)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (pderiv4 0 (fun u => h_t u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hΩ_Φ_open (hht_cd2 a b) |>.contDiffAt
              (hΩ_Φ_open.mem_nhds hz_Ω)).differentiableAt one_ne_zero
          exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h1_u_all a b) hz_Ω hz0 hd1 hd2 hk0
      · -- Differentiate `pderiv4 l` first; if `k = 0`, commute `pderiv4 0 (pderiv4 l ·)` to `pderiv4 l (pderiv4 0 ·)`!
        by_cases hk0 : k = 0
        · subst hk0
          rw [pderiv4_comm 0 l ((hM_cd2 a b).contDiffAt (hopen_cyl.mem_nhds hz)),
              pderiv4_comm 0 l ((hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω))]
          have hd1 : DifferentiableAt ℝ (pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hopen_cyl (hM_cd2 a b) |>.contDiffAt
              (hopen_cyl.mem_nhds hz)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (pderiv4 0 (fun u => h_t u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hΩ_Φ_open (hht_cd2 a b) |>.contDiffAt
              (hΩ_Φ_open.mem_nhds hz_Ω)).differentiableAt one_ne_zero
          exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h1_u_all a b) hz_Ω hz0 hd1 hd2 hl0
        · have h1_l : ∀ w ∈ Ω_Φ, w 0 = 0 →
              pderiv4 l (fun u => jetDoubleNullMetric4 J u a b) w =
                pderiv4 l (fun u => h_t u a b) w := fun w hw hw0 =>
            pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h0_all a b) hw hw0
              (((hM_cd2 a b).mono fun _ hu => hu.1).contDiffAt (hΩ_Φ_open.mem_nhds hw) |>.differentiableAt (by decide))
              ((hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hw) |>.differentiableAt (by decide))
              hl0
          have hd1 : DifferentiableAt ℝ (pderiv4 l (fun u => jetDoubleNullMetric4 J u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 l hopen_cyl (hM_cd2 a b) |>.contDiffAt
              (hopen_cyl.mem_nhds hz)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (pderiv4 l (fun u => h_t u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 l hΩ_Φ_open (hht_cd2 a b) |>.contDiffAt
              (hΩ_Φ_open.mem_nhds hz_Ω)).differentiableAt one_ne_zero
          exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open h1_l hz_Ω hz0 hd1 hd2 hk0
  have hdet_M : (jetDoubleNullMetric4 J z).det ≠ 0 :=
    det_jetDoubleNullMetric4_ne_zero hΩ_pos
      (mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet_pos z hz))
  rw [ricci4_eq_of_jet2_eq
    (fun a b => (hM_cd2 a b).contDiffAt (hopen_cyl.mem_nhds hz))
    (fun a b => (hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω))
    hdet_M hjet2 μ ν]
  rw [ricci4_pullback_on hΩ_Φ_open hS.isOpen_UK (fun _ hw => hw.2)
    (hΦ_3.mono fun _ hw => hw.1) (fun α β => hS.gK_cd 2 α β) hS.gK_symm hz_Ω
    (isUnit_iff_ne_zero.mpr (ne_of_gt hdetΦz))
    (isUnit_iff_ne_zero.mpr (hS.gK_det _ hz_Ω.2)) μ ν]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  rw [hS.gK_ric (Φ z) hz_Ω.2 α β, zero_mul, zero_mul]

end TruthMines.SubextremalKerrHorizonGluing
