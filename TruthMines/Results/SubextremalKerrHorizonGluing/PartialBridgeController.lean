module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 3.4 Exterior Boyer–Lindquist Outgoing Expansion Positivity (`M₁ ≥ 0`, `|a₁| ≤ M₁`, `r₁ > r_+`) -/

/-- Exact 2×2 angular determinant of `kerrIngoingPolarMetric4` at any `(v_K, r, X, Y)` (`r > 0`):
`g_{22} g_{33} - g_{23}² = (roundWeight4 z)² * kerrBL_A M a r (stereoY isNorth X Y)`. -/
lemma kerrIngoingPolarMetric4_angular_det (isNorth : Bool) {M r : ℝ}
    (_hM : 0 ≤ M) (hr : 0 < r) (a vK X Y : ℝ) :
    kerrIngoingPolarMetric4 isNorth M a (mkVec4 vK r X Y) 2 2 *
      kerrIngoingPolarMetric4 isNorth M a (mkVec4 vK r X Y) 3 3 -
      (kerrIngoingPolarMetric4 isNorth M a (mkVec4 vK r X Y) 2 3) ^ 2 =
      (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2) ^ 2 * kerrBL_A M a r (stereoY isNorth X Y) := by
  let y0 := mkVec4 vK r X Y
  let g := kerrIngoingPolarMetric4 isNorth M a y0
  change g 2 2 * g 3 3 - (g 2 3) ^ 2 = _
  set y := stereoY isNorth X Y
  have hSig_pos : 0 < kerrSigma a r y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr, sq_nonneg (a * y)]
  have hSig_ne : kerrSigma a r y ≠ 0 := ne_of_gt hSig_pos
  set p := 1 + (X ^ 2 + Y ^ 2)
  have hp_ne : p ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  let D := kerrIngoingPolarData4 M a
  let Q := if isNorth then D.Qpos r y else D.Qneg r y
  have hg22 : g 2 2 = (4 / p ^ 2) * (D.H33 r y + (2 * X ^ 2 / p) * Q) := by
    simp [g, y0, y, p, D, Q, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4]
  have hg23 : g 2 3 = (8 * X * Y / p ^ 3) * Q := by
    simp [g, y0, y, p, D, Q, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4]
  have hg33 : g 3 3 = (4 / p ^ 2) * (D.H33 r y + (2 * Y ^ 2 / p) * Q) := by
    simp [g, y0, y, p, D, Q, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4]
  rw [hg22, hg23, hg33]
  have hdet_alg :
      (4 / p ^ 2) * (D.H33 r y + (2 * X ^ 2 / p) * Q) *
        ((4 / p ^ 2) * (D.H33 r y + (2 * Y ^ 2 / p) * Q)) -
        ((8 * X * Y / p ^ 3) * Q) ^ 2 =
      (4 / p ^ 2) ^ 2 * D.H33 r y * (D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q) := by
    field_simp [hp_ne]; ring
  rw [hdet_alg]
  have h2r2_Q : (2 * (X ^ 2 + Y ^ 2) / p) * Q =
      -((1 - y ^ 2) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y := by
    cases isNorth
    · have h1py : 2 * (X ^ 2 + Y ^ 2) / p = 1 + y := by
        dsimp [y, stereoY, poleSign, p]; field_simp [hp_ne]; ring
      have hQf : Q = -((1 - y) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y := rfl
      rw [h1py, hQf]; ring
    · have h1my : 2 * (X ^ 2 + Y ^ 2) / p = 1 - y := by
        dsimp [y, stereoY, poleSign, p]; field_simp [hp_ne]; ring
      have hQt : Q = -((1 + y) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y := rfl
      rw [h1my, hQt]; ring
  have hsum_Sig : D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q = kerrSigma a r y := by
    rw [h2r2_Q]
    dsimp [D, kerrIngoingPolarData4]
    have hA_eq := kerrBL_A_eq M a r y
    have hA_def : ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) =
        kerrBL_A M a r y := rfl
    rw [hA_def, hA_eq]
    have hSig_def : r ^ 2 + a ^ 2 - a ^ 2 * (1 - y ^ 2) = kerrSigma a r y := by
      unfold kerrSigma; ring
    field_simp [hSig_ne]
    linear_combination kerrSigma a r y * hSig_def
  rw [hsum_Sig]
  dsimp [D, kerrIngoingPolarData4]
  have hA_def : ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) =
      kerrBL_A M a r y := rfl
  rw [hA_def]
  field_simp [hSig_ne]

/-- Strict radial monotonicity `∂_r (kerrBL_A M₁ a₁ r y) ≥ 4 r³ > 0` for all `0 ≤ M₁`, `r > 0`,
and `y² ≤ 1` (including flat 4D Minkowski `M₁ = a₁ = 0` and Schwarzschild `a₁ = 0`). -/
lemma hasDerivAt_kerrBL_A_r_pos (M₁ a₁ r y : ℝ) :
    HasDerivAt (fun ρ => kerrBL_A M₁ a₁ ρ y)
      (4 * r ^ 3 + 2 * r * a₁ ^ 2 * (1 + y ^ 2) + 2 * M₁ * a₁ ^ 2 * (1 - y ^ 2)) r := by
  have hpoly : (fun ρ => kerrBL_A M₁ a₁ ρ y) =
      fun ρ => ρ ^ 4 + a₁ ^ 2 * (1 + y ^ 2) * ρ ^ 2 + 2 * M₁ * a₁ ^ 2 * (1 - y ^ 2) * ρ +
        a₁ ^ 4 * y ^ 2 := by
    ext ρ; unfold kerrBL_A kerrDelta; ring
  rw [hpoly]
  have hd4 : HasDerivAt (fun ρ : ℝ => ρ ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have hd2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hd1 : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id r
  convert (((hd4.add (hd2.const_mul (a₁ ^ 2 * (1 + y ^ 2)))).add
    (hd1.const_mul (2 * M₁ * a₁ ^ 2 * (1 - y ^ 2)))).add_const (a₁ ^ 4 * y ^ 2)) using 1
  ring

private def blCollarDmin (M₁ a₁ r₁ : ℝ) : ℝ :=
  let Δ₁ := kerrDelta M₁ a₁ r₁
  let A_max : ℝ := (r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * Δ₁ + 1
  let rdot_min : ℝ := Δ₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt A_max)
  rdot_min * (4 / 25 : ℝ) ^ 2 * (4 * r₁ ^ 3)

private lemma blCollarDmin_pos {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁) :
    0 < blCollarDmin M₁ a₁ r₁ := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  have hΔ₁_pos : 0 < kerrDelta M₁ a₁ r₁ := kerrDelta_pos_of_gt_outerHorizonRadius hM₁ ha₁ hr₁
  have hA_max_pos : 0 < (r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * kerrDelta M₁ a₁ r₁ + 1 := by positivity
  have hrdot_min_pos :
      0 < kerrDelta M₁ a₁ r₁ /
        (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt ((r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * kerrDelta M₁ a₁ r₁ + 1)) :=
    div_pos hΔ₁_pos (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA_max_pos])
  unfold blCollarDmin
  exact mul_pos (mul_pos hrdot_min_pos (by norm_num)) (by positivity)

private lemma bilinForm4_basisVec4 (M0 : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4) :
    bilinForm4 M0 (basisVec4 A) (basisVec4 B) = M0 A B := by
  unfold bilinForm4
  fin_cases A <;> fin_cases B <;> simp [Fin.sum_univ_four, basisVec4_apply]

private lemma sum_bilin_deriv_basisVec4
    (fd G0 : Fin 4 → Fin 4 → ℝ) (dVA dVB : Fin 4 → ℝ) (A B : Fin 4) :
    fd A B + (∑ μ : Fin 4, G0 μ B * dVA μ) + (∑ ν : Fin 4, G0 A ν * dVB ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((fd μ ν * basisVec4 A μ + G0 μ ν * dVA μ) * basisVec4 B ν +
          G0 μ ν * basisVec4 A μ * dVB ν) := by
  fin_cases A <;> fin_cases B <;>
    simp [Fin.sum_univ_four, basisVec4_apply] <;> ring

private lemma blCollarDelta0_deriv_algebra
    (X Y a₁ pd qv hv r22 r23 r33 rd rdp phd phdp : ℝ) (hpd : pd ≠ 0) :
    let g12 := (4 * a₁ * Y) / pd ^ 2
    let g13 := (-4 * a₁ * X) / pd ^ 2
    let g22 := (4 / pd ^ 2) * (hv + (2 * X ^ 2 / pd) * qv)
    let g23 := (8 * X * Y / pd ^ 3) * qv
    let g33 := (4 / pd ^ 2) * (hv + (2 * Y ^ 2 / pd) * qv)
    let d22 := (rd * r22 + phd * ((4 / pd ^ 2) * (-4 * X * Y / pd * qv))) +
      (g12 * (2 * X * rdp) + g22 * (-2 * X * Y * phdp) + g23 * (phd + 2 * X ^ 2 * phdp)) +
      (g12 * (2 * X * rdp) + g22 * (-2 * X * Y * phdp) + g23 * (phd + 2 * X ^ 2 * phdp))
    let d23 := (rd * r23 + phd * ((8 * (X ^ 2 - Y ^ 2) / pd ^ 3) * qv)) +
      (g13 * (2 * X * rdp) + g23 * (-2 * X * Y * phdp) + g33 * (phd + 2 * X ^ 2 * phdp)) +
      (g12 * (2 * Y * rdp) + g22 * (-phd - 2 * Y ^ 2 * phdp) + g23 * (2 * X * Y * phdp))
    let d33 := (rd * r33 + phd * ((4 / pd ^ 2) * (4 * X * Y / pd * qv))) +
      (g13 * (2 * Y * rdp) + g23 * (-phd - 2 * Y ^ 2 * phdp) + g33 * (2 * X * Y * phdp)) +
      (g13 * (2 * Y * rdp) + g23 * (-phd - 2 * Y ^ 2 * phdp) + g33 * (2 * X * Y * phdp))
    rd * (g33 * r22 + g22 * r33 - 2 * g23 * r23) =
      (d22 * g33 + g22 * d33) - (d23 * g23 + g23 * d23) := by
  intro g12 g13 g22 g23 g33 d22 d23 d33
  dsimp only [g12, g13, g22, g23, g33, d22, d23, d33]
  field_simp [hpd]
  ring

private lemma kerrIngoingPolarMetric4_fderiv_azim_and_rad
    (b : Bool) {M₁ r₁ : ℝ} (hM₁ : 0 ≤ M₁) (hr_pos : 0 < r₁) (a₁ vK₁ X Y : ℝ)
    (hgK_diff : ∀ μ ν : Fin 4,
      DifferentiableAt ℝ (fun y => kerrIngoingPolarMetric4 b M₁ a₁ y μ ν)
        (mkVec4 vK₁ r₁ X Y)) :
    let g_K := kerrIngoingPolarMetric4 b M₁ a₁
    let y₀ := mkVec4 vK₁ r₁ X Y
    let p_den : ℝ := 1 + (X ^ 2 + Y ^ 2)
    let y_val : ℝ := stereoY b X Y
    let D_kerr := kerrIngoingPolarData4 M₁ a₁
    let H_val : ℝ := D_kerr.H33 r₁ y_val
    let Q_val : ℝ := if b then D_kerr.Qpos r₁ y_val else D_kerr.Qneg r₁ y_val
    (g_K y₀ 1 2 = (4 * a₁ * Y) / p_den ^ 2 ∧
     g_K y₀ 2 1 = (4 * a₁ * Y) / p_den ^ 2 ∧
     g_K y₀ 1 3 = (-4 * a₁ * X) / p_den ^ 2 ∧
     g_K y₀ 3 1 = (-4 * a₁ * X) / p_den ^ 2 ∧
     g_K y₀ 2 2 = (4 / p_den ^ 2) * (H_val + (2 * X ^ 2 / p_den) * Q_val) ∧
     g_K y₀ 2 3 = (8 * X * Y / p_den ^ 3) * Q_val ∧
     g_K y₀ 3 2 = (8 * X * Y / p_den ^ 3) * Q_val ∧
     g_K y₀ 3 3 = (4 / p_den ^ 2) * (H_val + (2 * Y ^ 2 / p_den) * Q_val)) ∧
    (fderiv ℝ (fun y => g_K y 2 2) y₀ (mkVec4 1 0 (-Y) X) =
        (4 / p_den ^ 2) * (-4 * X * Y / p_den * Q_val) ∧
     fderiv ℝ (fun y => g_K y 2 3) y₀ (mkVec4 1 0 (-Y) X) =
        (8 * (X ^ 2 - Y ^ 2) / p_den ^ 3) * Q_val ∧
     fderiv ℝ (fun y => g_K y 3 3) y₀ (mkVec4 1 0 (-Y) X) =
        (4 / p_den ^ 2) * (4 * X * Y / p_den * Q_val)) ∧
    (∀ A B : Fin 4, fderiv ℝ (fun y => g_K y A B) y₀ (basisVec4 0) = 0) ∧
    (g_K y₀ 3 3 * fderiv ℝ (fun y => g_K y 2 2) y₀ (basisVec4 1) +
       g_K y₀ 2 2 * fderiv ℝ (fun y => g_K y 3 3) y₀ (basisVec4 1) -
       2 * g_K y₀ 2 3 * fderiv ℝ (fun y => g_K y 2 3) y₀ (basisVec4 1) =
     (4 / p_den ^ 2) ^ 2 *
       (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
         2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2))) := by
  intro g_K y₀ p_den y_val D_kerr H_val Q_val
  have h_entries :
      g_K y₀ 1 2 = (4 * a₁ * Y) / p_den ^ 2 ∧
      g_K y₀ 2 1 = (4 * a₁ * Y) / p_den ^ 2 ∧
      g_K y₀ 1 3 = (-4 * a₁ * X) / p_den ^ 2 ∧
      g_K y₀ 3 1 = (-4 * a₁ * X) / p_den ^ 2 ∧
      g_K y₀ 2 2 = (4 / p_den ^ 2) * (H_val + (2 * X ^ 2 / p_den) * Q_val) ∧
      g_K y₀ 2 3 = (8 * X * Y / p_den ^ 3) * Q_val ∧
      g_K y₀ 3 2 = (8 * X * Y / p_den ^ 3) * Q_val ∧
      g_K y₀ 3 3 = (4 / p_den ^ 2) * (H_val + (2 * Y ^ 2 / p_den) * Q_val) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [g_K, y₀, y_val, p_den, D_kerr, H_val, Q_val, kerrIngoingPolarMetric4,
        stereoSym2OfPolarData4]
      simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      simp [kerrIngoingPolarData4]
      try ring
  let rot : ℝ → Vec4 := fun θ =>
    mkVec4 (vK₁ + θ) r₁ (X * Real.cos θ - Y * Real.sin θ) (X * Real.sin θ + Y * Real.cos θ)
  have hrot_0 : rot 0 = y₀ := by ext i; fin_cases i <;> simp [rot, y₀]
  have hrot_r2 : ∀ θ : ℝ, (rot θ 2) ^ 2 + (rot θ 3) ^ 2 = X ^ 2 + Y ^ 2 := fun θ => by
    dsimp [rot]
    linear_combination (X ^ 2 + Y ^ 2) * Real.cos_sq_add_sin_sq θ
  have hu_rot : HasDerivAt (fun θ : ℝ => X * Real.cos θ - Y * Real.sin θ) (-Y) 0 := by
    have hd : HasDerivAt (fun θ : ℝ => X * Real.cos θ - Y * Real.sin θ)
        (X * -Real.sin 0 - Y * Real.cos 0) 0 :=
      ((Real.hasDerivAt_cos 0).const_mul X).sub ((Real.hasDerivAt_sin 0).const_mul Y)
    simpa using hd
  have hv_rot : HasDerivAt (fun θ : ℝ => X * Real.sin θ + Y * Real.cos θ) X 0 := by
    have hd : HasDerivAt (fun θ : ℝ => X * Real.sin θ + Y * Real.cos θ)
        (X * Real.cos 0 + Y * -Real.sin 0) 0 :=
      ((Real.hasDerivAt_sin 0).const_mul X).add ((Real.hasDerivAt_cos 0).const_mul Y)
    simpa using hd
  have hrot_deriv : HasDerivAt rot (mkVec4 1 0 (-Y) X) 0 := by
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    change HasDerivAt (fun θ : ℝ => eLp ![vK₁ + θ, r₁, X * Real.cos θ - Y * Real.sin θ,
      X * Real.sin θ + Y * Real.cos θ]) (eLp ![1, 0, -Y, X]) 0
    refine eLp.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add vK₁
    · exact hasDerivAt_const 0 r₁
    · exact hu_rot
    · exact hv_rot
  have hfderiv_azim :
      fderiv ℝ (fun y => g_K y 2 2) y₀ (mkVec4 1 0 (-Y) X) = (4 / p_den ^ 2) * (-4 * X * Y / p_den * Q_val) ∧
      fderiv ℝ (fun y => g_K y 2 3) y₀ (mkVec4 1 0 (-Y) X) = (8 * (X ^ 2 - Y ^ 2) / p_den ^ 3) * Q_val ∧
      fderiv ℝ (fun y => g_K y 3 3) y₀ (mkVec4 1 0 (-Y) X) = (4 / p_den ^ 2) * (4 * X * Y / p_den * Q_val) := by
    have hy_rot : ∀ θ : ℝ, stereoY b (rot θ 2) (rot θ 3) = y_val := fun θ => by
      dsimp [y_val, stereoY]; rw [hrot_r2 θ]
    have hp_rot : ∀ θ : ℝ, 1 + ((rot θ 2) ^ 2 + (rot θ 3) ^ 2) = p_den := fun θ => by
      dsimp [p_den]; rw [hrot_r2 θ]
    refine ⟨?_, ?_, ?_⟩
    · have hg_at : HasFDerivAt (fun y => g_K y 2 2) (fderiv ℝ (fun y => g_K y 2 2) y₀) (rot 0) := by
        rw [hrot_0]; exact (hgK_diff 2 2).hasFDerivAt
      have hc := hg_at.comp_hasDerivAt (0 : ℝ) hrot_deriv
      have hfn : (fun θ : ℝ => g_K (rot θ) 2 2) =
          fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.cos θ - Y * Real.sin θ) ^ 2 / p_den) * Q_val) := by
        ext θ
        dsimp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4]
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hr1 : rot θ 1 = r₁ := by simp [rot]
        rw [hr1, hy_rot θ, hp_rot θ]
        cases b <;> dsimp [rot, H_val, Q_val, D_kerr, kerrIngoingPolarData4] <;> ring
      have hd_explicit : HasDerivAt
          (fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.cos θ - Y * Real.sin θ) ^ 2 / p_den) * Q_val))
          ((4 / p_den ^ 2) * (-4 * X * Y / p_den * Q_val)) 0 := by
        have hsq : HasDerivAt (fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) ^ 2) (-2 * X * Y) 0 := by
          have h1 : HasDerivAt
              (fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) *
                (X * Real.cos θ - Y * Real.sin θ))
              (-2 * X * Y) 0 := by
            convert hu_rot.mul hu_rot using 1; simp; ring
          have hsq_eq : (fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) ^ 2) =
              fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) *
                (X * Real.cos θ - Y * Real.sin θ) := by ext θ; ring
          rw [hsq_eq]; exact h1
        have hfull := (((hsq.const_mul 2).div_const p_den).mul_const Q_val).const_add H_val
          |>.const_mul (4 / p_den ^ 2)
        convert hfull using 1; ring
      rw [Function.comp_def, hfn] at hc
      exact hc.unique hd_explicit
    · have hg_at : HasFDerivAt (fun y => g_K y 2 3) (fderiv ℝ (fun y => g_K y 2 3) y₀) (rot 0) := by
        rw [hrot_0]; exact (hgK_diff 2 3).hasFDerivAt
      have hc := hg_at.comp_hasDerivAt (0 : ℝ) hrot_deriv
      have hfn : (fun θ : ℝ => g_K (rot θ) 2 3) =
          fun θ : ℝ => (8 * (X * Real.cos θ - Y * Real.sin θ) *
            (X * Real.sin θ + Y * Real.cos θ) / p_den ^ 3) * Q_val := by
        ext θ
        dsimp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4]
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        have hr1 : rot θ 1 = r₁ := by simp [rot]
        rw [hr1, hy_rot θ, hp_rot θ]
        cases b <;> dsimp [rot, Q_val, D_kerr, kerrIngoingPolarData4] <;> ring
      have hd_explicit : HasDerivAt
          (fun θ : ℝ => (8 * (X * Real.cos θ - Y * Real.sin θ) *
            (X * Real.sin θ + Y * Real.cos θ) / p_den ^ 3) * Q_val)
          ((8 * (X ^ 2 - Y ^ 2) / p_den ^ 3) * Q_val) 0 := by
        have hprod : HasDerivAt
            (fun θ : ℝ => 8 * (X * Real.cos θ - Y * Real.sin θ) *
              (X * Real.sin θ + Y * Real.cos θ))
            (8 * (X ^ 2 - Y ^ 2)) 0 := by
          have h1 := (hu_rot.const_mul 8).mul hv_rot
          convert h1 using 1; simp; ring
        have hfull := (hprod.div_const (p_den ^ 3)).mul_const Q_val
        convert hfull using 1
      rw [Function.comp_def, hfn] at hc
      exact hc.unique hd_explicit
    · have hg_at : HasFDerivAt (fun y => g_K y 3 3) (fderiv ℝ (fun y => g_K y 3 3) y₀) (rot 0) := by
        rw [hrot_0]; exact (hgK_diff 3 3).hasFDerivAt
      have hc := hg_at.comp_hasDerivAt (0 : ℝ) hrot_deriv
      have hfn : (fun θ : ℝ => g_K (rot θ) 3 3) =
          fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.sin θ + Y * Real.cos θ) ^ 2 / p_den) * Q_val) := by
        ext θ
        dsimp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4]
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        have hr1 : rot θ 1 = r₁ := by simp [rot]
        rw [hr1, hy_rot θ, hp_rot θ]
        cases b <;> dsimp [rot, H_val, Q_val, D_kerr, kerrIngoingPolarData4] <;> ring
      have hd_explicit : HasDerivAt
          (fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.sin θ + Y * Real.cos θ) ^ 2 / p_den) * Q_val))
          ((4 / p_den ^ 2) * (4 * X * Y / p_den * Q_val)) 0 := by
        have hsq : HasDerivAt (fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) ^ 2) (2 * X * Y) 0 := by
          have h1 : HasDerivAt
              (fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) *
                (X * Real.sin θ + Y * Real.cos θ))
              (2 * X * Y) 0 := by
            convert hv_rot.mul hv_rot using 1; simp; ring
          have hsq_eq : (fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) ^ 2) =
              fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) *
                (X * Real.sin θ + Y * Real.cos θ) := by ext θ; ring
          rw [hsq_eq]; exact h1
        have hfull := (((hsq.const_mul 2).div_const p_den).mul_const Q_val).const_add H_val
          |>.const_mul (4 / p_den ^ 2)
        convert hfull using 1; ring
      rw [Function.comp_def, hfn] at hc
      exact hc.unique hd_explicit
  have hfderiv_v0 : ∀ A B : Fin 4,
      fderiv ℝ (fun y => g_K y A B) y₀ (basisVec4 0) = 0 := fun A B => by
    have hsh : HasDerivAt (fun t : ℝ => y₀ + t • basisVec4 0) (basisVec4 0) 0 :=
      hasDerivAt_shift_basisVec4 y₀ 0 0
    have hy0_sh : y₀ + (0 : ℝ) • basisVec4 0 = y₀ := by simp
    have hg_at : HasFDerivAt (fun y => g_K y A B) (fderiv ℝ (fun y => g_K y A B) y₀)
        (y₀ + (0 : ℝ) • basisVec4 0) := by
      rw [hy0_sh]; exact (hgK_diff A B).hasFDerivAt
    have hc := hg_at.comp_hasDerivAt (0 : ℝ) hsh
    have hconst : (fun t : ℝ => g_K (y₀ + t • basisVec4 0) A B) =
        fun _ => g_K y₀ A B := by
      ext t
      fin_cases A <;> fin_cases B <;>
        simp [g_K, y₀, basisVec4_apply, kerrIngoingPolarMetric4, stereoSym2OfPolarData4,
          kerrIngoingPolarData4, stereoY]
    rw [Function.comp_def, hconst] at hc
    exact hc.unique (hasDerivAt_const 0 _)
  let r_deriv : Fin 4 → Fin 4 → ℝ := fun A B =>
    fderiv ℝ (fun y => g_K y A B) y₀ (basisVec4 1)
  have hdet_r_deriv :
      g_K y₀ 3 3 * r_deriv 2 2 + g_K y₀ 2 2 * r_deriv 3 3 -
        2 * g_K y₀ 2 3 * r_deriv 2 3 =
      (4 / p_den ^ 2) ^ 2 *
        (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
          2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2)) := by
    let rad : ℝ → Vec4 := fun ρ => y₀ + (ρ - r₁) • basisVec4 1
    have hrad_r1 : rad r₁ = y₀ := by simp [rad]
    have hrad_eq : ∀ ρ : ℝ, rad ρ = mkVec4 vK₁ ρ X Y := fun ρ => by
      ext i; fin_cases i <;> simp [rad, y₀, basisVec4_apply]
    have hrad_d : HasDerivAt rad (basisVec4 1) r₁ := by
      have h1 : HasDerivAt (fun ρ : ℝ => ρ - r₁) 1 r₁ := by
        simpa using (hasDerivAt_id r₁).sub_const r₁
      have h2 : HasDerivAt rad (0 + (1 : ℝ) • basisVec4 1) r₁ :=
        (hasDerivAt_const r₁ y₀).add (h1.smul_const (basisVec4 1))
      rwa [zero_add, one_smul] at h2
    have hcomp_rad : ∀ A B : Fin 4,
        HasDerivAt (fun ρ : ℝ => g_K (rad ρ) A B) (r_deriv A B) r₁ := fun A B => by
      dsimp [r_deriv]
      have hg_at : HasFDerivAt (fun y => g_K y A B) (fderiv ℝ (fun y => g_K y A B) y₀) (rad r₁) := by
        rw [hrad_r1]; exact (hgK_diff A B).hasFDerivAt
      exact hg_at.comp_hasDerivAt r₁ hrad_d
    have hd_lhs : HasDerivAt
        (fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 - (g_K (rad ρ) 2 3) ^ 2)
        ((r_deriv 2 2 * g_K (rad r₁) 3 3 + g_K (rad r₁) 2 2 * r_deriv 3 3) -
          (r_deriv 2 3 * g_K (rad r₁) 2 3 + g_K (rad r₁) 2 3 * r_deriv 2 3)) r₁ := by
      have h1 : HasDerivAt
          (fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 -
            g_K (rad ρ) 2 3 * g_K (rad ρ) 2 3)
          ((r_deriv 2 2 * g_K (rad r₁) 3 3 + g_K (rad r₁) 2 2 * r_deriv 3 3) -
            (r_deriv 2 3 * g_K (rad r₁) 2 3 + g_K (rad r₁) 2 3 * r_deriv 2 3)) r₁ :=
        ((hcomp_rad 2 2).mul (hcomp_rad 3 3)).sub ((hcomp_rad 2 3).mul (hcomp_rad 2 3))
      have hfn_sq : (fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 - (g_K (rad ρ) 2 3) ^ 2) =
          fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 -
            g_K (rad ρ) 2 3 * g_K (rad ρ) 2 3 := by ext ρ; ring
      rw [hfn_sq]; exact h1
    have hev_det : (fun ρ : ℝ =>
        g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 - (g_K (rad ρ) 2 3) ^ 2) =ᶠ[𝓝 r₁]
        fun ρ : ℝ => (4 / p_den ^ 2) ^ 2 * kerrBL_A M₁ a₁ ρ y_val := by
      filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with ρ hρ
      rw [hrad_eq ρ]
      exact kerrIngoingPolarMetric4_angular_det b hM₁ hρ a₁ vK₁ X Y
    have hd_rhs : HasDerivAt (fun ρ : ℝ => (4 / p_den ^ 2) ^ 2 * kerrBL_A M₁ a₁ ρ y_val)
        ((4 / p_den ^ 2) ^ 2 *
          (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
            2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2))) r₁ :=
      (hasDerivAt_kerrBL_A_r_pos M₁ a₁ r₁ y_val).const_mul _
    have heq := (hd_lhs.congr_of_eventuallyEq hev_det.symm).unique hd_rhs
    rw [hrad_r1] at heq
    linarith
  exact ⟨h_entries, hfderiv_azim, hfderiv_v0, hdet_r_deriv⟩

private lemma blCollarDelta0_pderiv1_ge {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (v₁ vK₁ : ℝ) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hS₀ : ∀ isNorth : Bool,
      OutgoingNullSliceData4 (v₁ - δ₀) (v₁ + δ₀) v₁ 0
        kerrPositiveRadiusDomain4
        (kerrIngoingPolarMetric4 isNorth M₁ a₁)
        (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁))
    (hv1_₀ : ∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀), w 1 = v₁ →
      blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
      sliceTangentVec4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) 1 w =
        blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3))
    (b : Bool) (X Y : ℝ) (hXY : X ^ 2 + Y ^ 2 < 4) :
    blCollarDmin M₁ a₁ r₁ ≤
      pderiv4 1 (collarDelta0 (kerrIngoingPolarMetric4 b M₁ a₁)
        (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁)) (mkVec4 0 v₁ X Y) := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  obtain ⟨δ_ode, hδ_ode_pos, hspec_ode⟩ := exists_blGeodDelta hM₁ ha₁ hr₁ vK₁
  let δ_base : ℝ := min δ₀ (δ_ode / 4)
  have hδ_base_pos : 0 < δ_base := lt_min hδ₀_pos (by linarith)
  let g_K := fun b => kerrIngoingPolarMetric4 b M₁ a₁
  let Φ₀ := fun b => blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁
  have hsub_base : cylH4 (v₁ - δ_base) (v₁ + δ_base) ⊆ cylH4 (v₁ - δ₀) (v₁ + δ₀) := fun w hw =>
    ⟨⟨lt_of_le_of_lt (by linarith [min_le_left δ₀ (δ_ode / 4)]) hw.1.1,
      lt_of_lt_of_le hw.1.2 (by linarith [min_le_left δ₀ (δ_ode / 4)])⟩, hw.2⟩
  let Δ₁ := kerrDelta M₁ a₁ r₁
  have hΔ₁_pos : 0 < Δ₁ := kerrDelta_pos_of_gt_outerHorizonRadius hM₁ ha₁ hr₁
  let A_max : ℝ := (r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * Δ₁ + 1
  have hA_max_pos : 0 < A_max := by dsimp [A_max]; positivity
  let rdot_min : ℝ := Δ₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt A_max)
  have hrdot_min_pos : 0 < rdot_min :=
    div_pos hΔ₁_pos (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA_max_pos])
  let D_min : ℝ := blCollarDmin M₁ a₁ r₁
  suffices D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (mkVec4 0 v₁ X Y) from this
  show D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (mkVec4 0 v₁ X Y)
  have _ : True := trivial
  exact (by
    let z := mkVec4 0 v₁ X Y
    have hz_base : z ∈ cylH4 (v₁ - δ_base) (v₁ + δ_base) :=
      ⟨⟨by show v₁ - δ_base < v₁; linarith, by show v₁ < v₁ + δ_base; linarith⟩,
       by simpa [z] using hXY⟩
    have hz₀ : z ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀) := hsub_base hz_base
    have hz0 : z 0 = 0 := by simp [z]
    have hz1 : z 1 = v₁ := by simp [z]
    have h2δ : 2 * δ_base ≤ δ_ode := by linarith [min_le_right δ₀ (δ_ode / 4)]
    obtain ⟨hV1_z, hV2_z, hV3_z⟩ :=
      (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).2 hδ_base_pos h2δ (hspec_ode b) z hz_base hz1
    have hΦ_z : Φ₀ b z = mkVec4 vK₁ r₁ X Y := (hv1_₀ b z hz₀ hz1).1
    -- Express `blOutgoingRdot` and `blOutgoingPhidot` as `C^∞` functions of `r2 = X² + Y²`:
    let yOfR2 : ℝ → ℝ := fun s => poleSign b * (1 - s) / (1 + s)
    let AOfR2 : ℝ → ℝ := fun s => kerrBL_A M₁ a₁ r₁ (yOfR2 s)
    let rdotOfR2 : ℝ → ℝ := fun s => Δ₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (AOfR2 s))
    let phidotOfR2 : ℝ → ℝ := fun s =>
      (2 * M₁ * a₁ * r₁ + a₁ * kerrSigma a₁ r₁ (yOfR2 s) * rdotOfR2 s) / AOfR2 s
    have hy_r2 : ∀ u v : ℝ, yOfR2 (u ^ 2 + v ^ 2) = stereoY b u v := fun u v => rfl
    have hrd_r2 : ∀ u v : ℝ, rdotOfR2 (u ^ 2 + v ^ 2) = blOutgoingRdot b M₁ a₁ r₁ u v :=
      fun u v => rfl
    have hphd_r2 : ∀ u v : ℝ, phidotOfR2 (u ^ 2 + v ^ 2) = blOutgoingPhidot b M₁ a₁ r₁ u v :=
      fun u v => rfl
    let s₀ : ℝ := X ^ 2 + Y ^ 2
    have hs₀_pos : -1 < s₀ := by dsimp [s₀]; linarith [sq_nonneg X, sq_nonneg Y]
    have hy_diff : DifferentiableAt ℝ yOfR2 s₀ := by
      dsimp [yOfR2]
      exact ((differentiableAt_const _).mul ((differentiableAt_const 1).sub differentiableAt_id)).div
        ((differentiableAt_const 1).add differentiableAt_id) (by linarith)
    have hA_s₀_pos : 0 < AOfR2 s₀ := by
      change 0 < kerrBL_A M₁ a₁ r₁ (yOfR2 (X ^ 2 + Y ^ 2))
      rw [hy_r2]; exact kerrBL_A_pos b hM₁ hr_pos a₁ X Y
    have hA_diff : DifferentiableAt ℝ AOfR2 s₀ := by
      dsimp [AOfR2, kerrBL_A]
      exact (differentiableAt_const _).sub
        ((differentiableAt_const _).mul ((differentiableAt_const 1).sub (hy_diff.pow 2)))
    have hrd_diff : DifferentiableAt ℝ rdotOfR2 s₀ := by
      dsimp [rdotOfR2]
      refine (differentiableAt_const Δ₁).div
        ((differentiableAt_const _).add (hA_diff.sqrt (ne_of_gt hA_s₀_pos))) ?_
      exact ne_of_gt (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA_s₀_pos])
    have hphd_diff : DifferentiableAt ℝ phidotOfR2 s₀ := by
      dsimp [phidotOfR2, kerrSigma]
      exact ((differentiableAt_const _).add
        (((differentiableAt_const _).mul
          ((differentiableAt_const _).add ((differentiableAt_const _).mul (hy_diff.pow 2)))).mul
          hrd_diff)).div hA_diff (ne_of_gt hA_s₀_pos)
    let rd_p := deriv rdotOfR2 s₀
    let phd := phidotOfR2 s₀
    let phd_p := deriv phidotOfR2 s₀
    let rd := rdotOfR2 s₀
    -- Compute `pderiv4 1 (sliceTangentVec4 (Φ₀ b) A · μ) z` (`A ∈ {2, 3}`) via `pderiv4_comm`:
    have hopen_₀ := isOpen_cylH4 (v₁ - δ₀) (v₁ + δ₀)
    have hΦ_cd3 : ContDiffOn ℝ 3 (Φ₀ b) (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := (hS₀ b).Φ₀_cd 3
    have hV_eq_pd : ∀ (A : Fin 4), A ≠ 0 → ∀ w : Vec4, ∀ μ : Fin 4,
        sliceTangentVec4 (Φ₀ b) A w μ = pderiv4 A (fun u => Φ₀ b u μ) (projH4 w) :=
      fun _ _ _ _ => rfl
    have hp1_V : ∀ (A : Fin 4), A = 2 ∨ A = 3 → ∀ μ : Fin 4,
        pderiv4 1 (fun w => sliceTangentVec4 (Φ₀ b) A w μ) z =
          pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z := by
      intro A hA μ
      have hA0 : A ≠ 0 := by rcases hA with rfl | rfl <;> decide
      have hev_V : (fun w => sliceTangentVec4 (Φ₀ b) A w μ) =ᶠ[𝓝 z]
          fun w => pderiv4 A (fun u => Φ₀ b u μ) (projH4 w) := Filter.EventuallyEq.rfl
      have hΦ_proj : ∀ u : Vec4, Φ₀ b (projH4 u) = Φ₀ b u :=
        blSlicePhi0_projH4 b M₁ a₁ v₁ vK₁ r₁
      have hev_noproj : (fun w => pderiv4 A (fun u => Φ₀ b u μ) (projH4 w)) =ᶠ[𝓝 z]
          fun w => pderiv4 A (fun u => Φ₀ b u μ) w := by
        filter_upwards [hopen_₀.mem_nhds hz₀] with w hw
        have hd_pw : DifferentiableAt ℝ (fun u => Φ₀ b u μ) (projH4 w) :=
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).contDiffAt
            (hopen_₀.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt (by decide)
        have hcomp := pderiv4_comp_projH4_ne_zero (f := fun u => Φ₀ b u μ) hd_pw hA0
        have hfn_eq : (fun u => Φ₀ b (projH4 u) μ) = fun u => Φ₀ b u μ := by
          ext u; rw [hΦ_proj u]
        rw [hfn_eq] at hcomp
        exact hcomp.symm
      have hcomm : pderiv4 1 (fun w => pderiv4 A (fun u => Φ₀ b u μ) w) z =
          pderiv4 A (pderiv4 1 (fun u => Φ₀ b u μ)) z :=
        pderiv4_comm 1 A (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).contDiffAt
          (hopen_₀.mem_nhds hz₀) |>.of_le (by norm_num))
      dsimp only [sliceTangentVec4]
      rw [pderiv4_eq_of_eventuallyEq hev_noproj 1, hcomm]
      -- Along `t ↦ z + t • basisVec4 A`, `(z + t • basisVec4 A) 1 = v₁`, so `pderiv4 1 (Φ₀ b · μ)`
      -- agrees with `blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ`!
      have hA1 : A ≠ 1 := by rcases hA with rfl | rfl <;> decide
      have hd_lhs : DifferentiableAt ℝ (pderiv4 1 (fun u => Φ₀ b u μ)) z :=
        (contDiffOn_pderiv4_of_open 1 1 hopen_₀
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).of_le (by norm_num)) |>.contDiffAt
          (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
      have hd_rhs : DifferentiableAt ℝ (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z :=
        (((coordCLM4 μ).contDiff.comp (contDiff_blOutgoingNullVec4 (n := 1) b hM₁ hr_pos a₁)).comp
          (((coordCLM4 2).contDiff).prodMk (coordCLM4 3).contDiff)).differentiable one_ne_zero z
      refine pderiv4_eq_of_hasDerivAt hd_lhs ?_
      have hev_t : (fun t : ℝ => pderiv4 1 (fun u => Φ₀ b u μ) (z + t • basisVec4 A)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 A) 2)
            ((z + t • basisVec4 A) 3) μ := by
        have hcont_line : ContinuousAt (fun t : ℝ => z + t • basisVec4 A) 0 :=
          (hasDerivAt_shift_basisVec4 z A 0).continuousAt
        have hz_nhds : cylH4 (v₁ - δ₀) (v₁ + δ₀) ∈ 𝓝 (z + (0 : ℝ) • basisVec4 A) := by
          simpa using hopen_₀.mem_nhds hz₀
        filter_upwards [hcont_line hz_nhds] with t ht
        have ht0 : (z + t • basisVec4 A) 0 = 0 := by simp [z, basisVec4_apply, hA0.symm]
        have ht1 : (z + t • basisVec4 A) 1 = v₁ := by simp [z, basisVec4_apply, hA1.symm]
        have hV1_t := (hv1_₀ b (z + t • basisVec4 A) ht ht1).2
        have hpt : projH4 (z + t • basisVec4 A) = z + t • basisVec4 A := projH4_eq_self ht0
        have hμ := congr_arg (fun v : Vec4 => v μ) hV1_t
        simpa [sliceTangentVec4, hpt] using hμ
      exact (pderiv4_hasDerivAt hd_rhs A).congr_of_eventuallyEq hev_t
    -- Explicit partial derivatives of `blOutgoingNullVec4`:
    have hr2_X : HasDerivAt (fun t : ℝ => (X + t) ^ 2 + Y ^ 2) (2 * X) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add X).pow 2).add_const (Y ^ 2)
    have hr2_Y : HasDerivAt (fun t : ℝ => X ^ 2 + (Y + t) ^ 2) (2 * Y) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add Y).pow 2).const_add (X ^ 2)
    have hd_L_diff : ∀ μ : Fin 4,
        DifferentiableAt ℝ (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z :=
      fun μ =>
        (((coordCLM4 μ).contDiff.comp (contDiff_blOutgoingNullVec4 (n := 1) b hM₁ hr_pos a₁)).comp
          (((coordCLM4 2).contDiff).prodMk (coordCLM4 3).contDiff)).differentiable one_ne_zero z
    have hs0_X : (X + (0 : ℝ)) ^ 2 + Y ^ 2 = s₀ := by simp [s₀]
    have hs0_Y : X ^ 2 + (Y + (0 : ℝ)) ^ 2 = s₀ := by simp [s₀]
    have hrd_X : HasDerivAt (fun t : ℝ => rdotOfR2 ((X + t) ^ 2 + Y ^ 2)) (2 * X * rd_p) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_X]; exact hrd_diff.hasDerivAt) hr2_X
      simpa [Function.comp_def, rd_p, mul_comm] using hc
    have hphd_X : HasDerivAt (fun t : ℝ => phidotOfR2 ((X + t) ^ 2 + Y ^ 2)) (phd_p * (2 * X)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_X]; exact hphd_diff.hasDerivAt) hr2_X
      simpa [Function.comp_def, phd_p] using hc
    have hrd_Y : HasDerivAt (fun t : ℝ => rdotOfR2 (X ^ 2 + (Y + t) ^ 2)) (2 * Y * rd_p) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_Y]; exact hrd_diff.hasDerivAt) hr2_Y
      simpa [Function.comp_def, rd_p, mul_comm] using hc
    have hphd_Y : HasDerivAt (fun t : ℝ => phidotOfR2 (X ^ 2 + (Y + t) ^ 2)) (phd_p * (2 * Y)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_Y]; exact hphd_diff.hasDerivAt) hr2_Y
      simpa [Function.comp_def, phd_p] using hc
    have hpd2_L :
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 0) z = 0 ∧
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 1) z = 2 * X * rd_p ∧
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 2) z = -2 * X * Y * phd_p ∧
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 3) z =
          phd + 2 * X ^ 2 * phd_p := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 0) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 0) = fun _ => 1 := by ext t; simp [blOutgoingNullVec4]
        rw [hfn]; exact hasDerivAt_const 0 1
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 1) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 1) =
            fun t => rdotOfR2 ((X + t) ^ 2 + Y ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hrd_r2, z, basisVec4_apply]
        rw [hfn]; exact hrd_X
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 2) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 2) =
            fun t => -Y * phidotOfR2 ((X + t) ^ 2 + Y ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have hc := hphd_X.const_mul (-Y)
        convert hc using 1; ring
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 3) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 3) =
            fun t => (X + t) * phidotOfR2 ((X + t) ^ 2 + Y ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ => X + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add X
        have hc : HasDerivAt (fun t : ℝ => (X + t) * phidotOfR2 ((X + t) ^ 2 + Y ^ 2))
            (1 * phidotOfR2 ((X + (0 : ℝ)) ^ 2 + Y ^ 2) + (X + (0 : ℝ)) * (phd_p * (2 * X))) 0 :=
          h1.mul hphd_X
        rw [hs0_X] at hc
        convert hc using 1; dsimp [phd]; ring
    have hpd3_L :
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 0) z = 0 ∧
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 1) z = 2 * Y * rd_p ∧
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 2) z =
          -phd - 2 * Y ^ 2 * phd_p ∧
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 3) z =
          2 * X * Y * phd_p := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 0) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 0) = fun _ => 1 := by ext t; simp [blOutgoingNullVec4]
        rw [hfn]; exact hasDerivAt_const 0 1
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 1) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 1) =
            fun t => rdotOfR2 (X ^ 2 + (Y + t) ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hrd_r2, z, basisVec4_apply]
        rw [hfn]; exact hrd_Y
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 2) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 2) =
            fun t => -(Y + t) * phidotOfR2 (X ^ 2 + (Y + t) ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ => -(Y + t)) (-1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add Y).neg
        have hc : HasDerivAt (fun t : ℝ => -(Y + t) * phidotOfR2 (X ^ 2 + (Y + t) ^ 2))
            ((-1) * phidotOfR2 (X ^ 2 + (Y + (0 : ℝ)) ^ 2) + -(Y + (0 : ℝ)) * (phd_p * (2 * Y))) 0 :=
          h1.mul hphd_Y
        rw [hs0_Y] at hc
        convert hc using 1; dsimp [phd]; ring
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 3) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 3) =
            fun t => X * phidotOfR2 (X ^ 2 + (Y + t) ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have hc := hphd_Y.const_mul X
        convert hc using 1; ring
    -- Now differentiate `collarDelta0 (g_K b) (Φ₀ b)` along `t ↦ z + t • basisVec4 1` at `t = 0`!
    -- Split `collarDelta0` at `w = z + t • basisVec4 1` via `M_AB(t) = ∑_{μ,ν} g_K(Φ₀(w))_{μ ν} V_A(w)_μ V_B(w)_ν`:
    let y₀ := mkVec4 vK₁ r₁ X Y
    have hy₀_pos : y₀ ∈ kerrPositiveRadiusDomain4 := hr_pos
    have hgK_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => g_K b y μ ν) y₀ := fun μ ν =>
      (((hS₀ b).gK_cd 1 μ ν).contDiffAt
        (isOpen_kerrPositiveRadiusDomain4.mem_nhds hy₀_pos)).differentiableAt one_ne_zero
    have hΦ_t : HasDerivAt (fun t : ℝ => Φ₀ b (z + t • basisVec4 1))
        (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) 0 := by
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      have hcoord : ∀ μ : Fin 4,
          HasDerivAt (fun t : ℝ => Φ₀ b (z + t • basisVec4 1) μ)
            (blOutgoingNullVec4 b M₁ a₁ r₁ X Y μ) 0 := fun μ => by
        have hdμ : DifferentiableAt ℝ (fun w => Φ₀ b w μ) z :=
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).contDiffAt
            (hopen_₀.mem_nhds hz₀)).differentiableAt (by decide)
        have h1 := pderiv4_hasDerivAt hdμ 1
        have hp_z : projH4 z = z := projH4_eq_self hz0
        have hv1μ := congr_arg (fun v : Vec4 => v μ) hV1_z
        dsimp [sliceTangentVec4] at hv1μ
        rw [hp_z] at hv1μ
        rwa [hv1μ] at h1
      change HasDerivAt (fun t : ℝ => eLp fun μ => Φ₀ b (z + t • basisVec4 1) μ)
        (eLp fun μ => blOutgoingNullVec4 b M₁ a₁ r₁ X Y μ) 0
      exact eLp.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.mpr hcoord)
    have hV2_t : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1) μ)
          (pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) 0 := fun μ => by
      have hV2_cd : ContDiffOn ℝ 1 (fun w => sliceTangentVec4 (Φ₀ b) 2 w μ)
          (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := by
        change ContDiffOn ℝ 1 (fun w => pderiv4 2 (fun u => Φ₀ b u μ) (projH4 w)) _
        exact (contDiffOn_pderiv4_of_open 1 2 hopen_₀
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).of_le (by norm_num))).comp
          contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
      have hd := (hV2_cd.contDiffAt (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
      rw [← hp1_V 2 (Or.inl rfl) μ]
      exact pderiv4_hasDerivAt hd 1
    have hV3_t : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1) μ)
          (pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) 0 := fun μ => by
      have hV3_cd : ContDiffOn ℝ 1 (fun w => sliceTangentVec4 (Φ₀ b) 3 w μ)
          (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := by
        change ContDiffOn ℝ 1 (fun w => pderiv4 3 (fun u => Φ₀ b u μ) (projH4 w)) _
        exact (contDiffOn_pderiv4_of_open 1 3 hopen_₀
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).of_le (by norm_num))).comp
          contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
      have hd := (hV3_cd.contDiffAt (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
      rw [← hp1_V 3 (Or.inr rfl) μ]
      exact pderiv4_hasDerivAt hd 1
    -- Call factored-out metric derivative helper:
    let p_den : ℝ := 1 + (X ^ 2 + Y ^ 2)
    have hp_den_ne : p_den ≠ 0 := one_add_sq_add_sq_ne_zero X Y
    let y_val : ℝ := stereoY b X Y
    let D_kerr := kerrIngoingPolarData4 M₁ a₁
    let H_val : ℝ := D_kerr.H33 r₁ y_val
    let Q_val : ℝ := if b then D_kerr.Qpos r₁ y_val else D_kerr.Qneg r₁ y_val
    let r_deriv : Fin 4 → Fin 4 → ℝ := fun A B =>
      fderiv ℝ (fun y => g_K b y A B) y₀ (basisVec4 1)
    obtain ⟨⟨hg12, hg21, hg13, hg31, hg22, hg23, hg32, hg33⟩,
        hfderiv_azim, hfderiv_v0, hdet_r_deriv⟩ :=
      kerrIngoingPolarMetric4_fderiv_azim_and_rad b hM₁ hr_pos a₁ vK₁ X Y hgK_diff
    -- Decompose `L₀ = blOutgoingNullVec4 b M₁ a₁ r₁ X Y` as
    -- `(1 - phd) • basisVec4 0 + rd • basisVec4 1 + phd • mkVec4 1 0 (-Y) X`:
    have hL0_decomp :
        blOutgoingNullVec4 b M₁ a₁ r₁ X Y =
          (1 - phd) • basisVec4 0 + rd • basisVec4 1 + phd • mkVec4 1 0 (-Y) X := by
      have hrd_eq : blOutgoingRdot b M₁ a₁ r₁ X Y = rd := (hrd_r2 X Y).symm
      have hphd_eq : blOutgoingPhidot b M₁ a₁ r₁ X Y = phd := (hphd_r2 X Y).symm
      ext i; fin_cases i <;>
        simp [blOutgoingNullVec4, hrd_eq, hphd_eq, basisVec4_apply]
    -- Compute `HasDerivAt` of `collarG22`, `collarG23`, `collarG33` along `t ↦ z + t • basisVec4 1` at `0`:
    have hz_sh0 : z + (0 : ℝ) • basisVec4 1 = z := by simp
    have hΦ_at0 : Φ₀ b (z + (0 : ℝ) • basisVec4 1) = y₀ := by rw [hz_sh0, hΦ_z]
    have hG_deriv : ∀ (A B : Fin 4),
        (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
        HasDerivAt
          (fun t : ℝ =>
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) A (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) B (z + t • basisVec4 1)))
          (fderiv ℝ (fun y => g_K b y A B) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) +
            (∑ μ : Fin 4, g_K b y₀ μ B *
              pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) +
            (∑ ν : Fin 4, g_K b y₀ A ν *
              pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)) 0 := by
      intro A B hA hB
      have hV_at : ∀ C : Fin 4, C = 2 ∨ C = 3 →
          sliceTangentVec4 (Φ₀ b) C z = basisVec4 C := fun C hC => by
        rcases hC with rfl | rfl
        · exact hV2_z
        · exact hV3_z
      have hV_hd : ∀ (C : Fin 4), C = 2 ∨ C = 3 → ∀ μ : Fin 4,
          HasDerivAt (fun t : ℝ => sliceTangentVec4 (Φ₀ b) C (z + t • basisVec4 1) μ)
            (pderiv4 C (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) 0 := fun C hC => by
        rcases hC with rfl | rfl
        · exact hV2_t
        · exact hV3_t
      have hfn_eq :
          (fun t : ℝ =>
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) A (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) B (z + t • basisVec4 1))) =
          fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
            (g_K b (Φ₀ b (z + t • basisVec4 1)) μ ν *
              sliceTangentVec4 (Φ₀ b) A (z + t • basisVec4 1) μ) *
              sliceTangentVec4 (Φ₀ b) B (z + t • basisVec4 1) ν := by
        ext t
        have hpt : projH4 (z + t • basisVec4 1) = z + t • basisVec4 1 :=
          projH4_eq_self (by simp [z, basisVec4_apply])
        simp [slicePair4, bilinForm4, hpt, Finset.mul_sum, mul_assoc]
      rw [hfn_eq]
      have hsum_hd := HasDerivAt.fun_sum fun μ (_ : μ ∈ Finset.univ) =>
        HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) => by
          have hg_at : HasFDerivAt (fun y => g_K b y μ ν) (fderiv ℝ (fun y => g_K b y μ ν) y₀)
              (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) := by
            rw [hΦ_at0]; exact (hgK_diff μ ν).hasFDerivAt
          have hg_t : HasDerivAt (fun t : ℝ => g_K b (Φ₀ b (z + t • basisVec4 1)) μ ν)
              (fderiv ℝ (fun y => g_K b y μ ν) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y)) 0 := by
            have hc := hg_at.comp_hasDerivAt (0 : ℝ) hΦ_t
            rwa [Function.comp_def] at hc
          exact (hg_t.fun_mul (hV_hd A hA μ)).fun_mul (hV_hd B hB ν)
      have hg_at0 : ∀ μ ν : Fin 4, g_K b (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) μ ν = g_K b y₀ μ ν :=
        fun μ ν => by rw [hΦ_at0]
      have hVA_at0 : ∀ μ : Fin 4,
          sliceTangentVec4 (Φ₀ b) A (z + (0 : ℝ) • basisVec4 1) μ = basisVec4 A μ :=
        fun μ => by rw [hz_sh0, hV_at A hA]
      have hVB_at0 : ∀ ν : Fin 4,
          sliceTangentVec4 (Φ₀ b) B (z + (0 : ℝ) • basisVec4 1) ν = basisVec4 B ν :=
        fun ν => by rw [hz_sh0, hV_at B hB]
      have hderiv_eq :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (((fderiv ℝ (fun y => g_K b y μ ν) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) *
                sliceTangentVec4 (Φ₀ b) A (z + (0 : ℝ) • basisVec4 1) μ +
              g_K b (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) μ ν *
                pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) *
                sliceTangentVec4 (Φ₀ b) B (z + (0 : ℝ) • basisVec4 1) ν) +
              (g_K b (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) μ ν *
                sliceTangentVec4 (Φ₀ b) A (z + (0 : ℝ) • basisVec4 1) μ) *
                pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)) =
          (fderiv ℝ (fun y => g_K b y A B) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) +
            (∑ μ : Fin 4, g_K b y₀ μ B *
              pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) +
            (∑ ν : Fin 4, g_K b y₀ A ν *
              pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)) := by
        refine (Eq.trans (sum_bilin_deriv_basisVec4
          (fun μ ν => fderiv ℝ (fun y => g_K b y μ ν) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y))
          (g_K b y₀)
          (fun μ => pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z)
          (fun ν => pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)
          A B) ?_).symm
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [hg_at0 μ ν, hVA_at0 μ, hVB_at0 ν]
      rwa [hderiv_eq] at hsum_hd
    -- Combine into `HasDerivAt` of `collarDelta0 (g_K b) (Φ₀ b)` along `t ↦ z + t • basisVec4 1`:
    have hd22 := hG_deriv 2 2 (Or.inl rfl) (Or.inl rfl)
    have hd23 := hG_deriv 2 3 (Or.inl rfl) (Or.inr rfl)
    have hd33 := hG_deriv 3 3 (Or.inr rfl) (Or.inr rfl)
    have hval_G : ∀ A B : Fin 4, (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
        slicePair4 (g_K b) (Φ₀ b) z (sliceTangentVec4 (Φ₀ b) A z) (sliceTangentVec4 (Φ₀ b) B z) =
          g_K b y₀ A B := by
      intro A B hA hB
      have hpz : projH4 z = z := projH4_eq_self hz0
      have hΦ_y0 : Φ₀ b z = y₀ := hΦ_z
      have hVA : sliceTangentVec4 (Φ₀ b) A z = basisVec4 A := by
        rcases hA with rfl | rfl; exact hV2_z; exact hV3_z
      have hVB : sliceTangentVec4 (Φ₀ b) B z = basisVec4 B := by
        rcases hB with rfl | rfl; exact hV2_z; exact hV3_z
      unfold slicePair4
      rw [hpz, hΦ_y0, hVA, hVB]
      exact bilinForm4_basisVec4 (g_K b y₀) A B
    have hd_Delta_t :
        HasDerivAt (fun t : ℝ => collarDelta0 (g_K b) (Φ₀ b) (z + t • basisVec4 1))
          (rd * (4 / p_den ^ 2) ^ 2 *
            (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
              2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2))) 0 := by
      have hfn_D : (fun t : ℝ => collarDelta0 (g_K b) (Φ₀ b) (z + t • basisVec4 1)) =
          fun t : ℝ =>
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1)) *
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1)) -
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1)) *
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1)) := by
        ext t
        have hpt : projH4 (z + t • basisVec4 1) = z + t • basisVec4 1 :=
          projH4_eq_self (by simp [z, basisVec4_apply])
        simp only [collarDelta0, collarG22, collarG23, collarG33, hpt, sq]
      rw [hfn_D]
      have hd_comb := ((hd22.fun_mul hd33).sub (hd23.fun_mul hd23))
      have hfd_exp : ∀ A B : Fin 4,
          fderiv ℝ (fun y => g_K b y A B) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) =
            rd * r_deriv A B + phd * fderiv ℝ (fun y => g_K b y A B) y₀ (mkVec4 1 0 (-Y) X) := by
        intro A B
        rw [hL0_decomp, map_add, map_add, map_smul, map_smul, map_smul, hfderiv_v0 A B]
        dsimp only [r_deriv]
        simp only [smul_eq_mul, mul_zero, zero_add]
      have hG22_0 : slicePair4 (g_K b) (Φ₀ b) (z + (0 : ℝ) • basisVec4 1)
          (sliceTangentVec4 (Φ₀ b) 2 (z + (0 : ℝ) • basisVec4 1))
          (sliceTangentVec4 (Φ₀ b) 2 (z + (0 : ℝ) • basisVec4 1)) = g_K b y₀ 2 2 := by
        rw [hz_sh0]; exact hval_G 2 2 (Or.inl rfl) (Or.inl rfl)
      have hG23_0 : slicePair4 (g_K b) (Φ₀ b) (z + (0 : ℝ) • basisVec4 1)
          (sliceTangentVec4 (Φ₀ b) 2 (z + (0 : ℝ) • basisVec4 1))
          (sliceTangentVec4 (Φ₀ b) 3 (z + (0 : ℝ) • basisVec4 1)) = g_K b y₀ 2 3 := by
        rw [hz_sh0]; exact hval_G 2 3 (Or.inl rfl) (Or.inr rfl)
      have hG33_0 : slicePair4 (g_K b) (Φ₀ b) (z + (0 : ℝ) • basisVec4 1)
          (sliceTangentVec4 (Φ₀ b) 3 (z + (0 : ℝ) • basisVec4 1))
          (sliceTangentVec4 (Φ₀ b) 3 (z + (0 : ℝ) • basisVec4 1)) = g_K b y₀ 3 3 := by
        rw [hz_sh0]; exact hval_G 3 3 (Or.inr rfl) (Or.inr rfl)
      rw [hG22_0, hG23_0, hG33_0] at hd_comb
      convert hd_comb using 1
      have hrd_det :
          rd * (4 / p_den ^ 2) ^ 2 *
            (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
              2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2)) =
          rd * (g_K b y₀ 3 3 * r_deriv 2 2 + g_K b y₀ 2 2 * r_deriv 3 3 -
            2 * g_K b y₀ 2 3 * r_deriv 2 3) := by
        rw [mul_assoc, ← hdet_r_deriv]
      dsimp only [g_K, y₀, p_den, y_val, D_kerr, H_val, Q_val, r_deriv] at hrd_det hfd_exp ⊢
      rw [hrd_det, hfd_exp 2 2, hfd_exp 2 3, hfd_exp 3 3,
          hfderiv_azim.1, hfderiv_azim.2.1, hfderiv_azim.2.2]
      simp only [Fin.sum_univ_four, hpd2_L.1, hpd2_L.2.1, hpd2_L.2.2.1, hpd2_L.2.2.2,
        hpd3_L.1, hpd3_L.2.1, hpd3_L.2.2.1, hpd3_L.2.2.2, mul_zero, zero_add]
      rw [hg12, hg21, hg13, hg31, hg22, hg23, hg32, hg33]
      exact blCollarDelta0_deriv_algebra X Y a₁ p_den Q_val H_val
        (r_deriv 2 2) (r_deriv 2 3) (r_deriv 3 3) rd rd_p phd phd_p hp_den_ne
    have hD_cd1 : ContDiffOn ℝ 1 (collarDelta0 (g_K b) (Φ₀ b)) (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := by
      have hJ_cd := (contDiffOn_doubleNullCubicCollar4 (r := 3) (hS₀ b)
        (w1_init := fun _ => 0) (w2_init := fun _ => 0) contDiffOn_const contDiffOn_const).2.1.of_le
        (by omega : 1 ≤ 3 + 4)
      exact (hJ_cd.hg22.mul hJ_cd.hg33).sub (hJ_cd.hg23.pow 2)
    have hD_diff : DifferentiableAt ℝ (collarDelta0 (g_K b) (Φ₀ b)) z :=
      (hD_cd1.contDiffAt (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_hasDerivAt hD_diff hd_Delta_t]
    have hy2_le : y_val ^ 2 ≤ 1 := stereoY_sq_le_one b X Y
    have hy2_nn : 0 ≤ y_val ^ 2 := sq_nonneg y_val
    have hA_le_max : AOfR2 s₀ ≤ A_max := by
      change kerrBL_A M₁ a₁ r₁ y_val ≤ A_max
      unfold kerrBL_A A_max
      have h_sub_nn : 0 ≤ a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y_val ^ 2) :=
        mul_nonneg (mul_nonneg (sq_nonneg a₁) (le_of_lt hΔ₁_pos)) (by linarith only [hy2_le])
      have h_add_nn : 0 ≤ a₁ ^ 2 * Δ₁ := mul_nonneg (sq_nonneg a₁) (le_of_lt hΔ₁_pos)
      linarith only [h_sub_nn, h_add_nn]
    have hrd_ge : rdot_min ≤ rd := by
      dsimp only [rdot_min, rd, rdotOfR2]
      have hden_pos : 0 < r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (AOfR2 s₀) :=
        add_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr_pos) (sq_nonneg a₁))
          (Real.sqrt_pos.mpr hA_s₀_pos)
      have hsqrt_le : Real.sqrt (AOfR2 s₀) ≤ Real.sqrt A_max := Real.sqrt_le_sqrt hA_le_max
      refine div_le_div_of_nonneg_left (le_of_lt hΔ₁_pos) hden_pos ?_
      linarith only [hsqrt_le]
    have hp_le_5 : p_den ≤ 5 := by change 1 + (X ^ 2 + Y ^ 2) ≤ 5; linarith only [hXY]
    have hp_pos : 0 < p_den := by
      have hx2 : 0 ≤ X ^ 2 := sq_nonneg X
      have hy2 : 0 ≤ Y ^ 2 := sq_nonneg Y
      change 0 < 1 + (X ^ 2 + Y ^ 2); linarith only [hx2, hy2]
    have hp2_le_25 : p_den ^ 2 ≤ 25 := by
      calc p_den ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (le_of_lt hp_pos) hp_le_5 2
        _ = 25 := by norm_num
    have h4p2_ge : (4 / 25 : ℝ) ≤ 4 / p_den ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp_pos) hp2_le_25
    have h4p2_sq_ge : (4 / 25 : ℝ) ^ 2 ≤ (4 / p_den ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h4p2_ge 2
    have hpoly_ge : 4 * r₁ ^ 3 ≤
        4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) + 2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2) := by
      have h1 : 0 ≤ 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr_pos)) (sq_nonneg a₁))
          (by linarith only [hy2_nn])
      have h2 : 0 ≤ 2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₁) (sq_nonneg a₁))
          (by linarith only [hy2_le])
      linarith only [h1, h2]
    dsimp only [D_min, blCollarDmin, rdot_min, A_max, Δ₁]
    calc (kerrDelta M₁ a₁ r₁ /
          (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt ((r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * kerrDelta M₁ a₁ r₁ + 1))) *
          (4 / 25 : ℝ) ^ 2 * (4 * r₁ ^ 3)
        ≤ rd * (4 / p_den ^ 2) ^ 2 * (4 * r₁ ^ 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hrd_ge h4p2_sq_ge (by norm_num) (le_trans (le_of_lt hrdot_min_pos) hrd_ge))
            (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hr_pos) 3))
      _ ≤ rd * (4 / p_den ^ 2) ^ 2 *
            (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
              2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2)) :=
          mul_le_mul_of_nonneg_left hpoly_ge
            (mul_nonneg (le_trans (le_of_lt hrdot_min_pos) hrd_ge) (sq_nonneg _)))

/-- **Strict Outgoing Area-Expansion Positivity Along the Exterior Boyer–Lindquist Collar
(`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`, Down to Flat Minkowski `M₁ = a₁ = 0`)**:
Produces a uniform collar half-width `0 < δ_exp` on which `blSlicePhi0` satisfies all hypotheses of
`boyerLindquistCollarEnd_spec` AND the conformal area radius
`φ_BL b := metricConformalPhi (collarG22 ...) (collarG23 ...) (collarG33 ...)` satisfies a uniform
positive expansion lower bound `c_exp ≤ pderiv4 1 (φ_BL b) w` across `cylH4 (v₁ - δ_exp) (v₁ + δ_exp)`
for both stereographic charts `b : Bool`. -/
theorem exists_boyerLindquistExpandingCollarData4 {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (v₁ vK₁ : ℝ) :
    ∃ (δ₁ c_exp : ℝ), 0 < δ₁ ∧ 0 < c_exp ∧
      (∀ isNorth : Bool,
        OutgoingNullSliceData4 (v₁ - δ₁) (v₁ + δ₁) v₁ 0
          kerrPositiveRadiusDomain4
          (kerrIngoingPolarMetric4 isNorth M₁ a₁)
          (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        halfTurnPolar4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w)) ∧
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
        (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 2) ^ 2 +
          (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 3) ^ 2 ≠ 0 ∧
        stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 1 = v₁ →
        blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
        sliceTangentVec4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) 1 w =
          blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        let g_K := kerrIngoingPolarMetric4 isNorth M₁ a₁
        let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
        c_exp ≤ pderiv4 1 (metricConformalPhi (collarG22 g_K Φ₀) (collarG23 g_K Φ₀)
          (collarG33 g_K Φ₀)) w) := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  obtain ⟨δ₀, hδ₀_pos, hS₀, hht₀, hst₀, hv1_₀⟩ :=
    exists_boyerLindquistOutgoingSliceData4 hM₁ ha₁ hr₁ v₁ vK₁
  obtain ⟨δ_ode, hδ_ode_pos, hspec_ode⟩ := exists_blGeodDelta hM₁ ha₁ hr₁ vK₁
  let δ_base : ℝ := min δ₀ (δ_ode / 4)
  have hδ_base_pos : 0 < δ_base := lt_min hδ₀_pos (by linarith)
  let g_K := fun b => kerrIngoingPolarMetric4 b M₁ a₁
  let Φ₀ := fun b => blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁
  let φ_BL := fun b =>
    metricConformalPhi (collarG22 (g_K b) (Φ₀ b)) (collarG23 (g_K b) (Φ₀ b))
      (collarG33 (g_K b) (Φ₀ b))
  have hsub_base : cylH4 (v₁ - δ_base) (v₁ + δ_base) ⊆ cylH4 (v₁ - δ₀) (v₁ + δ₀) := fun w hw =>
    ⟨⟨lt_of_le_of_lt (by linarith [min_le_left δ₀ (δ_ode / 4)]) hw.1.1,
      lt_of_lt_of_le hw.1.2 (by linarith [min_le_left δ₀ (δ_ode / 4)])⟩, hw.2⟩
  let D_min : ℝ := blCollarDmin M₁ a₁ r₁
  have hD_min_pos : 0 < D_min := blCollarDmin_pos hM₁ ha₁ hr₁
  have hpDelta_at_v1_open : ∀ (b : Bool) (X Y : ℝ), X ^ 2 + Y ^ 2 < 4 →
      D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (mkVec4 0 v₁ X Y) :=
    fun b X Y hXY => blCollarDelta0_pderiv1_ge hM₁ ha₁ hr₁ v₁ vK₁ hδ₀_pos hS₀ hv1_₀ b X Y hXY
  -- Step 2: Relate `pderiv4 1 (φ_BL b)` to `pderiv4 1 (collarDelta0)` on `cylH4 (v₁ - δ₀) (v₁ + δ₀)`,
  -- and use compactness of `{XY | XY.1² + XY.2² ≤ 4}` via `exists_blGeodDelta` to extract uniform `δ₁ > 0` and `c_exp > 0`!
  -- Notice `Φ₀ b` is `ContDiffAt ℝ ⊤` at EVERY `z₀ = mkVec4 0 v₁ X Y` with `X² + Y² ≤ 4`!
  let K_disk : Set (ℝ × ℝ) := {XY | XY.1 ^ 2 + XY.2 ^ 2 ≤ 4}
  have hK_closed : IsClosed K_disk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_bdd : Bornology.IsBounded K_disk := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨3, fun XY hXY => ?_⟩
    have hXY' : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have h1 : |XY.1| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.2, hXY'],
      by nlinarith [sq_nonneg XY.2, hXY']⟩
    have h2 : |XY.2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.1, hXY'],
      by nlinarith [sq_nonneg XY.1, hXY']⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_disk := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  -- Upper bound on `φ_BL` at `v = v₁` (`X² + Y² ≤ 4`):
  -- At `z₀ = mkVec4 0 v₁ X Y`, `collarDelta0 = (4 / p²)² * kerrBL_A ≤ (4 / p²)² * A_max = roundWeight4² * A_max`,
  -- so `φ_BL(z₀) ≤ A_max^(1/4)`! Set `c_exp := D_min / (16 * (4 ^ 2) * (Real.sqrt A_max + 1) ^ 2)`?
  -- Even simpler: `pderiv4 1 (φ_BL b)` is continuous at EVERY `z₀ = mkVec4 0 v₁ X Y` (`X² + Y² ≤ 4`) AND strictly positive at `z₀`!
  have hφ_pos_and_cont_v1 : ∀ (b : Bool) (XY : ℝ × ℝ), XY ∈ K_disk →
      ∃ (r_xy c_xy : ℝ), 0 < r_xy ∧ r_xy ≤ δ_base ∧ 0 < c_xy ∧
        ∀ u : Vec4, |u 1 - v₁| < r_xy → dist (u 2, u 3) XY < r_xy →
          c_xy ≤ pderiv4 1 (φ_BL b) u := by
    intro b XY hXY
    let z₀ := mkVec4 0 v₁ XY.1 XY.2
    have hz₀_0 : z₀ 0 = 0 := by simp [z₀]
    have hz₀_1 : z₀ 1 = v₁ := by simp [z₀]
    have hp₀_cd := (hspec_ode b (0, XY.1, XY.2) (by simp [hδ_ode_pos]) hXY).1
    have hΦ_z₀ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Φ₀ b) z₀ :=
      (contDiffAt_blSlicePhi0_and_Vel b M₁ a₁ v₁ vK₁ r₁ (by simpa [z₀] using hp₀_cd)).1
    -- `Φ₀ b z₀ = mkVec4 vK₁ r₁ XY.1 XY.2 ∈ kerrPositiveRadiusDomain4`:
    have hΦ_val : Φ₀ b z₀ = mkVec4 vK₁ r₁ XY.1 XY.2 :=
      (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 z₀ hz₀_1
    have hΦ_mem : Φ₀ b z₀ ∈ kerrPositiveRadiusDomain4 := by rw [hΦ_val]; exact hr_pos
    -- Smoothness of `collarG22, collarG23, collarG33` at `z₀`:
    have hV_cd : ∀ j : Fin 4, ContDiffAt ℝ 2 (sliceTangentVec4 (Φ₀ b) j) z₀ := fun j => by
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      change ContDiffAt ℝ 2 (fun w => eLp fun i => pderiv4 j (fun u => Φ₀ b u i) (projH4 w)) z₀
      refine eLp.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
      have h1 : ContDiffAt ℝ 2 (pderiv4 j (fun u => Φ₀ b u i)) (projH4 z₀) := by
        rw [projH4_eq_self hz₀_0]
        exact contDiffAt_pderiv4 (n := 2) j
          (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).of_le
            (le_top : ((3 : ℕ∞) : WithTop ℕ∞) ≤ ⊤)) (by norm_num)
      exact h1.comp z₀ contDiff_projH4.contDiffAt
    have hg_comp_cd : ∀ μ ν : Fin 4,
        ContDiffAt ℝ 2 (fun w => g_K b (Φ₀ b (projH4 w)) μ ν) z₀ := fun μ ν => by
      have hg_at : ContDiffAt ℝ 2 (fun y => g_K b y μ ν) (Φ₀ b (projH4 z₀)) := by
        rw [projH4_eq_self hz₀_0]
        exact ((hS₀ b).gK_cd 2 μ ν).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds hΦ_mem)
      have hΦp_at : ContDiffAt ℝ 2 (fun w => Φ₀ b (projH4 w)) z₀ := by
        have h1 : ContDiffAt ℝ 2 (Φ₀ b) (projH4 z₀) := by
          rw [projH4_eq_self hz₀_0]
          exact hΦ_z₀.of_le le_top
        exact h1.comp z₀ contDiff_projH4.contDiffAt
      exact hg_at.comp z₀ hΦp_at
    have hsp_cd : ∀ j l : Fin 4,
        ContDiffAt ℝ 2 (fun w => slicePair4 (g_K b) (Φ₀ b) (projH4 w)
          (sliceTangentVec4 (Φ₀ b) j (projH4 w)) (sliceTangentVec4 (Φ₀ b) l (projH4 w))) z₀ := by
      intro j l
      have hfn : (fun w => slicePair4 (g_K b) (Φ₀ b) (projH4 w)
            (sliceTangentVec4 (Φ₀ b) j (projH4 w)) (sliceTangentVec4 (Φ₀ b) l (projH4 w))) =
          fun w => ∑ μ : Fin 4, ∑ ν : Fin 4,
            (g_K b (Φ₀ b (projH4 w)) μ ν * sliceTangentVec4 (Φ₀ b) j w μ) *
              sliceTangentVec4 (Φ₀ b) l w ν := by
        ext w
        simp [slicePair4, bilinForm4, projH4_idem, sliceTangentVec4_projH4,
          Finset.mul_sum, mul_assoc]
      rw [hfn]
      exact ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ =>
        ((hg_comp_cd μ ν).mul (((coordCLM4 μ).contDiff.contDiffAt).comp z₀ (hV_cd j))).mul
          (((coordCLM4 ν).contDiff.contDiffAt).comp z₀ (hV_cd l))
    have hD_cd2 : ContDiffAt ℝ 2 (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
      ((hsp_cd 2 2).mul (hsp_cd 3 3)).sub ((hsp_cd 2 3).pow 2)
    -- Positivity of `collarDelta0 (g_K b) (Φ₀ b) z₀` via `z_c = mkVec4 0 v₁ (c X) (c Y)` (`c → 1⁻`):
    let z_seq : ℝ → Vec4 := fun c => mkVec4 0 v₁ (c * XY.1) (c * XY.2)
    have hseq_tend : Filter.Tendsto z_seq (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
      have hc : Continuous z_seq := by
        let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
        change Continuous (fun c : ℝ => eLp ![0, v₁, c * XY.1, c * XY.2])
        refine eLp.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp <;> fun_prop
      have h1 : z_seq 1 = z₀ := by ext i; fin_cases i <;> simp [z_seq, z₀]
      rw [← h1]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hD_ge_seq : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        (4 / 25 : ℝ) ^ 2 * r₁ ^ 4 ≤ collarDelta0 (g_K b) (Φ₀ b) (z_seq c) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with c hc
      have hc_lt4 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 < 4 := by
        have hXY4 : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
        by_cases h0 : XY.1 ^ 2 + XY.2 ^ 2 = 0
        · have h1 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 = c ^ 2 * (XY.1 ^ 2 + XY.2 ^ 2) := by ring
          rw [h1, h0, mul_zero]; norm_num
        · have hpos : 0 < XY.1 ^ 2 + XY.2 ^ 2 :=
            lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
          have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
          nlinarith [mul_lt_mul_of_pos_right hc2 hpos, hXY4]
      have hzc_mem : z_seq c ∈ cylH4 (v₁ - δ_base) (v₁ + δ_base) :=
        ⟨⟨by show v₁ - δ_base < v₁; linarith, by show v₁ < v₁ + δ_base; linarith⟩,
         by simpa [z_seq] using hc_lt4⟩
      have hzc_0 : z_seq c ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀) := hsub_base hzc_mem
      have h2δ : 2 * δ_base ≤ δ_ode := by linarith [min_le_right δ₀ (δ_ode / 4)]
      obtain ⟨_, hV2_c, hV3_c⟩ :=
        (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).2 hδ_base_pos h2δ (hspec_ode b)
          (z_seq c) hzc_mem (by simp [z_seq])
      have hΦ_c : Φ₀ b (z_seq c) = mkVec4 vK₁ r₁ (c * XY.1) (c * XY.2) :=
        (hv1_₀ b (z_seq c) hzc_0 (by simp [z_seq])).1
      have hp_c : projH4 (z_seq c) = z_seq c := projH4_eq_self (by simp [z_seq])
      have hG_c :
          collarDelta0 (g_K b) (Φ₀ b) (z_seq c) =
            (4 / (1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2)) ^ 2) ^ 2 *
              kerrBL_A M₁ a₁ r₁ (stereoY b (c * XY.1) (c * XY.2)) := by
        unfold collarDelta0 collarG22 collarG23 collarG33 slicePair4 bilinForm4
        dsimp only [Φ₀, g_K] at hΦ_c ⊢
        simp only [hp_c, hΦ_c, hV2_c, hV3_c, Fin.sum_univ_four, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
        exact kerrIngoingPolarMetric4_angular_det b hM₁ hr_pos a₁ vK₁ (c * XY.1) (c * XY.2)
      rw [hG_c]
      have hA_ge := kerrBL_A_ge_pow4 b hM₁ (le_of_lt hr_pos) a₁ (c * XY.1) (c * XY.2)
      have hp_le5 : 1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2) ≤ 5 := by linarith
      have hp_pos : 0 < 1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2) := by positivity
      have h4_ge : (4 / 25 : ℝ) ≤ 4 / (1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2)) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp_pos) (by nlinarith)
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h4_ge 2) hA_ge (by positivity)
        (sq_nonneg _)
    have hD_z0_pos : 0 < collarDelta0 (g_K b) (Φ₀ b) z₀ := by
      have hle := ge_of_tendsto (hD_cd2.continuousAt.tendsto.comp hseq_tend) hD_ge_seq
      exact lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hr_pos 4)) hle
    have hpD_ge_seq : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (z_seq c) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with c hc
      have hc_lt4 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 < 4 := by
        have hXY4 : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
        by_cases h0 : XY.1 ^ 2 + XY.2 ^ 2 = 0
        · have h1 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 = c ^ 2 * (XY.1 ^ 2 + XY.2 ^ 2) := by ring
          rw [h1, h0, mul_zero]; norm_num
        · have hpos : 0 < XY.1 ^ 2 + XY.2 ^ 2 :=
            lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
          have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
          nlinarith [mul_lt_mul_of_pos_right hc2 hpos, hXY4]
      exact hpDelta_at_v1_open b (c * XY.1) (c * XY.2) hc_lt4
    have hpD_cont : ContinuousAt (pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b))) z₀ :=
      (contDiffAt_pderiv4 (n := 1) 1 hD_cd2 (by norm_num)).continuousAt
    have hpD_z0 : D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
      ge_of_tendsto (hpD_cont.tendsto.comp hseq_tend) hpD_ge_seq
    -- Therefore `φ_BL b` is `ContDiffAt ℝ 2` at `z₀` and `pderiv4 1 (φ_BL b) z₀ > 0`!
    have hφ_cd2 : ContDiffAt ℝ 2 (φ_BL b) z₀ := by
      dsimp [φ_BL, metricConformalPhi]
      have hsq1 : ContDiffAt ℝ 2 (fun w => Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) w)) z₀ :=
        hD_cd2.sqrt (ne_of_gt hD_z0_pos)
      have hquot : ContDiffAt ℝ 2
          (fun w => Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) w) / roundWeight4 w) z₀ :=
        hsq1.div (contDiff_roundWeight4 (n := 2)).contDiffAt (roundWeight4_ne_zero z₀)
      exact hquot.sqrt (ne_of_gt (div_pos (Real.sqrt_pos.mpr hD_z0_pos) (roundWeight4_pos z₀)))
    have hpφ_pos : 0 < pderiv4 1 (φ_BL b) z₀ := by
      have hdD : DifferentiableAt ℝ (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
        hD_cd2.differentiableAt (by norm_num)
      have hdφ : DifferentiableAt ℝ (φ_BL b) z₀ := hφ_cd2.differentiableAt (by norm_num)
      have hz₀_add : z₀ + (0 : ℝ) • basisVec4 1 = z₀ := by simp
      have hD_ne0 : collarDelta0 (g_K b) (Φ₀ b) (z₀ + (0 : ℝ) • basisVec4 1) ≠ 0 := by
        rw [hz₀_add]; exact ne_of_gt hD_z0_pos
      have hsq_t : HasDerivAt
          (fun t : ℝ => Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) (z₀ + t • basisVec4 1)) /
            roundWeight4 z₀)
          (pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ /
            (2 * Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) z₀)) / roundWeight4 z₀) 0 := by
        have h1 := ((pderiv4_hasDerivAt hdD 1).sqrt hD_ne0).div_const (roundWeight4 z₀)
        rwa [hz₀_add] at h1
      have hrw_t : ∀ t : ℝ, roundWeight4 (z₀ + t • basisVec4 1) = roundWeight4 z₀ := fun t => by
        simp [roundWeight4, basisVec4_apply]
      have hφ_t : HasDerivAt (fun t : ℝ => φ_BL b (z₀ + t • basisVec4 1))
          ((pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ /
            (2 * Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) z₀)) / roundWeight4 z₀) /
            (2 * φ_BL b z₀)) 0 := by
        have hfn : (fun t : ℝ => φ_BL b (z₀ + t • basisVec4 1)) =
            fun t : ℝ => Real.sqrt (Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) (z₀ + t • basisVec4 1)) /
              roundWeight4 z₀) := by
          ext t; simp [φ_BL, metricConformalPhi, collarDelta0, hrw_t t]
        rw [hfn]
        have hq_ne0 : Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) (z₀ + (0 : ℝ) • basisVec4 1)) /
            roundWeight4 z₀ ≠ 0 := by
          rw [hz₀_add]
          exact ne_of_gt (div_pos (Real.sqrt_pos.mpr hD_z0_pos) (roundWeight4_pos z₀))
        have h1 := hsq_t.sqrt hq_ne0
        rw [hz₀_add] at h1
        exact h1
      rw [pderiv4_eq_of_hasDerivAt hdφ hφ_t]
      have hφ_z0_pos : 0 < φ_BL b z₀ := metricConformalPhi_pos hD_z0_pos
      have hpD_pos : 0 < pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
        lt_of_lt_of_le hD_min_pos hpD_z0
      exact div_pos
        (div_pos (div_pos hpD_pos (mul_pos two_pos (Real.sqrt_pos.mpr hD_z0_pos)))
          (roundWeight4_pos z₀))
        (mul_pos two_pos hφ_z0_pos)
    -- Continuity of `pderiv4 1 (φ_BL b)` at `z₀` gives a `Vec4` ball around `z₀`, lifted to `projH4`!
    have hpφ_cont : ContinuousAt (pderiv4 1 (φ_BL b)) z₀ :=
      (contDiffAt_pderiv4 (n := 1) 1 hφ_cd2 (by norm_num)).continuousAt
    let c_xy : ℝ := pderiv4 1 (φ_BL b) z₀ / 2
    have hc_pos : 0 < c_xy := half_pos hpφ_pos
    have hev_ball := hpφ_cont (isOpen_lt continuous_const continuous_id |>.mem_nhds
      (show c_xy < pderiv4 1 (φ_BL b) z₀ by dsimp [c_xy]; linarith))
    obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hev_ball
    let r_xy := min (r₀ / 3) δ_base
    have hr_xy_pos : 0 < r_xy := lt_min (by linarith) hδ_base_pos
    refine ⟨r_xy, c_xy, hr_xy_pos, min_le_right _ _, hc_pos, fun u hτ hxy => ?_⟩
    -- Note `φ_BL b (projH4 u) = φ_BL b u` everywhere!
    have hφ_proj : ∀ w : Vec4, φ_BL b (projH4 w) = φ_BL b w := fun w => by
      simp [φ_BL, metricConformalPhi, collarG22, collarG23, collarG33, projH4_idem]
    have hp1_proj : pderiv4 1 (φ_BL b) u = pderiv4 1 (φ_BL b) (projH4 u) := by
      have hcomp_eq : φ_BL b = (φ_BL b) ∘ projH4CLM := funext fun w => (hφ_proj w).symm
      by_cases hd : DifferentiableAt ℝ (φ_BL b) (projH4 u)
      · unfold pderiv4
        have hd_clm : DifferentiableAt ℝ (φ_BL b) (projH4CLM u) := hd
        conv_lhs => rw [hcomp_eq]
        rw [fderiv_comp u hd_clm projH4CLM.differentiableAt, ContinuousLinearMap.fderiv,
          ContinuousLinearMap.comp_apply, projH4CLM_basisVec4_ne_zero (by decide)]
        rfl
      · have hnd_u : ¬ DifferentiableAt ℝ (φ_BL b) u := fun hdu => hd <| by
          have htr : φ_BL b = fun w => φ_BL b (w + (u 0) • basisVec4 0) := by
            ext w
            rw [← hφ_proj w, ← hφ_proj (w + (u 0) • basisVec4 0)]
            have hp_eq : projH4 (w + (u 0) • basisVec4 0) = projH4 w := by
              ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
            rw [hp_eq]
          have hu_eq : projH4 u + (u 0) • basisVec4 0 = u := by
            ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
          have hd_add : DifferentiableAt ℝ (fun w : Vec4 => w + (u 0) • basisVec4 0) (projH4 u) :=
            differentiableAt_id.add (differentiableAt_const _)
          have hdu' : DifferentiableAt ℝ (φ_BL b) (projH4 u + (u 0) • basisVec4 0) := by
            rwa [hu_eq]
          have hcomp_d := DifferentiableAt.comp (projH4 u) hdu' hd_add
          rw [Function.comp_def, ← htr] at hcomp_d
          exact hcomp_d
        unfold pderiv4
        rw [fderiv_zero_of_not_differentiableAt hnd_u, fderiv_zero_of_not_differentiableAt hd]
    rw [hp1_proj]
    have hdist_pu : dist (projH4 u) z₀ < r₀ := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      have hle_r : r_xy ≤ r₀ / 3 := min_le_left _ _
      have hxy_1 : |u 2 - XY.1| < r_xy := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hxy)
      have hxy_2 : |u 3 - XY.2| < r_xy := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hxy)
      have hsq : ∑ i : Fin 4, ‖(projH4 u - z₀) i‖ ^ 2 < (3 * r_xy) ^ 2 := by
        have hp0 : (projH4 u) 0 = 0 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hp1 : (projH4 u) 1 = u 1 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hp2 : (projH4 u) 2 = u 2 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hp3 : (projH4 u) 3 = u 3 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hsum_eq :
            ∑ i : Fin 4, ‖(projH4 u - z₀) i‖ ^ 2 =
            (u 1 - v₁) ^ 2 + (u 2 - XY.1) ^ 2 + (u 3 - XY.2) ^ 2 := by
          simp [Fin.sum_univ_four, hp0, hp1, hp2, hp3, z₀, sq_abs]
        rw [hsum_eq]
        have h1_sq : (u 1 - v₁) ^ 2 < r_xy ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_xy_pos])
        have h2_sq : (u 2 - XY.1) ^ 2 < r_xy ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_xy_pos])
        have h3_sq : (u 3 - XY.2) ^ 2 < r_xy ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_xy_pos])
        nlinarith
      calc Real.sqrt (∑ i : Fin 4, ‖(projH4 u - z₀) i‖ ^ 2)
          < Real.sqrt ((3 * r_xy) ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq
        _ = 3 * r_xy := Real.sqrt_sq (by linarith)
        _ ≤ r₀ := by linarith
    exact le_of_lt (hball hdist_pu)
  -- Finite subcover over compact `K_disk` across both `b ∈ {true, false}`:
  choose r_pt c_pt hr_pt_pos hr_pt_le hc_pt_pos hpt_spec using fun XY : {q : ℝ × ℝ // q ∈ K_disk} =>
    show ∃ (r c : ℝ), 0 < r ∧ r ≤ δ_base ∧ 0 < c ∧
        ∀ (b : Bool) (u : Vec4), |u 1 - v₁| < r → dist (u 2, u 3) XY.1 < r →
          c ≤ pderiv4 1 (φ_BL b) u from by
      obtain ⟨rT, cT, hrT, hrT_le, hcT, hT⟩ := hφ_pos_and_cont_v1 true XY.1 XY.2
      obtain ⟨rF, cF, hrF, hrF_le, hcF, hF⟩ := hφ_pos_and_cont_v1 false XY.1 XY.2
      refine ⟨min rT rF, min cT cF, lt_min hrT hrF, le_trans (min_le_left _ _) hrT_le,
        lt_min hcT hcF, fun b u hτ hxy => ?_⟩
      cases b
      · exact le_trans (min_le_right _ _)
          (hF u (lt_of_lt_of_le hτ (min_le_right _ _)) (lt_of_lt_of_le hxy (min_le_right _ _)))
      · exact le_trans (min_le_left _ _)
          (hT u (lt_of_lt_of_le hτ (min_le_left _ _)) (lt_of_lt_of_le hxy (min_le_left _ _)))
  let ball_sub : (ℝ × ℝ) → Set (ℝ × ℝ) := fun XY =>
    if h : XY ∈ K_disk then Metric.ball XY (r_pt ⟨XY, h⟩) else Set.univ
  obtain ⟨t_fin, ht_sub, hcover⟩ :=
    hK_comp.elim_nhds_subcover ball_sub fun XY hXY => by
      dsimp [ball_sub]; rw [dite_eq_left_of_eq_true (eq_true hXY)]
      exact Metric.ball_mem_nhds XY (hr_pt_pos ⟨XY, hXY⟩)
  have ht_ne : t_fin.Nonempty := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K_disk := by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 4; norm_num
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hcover h0_mem)
    exact ⟨x, hx⟩
  let r_on_fin : (ℝ × ℝ) → ℝ := fun XY => if h : XY ∈ K_disk then r_pt ⟨XY, h⟩ else δ_base
  let c_on_fin : (ℝ × ℝ) → ℝ := fun XY => if h : XY ∈ K_disk then c_pt ⟨XY, h⟩ else 1
  let δ₁ : ℝ := t_fin.inf' ht_ne r_on_fin
  let c_exp : ℝ := t_fin.inf' ht_ne c_on_fin
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff ht_ne).mpr fun XY hXY => by
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY hXY))]; exact hr_pt_pos _
  have hc_exp_pos : 0 < c_exp := (Finset.lt_inf'_iff ht_ne).mpr fun XY hXY => by
    dsimp [c_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY hXY))]; exact hc_pt_pos _
  have hδ₁_le_base : δ₁ ≤ δ_base := by
    rcases ht_ne with ⟨XY₀, hXY₀⟩
    refine le_trans (Finset.inf'_le r_on_fin hXY₀) ?_
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY₀ hXY₀))]; exact hr_pt_le _
  have hδ₁_le_₀ : δ₁ ≤ δ₀ := le_trans hδ₁_le_base (min_le_left _ _)
  have hsub₁ : cylH4 (v₁ - δ₁) (v₁ + δ₁) ⊆ cylH4 (v₁ - δ₀) (v₁ + δ₀) := fun w hw =>
    ⟨⟨lt_of_le_of_lt (by linarith) hw.1.1, lt_of_lt_of_le hw.1.2 (by linarith)⟩, hw.2⟩
  refine ⟨δ₁, c_exp, hδ₁_pos, hc_exp_pos,
    fun b =>
      { v₀_mem := ⟨by linarith, by linarith⟩
        isOpen_UK := isOpen_kerrPositiveRadiusDomain4
        convex_UK := (hS₀ b).convex_UK
        gK_cd := (hS₀ b).gK_cd
        gK_symm := (hS₀ b).gK_symm
        gK_det := (hS₀ b).gK_det
        gK_ric := (hS₀ b).gK_ric
        Φ₀_proj := (hS₀ b).Φ₀_proj
        Φ₀_cd := fun s => ((hS₀ b).Φ₀_cd s).mono hsub₁
        Φ₀_maps := fun _ hw => (hS₀ b).Φ₀_maps (hsub₁ hw)
        null_11 := fun w hw => (hS₀ b).null_11 w (hsub₁ hw)
        null_12 := fun w hw => (hS₀ b).null_12 w (hsub₁ hw)
        null_13 := fun w hw => (hS₀ b).null_13 w (hsub₁ hw)
        g22_pos := fun w hw => (hS₀ b).g22_pos w (hsub₁ hw)
        det0_pos := fun w hw => (hS₀ b).det0_pos w (hsub₁ hw)
        cr_pos := fun w hw => (hS₀ b).cr_pos w (hsub₁ hw)
        orient_pos := fun w hw => (hS₀ b).orient_pos w (hsub₁ hw)
        covAccel := fun w hw hw0 => (hS₀ b).covAccel w (hsub₁ hw) hw0 },
    fun b w hw => hht₀ b w (hsub₁ hw),
    fun w hw => hst₀ w ⟨hsub₁ hw.1, hw.2⟩,
    fun b w hw hw1 => hv1_₀ b w (hsub₁ hw) hw1,
    fun b w hw => ?_⟩
  have hXY_K : (w 2, w 3) ∈ K_disk := le_of_lt hw.2
  obtain ⟨XY₀, hXY₀_fin, hmem_ball⟩ := Set.mem_iUnion₂.mp (hcover hXY_K)
  have hXY₀_K : XY₀ ∈ K_disk := ht_sub XY₀ hXY₀_fin
  dsimp [ball_sub] at hmem_ball
  rw [dite_eq_left_of_eq_true (eq_true hXY₀_K), Metric.mem_ball] at hmem_ball
  have hr_ge : δ₁ ≤ r_pt ⟨XY₀, hXY₀_K⟩ := by
    refine le_trans (Finset.inf'_le r_on_fin hXY₀_fin) ?_
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true hXY₀_K)]
  have hc_le : c_exp ≤ c_pt ⟨XY₀, hXY₀_K⟩ := by
    refine le_trans (Finset.inf'_le c_on_fin hXY₀_fin) ?_
    dsimp [c_on_fin]; rw [dite_eq_left_of_eq_true (eq_true hXY₀_K)]
  have hτ : |w 1 - v₁| < r_pt ⟨XY₀, hXY₀_K⟩ := by
    rw [abs_lt]; exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  exact le_trans hc_le (hpt_spec ⟨XY₀, hXY₀_K⟩ b w hτ hmem_ball)

end TruthMines.SubextremalKerrHorizonGluing
