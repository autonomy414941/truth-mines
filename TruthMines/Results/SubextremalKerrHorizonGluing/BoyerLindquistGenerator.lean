module

public import TruthMines.Results.SubextremalKerrHorizonGluing.HorizonCollar

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 4. Parametric `C^∞` Geodesic-Flow Boyer–Lindquist Initial End `Φ₁` (`v = v₁`) -/

/-! #### 4A. Outgoing Null Generator on Any Exterior Boyer–Lindquist Sphere (`0 ≤ M₁`, `|a₁| ≤ M₁`) -/

lemma kerrOuterHorizonRadius_nonneg {M : ℝ} (hM : 0 ≤ M) (a : ℝ) :
    0 ≤ kerrOuterHorizonRadius M a := by
  unfold kerrOuterHorizonRadius
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

lemma pos_of_gt_kerrOuterHorizonRadius {M a r : ℝ} (hM : 0 ≤ M)
    (hr : kerrOuterHorizonRadius M a < r) : 0 < r :=
  lt_of_le_of_lt (kerrOuterHorizonRadius_nonneg hM a) hr

lemma kerrDelta_pos_of_gt_outerHorizonRadius {M a r : ℝ}
    (hM : 0 ≤ M) (ha : |a| ≤ M) (hr : kerrOuterHorizonRadius M a < r) :
    0 < kerrDelta M a r := by
  have hdisc : 0 ≤ M ^ 2 - a ^ 2 := by
    have ha2 : a ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
    linarith
  set s := Real.sqrt (M ^ 2 - a ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hdisc
  have hr_plus : M + s < r := hr
  have hr_minus : M - s < r := by linarith
  have hfac : kerrDelta M a r = (r - (M + s)) * (r - (M - s)) := by
    unfold kerrDelta
    linear_combination hs_sq
  rw [hfac]
  exact mul_pos (by linarith) (by linarith)

/-- Boyer–Lindquist azimuthal metric polynomial `A(M, a, r, y) = (r² + a²)² - a² Δ(M, a, r) (1 - y²)`. -/
def kerrBL_A (M a r y : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)

lemma kerrBL_A_eq (M a r y : ℝ) :
    kerrBL_A M a r y =
      (r ^ 2 + a ^ 2) * kerrSigma a r y + 2 * M * r * a ^ 2 * (1 - y ^ 2) := by
  unfold kerrBL_A kerrDelta kerrSigma
  ring

lemma stereoY_sq_le_one (isNorth : Bool) (X Y : ℝ) :
    (stereoY isNorth X Y) ^ 2 ≤ 1 := by
  have h := one_sub_stereoY_sq isNorth X Y
  have hnonneg : 0 ≤ 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by positivity
  linarith

lemma kerrBL_A_ge_pow4 (isNorth : Bool) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (a X Y : ℝ) :
    r ^ 4 ≤ kerrBL_A M a r (stereoY isNorth X Y) := by
  rw [kerrBL_A_eq]
  unfold kerrSigma
  have hy2 : 0 ≤ 1 - (stereoY isNorth X Y) ^ 2 := by linarith [stereoY_sq_le_one isNorth X Y]
  have hterm2 : 0 ≤ 2 * M * r * a ^ 2 * (1 - (stereoY isNorth X Y) ^ 2) := by positivity
  have hterm1 : r ^ 4 ≤ (r ^ 2 + a ^ 2) * (r ^ 2 + a ^ 2 * (stereoY isNorth X Y) ^ 2) := by
    nlinarith [sq_nonneg r, sq_nonneg a, sq_nonneg (a * stereoY isNorth X Y)]
  linarith

lemma kerrBL_A_pos (isNorth : Bool) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (a X Y : ℝ) :
    0 < kerrBL_A M a r (stereoY isNorth X Y) :=
  lt_of_lt_of_le (pow_pos hr 4) (kerrBL_A_ge_pow4 isNorth hM (le_of_lt hr) a X Y)

/-- Outgoing radial velocity `ṙ = Δ₁ / (r₁² + a₁² + √A₁) > 0` at `{v_K = vK₁, r = r₁}` in ingoing Kerr
coordinates (reduces cleanly to `ṙ = 1 / 2` at flat Minkowski `M₁ = a₁ = 0`). -/
def blOutgoingRdot (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) : ℝ :=
  let y := stereoY isNorth X Y
  kerrDelta M₁ a₁ r₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (kerrBL_A M₁ a₁ r₁ y))

/-- Outgoing azimuthal velocity `φ̇ = a₁ (2 M₁ r₁ + Σ₁ ṙ) / A₁` ensuring `g_K(L₀, ∂_X) = g_K(L₀, ∂_Y) = 0`. -/
def blOutgoingPhidot (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) : ℝ :=
  let y := stereoY isNorth X Y
  (2 * M₁ * a₁ * r₁ + a₁ * kerrSigma a₁ r₁ y * blOutgoingRdot isNorth M₁ a₁ r₁ X Y) /
    kerrBL_A M₁ a₁ r₁ y

/-- Smooth outgoing null generator `L₀ = ∂_v + ṙ ∂_r + φ̇ (-Y ∂_X + X ∂_Y)` orthogonal to the
Boyer–Lindquist coordinate sphere `{v_K = vK₁, r = r₁}` across both stereographic charts. -/
def blOutgoingNullVec4 (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) : Vec4 :=
  let rdot := blOutgoingRdot isNorth M₁ a₁ r₁ X Y
  let phidot := blOutgoingPhidot isNorth M₁ a₁ r₁ X Y
  mkVec4 1 rdot (-phidot * Y) (phidot * X)

lemma blOutgoingRdot_pos (isNorth : Bool) {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁) (X Y : ℝ) :
    0 < blOutgoingRdot isNorth M₁ a₁ r₁ X Y := by
  unfold blOutgoingRdot
  have hr_pos := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  have hΔ := kerrDelta_pos_of_gt_outerHorizonRadius hM₁ ha₁ hr₁
  have hA := kerrBL_A_pos isNorth hM₁ hr_pos a₁ X Y
  have hden : 0 < r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (kerrBL_A M₁ a₁ r₁ (stereoY isNorth X Y)) := by
    nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA]
  exact div_pos hΔ hden

lemma contDiff_stereoY_pair {n : WithTop ℕ∞} (isNorth : Bool) :
    ContDiff ℝ n (fun XY : ℝ × ℝ => stereoY isNorth XY.1 XY.2) := by
  unfold stereoY
  refine (contDiff_const.mul (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).div
    (contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))) ?_
  intro XY
  exact one_add_sq_add_sq_ne_zero XY.1 XY.2

lemma contDiff_blOutgoingNullVec4 {n : WithTop ℕ∞} (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ : ℝ) :
    ContDiff ℝ n (fun XY : ℝ × ℝ => blOutgoingNullVec4 isNorth M₁ a₁ r₁ XY.1 XY.2) := by
  have hy : ContDiff ℝ n (fun XY : ℝ × ℝ => stereoY isNorth XY.1 XY.2) :=
    contDiff_stereoY_pair isNorth
  have hSig : ContDiff ℝ n (fun XY : ℝ × ℝ => kerrSigma a₁ r₁ (stereoY isNorth XY.1 XY.2)) := by
    unfold kerrSigma
    exact contDiff_const.add (contDiff_const.mul (hy.pow 2))
  have hA : ContDiff ℝ n (fun XY : ℝ × ℝ => kerrBL_A M₁ a₁ r₁ (stereoY isNorth XY.1 XY.2)) := by
    unfold kerrBL_A
    exact contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (hy.pow 2)))
  have hA_ne : ∀ XY : ℝ × ℝ, kerrBL_A M₁ a₁ r₁ (stereoY isNorth XY.1 XY.2) ≠ 0 :=
    fun XY => ne_of_gt (kerrBL_A_pos isNorth hM₁ hr₁ a₁ XY.1 XY.2)
  have hsqA : ContDiff ℝ n
      (fun XY : ℝ × ℝ => Real.sqrt (kerrBL_A M₁ a₁ r₁ (stereoY isNorth XY.1 XY.2))) :=
    hA.sqrt hA_ne
  have hrdot : ContDiff ℝ n (fun XY : ℝ × ℝ => blOutgoingRdot isNorth M₁ a₁ r₁ XY.1 XY.2) := by
    unfold blOutgoingRdot
    refine contDiff_const.div (contDiff_const.add hsqA) fun XY => ne_of_gt ?_
    nlinarith [sq_pos_of_pos hr₁, sq_nonneg a₁,
      Real.sqrt_pos.mpr (kerrBL_A_pos isNorth hM₁ hr₁ a₁ XY.1 XY.2)]
  have hphidot : ContDiff ℝ n (fun XY : ℝ × ℝ => blOutgoingPhidot isNorth M₁ a₁ r₁ XY.1 XY.2) := by
    unfold blOutgoingPhidot
    exact (contDiff_const.add ((contDiff_const.mul hSig).mul hrdot)).div hA hA_ne
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa [blOutgoingNullVec4] using (contDiff_const : ContDiff ℝ n fun _ : ℝ × ℝ => (1 : ℝ))
  · simpa [blOutgoingNullVec4] using hrdot
  · simpa [blOutgoingNullVec4] using hphidot.neg.mul contDiff_snd
  · simpa [blOutgoingNullVec4] using hphidot.mul contDiff_fst

/-- Exact covector components `(g_K(z) * L₀)_α` at `z = (vK₁, r₁, X, Y)`:
the angular components `α = 2, 3` vanish identically, `(g_K * L₀)_1 = Σ₁ / √A₁ > 0`, and
`L₀ᵀ g_K L₀ = 0` across both stereographic charts (including the poles and flat Minkowski `M₁ = a₁ = 0`). -/
lemma blOutgoingNull_pairings (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ X Y : ℝ) :
    let z := mkVec4 vK₁ r₁ X Y
    let g := kerrIngoingPolarMetric4 isNorth M₁ a₁ z
    let L₀ := blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y
    let y := stereoY isNorth X Y
    bilinForm4 g L₀ L₀ = 0 ∧
    bilinForm4 g L₀ (basisVec4 2) = 0 ∧
    bilinForm4 g L₀ (basisVec4 3) = 0 ∧
    bilinForm4 g (basisVec4 1) L₀ = kerrSigma a₁ r₁ y / Real.sqrt (kerrBL_A M₁ a₁ r₁ y) := by
  intro z g L₀ y
  have hA_pos : 0 < kerrBL_A M₁ a₁ r₁ y := kerrBL_A_pos isNorth hM₁ hr₁ a₁ X Y
  have hA_ne : kerrBL_A M₁ a₁ r₁ y ≠ 0 := ne_of_gt hA_pos
  set sqA := Real.sqrt (kerrBL_A M₁ a₁ r₁ y)
  have hsqA_pos : 0 < sqA := Real.sqrt_pos.mpr hA_pos
  have hsqA_ne : sqA ≠ 0 := ne_of_gt hsqA_pos
  have hsqA_sq : sqA ^ 2 = kerrBL_A M₁ a₁ r₁ y := Real.sq_sqrt (le_of_lt hA_pos)
  have hSig_pos : 0 < kerrSigma a₁ r₁ y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr₁, sq_nonneg (a₁ * y)]
  have hSig_ne : kerrSigma a₁ r₁ y ≠ 0 := ne_of_gt hSig_pos
  have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hden_pos : 0 < r₁ ^ 2 + a₁ ^ 2 + sqA := by
    nlinarith [sq_pos_of_pos hr₁, sq_nonneg a₁, hsqA_pos]
  have hden_ne : r₁ ^ 2 + a₁ ^ 2 + sqA ≠ 0 := ne_of_gt hden_pos
  set rdot := blOutgoingRdot isNorth M₁ a₁ r₁ X Y with hrdot_eq
  set phidot := blOutgoingPhidot isNorth M₁ a₁ r₁ X Y with hphidot_eq
  have hrdot_def : rdot = kerrDelta M₁ a₁ r₁ / (r₁ ^ 2 + a₁ ^ 2 + sqA) := rfl
  have hphidot_def : phidot = (2 * M₁ * a₁ * r₁ + a₁ * kerrSigma a₁ r₁ y * rdot) /
      kerrBL_A M₁ a₁ r₁ y := rfl
  -- Key azimuthal orthogonality relation `H03 + rdot * H13 + phidot * H33 = 0`:
  have hazim : (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) + rdot * (-a₁) +
      phidot * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
        kerrSigma a₁ r₁ y) = 0 := by
    have hA_unfold : (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2) =
        kerrBL_A M₁ a₁ r₁ y := rfl
    rw [hA_unfold, hphidot_def]
    field_simp [hSig_ne, hA_ne]
    ring
  have hgz : g =
      let p := 1 + (X ^ 2 + Y ^ 2)
      let D := kerrIngoingPolarData4 M₁ a₁
      let Q := if isNorth then D.Qpos r₁ y else D.Qneg r₁ y
      !![D.F00 r₁ y, 1, (-4 * Y * D.H03 r₁ y) / p ^ 2, (4 * X * D.H03 r₁ y) / p ^ 2;
         1, 0, (-4 * Y * D.H13 r₁ y) / p ^ 2, (4 * X * D.H13 r₁ y) / p ^ 2;
         (-4 * Y * D.H03 r₁ y) / p ^ 2, (-4 * Y * D.H13 r₁ y) / p ^ 2,
           (4 / p ^ 2) * (D.H33 r₁ y + (2 * X ^ 2 / p) * Q), (8 * X * Y / p ^ 3) * Q;
         (4 * X * D.H03 r₁ y) / p ^ 2, (4 * X * D.H13 r₁ y) / p ^ 2,
           (8 * X * Y / p ^ 3) * Q, (4 / p ^ 2) * (D.H33 r₁ y + (2 * Y ^ 2 / p) * Q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [g, z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
      simp [kerrIngoingPolarData4]
  have hL2 : bilinForm4 g L₀ (basisVec4 2) = 0 := by
    rw [hgz]
    unfold bilinForm4
    simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
    dsimp only [kerrIngoingPolarData4]
    set P := 1 + (X ^ 2 + Y ^ 2)
    set Q := if isNorth
      then -((1 + y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
      else -((1 - y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
    have hlin : (-4 * Y * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y)) / P ^ 2 +
        (-4 * Y * (-a₁)) / P ^ 2 * rdot +
        4 / P ^ 2 * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
          kerrSigma a₁ r₁ y + 2 * X ^ 2 / P * Q) * (-phidot * Y) +
        8 * X * Y / P ^ 3 * Q * (phidot * X) =
        (-4 * Y / P ^ 2) * ((-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) + rdot * (-a₁) +
          phidot * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
            kerrSigma a₁ r₁ y)) := by
      field_simp [hp_ne]; ring
    rw [hlin, hazim, mul_zero]
  have hL3 : bilinForm4 g L₀ (basisVec4 3) = 0 := by
    rw [hgz]
    unfold bilinForm4
    simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
    dsimp only [kerrIngoingPolarData4]
    set P := 1 + (X ^ 2 + Y ^ 2)
    set Q := if isNorth
      then -((1 + y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
      else -((1 - y) * a₁ ^ 2 * (kerrSigma a₁ r₁ y + 2 * M₁ * r₁)) / kerrSigma a₁ r₁ y
    have hlin : (4 * X * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y)) / P ^ 2 +
        (4 * X * (-a₁)) / P ^ 2 * rdot +
        8 * X * Y / P ^ 3 * Q * (-phidot * Y) +
        4 / P ^ 2 * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
          kerrSigma a₁ r₁ y + 2 * Y ^ 2 / P * Q) * (phidot * X) =
        (4 * X / P ^ 2) * ((-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) + rdot * (-a₁) +
          phidot * (((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2)) /
            kerrSigma a₁ r₁ y)) := by
      field_simp [hp_ne]; ring
    rw [hlin, hazim, mul_zero]
  have hs2 : 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 = 1 - y ^ 2 :=
    (one_sub_stereoY_sq isNorth X Y).symm
  have hcr : bilinForm4 g (basisVec4 1) L₀ = kerrSigma a₁ r₁ y / sqA := by
    rw [hgz]
    unfold bilinForm4
    simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
    dsimp only [kerrIngoingPolarData4]
    have h1 : 1 + (-4 * Y * -a₁) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-phidot * Y) +
        4 * X * -a₁ / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (phidot * X) =
        1 - a₁ * (4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * phidot := by
      field_simp [hp_ne]; ring
    rw [h1, hs2, hphidot_def, hrdot_def]
    have hA_rel := kerrBL_A_eq M₁ a₁ r₁ y
    have hA_def : kerrBL_A M₁ a₁ r₁ y =
        (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y ^ 2) := rfl
    apply sub_eq_zero.mp
    field_simp [hA_ne, hden_ne, hsqA_ne]
    linear_combination
      (kerrSigma a₁ r₁ y * (r₁ ^ 2 + a₁ ^ 2)) * hsqA_sq +
      (sqA * (r₁ ^ 2 + a₁ ^ 2 + sqA)) * hA_rel +
      (-kerrSigma a₁ r₁ y * sqA) * hA_def
  have hsym : g.IsSymm := by
    ext i j; rw [hgz]; fin_cases i <;> fin_cases j <;> rfl
  have hL00 : bilinForm4 g L₀ L₀ = 0 := by
    have hdecomp : L₀ = basisVec4 0 + rdot • basisVec4 1 +
        (-phidot * Y) • basisVec4 2 + (phidot * X) • basisVec4 3 := by
      ext i; fin_cases i <;> simp [L₀, blOutgoingNullVec4, ← hrdot_eq, ← hphidot_eq, basisVec4_apply]
    have hbilin_add_r : ∀ A B C : Vec4, bilinForm4 g A (B + C) = bilinForm4 g A B + bilinForm4 g A C := by
      intro A B C; unfold bilinForm4
      simp only [PiLp.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hbilin_smul_r : ∀ A B : Vec4, ∀ c : ℝ, bilinForm4 g A (c • B) = c * bilinForm4 g A B := by
      intro A B c; unfold bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hL1 : bilinForm4 g L₀ (basisVec4 1) = kerrSigma a₁ r₁ y / sqA := by
      unfold bilinForm4 at hcr ⊢
      calc ∑ i : Fin 4, ∑ j : Fin 4, g i j * L₀ i * basisVec4 1 j
          = ∑ j : Fin 4, ∑ i : Fin 4, g i j * L₀ i * basisVec4 1 j := Finset.sum_comm
        _ = ∑ j : Fin 4, ∑ i : Fin 4, g j i * basisVec4 1 j * L₀ i :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [hsym.apply j i]; ring
        _ = kerrSigma a₁ r₁ y / sqA := hcr
    have hL0 : bilinForm4 g L₀ (basisVec4 0) =
        -(1 - 2 * M₁ * r₁ / kerrSigma a₁ r₁ y) + rdot +
          (1 - y ^ 2) * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) * phidot := by
      rw [hgz]
      unfold bilinForm4
      simp only [L₀, blOutgoingNullVec4, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
        basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hrdot_eq, ← hphidot_eq, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add]
      dsimp only [kerrIngoingPolarData4]
      have h0 : -(1 - 2 * M₁ * r₁ / kerrSigma a₁ r₁ y) + rdot +
          (-4 * Y * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y)) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-phidot * Y) +
          4 * X * (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (phidot * X) =
          -(1 - 2 * M₁ * r₁ / kerrSigma a₁ r₁ y) + rdot +
            (4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) *
              (-2 * M₁ * a₁ * r₁ / kerrSigma a₁ r₁ y) * phidot := by
        field_simp [hp_ne]; ring
      rw [h0, hs2]
    calc bilinForm4 g L₀ L₀
        = bilinForm4 g L₀ (basisVec4 0 + rdot • basisVec4 1 +
            (-phidot * Y) • basisVec4 2 + (phidot * X) • basisVec4 3) := by
          conv_rhs => rw [← hdecomp]
      _ = bilinForm4 g L₀ (basisVec4 0) + rdot * bilinForm4 g L₀ (basisVec4 1) +
            (-phidot * Y) * bilinForm4 g L₀ (basisVec4 2) +
            (phidot * X) * bilinForm4 g L₀ (basisVec4 3) := by
          rw [hbilin_add_r, hbilin_add_r, hbilin_add_r, hbilin_smul_r, hbilin_smul_r, hbilin_smul_r]
      _ = 0 := by
          rw [hL0, hL1, hL2, hL3, mul_zero, mul_zero, add_zero, add_zero, hphidot_def, hrdot_def]
          have hSig_def : kerrSigma a₁ r₁ y = r₁ ^ 2 + a₁ ^ 2 * y ^ 2 := rfl
          have hΔ_def : kerrDelta M₁ a₁ r₁ = r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2 := rfl
          have hA_def : kerrBL_A M₁ a₁ r₁ y =
              (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2) := rfl
          have hsq2 : sqA ^ 2 =
              (r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2) := by
            rw [hsqA_sq, hA_def]
          have hsq3 : sqA ^ 3 = sqA *
              ((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2)) := by
            rw [show sqA ^ 3 = sqA * sqA ^ 2 by ring, hsq2]
          have hsq4 : sqA ^ 4 =
              ((r₁ ^ 2 + a₁ ^ 2) ^ 2 - a₁ ^ 2 * (r₁ ^ 2 - 2 * M₁ * r₁ + a₁ ^ 2) * (1 - y ^ 2)) ^ 2 := by
            rw [show sqA ^ 4 = (sqA ^ 2) ^ 2 by ring, hsq2]
          apply sub_eq_zero.mp
          field_simp [hSig_ne, hA_ne, hden_ne, hsqA_ne]
          rw [hSig_def, hΔ_def, hA_def]
          ring_nf
          simp only [hsq4, hsq3, hsq2]
          ring
  exact ⟨hL00, hL2, hL3, hcr⟩

lemma blOutgoingNull_cr_pos (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ X Y : ℝ) :
    0 < bilinForm4 (kerrIngoingPolarMetric4 isNorth M₁ a₁ (mkVec4 vK₁ r₁ X Y))
          (basisVec4 1) (blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y) := by
  rw [(blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ X Y).2.2.2]
  have hSig : 0 < kerrSigma a₁ r₁ (stereoY isNorth X Y) := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr₁, sq_nonneg (a₁ * stereoY isNorth X Y)]
  exact div_pos hSig (Real.sqrt_pos.mpr (kerrBL_A_pos isNorth hM₁ hr₁ a₁ X Y))

lemma blOutgoingNullVec4_halfTurn (isNorth : Bool) (M₁ a₁ r₁ X Y : ℝ) :
    blOutgoingNullVec4 isNorth M₁ a₁ r₁ (-X) (-Y) =
      halfTurnPolar4 (blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y) := by
  have hy : stereoY isNorth (-X) (-Y) = stereoY isNorth X Y := by
    unfold stereoY; ring
  have hrdot : blOutgoingRdot isNorth M₁ a₁ r₁ (-X) (-Y) =
      blOutgoingRdot isNorth M₁ a₁ r₁ X Y := by
    unfold blOutgoingRdot; simp only [hy]
  have hphidot : blOutgoingPhidot isNorth M₁ a₁ r₁ (-X) (-Y) =
      blOutgoingPhidot isNorth M₁ a₁ r₁ X Y := by
    unfold blOutgoingPhidot; simp only [hy, hrdot]
  ext i
  fin_cases i <;>
    simp [blOutgoingNullVec4, halfTurnPolar4, hrdot, hphidot]

lemma stereoY_stereoTransition_pair {X Y : ℝ} (hXY : X ^ 2 + Y ^ 2 ≠ 0) :
    stereoY false (X / (X ^ 2 + Y ^ 2)) (Y / (X ^ 2 + Y ^ 2)) = stereoY true X Y := by
  unfold stereoY poleSign
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hp : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hpm : 1 + ((X / (X ^ 2 + Y ^ 2)) ^ 2 + (Y / (X ^ 2 + Y ^ 2)) ^ 2) ≠ 0 :=
    one_add_sq_add_sq_ne_zero _ _
  apply sub_eq_zero.mp
  field_simp [hXY, hp, hpm]
  ring

lemma blOutgoingNullVec4_stereoTransition (M₁ a₁ vK₁ r₁ : ℝ) {X Y : ℝ}
    (hXY : X ^ 2 + Y ^ 2 ≠ 0) :
    let z := mkVec4 vK₁ r₁ X Y
    let ρ2 := X ^ 2 + Y ^ 2
    jacobianMat4 stereoTransition4 z *ᵥ blOutgoingNullVec4 true M₁ a₁ r₁ X Y =
      blOutgoingNullVec4 false M₁ a₁ r₁ (X / ρ2) (Y / ρ2) := by
  intro z ρ2
  have hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := by simpa [z] using hXY
  have hy := stereoY_stereoTransition_pair hXY
  have hrdot : blOutgoingRdot false M₁ a₁ r₁ (X / ρ2) (Y / ρ2) =
      blOutgoingRdot true M₁ a₁ r₁ X Y := by
    unfold blOutgoingRdot; simp only [ρ2, hy]
  have hphidot : blOutgoingPhidot false M₁ a₁ r₁ (X / ρ2) (Y / ρ2) =
      blOutgoingPhidot true M₁ a₁ r₁ X Y := by
    unfold blOutgoingPhidot; simp only [ρ2, hy, hrdot]
  rw [jacobianMat4_stereoTransition4 hz]
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      blOutgoingNullVec4, z, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hrdot, hphidot]
  · ring
  · ring
  · dsimp [ρ2]; field_simp [hXY]; ring
  · dsimp [ρ2]; field_simp [hXY]; ring

/-! #### 4B. Real-Analytic Banach-Algebra Lift of Polar Kerr Christoffel Symbols on `C([0, 1])` -/

abbrev BCF01 := UnitInterval01 →ᵇ ℝ

def constBCF01 : ℝ →L[ℝ] BCF01 :=
  LinearMap.mkContinuous
    { toFun := fun c => BoundedContinuousFunction.const UnitInterval01 c
      map_add' := fun a b => by ext s; simp
      map_smul' := fun r a => by ext s; simp }
    1
    (fun c => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun s => le_rfl)

@[simp]
lemma constBCF01_apply (c : ℝ) (s : UnitInterval01) : constBCF01 c s = c := rfl

def vecAtBCF01 (γ : Fin 4 → BCF01) (s : UnitInterval01) : Vec4 :=
  WithLp.toLp 2 fun i => γ i s

@[simp]
lemma vecAtBCF01_apply (γ : Fin 4 → BCF01) (s : UnitInterval01) (i : Fin 4) :
    vecAtBCF01 γ s i = γ i s := rfl

/-- A scalar field `f : Vec4 → ℝ` on `U` admits a real-analytic (`ContDiffAt ℝ ω`) superposition
lift `(Fin 4 → BCF01) → BCF01` on `{γ | ∀ s ∈ [0, 1], γ(s) ∈ U}`. -/
def LiftableAnalyticOn (U : Set Vec4) (f : Vec4 → ℝ) : Prop :=
  ∃ F : (Fin 4 → BCF01) → BCF01,
    (∀ γ : Fin 4 → BCF01, (∀ s : UnitInterval01, vecAtBCF01 γ s ∈ U) →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) F γ) ∧
    (∀ γ : Fin 4 → BCF01, (∀ s : UnitInterval01, vecAtBCF01 γ s ∈ U) →
      ∀ s : UnitInterval01, F γ s = f (vecAtBCF01 γ s))

lemma LiftableAnalyticOn.congr {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hfg : ∀ z ∈ U, g z = f z) :
    LiftableAnalyticOn U g := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  exact ⟨F, hF_cd, fun γ hγ s => (hF_ev γ hγ s).trans (hfg _ (hγ s)).symm⟩

lemma LiftableAnalyticOn.const (U : Set Vec4) (c : ℝ) :
    LiftableAnalyticOn U (fun _ => c) :=
  ⟨fun _ => constBCF01 c, fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩

lemma LiftableAnalyticOn.coord (U : Set Vec4) (i : Fin 4) :
    LiftableAnalyticOn U (fun z => z i) :=
  ⟨fun γ => γ i,
   fun _ _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) i).contDiff.contDiffAt,
   fun _ _ _ => rfl⟩

lemma LiftableAnalyticOn.add {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g) :
    LiftableAnalyticOn U (fun z => f z + g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ + G γ, fun γ hγ => (hF_cd γ hγ).add (hG_cd γ hγ), fun γ hγ s => ?_⟩
  change F γ s + G γ s = f (vecAtBCF01 γ s) + g (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s, hG_ev γ hγ s]

lemma LiftableAnalyticOn.sub {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g) :
    LiftableAnalyticOn U (fun z => f z - g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ - G γ, fun γ hγ => (hF_cd γ hγ).sub (hG_cd γ hγ), fun γ hγ s => ?_⟩
  change F γ s - G γ s = f (vecAtBCF01 γ s) - g (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s, hG_ev γ hγ s]

lemma LiftableAnalyticOn.neg {U : Set Vec4} {f : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) :
    LiftableAnalyticOn U (fun z => -f z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  refine ⟨fun γ => -F γ, fun γ hγ => (hF_cd γ hγ).neg, fun γ hγ s => ?_⟩
  change -(F γ s) = -f (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s]

lemma LiftableAnalyticOn.mul {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g) :
    LiftableAnalyticOn U (fun z => f z * g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ * G γ, fun γ hγ => (hF_cd γ hγ).mul (hG_cd γ hγ), fun γ hγ s => ?_⟩
  change F γ s * G γ s = f (vecAtBCF01 γ s) * g (vecAtBCF01 γ s)
  rw [hF_ev γ hγ s, hG_ev γ hγ s]

lemma LiftableAnalyticOn.pow {U : Set Vec4} {f : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (m : ℕ) :
    LiftableAnalyticOn U (fun z => (f z) ^ m) := by
  induction m with
  | zero => simpa using LiftableAnalyticOn.const U 1
  | succ m ih =>
    simpa [pow_succ] using ih.mul hf

lemma LiftableAnalyticOn.sum {ι : Type*} (S : Finset ι) {U : Set Vec4}
    {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ S, LiftableAnalyticOn U (f i)) :
    LiftableAnalyticOn U (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LiftableAnalyticOn.const U 0
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr fun z _ => by simp [Finset.sum_insert ha]

lemma LiftableAnalyticOn.prod {ι : Type*} (S : Finset ι) {U : Set Vec4}
    {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ S, LiftableAnalyticOn U (f i)) :
    LiftableAnalyticOn U (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LiftableAnalyticOn.const U 1
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.mul h2).congr fun z _ => by simp [Finset.prod_insert ha]

lemma isUnit_bcf01_of_forall_ne_zero (g : BCF01) (hg : ∀ s : UnitInterval01, g s ≠ 0) :
    ∃ u : BCF01ˣ, ↑u = g ∧ ∀ s : UnitInterval01, (↑u⁻¹ : BCF01) s = (g s)⁻¹ := by
  let g_inv : BCF01 :=
    BoundedContinuousFunction.mkOfCompact ⟨fun s => (g s)⁻¹, g.continuous.inv₀ hg⟩
  have hmul1 : g * g_inv = 1 := by
    ext s; change g s * (g s)⁻¹ = 1; exact mul_inv_cancel₀ (hg s)
  have hmul2 : g_inv * g = 1 := by
    ext s; change (g s)⁻¹ * g s = 1; exact inv_mul_cancel₀ (hg s)
  refine ⟨⟨g, g_inv, hmul1, hmul2⟩, rfl, fun _ => rfl⟩

lemma LiftableAnalyticOn.div {U : Set Vec4} {f g : Vec4 → ℝ}
    (hf : LiftableAnalyticOn U f) (hg : LiftableAnalyticOn U g)
    (hne : ∀ z ∈ U, g z ≠ 0) :
    LiftableAnalyticOn U (fun z => f z / g z) := by
  rcases hf with ⟨F, hF_cd, hF_ev⟩
  rcases hg with ⟨G, hG_cd, hG_ev⟩
  refine ⟨fun γ => F γ * Ring.inverse (G γ), fun γ hγ => ?_, fun γ hγ s => ?_⟩
  · obtain ⟨u, hu_eq, _⟩ := isUnit_bcf01_of_forall_ne_zero (G γ)
      (fun s => by rw [hG_ev γ hγ s]; exact hne _ (hγ s))
    have hinv_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Ring.inverse (G γ) := by
      rw [← hu_eq]
      exact contDiffAt_ringInverse ℝ (n := (⊤ : WithTop ℕ∞)) u
    exact (hF_cd γ hγ).mul (hinv_cd.comp γ (hG_cd γ hγ))
  · obtain ⟨u, hu_eq, hu_inv⟩ := isUnit_bcf01_of_forall_ne_zero (G γ)
      (fun t => by rw [hG_ev γ hγ t]; exact hne _ (hγ t))
    have hri : Ring.inverse (G γ) = (↑u⁻¹ : BCF01) := by
      rw [← hu_eq, Ring.inverse_unit]
    change F γ s * (Ring.inverse (G γ)) s = f (vecAtBCF01 γ s) / g (vecAtBCF01 γ s)
    rw [hri, hu_inv s, hF_ev γ hγ s, hG_ev γ hγ s, div_eq_mul_inv]

/-- A `C¹` scalar field on open `U` such that both `f` and all four partial derivatives `pderiv4 μ f`
admit real-analytic lifts to `BCF01`. -/
def SmoothRationalAnalyticOn (U : Set Vec4) (f : Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ 1 f U ∧ LiftableAnalyticOn U f ∧ ∀ μ : Fin 4, LiftableAnalyticOn U (pderiv4 μ f)

lemma SmoothRationalAnalyticOn.const {U : Set Vec4} (c : ℝ) :
    SmoothRationalAnalyticOn U (fun _ => c) :=
  ⟨contDiffOn_const, LiftableAnalyticOn.const U c,
   fun μ => (LiftableAnalyticOn.const U 0).congr fun z _ => pderiv4_const μ c z⟩

lemma SmoothRationalAnalyticOn.coord {U : Set Vec4} (i : Fin 4) :
    SmoothRationalAnalyticOn U (fun z => z i) :=
  ⟨contDiffOn_coord4 i U, LiftableAnalyticOn.coord U i,
   fun μ => (LiftableAnalyticOn.const U (if i = μ then 1 else 0)).congr
     fun z _ => pderiv4_coord μ i z⟩

lemma SmoothRationalAnalyticOn.add {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g) :
    SmoothRationalAnalyticOn U (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun μ => ((hf.2.2 μ).add (hg.2.2 μ)).congr fun z hz => ?_⟩
  exact pderiv4_add ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) μ

lemma SmoothRationalAnalyticOn.sub {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g) :
    SmoothRationalAnalyticOn U (fun z => f z - g z) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun μ => ((hf.2.2 μ).sub (hg.2.2 μ)).congr fun z hz => ?_⟩
  exact pderiv4_sub ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) μ

lemma SmoothRationalAnalyticOn.neg {U : Set Vec4} (hU : IsOpen U) {f : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) :
    SmoothRationalAnalyticOn U (fun z => -f z) := by
  simpa [zero_sub] using (SmoothRationalAnalyticOn.const 0).sub hU hf

lemma SmoothRationalAnalyticOn.mul {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g) :
    SmoothRationalAnalyticOn U (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, fun μ =>
    (((hf.2.2 μ).mul hg.2.1).add (hf.2.1.mul (hg.2.2 μ))).congr fun z hz => ?_⟩
  exact pderiv4_mul ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) μ

lemma SmoothRationalAnalyticOn.pow {U : Set Vec4} (hU : IsOpen U) {f : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (m : ℕ) :
    SmoothRationalAnalyticOn U (fun z => (f z) ^ m) := by
  induction m with
  | zero => simpa using SmoothRationalAnalyticOn.const (U := U) 1
  | succ m ih => simpa [pow_succ] using ih.mul hU hf

lemma SmoothRationalAnalyticOn.div {U : Set Vec4} (hU : IsOpen U) {f g : Vec4 → ℝ}
    (hf : SmoothRationalAnalyticOn U f) (hg : SmoothRationalAnalyticOn U g)
    (hne : ∀ z ∈ U, g z ≠ 0) :
    SmoothRationalAnalyticOn U (fun z => f z / g z) := by
  refine ⟨hf.1.div hg.1 hne, hf.2.1.div hg.2.1 hne, fun μ =>
    ((((hf.2.2 μ).mul hg.2.1).sub (hf.2.1.mul (hg.2.2 μ))).div
      (hg.2.1.pow 2) (fun z hz => pow_ne_zero 2 (hne z hz))).congr fun z hz => ?_⟩
  exact pderiv4_div_of_ne ((hf.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    ((hg.1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) (hne z hz) μ

lemma smoothRationalAnalyticOn_kerrIngoingPolarMetric4
    (isNorth : Bool) (M a : ℝ) (α β : Fin 4) :
    SmoothRationalAnalyticOn kerrPositiveRadiusDomain4
      (fun z => kerrIngoingPolarMetric4 isNorth M a z α β) := by
  let U := kerrPositiveRadiusDomain4
  have hU : IsOpen U := isOpen_kerrPositiveRadiusDomain4
  have hc0 := SmoothRationalAnalyticOn.coord (U := U) 0
  have hc1 := SmoothRationalAnalyticOn.coord (U := U) 1
  have hc2 := SmoothRationalAnalyticOn.coord (U := U) 2
  have hc3 := SmoothRationalAnalyticOn.coord (U := U) 3
  have hρ2 : SmoothRationalAnalyticOn U (fun z => (z 2) ^ 2 + (z 3) ^ 2) :=
    (hc2.pow hU 2).add hU (hc3.pow hU 2)
  have hp : SmoothRationalAnalyticOn U (fun z => 1 + ((z 2) ^ 2 + (z 3) ^ 2)) :=
    (SmoothRationalAnalyticOn.const 1).add hU hρ2
  have hp_ne : ∀ z ∈ U, 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 :=
    fun z _ => one_add_sq_add_sq_ne_zero (z 2) (z 3)
  have hy : SmoothRationalAnalyticOn U (fun z => stereoY isNorth (z 2) (z 3)) := by
    unfold stereoY
    exact ((SmoothRationalAnalyticOn.const (poleSign isNorth)).mul hU
      ((SmoothRationalAnalyticOn.const 1).sub hU hρ2)).div hU hp hp_ne
  have hSig : SmoothRationalAnalyticOn U
      (fun z => kerrSigma a (z 1) (stereoY isNorth (z 2) (z 3))) := by
    unfold kerrSigma
    exact (hc1.pow hU 2).add hU ((SmoothRationalAnalyticOn.const (a ^ 2)).mul hU (hy.pow hU 2))
  have hSig_ne : ∀ z ∈ U, kerrSigma a (z 1) (stereoY isNorth (z 2) (z 3)) ≠ 0 := by
    intro z hz
    have hr : 0 < z 1 := hz
    unfold kerrSigma
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg (a * stereoY isNorth (z 2) (z 3))])
  have hΔ : SmoothRationalAnalyticOn U (fun z => kerrDelta M a (z 1)) := by
    unfold kerrDelta
    exact ((hc1.pow hU 2).sub hU
      (((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1))).add hU
      (SmoothRationalAnalyticOn.const (a ^ 2))
  have hF00 : SmoothRationalAnalyticOn U
      (fun z => (kerrIngoingPolarData4 M a).F00 (z 1) (stereoY isNorth (z 2) (z 3))) := by
    dsimp only [kerrIngoingPolarData4]
    exact ((SmoothRationalAnalyticOn.const 1).sub hU
      ((((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1)).div hU hSig hSig_ne)).neg hU
  have hH03 : SmoothRationalAnalyticOn U
      (fun z => (kerrIngoingPolarData4 M a).H03 (z 1) (stereoY isNorth (z 2) (z 3))) := by
    dsimp only [kerrIngoingPolarData4]
    exact (((SmoothRationalAnalyticOn.const (-2 * M * a)).mul hU hc1)).div hU hSig hSig_ne
  have hH33 : SmoothRationalAnalyticOn U
      (fun z => (kerrIngoingPolarData4 M a).H33 (z 1) (stereoY isNorth (z 2) (z 3))) := by
    dsimp only [kerrIngoingPolarData4]
    exact ((((hc1.pow hU 2).add hU (SmoothRationalAnalyticOn.const (a ^ 2))).pow hU 2).sub hU
      (((SmoothRationalAnalyticOn.const (a ^ 2)).mul hU hΔ).mul hU
        ((SmoothRationalAnalyticOn.const 1).sub hU (hy.pow hU 2)))).div hU hSig hSig_ne
  have hQ : SmoothRationalAnalyticOn U
      (fun z => if isNorth
        then (kerrIngoingPolarData4 M a).Qpos (z 1) (stereoY isNorth (z 2) (z 3))
        else (kerrIngoingPolarData4 M a).Qneg (z 1) (stereoY isNorth (z 2) (z 3))) := by
    cases isNorth <;> dsimp only [ ↓reduceIte, Bool.false_eq_true, kerrIngoingPolarData4]
    · exact (((((SmoothRationalAnalyticOn.const 1).sub hU hy).mul hU
        (SmoothRationalAnalyticOn.const (a ^ 2))).mul hU
        (hSig.add hU ((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1))).neg hU).div
        hU hSig hSig_ne
    · exact (((((SmoothRationalAnalyticOn.const 1).add hU hy).mul hU
        (SmoothRationalAnalyticOn.const (a ^ 2))).mul hU
        (hSig.add hU ((SmoothRationalAnalyticOn.const (2 * M)).mul hU hc1))).neg hU).div
        hU hSig hSig_ne
  -- Assemble each matrix entry of `stereoSym2OfPolarData4 isNorth (kerrIngoingPolarData4 M a)`:
  fin_cases α <;> fin_cases β <;>
    dsimp only [kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · exact hF00
  · exact SmoothRationalAnalyticOn.const 1
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const 0)).sub hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc3).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const 0)).add hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact SmoothRationalAnalyticOn.const 1
  · exact SmoothRationalAnalyticOn.const 0
  · exact ((((SmoothRationalAnalyticOn.const (-4)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const 0)).sub hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc3).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const (-4)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact (((SmoothRationalAnalyticOn.const 4).div hU (hp.pow hU 2)
      (fun z hz => pow_ne_zero 2 (hp_ne z hz))).mul hU
      (hH33.add hU ((((SmoothRationalAnalyticOn.const 2).mul hU (hc2.pow hU 2)).div hU hp hp_ne).mul
        hU hQ))).add hU
      (((((SmoothRationalAnalyticOn.const (32 * poleSign isNorth)).mul hU hc2).mul hU hc3).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0))
  · exact ((((((SmoothRationalAnalyticOn.const 8).mul hU hc2).mul hU hc3).div hU
      (hp.pow hU 3) (fun z hz => pow_ne_zero 3 (hp_ne z hz))).mul hU hQ)).sub hU
      (((((SmoothRationalAnalyticOn.const (16 * poleSign isNorth)).mul hU
        ((hc2.pow hU 2).sub hU (hc3.pow hU 2))).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0)))
  · exact ((((SmoothRationalAnalyticOn.const (-4 * poleSign isNorth)).mul hU hc3).mul hU
      (SmoothRationalAnalyticOn.const 0)).add hU
      (((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU hH03)).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((SmoothRationalAnalyticOn.const 4).mul hU hc2).mul hU
      (SmoothRationalAnalyticOn.const (-a)))).div hU
      (hp.pow hU 2) (fun z hz => pow_ne_zero 2 (hp_ne z hz))
  · exact ((((((SmoothRationalAnalyticOn.const 8).mul hU hc2).mul hU hc3).div hU
      (hp.pow hU 3) (fun z hz => pow_ne_zero 3 (hp_ne z hz))).mul hU hQ)).sub hU
      (((((SmoothRationalAnalyticOn.const (16 * poleSign isNorth)).mul hU
        ((hc2.pow hU 2).sub hU (hc3.pow hU 2))).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0)))
  · exact (((SmoothRationalAnalyticOn.const 4).div hU (hp.pow hU 2)
      (fun z hz => pow_ne_zero 2 (hp_ne z hz))).mul hU
      (hH33.add hU ((((SmoothRationalAnalyticOn.const 2).mul hU (hc3.pow hU 2)).div hU hp hp_ne).mul
        hU hQ))).sub hU
      (((((SmoothRationalAnalyticOn.const (32 * poleSign isNorth)).mul hU hc2).mul hU hc3).div hU
        (hp.pow hU 4) (fun z hz => pow_ne_zero 4 (hp_ne z hz))).mul hU
        (SmoothRationalAnalyticOn.const 0))

lemma liftableAnalyticOn_det4 {U : Set Vec4} {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j : Fin 4, LiftableAnalyticOn U (fun z => A z i j)) :
    LiftableAnalyticOn U (fun z => (A z).det) := by
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      LiftableAnalyticOn U (fun z => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, A z (σ i) i) :=
    fun σ => (LiftableAnalyticOn.const U (Equiv.Perm.sign σ : ℝ)).mul
      (LiftableAnalyticOn.prod Finset.univ fun i _ => hA (σ i) i)
  refine (LiftableAnalyticOn.sum Finset.univ fun σ _ => hterm σ).congr fun z _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

lemma liftableAnalyticOn_inv_entry4 {U : Set Vec4} {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j : Fin 4, LiftableAnalyticOn U (fun z => A z i j))
    (hdet : ∀ z ∈ U, (A z).det ≠ 0) (σ ρ : Fin 4) :
    LiftableAnalyticOn U (fun z => (A z)⁻¹ σ ρ) := by
  have hadj : LiftableAnalyticOn U (fun z => (A z).adjugate σ ρ) := by
    have hupd : ∀ i j : Fin 4,
        LiftableAnalyticOn U (fun z => Matrix.updateRow (A z) ρ (Pi.single σ (1 : ℝ)) i j) := by
      intro i j
      by_cases hi : i = ρ
      · subst hi
        exact (LiftableAnalyticOn.const U ((Pi.single σ (1 : ℝ) : Fin 4 → ℝ) j)).congr
          fun z _ => by simp [Matrix.updateRow_self]
      · exact (hA i j).congr fun z _ => by simp [Matrix.updateRow_ne hi]
    exact (liftableAnalyticOn_det4 hupd).congr fun z _ => Matrix.adjugate_apply (A z) σ ρ
  refine (hadj.div (liftableAnalyticOn_det4 hA) hdet).congr fun z hz => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]

lemma liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4
    (isNorth : Bool) (M a : ℝ) (σ μ ν : Fin 4) :
    LiftableAnalyticOn kerrPositiveRadiusDomain4
      (fun z => christoffel4 (kerrIngoingPolarMetric4 isNorth M a) z σ μ ν) := by
  let U := kerrPositiveRadiusDomain4
  have hg := smoothRationalAnalyticOn_kerrIngoingPolarMetric4 isNorth M a
  have hdet : ∀ z ∈ U, (kerrIngoingPolarMetric4 isNorth M a z).det ≠ 0 := fun z hz =>
    ne_of_lt ((satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M a).lorentzian z hz).det_neg
  unfold christoffel4
  exact (LiftableAnalyticOn.const U (1 / 2 : ℝ)).mul
    (LiftableAnalyticOn.sum Finset.univ fun ρ _ =>
      (liftableAnalyticOn_inv_entry4 (fun i j => (hg i j).2.1) hdet σ ρ).mul
        ((((hg ν ρ).2.2 μ).add ((hg μ ρ).2.2 ν)).sub ((hg μ ν).2.2 ρ)))

end TruthMines.SubextremalKerrHorizonGluing
