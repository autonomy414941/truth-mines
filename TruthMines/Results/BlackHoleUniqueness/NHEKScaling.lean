module

public import TruthMines.Results.BlackHoleUniqueness.DistortedExtremalKerrPolarCharts

/-!
# Near-Horizon Boost Scaling Family and Cylinder-to-Stereographic Smoothness

Defines the 1-parameter near-horizon boost dilation `D_s(v, r, y, φ) = (v / s, s r, y, φ)` and the
division-free rescaled metric family `dekScaledMetric4 a₀ N q s`, whose `s → 0` limit is
`nhekMetric4 a₀` for every multipole truncation `(N, q)`.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-- Near-horizon boost dilation `D_s(v, r, z₂, z₃) = (v / s, s * r, z₂, z₃)`. -/
def nhekBoostDilation4 (s : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (x 0 / s) (s * x 1) (x 2) (x 3)

lemma contDiff_nhekBoostDilation4 (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekBoostDilation4 s) := by
  have heq : nhekBoostDilation4 s = fun x : Vec4 =>
      (x 0 / s) • basisVec4 0 + (s * x 1) • basisVec4 1 +
        (x 2) • basisVec4 2 + (x 3) • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [nhekBoostDilation4, mkVec4, basisVec4_apply]
  rw [heq]
  exact (((((contDiff_coord4 0).div_const s).smul contDiff_const).add
    ((contDiff_const.mul (contDiff_coord4 1)).smul contDiff_const)).add
    ((contDiff_coord4 2).smul contDiff_const)).add
    ((contDiff_coord4 3).smul contDiff_const)

lemma jacobianMat4_nhekBoostDilation4 (s : ℝ) (x : Vec4) :
    jacobianMat4 (nhekBoostDilation4 s) x =
      !![1 / s, 0, 0, 0;
         0,     s, 0, 0;
         0,     0, 1, 0;
         0,     0, 0, 1] := by
  have hd0 : DifferentiableAt ℝ (fun z : Vec4 => z 0 / s) x :=
    ((contDiff_coord4 (n := 1) 0).div_const s).differentiable one_ne_zero x
  have hd1 : DifferentiableAt ℝ (fun z : Vec4 => s * z 1) x :=
    (contDiff_const.mul (contDiff_coord4 (n := 1) 1)).differentiable one_ne_zero x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, nhekBoostDilation4, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · have h : (fun z : Vec4 => z 0 / s) = fun z : Vec4 => (1 / s) * z 0 := by ext z; ring
    rw [h, pderiv4_const_mul (differentiableAt_coord4 0 x) (1 / s) 0, pderiv4_coord 0 0 x]; simp
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · rw [pderiv4_const_mul (differentiableAt_coord4 1 x) s 1, pderiv4_coord 1 1 x]; simp
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · exact pderiv4_coord 0 2 x
  · exact pderiv4_coord 1 2 x
  · exact pderiv4_coord 2 2 x
  · exact pderiv4_coord 3 2 x
  · exact pderiv4_coord 0 3 x
  · exact pderiv4_coord 1 3 x
  · exact pderiv4_coord 2 3 x
  · exact pderiv4_coord 3 3 x

lemma det_jacobianMat4_nhekBoostDilation4 {s : ℝ} (hs : s ≠ 0) (x : Vec4) :
    (jacobianMat4 (nhekBoostDilation4 s) x).det = 1 := by
  rw [jacobianMat4_nhekBoostDilation4 s x, det_block2_2_mat4]
  field_simp [hs]
  ring

/-- Division-free 1-parameter rescaled distorted extremal Kerr family `D_s^* G_{a₀, N, q}`, smooth
across `s = 0` with `s = 0` limit `nhekMetric4 a₀`. -/
def dekScaledMetric4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (s : ℝ) (x : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let rs := s * r
  let den := dekDen a₀ N q rs y
  let g00 := (-a₀ ^ 2 * r ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) +
      (4 * a₀ * rs + rs ^ 2) * (y ^ 2 - 1)) +
      a₀ ^ 2 * dekDDt a₀ N q rs y * s ^ 2 * r ^ 4) / den
  let g01 := dekF01 a₀ N q rs y / den
  let g03 := (-a₀ * r * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * rs * (y ^ 2 + 7) +
      4 * a₀ * rs ^ 2 + rs ^ 3) +
      a₀ * dekDDt a₀ N q rs y * s ^ 3 * r ^ 4 +
      4 * a₀ ^ 2 * s ^ 2 * r ^ 3 * dekCombCt a₀ N q rs y) / den
  let g11 := s ^ 2 * dekF11 a₀ N q rs y / den
  let g13 := s * dekF13 a₀ N q rs y / den
  let g22 := dekBs a₀ N q rs y * dekEVs N q rs y / (dekEUs N q rs y * (1 - y ^ 2))
  let g33 := dekF33 a₀ N q rs y / den
  !![g00, g01, 0,   g03;
     g01, g11, 0,   g13;
     0,   0,   g22, 0;
     g03, g13, 0,   g33]

lemma dekScaledMetric4_eq_pullback (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0) (x : Vec4) :
    dekScaledMetric4 a₀ N q s x =
      pullbackSym2_4 (nhekBoostDilation4 s) (distortedExtremalKerrMetric4 a₀ N q) x := by
  have hl : ∀ a u d : ℝ, a * (u / d) = (a * u) / d := fun _ _ _ => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  have hr : ∀ u d b : ℝ, (u / d) * b = (u * b) / d := fun _ _ _ => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  unfold pullbackSym2_4
  rw [jacobianMat4_nhekBoostDilation4 s x]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dekScaledMetric4, distortedExtremalKerrMetric4, nhekBoostDilation4,
      dekF00, dekF03, mkVec4_one, mkVec4_two, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, one_div, hl, hr, zero_div] <;>
    try field_simp [hs]

lemma dekScaledMetric4_zero {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    dekScaledMetric4 a₀ N q 0 x = nhekMetric4 a₀ x := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  have h1p' : (x 2) ^ 2 + 1 ≠ 0 := by positivity
  have hEUs0 : dekEUs N q 0 (x 2) = 1 := by simp [dekEUs]
  have hEVs0 : dekEVs N q 0 (x 2) = 1 := by simp [dekEVs]
  have hBs0 : dekBs a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) := by
    unfold dekBs; simp; ring
  have hDen0 : dekDen a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) := by
    unfold dekDen; rw [hEUs0, hBs0]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dekScaledMetric4, nhekMetric4, dekF01, dekF33, extKerrGamma0, extKerrGyy,
      extKerrGpp, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero, sub_zero, zero_div,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    try (
      try rw [show dekDen a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) from hDen0]
      try rw [show dekBs a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) from hBs0,
              show dekEVs N q 0 (x 2) = 1 from hEVs0,
              show dekEUs N q 0 (x 2) = 1 from hEUs0]
      apply sub_eq_zero.mp
      field_simp [ha2, h1p, h1p']
      ring)

/-- Division-free difference `(D_s^* G_Kerr - g_NHEK) / s` for undistorted extremal Kerr (`q = 0`). -/
def extremalKerrScaledRem4 (a₀ s : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let rs := s * r
  let B := (a₀ + rs) ^ 2 + a₀ ^ 2 * y ^ 2
  let S := 1 + y ^ 2
  let d00 := -2 * a₀ ^ 2 * r ^ 3 * (a₀ * y ^ 4 - 6 * a₀ * y ^ 2 + a₀ - 3 * rs * y ^ 2 + rs) /
    (S * B)
  let d03 := -a₀ * r ^ 2 * (y ^ 2 - 1) *
    (a₀ ^ 2 * y ^ 4 + 8 * a₀ ^ 2 * y ^ 2 - a₀ ^ 2 + 4 * a₀ * rs * y ^ 2 +
      rs ^ 2 * y ^ 2 + rs ^ 2) / (S * B)
  let d13 := a₀ * (y ^ 2 - 1)
  let d22 := r * (2 * a₀ + rs) / (1 - y ^ 2)
  let d33 := -r * (y ^ 2 - 1) *
    (8 * a₀ ^ 3 * y ^ 2 + a₀ ^ 2 * rs * y ^ 4 + 8 * a₀ ^ 2 * rs * y ^ 2 + 3 * a₀ ^ 2 * rs +
      4 * a₀ * rs ^ 2 * y ^ 2 + 4 * a₀ * rs ^ 2 + rs ^ 3 * y ^ 2 + rs ^ 3) / (S * B)
  !![d00, 0,   0,   d03;
     0,   0,   0,   d13;
     0,   0,   d22, 0;
     d03, d13, 0,   d33]

lemma dekZero_helpers (a₀ r y : ℝ) :
    dekEUs 2 (fun _ => 0) r y = 1 ∧
    dekEVs 2 (fun _ => 0) r y = 1 ∧
    dekUp 2 (fun _ => 0) r y = 0 ∧
    dekVp 2 (fun _ => 0) r y = 0 ∧
    dekDB a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDCt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDDt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDA3 a₀ 2 (fun _ => 0) r y = 0 ∧
    dekCombCt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekBs a₀ 2 (fun _ => 0) r y = (a₀ + r) ^ 2 + a₀ ^ 2 * y ^ 2 ∧
    dekDen a₀ 2 (fun _ => 0) r y = (a₀ + r) ^ 2 + a₀ ^ 2 * y ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [weylReducedU, weylReducedPhi, weylReducedSigma, weylReducedV,
      dekSh, dekUp, dekVp, dekDA3, dekDB, dekDCt, dekDDt, dekEUs, dekEVs, dekBs, dekDen,
      dekCombCt]; try ring)

lemma dekScaledMetric4_kerr_eq_add_rem {a₀ s : ℝ} {x : Vec4}
    (hB : (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2 ≠ 0) (hx : x ∈ nhekDomain4) :
    dekScaledMetric4 a₀ 2 (fun _ => 0) s x =
      nhekMetric4 a₀ x + (s ^ 1) • extremalKerrScaledRem4 a₀ s x := by
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  have h1my : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  obtain ⟨hEUs, hEVs, hUp, hVp, hDB, _, hDDt, hDA3, hComb, hBs, hDen⟩ :=
    dekZero_helpers a₀ (s * x 1) (x 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dekScaledMetric4, nhekMetric4, extremalKerrScaledRem4,
      dekF01, dekF11, dekF13, dekF33, extKerrGamma0, extKerrGyy, extKerrGpp,
      pow_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mul_zero, add_zero, zero_add] <;>
    try (
      simp only [show dekEUs 2 (fun _ => 0) (s * x 1) (x 2) = 1 from hEUs,
        show dekEVs 2 (fun _ => 0) (s * x 1) (x 2) = 1 from hEVs,
        show dekUp 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hUp,
        show dekVp 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hVp,
        show dekDB a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hDB,
        show dekDDt a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hDDt,
        show dekDA3 a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hDA3,
        show dekCombCt a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hComb,
        show dekBs a₀ 2 (fun _ => 0) (s * x 1) (x 2) = (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2
          from hBs,
        show dekDen a₀ 2 (fun _ => 0) (s * x 1) (x 2) = (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2
          from hDen]
      generalize hB_eq : (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2 = B at hB ⊢
      apply sub_eq_zero.mp
      field_simp [hB, h1p, h1my]
      rw [← hB_eq]
      ring)

/-- Smoothness of `cylToStereo4 isNorth` on `nhekDomain4 = {|x 2| < 1}`. -/
lemma contDiffOn_cylToStereo4 (isNorth : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cylToStereo4 isNorth) nhekDomain4 := by
  intro x hx
  have hlt := abs_lt.mp (show |x 2| < 1 from hx)
  set ε := poleSign isNorth
  have h1my : 0 < 1 - ε * x 2 := by dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have h1py : 0 < 1 + ε * x 2 := by dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have hq_ne : (1 - ε * x 2) / (1 + ε * x 2) ≠ 0 := ne_of_gt (div_pos h1my h1py)
  have hquot : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => (1 - ε * w 2) / (1 + ε * w 2)) x :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_coord4 2 x))).div
      (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_coord4 2 x))) (ne_of_gt h1py)
  have hρ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2))) x :=
    hquot.sqrt hq_ne
  have hcos : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.cos (w 3)) x :=
    Real.contDiff_cos.contDiffAt.comp x (contDiffAt_coord4 3 x)
  have hsin : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.sin (w 3)) x :=
    Real.contDiff_sin.contDiffAt.comp x (contDiffAt_coord4 3 x)
  have heq : cylToStereo4 isNorth = fun w : Vec4 =>
      (w 0) • basisVec4 0 + (w 1) • basisVec4 1 +
      (Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2)) * Real.cos (w 3)) • basisVec4 2 +
      (Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2)) * Real.sin (w 3)) • basisVec4 3 := by
    ext w i; fin_cases i <;> simp [cylToStereo4, ε, basisVec4_apply]
  rw [heq]
  exact (((((contDiffAt_coord4 0 x).smul contDiffAt_const).add
    ((contDiffAt_coord4 1 x).smul contDiffAt_const)).add
    ((hρ.mul hcos).smul contDiffAt_const)).add
    ((hρ.mul hsin).smul contDiffAt_const)).contDiffWithinAt

end TruthMines.BlackHoleUniqueness
