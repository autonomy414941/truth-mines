module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.BlackHoleUniqueness.DistortedExtremalKerr
public import TruthMines.BlackHoleUniqueness.NHEKScaling

/-!
# Standard Extremal Kerr Pullback Bridges and Closed-Form Boyer–Lindquist Weyl Trace Scalars

Establishes the coordinate bridges and algebraic curvature-trace evaluations underlying the unmarked
non-isometry and horizon-jet theorems in `UnmarkedNonIsometry.lean`:

1. **Standard Ingoing Eddington–Finkelstein & Boyer–Lindquist Extremal Kerr Pullback Bridges
   (`extremalKerrMetric4_eq_pullback_standardIngoingEF`,
   `boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF`)**:
   Certifies by explicit `C^∞` coordinate diffeomorphism pullback (`det(DΦ_EF) = 2 a₀² > 0`) that
   `extremalKerrMetric4 a₀ = distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0)` is isometric across the
   entire two-sided horizon domain to textbook ingoing Eddington–Finkelstein extremal Kerr
   (`M = a = a₀`), and on the exterior `r > 0` (`r_BL = a₀ + r > a₀`) to Boyer–Lindquist extremal
   Kerr.
2. **Diffeomorphism-Invariant Algebraic Weyl Trace Scalars & Carter Bivector Diagonalization
   (`mixedRiemannMat4_pullback_on`, `curvatureTrace4_pullback_on`,
   `curvatureTrace4_boyerLindquistExtremalKerr`)**:
   Proves `C³` diffeomorphism pullback invariance of `curvatureTrace4 m g x = tr(M(g)(x)^m)` for
   all `m ∈ ℕ` and evaluates `ℐ₂, ℐ₃, (1/2) ℐ₂² - ℐ₄` in closed rational form on exterior
   Boyer–Lindquist extremal Kerr via rational `6 × 6` bivector conjugation.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Standard ingoing Eddington–Finkelstein and Boyer–Lindquist extremal Kerr bridges -/

/-- Textbook ingoing Eddington–Finkelstein extremal Kerr metric (`M = a = a₀`) in standard
coordinates `z = (v_EF, R, y, φ_EF)` (`R = r_BL`, `y = cos θ`, `Σ = R² + a₀² y²`,
`Δ = (R - a₀)²`):
`ds² = -(1 - 2 a₀ R / Σ) dv_EF² + 2 dv_EF dR - (4 a₀² R (1 - y²) / Σ) dv_EF dφ_EF`
`      - 2 a₀ (1 - y²) dR dφ_EF + (Σ / (1 - y²)) dy²`
`      + ((1 - y²) ((R² + a₀²)² - Δ a₀² (1 - y²)) / Σ) dφ_EF²`. -/
def standardIngoingEFExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1
  let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let g00 := -(1 - 2 * a₀ * R / Sig)
  let g03 := -2 * a₀ ^ 2 * R * (1 - y ^ 2) / Sig
  let g13 := -a₀ * (1 - y ^ 2)
  let g22 := Sig / (1 - y ^ 2)
  let g33 := (1 - y ^ 2) * ((R ^ 2 + a₀ ^ 2) ^ 2 - Del * a₀ ^ 2 * (1 - y ^ 2)) / Sig
  !![g00, 1,   0,   g03;
     1,   0,   0,   g13;
     0,   0,   g22, 0;
     g03, g13, 0,   g33]

/-- Global affine `C^∞` diffeomorphism `(v, r, y, φ) ↦ (2 a₀² v, a₀ + r, y, φ + a₀ v)` mapping
horizon-adapted two-sided coordinates (`{r = 0}` horizon, corotating generator `∂_v`) onto standard
ingoing Eddington–Finkelstein extremal Kerr coordinates (`{R = a₀}` horizon). -/
def efExtremalKerrCoordMap4 (a₀ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (2 * a₀ ^ 2 * x 0) (a₀ + x 1) (x 2) (x 3 + a₀ * x 0)

lemma contDiff_efExtremalKerrCoordMap4 (a₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (efExtremalKerrCoordMap4 a₀) := by
  have heq : efExtremalKerrCoordMap4 a₀ = fun x : Vec4 =>
      (2 * a₀ ^ 2 * x 0) • basisVec4 0 + (a₀ + x 1) • basisVec4 1 +
        (x 2) • basisVec4 2 + (x 3 + a₀ * x 0) • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [efExtremalKerrCoordMap4, mkVec4, basisVec4_apply]
  rw [heq]
  exact (((((contDiff_const.mul (contDiff_coord4 0)).smul contDiff_const).add
    ((contDiff_const.add (contDiff_coord4 1)).smul contDiff_const)).add
    ((contDiff_coord4 2).smul contDiff_const)).add
    (((contDiff_coord4 3).add (contDiff_const.mul (contDiff_coord4 0))).smul contDiff_const))

lemma jacobianMat4_efExtremalKerrCoordMap4 (a₀ : ℝ) (x : Vec4) :
    jacobianMat4 (efExtremalKerrCoordMap4 a₀) x =
      !![2 * a₀ ^ 2, 0, 0, 0;
         0,          1, 0, 0;
         0,          0, 1, 0;
         a₀,         0, 0, 1] := by
  have hd0 : DifferentiableAt ℝ (fun z : Vec4 => 2 * a₀ ^ 2 * z 0) x :=
    (contDiff_const.mul (contDiff_coord4 (n := 1) 0)).differentiable one_ne_zero x
  have hd1 : DifferentiableAt ℝ (fun z : Vec4 => a₀ + z 1) x :=
    (contDiff_const.add (contDiff_coord4 (n := 1) 1)).differentiable one_ne_zero x
  have hd3 : DifferentiableAt ℝ (fun z : Vec4 => z 3 + a₀ * z 0) x :=
    ((contDiff_coord4 (n := 1) 3).add
      (contDiff_const.mul (contDiff_coord4 (n := 1) 0))).differentiable one_ne_zero x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, efExtremalKerrCoordMap4, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [pderiv4_const_mul (differentiableAt_coord4 0 x) (2 * a₀ ^ 2) 0, pderiv4_coord 0 0 x]; simp
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · rw [pderiv4_add (differentiableAt_const a₀) (differentiableAt_coord4 1 x) 1,
      pderiv4_const, pderiv4_coord 1 1 x]; simp
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · exact pderiv4_coord 0 2 x
  · exact pderiv4_coord 1 2 x
  · exact pderiv4_coord 2 2 x
  · exact pderiv4_coord 3 2 x
  · rw [pderiv4_add (differentiableAt_coord4 3 x)
      ((differentiableAt_coord4 0 x).const_mul a₀) 0,
      pderiv4_coord 0 3 x, pderiv4_const_mul (differentiableAt_coord4 0 x) a₀ 0,
      pderiv4_coord 0 0 x]; simp
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · rw [pderiv4_add (differentiableAt_coord4 3 x)
      ((differentiableAt_coord4 0 x).const_mul a₀) 3,
      pderiv4_coord 3 3 x, pderiv4_const_mul (differentiableAt_coord4 0 x) a₀ 3,
      pderiv4_coord 3 0 x]; simp

lemma det_jacobianMat4_efExtremalKerrCoordMap4 (a₀ : ℝ) (x : Vec4) :
    (jacobianMat4 (efExtremalKerrCoordMap4 a₀) x).det = 2 * a₀ ^ 2 := by
  rw [jacobianMat4_efExtremalKerrCoordMap4, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]

/-- Exact global two-sided diffeomorphism equivalence between `extremalKerrMetric4 a₀`
(`distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0)`) and textbook ingoing Eddington–Finkelstein
extremal Kerr (`M = a = a₀`). -/
theorem extremalKerrMetric4_eq_pullback_standardIngoingEF {a₀ : ℝ} {x : Vec4}
    (hx : x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0)) :
    pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
      (standardIngoingEFExtremalKerrMetric4 a₀) x =
      extremalKerrMetric4 a₀ x := by
  have h1my : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx.1)
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  have hB : (a₀ + x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2 ≠ 0 := by
    have hBs := (dekZero_helpers a₀ (x 1) (x 2)).2.2.2.2.2.2.2.2.2.1
    rw [dekBs_eq_distortedExtremalKerrB] at hBs
    exact ne_of_gt (hBs ▸ hx.2)
  have hkerr : extremalKerrMetric4 a₀ x =
      nhekMetric4 a₀ x + extremalKerrScaledRem4 a₀ 1 x := by
    have h1 := dekScaledMetric4_kerr_eq_add_rem (a₀ := a₀) (s := 1) (x := x)
      (by simpa using hB) hx.1
    have h2 := dekScaledMetric4_eq_pullback a₀ 2 (fun _ => 0) one_ne_zero x
    have hJ1 : jacobianMat4 (nhekBoostDilation4 1) x = 1 := by
      rw [jacobianMat4_nhekBoostDilation4]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hD1 : nhekBoostDilation4 1 x = x := by
      ext i; fin_cases i <;> simp [nhekBoostDilation4]
    unfold pullbackSym2_4 at h2
    rw [hJ1, hD1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h2
    simpa [extremalKerrMetric4, one_smul] using h2.symm.trans h1
  rw [hkerr]
  unfold pullbackSym2_4
  rw [jacobianMat4_efExtremalKerrCoordMap4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [standardIngoingEFExtremalKerrMetric4, efExtremalKerrCoordMap4,
      nhekMetric4, extremalKerrScaledRem4, extKerrGamma0, extKerrGyy, extKerrGpp,
      mkVec4_one, mkVec4_two, one_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, mul_zero, zero_mul, add_zero, zero_add] <;>
    (generalize hB_eq : (a₀ + x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2 = B at hB ⊢
     apply sub_eq_zero.mp; field_simp [hB, h1my, h1p]; try rw [← hB_eq]
     ring)

/-- Exterior Boyer–Lindquist domain `Ω_BL = {z = (t, R, y, φ_BL) ∈ ℝ⁴ | a₀ < R ∧ |y| < 1}`. -/
def blExtremalKerrDomain4 (a₀ : ℝ) : Set Vec4 :=
  {z : Vec4 | a₀ < z 1 ∧ |z 2| < 1}

lemma isOpen_blExtremalKerrDomain4 (a₀ : ℝ) :
    IsOpen (blExtremalKerrDomain4 a₀) :=
  (isOpen_lt continuous_const (coordCLM4 1).continuous).inter
    (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)

/-- Textbook Boyer–Lindquist extremal Kerr metric (`M = a = a₀`) in coordinates
`z = (t, R, y, φ_BL)` on `blExtremalKerrDomain4 a₀`. -/
def boyerLindquistExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1
  let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let g00 := -(1 - 2 * a₀ * R / Sig)
  let g03 := -2 * a₀ ^ 2 * R * (1 - y ^ 2) / Sig
  let g11 := Sig / Del
  let g22 := Sig / (1 - y ^ 2)
  let g33 := (1 - y ^ 2) * ((R ^ 2 + a₀ ^ 2) ^ 2 - Del * a₀ ^ 2 * (1 - y ^ 2)) / Sig
  !![g00, 0,   0,   g03;
     0,   g11, 0,   0;
     0,   0,   g22, 0;
     g03, 0,   0,   g33]

/-- Exterior tortoise coordinate diffeomorphism `(t, R, y, φ_BL) ↦ (v_EF, R, y, φ_EF)` on `R > a₀`:
`v_EF = t + R + 2 a₀ log(R - a₀) - 2 a₀² / (R - a₀)`, `φ_EF = φ_BL - a₀ / (R - a₀)`. -/
def blToIngoingEF4 (a₀ : ℝ) (z : Vec4) : Vec4 :=
  mkVec4
    (z 0 + z 1 + 2 * a₀ * Real.log (z 1 - a₀) - 2 * a₀ ^ 2 / (z 1 - a₀))
    (z 1)
    (z 2)
    (z 3 - a₀ / (z 1 - a₀))

lemma contDiffOn_blToIngoingEF4 (a₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (blToIngoingEF4 a₀) (blExtremalKerrDomain4 a₀) := by
  have heq : blToIngoingEF4 a₀ = fun z : Vec4 =>
      (z 0 + z 1 + 2 * a₀ * Real.log (z 1 - a₀) - 2 * a₀ ^ 2 / (z 1 - a₀)) • basisVec4 0 +
      (z 1) • basisVec4 1 + (z 2) • basisVec4 2 +
      (z 3 - a₀ / (z 1 - a₀)) • basisVec4 3 := by
    ext z i; fin_cases i <;> simp [blToIngoingEF4, mkVec4, basisVec4_apply]
  rw [heq]
  have hsub_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, z 1 - a₀ ≠ 0 :=
    fun _ hz => ne_of_gt (sub_pos.mpr hz.1)
  have hsub_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1 - a₀) (blExtremalKerrDomain4 a₀) :=
    (contDiffOn_coord4 1 _).sub contDiffOn_const
  have hlog_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.log (z 1 - a₀))
      (blExtremalKerrDomain4 a₀) :=
    hsub_cd.log hsub_ne
  have h0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => z 0 + z 1 + 2 * a₀ * Real.log (z 1 - a₀) - 2 * a₀ ^ 2 / (z 1 - a₀))
      (blExtremalKerrDomain4 a₀) :=
    ((((contDiffOn_coord4 0 _).add (contDiffOn_coord4 1 _)).add
      (contDiffOn_const.mul hlog_cd)).sub (contDiffOn_const.div hsub_cd hsub_ne))
  have h3 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => z 3 - a₀ / (z 1 - a₀)) (blExtremalKerrDomain4 a₀) :=
    (contDiffOn_coord4 3 _).sub (contDiffOn_const.div hsub_cd hsub_ne)
  exact (((h0.smul contDiffOn_const).add
    ((contDiffOn_coord4 1 _).smul contDiffOn_const)).add
    ((contDiffOn_coord4 2 _).smul contDiffOn_const)).add
    (h3.smul contDiffOn_const)

lemma jacobianMat4_blToIngoingEF4 {a₀ : ℝ} {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    jacobianMat4 (blToIngoingEF4 a₀) z =
      !![1, ((z 1) ^ 2 + a₀ ^ 2) / (z 1 - a₀) ^ 2, 0, 0;
         0, 1,                                     0, 0;
         0, 0,                                     1, 0;
         0, a₀ / (z 1 - a₀) ^ 2,                   0, 1] := by
  have hsub_ne : z 1 - a₀ ≠ 0 := ne_of_gt (sub_pos.mpr hz.1)
  have hsub_diff : DifferentiableAt ℝ (fun w : Vec4 => w 1 - a₀) z :=
    (differentiableAt_coord4 1 z).sub_const a₀
  have hdiv0 : DifferentiableAt ℝ (fun w : Vec4 => 2 * a₀ ^ 2 / (w 1 - a₀)) z := by
    have h := (hsub_diff.inv hsub_ne).const_mul (2 * a₀ ^ 2)
    simpa [div_eq_mul_inv] using h
  have hdiv3 : DifferentiableAt ℝ (fun w : Vec4 => a₀ / (w 1 - a₀)) z := by
    have h := (hsub_diff.inv hsub_ne).const_mul a₀
    simpa [div_eq_mul_inv] using h
  have hd0 : DifferentiableAt ℝ
      (fun w : Vec4 => w 0 + w 1 + 2 * a₀ * Real.log (w 1 - a₀) - 2 * a₀ ^ 2 / (w 1 - a₀)) z :=
    (((differentiableAt_coord4 0 z).add (differentiableAt_coord4 1 z)).add
      ((hsub_diff.log hsub_ne).const_mul (2 * a₀))).sub hdiv0
  have hd3 : DifferentiableAt ℝ (fun w : Vec4 => w 3 - a₀ / (w 1 - a₀)) z :=
    (differentiableAt_coord4 3 z).sub hdiv3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, blToIngoingEF4, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · refine pderiv4_eq_of_hasDerivAt hd0 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 0) 0 + (z + t • basisVec4 0) 1 +
        2 * a₀ * Real.log ((z + t • basisVec4 0) 1 - a₀) -
        2 * a₀ ^ 2 / ((z + t • basisVec4 0) 1 - a₀)) =
        fun t : ℝ => t + (z 0 + z 1 + 2 * a₀ * Real.log (z 1 - a₀) - 2 * a₀ ^ 2 / (z 1 - a₀)) := by
      ext t; simp [basisVec4_apply]; ring
    rw [hsh]
    exact (hasDerivAt_id (0 : ℝ)).add_const _
  · refine pderiv4_eq_of_hasDerivAt hd0 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 1) 0 + (z + t • basisVec4 1) 1 +
        2 * a₀ * Real.log ((z + t • basisVec4 1) 1 - a₀) -
        2 * a₀ ^ 2 / ((z + t • basisVec4 1) 1 - a₀)) =
        fun t : ℝ => z 0 + (z 1 + t) +
          2 * a₀ * Real.log ((z 1 - a₀) + t) - 2 * a₀ ^ 2 / ((z 1 - a₀) + t) := by
      ext t; simp [basisVec4_apply]; ring_nf
    rw [hsh]
    have hu : HasDerivAt (fun t : ℝ => (z 1 - a₀) + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (z 1 - a₀)
    have hu0 : (z 1 - a₀) + 0 ≠ 0 := by simpa using hsub_ne
    have hlog : HasDerivAt (fun t : ℝ => Real.log ((z 1 - a₀) + t)) (1 / (z 1 - a₀)) 0 := by
      simpa using hu.log hu0
    have hdiv : HasDerivAt (fun t : ℝ => 2 * a₀ ^ 2 / ((z 1 - a₀) + t))
        (-(2 * a₀ ^ 2) / (z 1 - a₀) ^ 2) 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) (2 * a₀ ^ 2)).div hu hu0
      convert hd using 1; ring
    have hl : HasDerivAt (fun t : ℝ => z 0 + (z 1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z 1)).const_add (z 0)
    refine ((hl.add (hlog.const_mul (2 * a₀))).sub hdiv).congr_deriv ?_
    apply sub_eq_zero.mp; field_simp [hsub_ne]; ring
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_coord 0 1 z
  · exact pderiv4_coord 1 1 z
  · exact pderiv4_coord 2 1 z
  · exact pderiv4_coord 3 1 z
  · exact pderiv4_coord 0 2 z
  · exact pderiv4_coord 1 2 z
  · exact pderiv4_coord 2 2 z
  · exact pderiv4_coord 3 2 z
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 1) 3 - a₀ / ((z + t • basisVec4 1) 1 - a₀)) =
        fun t : ℝ => z 3 - a₀ / ((z 1 - a₀) + t) := by
      ext t; simp [basisVec4_apply]; ring_nf
    rw [hsh]
    have hu : HasDerivAt (fun t : ℝ => (z 1 - a₀) + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (z 1 - a₀)
    have hu0 : (z 1 - a₀) + 0 ≠ 0 := by simpa using hsub_ne
    have hdiv : HasDerivAt (fun t : ℝ => a₀ / ((z 1 - a₀) + t)) (-a₀ / (z 1 - a₀) ^ 2) 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) a₀).div hu hu0
      convert hd using 1; ring
    exact ((hasDerivAt_const (0 : ℝ) (z 3)).sub hdiv).congr_deriv (by ring)
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 3) 3 - a₀ / ((z + t • basisVec4 3) 1 - a₀)) =
        fun t : ℝ => t + (z 3 - a₀ / (z 1 - a₀)) := by
      ext t; simp [basisVec4_apply]; ring
    rw [hsh]
    exact (hasDerivAt_id (0 : ℝ)).add_const _

lemma det_jacobianMat4_blToIngoingEF4 {a₀ : ℝ} {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    (jacobianMat4 (blToIngoingEF4 a₀) z).det = 1 := by
  rw [jacobianMat4_blToIngoingEF4 hz, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]

/-- Exterior diffeomorphism pullback identity (`R > a₀`, `|y| < 1`): textbook Boyer–Lindquist
extremal Kerr is the exact pullback of textbook ingoing Eddington–Finkelstein extremal Kerr under
`blToIngoingEF4 a₀`. -/
theorem boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF
    {a₀ : ℝ} (ha₀ : 0 < a₀) {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) :
    pullbackSym2_4 (blToIngoingEF4 a₀) (standardIngoingEFExtremalKerrMetric4 a₀) z =
      boyerLindquistExtremalKerrMetric4 a₀ z := by
  have hsub_ne : z 1 - a₀ ≠ 0 := ne_of_gt (sub_pos.mpr hz.1)
  have h1my : 1 - (z 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hz.2)
  have hR_pos : 0 < z 1 := lt_trans ha₀ hz.1
  have hSig : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 ≠ 0 := by
    have : 0 < (z 1) ^ 2 := sq_pos_of_pos hR_pos
    nlinarith [sq_nonneg (a₀ * z 2)]
  unfold pullbackSym2_4
  rw [jacobianMat4_blToIngoingEF4 hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [standardIngoingEFExtremalKerrMetric4, boyerLindquistExtremalKerrMetric4,
      blToIngoingEF4, mkVec4_one, mkVec4_two, one_mul, mul_one,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, mul_zero, zero_mul, add_zero, zero_add] <;>
    (apply sub_eq_zero.mp; field_simp [hsub_ne, h1my, hSig]; ring)

/-! ### 2. Diffeomorphism invariance of `curvatureTrace4` and Boyer–Lindquist Weyl trace evaluation -/

/-- Tensor-square matrix `(A ⊗ A)_{(p₁, p₂), (q₁, q₂)} = A_{p₁, q₁} A_{p₂, q₂}` on `Fin 4 × Fin 4`. -/
private def kronMat4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  fun p q => A p.1 q.1 * A p.2 q.2

private lemma kronMat4_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    kronMat4 A * kronMat4 B = kronMat4 (A * B) := by
  ext p q
  simp only [kronMat4, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma kronMat4_one : kronMat4 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [kronMat4, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> simp [h1, h2]

/-- General trace-power reduction: if `P * E = 1`, then `(E * M * P)^m = E * M^m * P` and
`tr((E * M * P)^m) = tr(M^m)` for every `m ≥ 1`. -/
private lemma factor_pow_eq_of_left_inv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (E : Matrix α β ℝ) (M : Matrix β β ℝ) (P : Matrix β α ℝ)
    (hPE : P * E = 1) :
    ∀ {m : ℕ}, 1 ≤ m → (E * M * P) ^ m = E * M ^ m * P := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp [pow_one]
      | succ l =>
          rw [pow_succ, ih (by omega), pow_succ]
          calc
            (E * M ^ (l + 1) * P) * (E * M * P)
              = E * M ^ (l + 1) * (P * E) * M * P := by simp only [Matrix.mul_assoc]
            _ = E * (M ^ (l + 1) * M) * P := by
                  rw [hPE, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma trace_factor_pow_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (E : Matrix α β ℝ) (M : Matrix β β ℝ) (P : Matrix β α ℝ)
    (hPE : P * E = 1) {m : ℕ} (hm : 1 ≤ m) :
    Matrix.trace ((E * M * P) ^ m) = Matrix.trace (M ^ m) := by
  rw [factor_pow_eq_of_left_inv E M P hPE hm, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hPE, Matrix.one_mul]

/-- Tensorial similarity law of `mixedRiemannMat4` under `pullbackSym2_4` for any `C³` local
diffeomorphism `Φ : U → V`. -/
private lemma mixedRiemannMat4_pullback_on {Φ : Vec4 → Vec4} {g : Sym2Field4} {U V : Set Vec4}
    {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) :
    mixedRiemannMat4 (pullbackSym2_4 Φ g) x =
      kronMat4 ((jacobianMat4 Φ x)⁻¹) * mixedRiemannMat4 g (Φ x) *
        kronMat4 (jacobianMat4 Φ x) := by
  set J := jacobianMat4 Φ x
  set K := J⁻¹
  have hJK : ∀ p' p : Fin 4, (∑ i : Fin 4, J p' i * K i p) = if p' = p then 1 else 0 := by
    intro p' p
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJ) p') p
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  ext ⟨a, b⟩ ⟨m, j⟩
  have hR : ∀ i : Fin 4, riemann4 (pullbackSym2_4 Φ g) x a i m j =
      ∑ r : Fin 4, K a r * ∑ p' : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
        riemann4 g (Φ x) r p' s q * J p' i * J s m * J q j :=
    fun i => riemann4_pullback_on hU hV hmaps hΦ hg hg_symm hx hJ hG a i m j
  have hGinv : ∀ i : Fin 4, (pullbackSym2_4 Φ g x)⁻¹ b i =
      ∑ r' : Fin 4, ∑ p : Fin 4, K b r' * (g (Φ x))⁻¹ r' p * K i p :=
    fun i => inv_pullbackSym2_4_apply hJ hG b i
  let U : Fin 4 → ℝ := fun p => ∑ r' : Fin 4, K b r' * (g (Φ x))⁻¹ r' p
  let V : Fin 4 → ℝ := fun p' =>
    ∑ r : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
      K a r * riemann4 g (Φ x) r p' s q * J s m * J q j
  have hU_eq : ∀ i : Fin 4, (pullbackSym2_4 Φ g x)⁻¹ b i = ∑ p : Fin 4, U p * K i p := by
    intro i
    rw [hGinv i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by dsimp [U]; rw [Finset.sum_mul]
  have hV_eq : ∀ i : Fin 4, riemann4 (pullbackSym2_4 Φ g) x a i m j =
      ∑ p' : Fin 4, J p' i * V p' := by
    intro i
    rw [hR i]
    have h1 : ∀ r : Fin 4,
        K a r * (∑ p' : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
          riemann4 g (Φ x) r p' s q * J p' i * J s m * J q j) =
        ∑ p' : Fin 4, J p' i *
          (∑ s : Fin 4, ∑ q : Fin 4, K a r * riemann4 g (Φ x) r p' s q * J s m * J q j) := by
      intro r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => by dsimp [V]; rw [Finset.mul_sum]
  have hUV : (∑ i : Fin 4, (∑ p : Fin 4, U p * K i p) * (∑ p' : Fin 4, J p' i * V p')) =
      ∑ p : Fin 4, U p * V p := by
    have h1 : ∀ i : Fin 4,
        (∑ p : Fin 4, U p * K i p) * (∑ p' : Fin 4, J p' i * V p') =
        ∑ p : Fin 4, ∑ p' : Fin 4, (U p * V p') * (J p' i * K i p) := by
      intro i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hJK]
    simp
  change (1 / 2 : ℝ) * (∑ i : Fin 4,
      (pullbackSym2_4 Φ g x)⁻¹ b i * riemann4 (pullbackSym2_4 Φ g) x a i m j) =
    ∑ x₁ : Fin 4 × Fin 4,
      (∑ x₂ : Fin 4 × Fin 4, kronMat4 K (a, b) x₂ * mixedRiemannMat4 g (Φ x) x₂ x₁) *
      kronMat4 J x₁ (m, j)
  simp_rw [hU_eq, hV_eq]
  rw [hUV]
  dsimp only [U, V, kronMat4, mixedRiemannMat4]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  ring

/-- Exact `C³` diffeomorphism pullback invariance of all algebraic Riemann trace scalars
`curvatureTrace4 m g x = tr(M(g)(x)^m)` (`m ∈ ℕ`). -/
theorem curvatureTrace4_pullback_on (m : ℕ)
    {Φ : Vec4 → Vec4} {g : Sym2Field4} {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) :
    curvatureTrace4 m (pullbackSym2_4 Φ g) x = curvatureTrace4 m g (Φ x) := by
  cases m with
  | zero => simp [curvatureTrace4]
  | succ k =>
      unfold curvatureTrace4
      rw [mixedRiemannMat4_pullback_on hU hV hmaps hΦ hg hg_symm hx hJ hG]
      refine trace_factor_pow_eq (kronMat4 ((jacobianMat4 Φ x)⁻¹))
        (mixedRiemannMat4 g (Φ x)) (kronMat4 (jacobianMat4 Φ x)) ?_ (Nat.succ_le_succ (Nat.zero_le k))
      rw [kronMat4_mul, Matrix.mul_nonsing_inv _ hJ, kronMat4_one]

/-! #### 2.1 Boyer–Lindquist inverse metric, determinant, and Christoffel symbols -/

private lemma bl_domain_denoms {a₀ : ℝ} (ha₀ : 0 < a₀) {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    z 1 - a₀ ≠ 0 ∧ 1 - (z 2) ^ 2 ≠ 0 ∧ (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 ≠ 0 := by
  have hsub : 0 < z 1 - a₀ := sub_pos.mpr hz.1
  have h1my : 0 < 1 - (z 2) ^ 2 := one_sub_sq_pos_of_mem_nhekDomain4 hz.2
  have hR : 0 < z 1 := lt_trans ha₀ hz.1
  have hSig : 0 < (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 := by
    have : 0 < (z 1) ^ 2 := sq_pos_of_pos hR
    nlinarith [sq_nonneg (a₀ * z 2)]
  exact ⟨ne_of_gt hsub, ne_of_gt h1my, ne_of_gt hSig⟩

lemma isSymm_boyerLindquistExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) :
    (boyerLindquistExtremalKerrMetric4 a₀ z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma isSymm_standardIngoingEFExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) :
    (standardIngoingEFExtremalKerrMetric4 a₀ z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma contDiffOn_boyerLindquistExtremalKerrMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => boyerLindquistExtremalKerrMetric4 a₀ z μ ν)
      (blExtremalKerrDomain4 a₀) := by
  have hSig_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 ≠ 0 :=
    fun _ hz => (bl_domain_denoms ha₀ hz).2.2
  have hDel_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, (z 1 - a₀) ^ 2 ≠ 0 :=
    fun _ hz => pow_ne_zero 2 (bl_domain_denoms ha₀ hz).1
  have hOm_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, 1 - (z 2) ^ 2 ≠ 0 :=
    fun _ hz => (bl_domain_denoms ha₀ hz).2.1
  have cR := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 (blExtremalKerrDomain4 a₀)
  have cy := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 (blExtremalKerrDomain4 a₀)
  have cSig : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2)
      (blExtremalKerrDomain4 a₀) := (cR.pow 2).add (contDiffOn_const.mul (cy.pow 2))
  have cDel : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1 - a₀) ^ 2)
      (blExtremalKerrDomain4 a₀) := (cR.sub contDiffOn_const).pow 2
  have cOm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => 1 - (z 2) ^ 2)
      (blExtremalKerrDomain4 a₀) := contDiffOn_const.sub (cy.pow 2)
  fin_cases μ <;> fin_cases ν <;>
    simp only [boyerLindquistExtremalKerrMetric4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact (contDiffOn_const.sub ((contDiffOn_const.mul cR).div cSig hSig_ne)).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul cR).mul cOm).div cSig hSig_ne
  · exact contDiffOn_const
  · exact cSig.div cDel hDel_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact cSig.div cOm hOm_ne
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul cR).mul cOm).div cSig hSig_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (cOm.mul ((((cR.pow 2).add contDiffOn_const).pow 2).sub
      ((cDel.mul contDiffOn_const).mul cOm))).div cSig hSig_ne

lemma det_boyerLindquistExtremalKerrMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    (boyerLindquistExtremalKerrMetric4 a₀ z).det =
      -((z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2) ^ 2 := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, boyerLindquistExtremalKerrMetric4, Matrix.det_fin_three]
  apply sub_eq_zero.mp
  field_simp [hsub, h1my, hSig]
  ring

/-- Explicit inverse matrix `(boyerLindquistExtremalKerrMetric4 a₀ z)⁻¹` on
`blExtremalKerrDomain4 a₀`. -/
private def blInvMat4 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1
  let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let Om := 1 - y ^ 2
  let gi00 := -((R ^ 2 + a₀ ^ 2) ^ 2 - Del * a₀ ^ 2 * Om) / (Del * Sig)
  let gi03 := -2 * a₀ ^ 2 * R / (Del * Sig)
  let gi11 := Del / Sig
  let gi22 := Om / Sig
  let gi33 := (Sig - 2 * a₀ * R) / (Del * Sig * Om)
  !![gi00, 0,    0,    gi03;
     0,    gi11, 0,    0;
     0,    0,    gi22, 0;
     gi03, 0,    0,    gi33]

private lemma inv_boyerLindquistExtremalKerrMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    (boyerLindquistExtremalKerrMetric4 a₀ z)⁻¹ = blInvMat4 a₀ z := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [boyerLindquistExtremalKerrMetric4, blInvMat4, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;>
    try (apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; ring)

/-- Standard Boyer–Lindquist denominator `(R - a₀)^a * (1 - y²)^b * (R² + a₀² y²)^c`. -/
private def blDen (a₀ : ℝ) (a b c : ℕ) (R y : ℝ) : ℝ :=
  (R - a₀) ^ a * (1 - y ^ 2) ^ b * (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ c

private lemma blDen_ne_zero {a₀ : ℝ} (ha₀ : 0 < a₀) (a b c : ℕ) {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    blDen a₀ a b c (z 1) (z 2) ≠ 0 := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero a hsub) (pow_ne_zero b h1my)) (pow_ne_zero c hSig)

private def blDenDerivR (a₀ : ℝ) (a b c : ℕ) (R y : ℝ) : ℝ :=
  ((a : ℝ) * (R - a₀) ^ (a - 1)) * (1 - y ^ 2) ^ b * (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ c +
    (R - a₀) ^ a * (1 - y ^ 2) ^ b * ((c : ℝ) * (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ (c - 1) * (2 * R))

private def blDenDerivY (a₀ : ℝ) (a b c : ℕ) (R y : ℝ) : ℝ :=
  (R - a₀) ^ a * ((b : ℝ) * (1 - y ^ 2) ^ (b - 1) * (-2 * y)) *
      (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ c +
    (R - a₀) ^ a * (1 - y ^ 2) ^ b *
      ((c : ℝ) * (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ (c - 1) * (2 * a₀ ^ 2 * y))

private lemma hasDerivAt_blDen_R (a₀ : ℝ) (a b c : ℕ) (R y : ℝ) :
    HasDerivAt (fun s => blDen a₀ a b c s y) (blDenDerivR a₀ a b c R y) R := by
  unfold blDen blDenDerivR
  have h1 : HasDerivAt (fun s : ℝ => (s - a₀) ^ a) ((a : ℝ) * (R - a₀) ^ (a - 1)) R := by
    simpa [mul_one] using ((hasDerivAt_id R).sub_const a₀).fun_pow a
  have h2 : HasDerivAt (fun _ : ℝ => (1 - y ^ 2) ^ b) 0 R := hasDerivAt_const R _
  have h3_base : HasDerivAt (fun s : ℝ => s ^ 2 + a₀ ^ 2 * y ^ 2) (2 * R) R := by
    simpa using (hasDerivAt_pow 2 R).add_const (a₀ ^ 2 * y ^ 2)
  have h3 : HasDerivAt (fun s : ℝ => (s ^ 2 + a₀ ^ 2 * y ^ 2) ^ c)
      ((c : ℝ) * (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ (c - 1) * (2 * R)) R := h3_base.fun_pow c
  exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by ring)

private lemma hasDerivAt_blDen_Y (a₀ : ℝ) (a b c : ℕ) (R y : ℝ) :
    HasDerivAt (fun s => blDen a₀ a b c R s) (blDenDerivY a₀ a b c R y) y := by
  unfold blDen blDenDerivY
  have h1 : HasDerivAt (fun _ : ℝ => (R - a₀) ^ a) 0 y := hasDerivAt_const y _
  have h2_base : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ b)
      ((b : ℝ) * (1 - y ^ 2) ^ (b - 1) * (-2 * y)) y := h2_base.fun_pow b
  have h3_base : HasDerivAt (fun s : ℝ => R ^ 2 + a₀ ^ 2 * s ^ 2) (2 * a₀ ^ 2 * y) y := by
    have hm : HasDerivAt (fun s : ℝ => a₀ ^ 2 * s ^ 2) (2 * a₀ ^ 2 * y) y :=
      ((hasDerivAt_pow 2 y).const_mul (a₀ ^ 2)).congr_deriv (by ring)
    simpa using hm.const_add (R ^ 2)
  have h3 : HasDerivAt (fun s : ℝ => (R ^ 2 + a₀ ^ 2 * s ^ 2) ^ c)
      ((c : ℝ) * (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ (c - 1) * (2 * a₀ ^ 2 * y)) y := h3_base.fun_pow c
  exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by ring)

private lemma contDiffOn_blDen_vec4 {a₀ : ℝ} (a b c : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => blDen a₀ a b c (z 1) (z 2))
      (blExtremalKerrDomain4 a₀) := by
  unfold blDen
  have cR := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 (blExtremalKerrDomain4 a₀)
  have cy := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 (blExtremalKerrDomain4 a₀)
  exact (((cR.sub contDiffOn_const).pow a).mul ((contDiffOn_const.sub (cy.pow 2)).pow b)).mul
    (((cR.pow 2).add (contDiffOn_const.mul (cy.pow 2))).pow c)

private def poly8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) (s : ℝ) : ℝ :=
  c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 +
    c5 * s ^ 5 + c6 * s ^ 6 + c7 * s ^ 7 + c8 * s ^ 8

private def poly8' (c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) (s : ℝ) : ℝ :=
  c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * c4 * s ^ 3 +
    5 * c5 * s ^ 4 + 6 * c6 * s ^ 5 + 7 * c7 * s ^ 6 + 8 * c8 * s ^ 7

private lemma hasDerivAt_poly8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 y : ℝ) :
    HasDerivAt (poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8) (poly8' c1 c2 c3 c4 c5 c6 c7 c8 y) y := by
  unfold poly8 poly8'
  have h1 := (hasDerivAt_id y).const_mul c1
  have h2 := (hasDerivAt_pow 2 y).const_mul c2
  have h3 := (hasDerivAt_pow 3 y).const_mul c3
  have h4 := (hasDerivAt_pow 4 y).const_mul c4
  have h5 := (hasDerivAt_pow 5 y).const_mul c5
  have h6 := (hasDerivAt_pow 6 y).const_mul c6
  have h7 := (hasDerivAt_pow 7 y).const_mul c7
  have h8 := (hasDerivAt_pow 8 y).const_mul c8
  convert ((((((((hasDerivAt_const y c0).fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add
    h5).fun_add h6).fun_add h7).fun_add h8 using 1
  norm_num; ring

private lemma pderiv4_one_blPoly8 {a₀ : ℝ} (ha₀ : 0 < a₀) (a b c : ℕ)
    (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ → ℝ)
    (hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      poly8 (c₀ p.2) (c₁ p.2) (c₂ p.2) (c₃ p.2) (c₄ p.2) (c₅ p.2) (c₆ p.2) (c₇ p.2) (c₈ p.2) p.1))
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) :
    let P := fun R y => poly8 (c₀ y) (c₁ y) (c₂ y) (c₃ y) (c₄ y) (c₅ y) (c₆ y) (c₇ y) (c₈ y) R
    let PR := poly8' (c₁ (z 2)) (c₂ (z 2)) (c₃ (z 2)) (c₄ (z 2)) (c₅ (z 2))
      (c₆ (z 2)) (c₇ (z 2)) (c₈ (z 2)) (z 1)
    pderiv4 1 (fun w : Vec4 => P (w 1) (w 2) / blDen a₀ a b c (w 1) (w 2)) z =
      (PR * blDen a₀ a b c (z 1) (z 2) -
        P (z 1) (z 2) * blDenDerivR a₀ a b c (z 1) (z 2)) /
        (blDen a₀ a b c (z 1) (z 2)) ^ 2 := by
  dsimp only
  have hden0 := blDen_ne_zero ha₀ a b c hz
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
      poly8 (c₀ (w 2)) (c₁ (w 2)) (c₂ (w 2)) (c₃ (w 2)) (c₄ (w 2))
        (c₅ (w 2)) (c₆ (w 2)) (c₇ (w 2)) (c₈ (w 2)) (w 1)) :=
    hc.comp ((contDiff_coord4 1).prodMk (contDiff_coord4 2))
  have hD_cd := (contDiffOn_blDen_vec4 a b c).contDiffAt
    ((isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz)
  have hdiff : DifferentiableAt ℝ (fun w : Vec4 =>
      poly8 (c₀ (w 2)) (c₁ (w 2)) (c₂ (w 2)) (c₃ (w 2)) (c₄ (w 2))
        (c₅ (w 2)) (c₆ (w 2)) (c₇ (w 2)) (c₈ (w 2)) (w 1) /
        blDen a₀ a b c (w 1) (w 2)) z :=
    (hP_cd.contDiffAt.div hD_cd hden0).differentiableAt (by simp)
  refine pderiv4_eq_of_hasDerivAt hdiff ?_
  have hsh : (fun t : ℝ =>
      poly8 (c₀ ((z + t • basisVec4 1) 2)) (c₁ ((z + t • basisVec4 1) 2))
        (c₂ ((z + t • basisVec4 1) 2)) (c₃ ((z + t • basisVec4 1) 2))
        (c₄ ((z + t • basisVec4 1) 2)) (c₅ ((z + t • basisVec4 1) 2))
        (c₆ ((z + t • basisVec4 1) 2)) (c₇ ((z + t • basisVec4 1) 2))
        (c₈ ((z + t • basisVec4 1) 2)) ((z + t • basisVec4 1) 1) /
      blDen a₀ a b c ((z + t • basisVec4 1) 1) ((z + t • basisVec4 1) 2)) =
      (fun s : ℝ => poly8 (c₀ (z 2)) (c₁ (z 2)) (c₂ (z 2)) (c₃ (z 2)) (c₄ (z 2))
        (c₅ (z 2)) (c₆ (z 2)) (c₇ (z 2)) (c₈ (z 2)) s / blDen a₀ a b c s (z 2)) ∘
        (fun t : ℝ => z 1 + t) := by
    ext t; simp [Function.comp, basisVec4_apply]
  rw [hsh]
  have hnum_hd := hasDerivAt_poly8 (c₀ (z 2)) (c₁ (z 2)) (c₂ (z 2)) (c₃ (z 2)) (c₄ (z 2))
    (c₅ (z 2)) (c₆ (z 2)) (c₇ (z 2)) (c₈ (z 2)) (z 1)
  have hden_hd := hasDerivAt_blDen_R a₀ a b c (z 1) (z 2)
  have hq := hnum_hd.div hden_hd hden0
  have hl : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 1)
  have hq0 : HasDerivAt
      (fun s : ℝ => poly8 (c₀ (z 2)) (c₁ (z 2)) (c₂ (z 2)) (c₃ (z 2)) (c₄ (z 2))
        (c₅ (z 2)) (c₆ (z 2)) (c₇ (z 2)) (c₈ (z 2)) s / blDen a₀ a b c s (z 2))
      ((poly8' (c₁ (z 2)) (c₂ (z 2)) (c₃ (z 2)) (c₄ (z 2)) (c₅ (z 2))
          (c₆ (z 2)) (c₇ (z 2)) (c₈ (z 2)) (z 1) * blDen a₀ a b c (z 1) (z 2) -
        poly8 (c₀ (z 2)) (c₁ (z 2)) (c₂ (z 2)) (c₃ (z 2)) (c₄ (z 2))
          (c₅ (z 2)) (c₆ (z 2)) (c₇ (z 2)) (c₈ (z 2)) (z 1) *
          blDenDerivR a₀ a b c (z 1) (z 2)) /
        (blDen a₀ a b c (z 1) (z 2)) ^ 2) (z 1 + 0) := by
    rw [add_zero]; convert hq using 1
  exact (HasDerivAt.comp (0 : ℝ) hq0 hl).congr_deriv (mul_one _)

private lemma pderiv4_two_blPoly8 {a₀ : ℝ} (ha₀ : 0 < a₀) (a b c : ℕ)
    (d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ : ℝ → ℝ)
    (hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      poly8 (d₀ p.1) (d₁ p.1) (d₂ p.1) (d₃ p.1) (d₄ p.1) (d₅ p.1) (d₆ p.1) (d₇ p.1) (d₈ p.1) p.2))
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) :
    let P := fun R y => poly8 (d₀ R) (d₁ R) (d₂ R) (d₃ R) (d₄ R) (d₅ R) (d₆ R) (d₇ R) (d₈ R) y
    let PY := poly8' (d₁ (z 1)) (d₂ (z 1)) (d₃ (z 1)) (d₄ (z 1)) (d₅ (z 1))
      (d₆ (z 1)) (d₇ (z 1)) (d₈ (z 1)) (z 2)
    pderiv4 2 (fun w : Vec4 => P (w 1) (w 2) / blDen a₀ a b c (w 1) (w 2)) z =
      (PY * blDen a₀ a b c (z 1) (z 2) -
        P (z 1) (z 2) * blDenDerivY a₀ a b c (z 1) (z 2)) /
        (blDen a₀ a b c (z 1) (z 2)) ^ 2 := by
  dsimp only
  have hden0 := blDen_ne_zero ha₀ a b c hz
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
      poly8 (d₀ (w 1)) (d₁ (w 1)) (d₂ (w 1)) (d₃ (w 1)) (d₄ (w 1))
        (d₅ (w 1)) (d₆ (w 1)) (d₇ (w 1)) (d₈ (w 1)) (w 2)) :=
    hd.comp ((contDiff_coord4 1).prodMk (contDiff_coord4 2))
  have hD_cd := (contDiffOn_blDen_vec4 a b c).contDiffAt
    ((isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz)
  have hdiff : DifferentiableAt ℝ (fun w : Vec4 =>
      poly8 (d₀ (w 1)) (d₁ (w 1)) (d₂ (w 1)) (d₃ (w 1)) (d₄ (w 1))
        (d₅ (w 1)) (d₆ (w 1)) (d₇ (w 1)) (d₈ (w 1)) (w 2) /
        blDen a₀ a b c (w 1) (w 2)) z :=
    (hP_cd.contDiffAt.div hD_cd hden0).differentiableAt (by simp)
  refine pderiv4_eq_of_hasDerivAt hdiff ?_
  have hsh : (fun t : ℝ =>
      poly8 (d₀ ((z + t • basisVec4 2) 1)) (d₁ ((z + t • basisVec4 2) 1))
        (d₂ ((z + t • basisVec4 2) 1)) (d₃ ((z + t • basisVec4 2) 1))
        (d₄ ((z + t • basisVec4 2) 1)) (d₅ ((z + t • basisVec4 2) 1))
        (d₆ ((z + t • basisVec4 2) 1)) (d₇ ((z + t • basisVec4 2) 1))
        (d₈ ((z + t • basisVec4 2) 1)) ((z + t • basisVec4 2) 2) /
      blDen a₀ a b c ((z + t • basisVec4 2) 1) ((z + t • basisVec4 2) 2)) =
      (fun s : ℝ => poly8 (d₀ (z 1)) (d₁ (z 1)) (d₂ (z 1)) (d₃ (z 1)) (d₄ (z 1))
        (d₅ (z 1)) (d₆ (z 1)) (d₇ (z 1)) (d₈ (z 1)) s / blDen a₀ a b c (z 1) s) ∘
        (fun t : ℝ => z 2 + t) := by
    ext t; simp [Function.comp, basisVec4_apply]
  rw [hsh]
  have hnum_hd := hasDerivAt_poly8 (d₀ (z 1)) (d₁ (z 1)) (d₂ (z 1)) (d₃ (z 1)) (d₄ (z 1))
    (d₅ (z 1)) (d₆ (z 1)) (d₇ (z 1)) (d₈ (z 1)) (z 2)
  have hden_hd := hasDerivAt_blDen_Y a₀ a b c (z 1) (z 2)
  have hq := hnum_hd.div hden_hd hden0
  have hl : HasDerivAt (fun t : ℝ => z 2 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 2)
  have hq0 : HasDerivAt
      (fun s : ℝ => poly8 (d₀ (z 1)) (d₁ (z 1)) (d₂ (z 1)) (d₃ (z 1)) (d₄ (z 1))
        (d₅ (z 1)) (d₆ (z 1)) (d₇ (z 1)) (d₈ (z 1)) s / blDen a₀ a b c (z 1) s)
      ((poly8' (d₁ (z 1)) (d₂ (z 1)) (d₃ (z 1)) (d₄ (z 1)) (d₅ (z 1))
          (d₆ (z 1)) (d₇ (z 1)) (d₈ (z 1)) (z 2) * blDen a₀ a b c (z 1) (z 2) -
        poly8 (d₀ (z 1)) (d₁ (z 1)) (d₂ (z 1)) (d₃ (z 1)) (d₄ (z 1))
          (d₅ (z 1)) (d₆ (z 1)) (d₇ (z 1)) (d₈ (z 1)) (z 2) *
          blDenDerivY a₀ a b c (z 1) (z 2)) /
        (blDen a₀ a b c (z 1) (z 2)) ^ 2) (z 2 + 0) := by
    rw [add_zero]; convert hq using 1
  exact (HasDerivAt.comp (0 : ℝ) hq0 hl).congr_deriv (mul_one _)

private lemma v4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma v4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma v4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma v4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma v6_0 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 0 = a := rfl
private lemma v6_1 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 1 = b := rfl
private lemma v6_2 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 2 = c := rfl
private lemma v6_3 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 3 = d := rfl
private lemma v6_4 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 4 = e := rfl
private lemma v6_5 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 5 = f := rfl

private def blMetricDeriv_1 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1; let y := z 2
  !![(-2 * R ^ 2 * a₀ + 2 * a₀ ^ 3 * y ^ 2) / blDen a₀ 0 0 2 R y, 0, 0, (-2 * R ^ 2 * a₀ ^ 2 * y ^ 2 + 2 * R ^ 2 * a₀ ^ 2 + 2 * a₀ ^ 4 * y ^ 4 - 2 * a₀ ^ 4 * y ^ 2) / blDen a₀ 0 0 2 R y;
     0, (-2 * R * a₀ - 2 * a₀ ^ 2 * y ^ 2) / blDen a₀ 3 0 0 R y, 0, 0;
     0, 0, (2 * R) / blDen a₀ 0 1 0 R y, 0;
     (-2 * R ^ 2 * a₀ ^ 2 * y ^ 2 + 2 * R ^ 2 * a₀ ^ 2 + 2 * a₀ ^ 4 * y ^ 4 - 2 * a₀ ^ 4 * y ^ 2) / blDen a₀ 0 0 2 R y, 0, 0, (-2 * R ^ 5 * y ^ 2 + 2 * R ^ 5 - 4 * R ^ 3 * a₀ ^ 2 * y ^ 4 + 4 * R ^ 3 * a₀ ^ 2 * y ^ 2 - 2 * R ^ 2 * a₀ ^ 3 * y ^ 4 + 4 * R ^ 2 * a₀ ^ 3 * y ^ 2 - 2 * R ^ 2 * a₀ ^ 3 - 2 * R * a₀ ^ 4 * y ^ 6 + 2 * R * a₀ ^ 4 * y ^ 4 + 2 * a₀ ^ 5 * y ^ 6 - 4 * a₀ ^ 5 * y ^ 4 + 2 * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 2 R y]

private def blMetricDeriv_2 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1; let y := z 2
  !![(-4 * R * a₀ ^ 3 * y) / blDen a₀ 0 0 2 R y, 0, 0, (4 * R ^ 3 * a₀ ^ 2 * y + 4 * R * a₀ ^ 4 * y) / blDen a₀ 0 0 2 R y;
     0, (2 * a₀ ^ 2 * y) / blDen a₀ 2 0 0 R y, 0, 0;
     0, 0, (2 * R ^ 2 * y + 2 * a₀ ^ 2 * y) / blDen a₀ 0 2 0 R y, 0;
     (4 * R ^ 3 * a₀ ^ 2 * y + 4 * R * a₀ ^ 4 * y) / blDen a₀ 0 0 2 R y, 0, 0, (-2 * R ^ 6 * y - 4 * R ^ 4 * a₀ ^ 2 * y ^ 3 - 2 * R ^ 4 * a₀ ^ 2 * y + 8 * R ^ 3 * a₀ ^ 3 * y ^ 3 - 8 * R ^ 3 * a₀ ^ 3 * y - 2 * R ^ 2 * a₀ ^ 4 * y ^ 5 - 4 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 4 * R * a₀ ^ 5 * y ^ 5 - 4 * R * a₀ ^ 5 * y - 2 * a₀ ^ 6 * y ^ 5) / blDen a₀ 0 0 2 R y]

private def blMetricDeriv (a₀ : ℝ) (z : Vec4) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, blMetricDeriv_1 a₀ z, blMetricDeriv_2 a₀ z, 0]

private lemma pderiv4_boyerLindquist_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (lam μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 lam (fun w => boyerLindquistExtremalKerrMetric4 a₀ w μ ν) z =
      blMetricDeriv a₀ z lam μ ν := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  have hd_entry : DifferentiableAt ℝ (fun w => boyerLindquistExtremalKerrMetric4 a₀ w μ ν) z :=
    ((contDiffOn_boyerLindquistExtremalKerrMetric4 ha₀ μ ν).contDiffAt
      ((isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz)).differentiableAt (by simp)
  fin_cases lam <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hd_entry ⊢
  · have h0 : pderiv4 0 (fun w => boyerLindquistExtremalKerrMetric4 a₀ w μ ν) z = 0 :=
      pderiv4_eq_zero_of_indep hd_entry fun t => by
        fin_cases μ <;> fin_cases ν <;>
          simp [boyerLindquistExtremalKerrMetric4, basisVec4_apply]
    rw [h0]; fin_cases μ <;> fin_cases ν <;> rfl
  · fin_cases μ <;> fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle hd_entry ⊢ <;>
      try (exfalso; revert hle; decide)
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 0 0) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 2 * y ^ 2) (w 2)) ((fun y => 2 * a₀) (w 2)) ((fun y => -1) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_blPoly8 ha₀ 0 0 1 (fun y => -a₀ ^ 2 * y ^ 2) (fun y => 2 * a₀) (fun y => -1) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivR, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 1 (0 : ℝ) z
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 1 (0 : ℝ) z
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 0 3) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => 2 * a₀ ^ 2 * y ^ 2 - 2 * a₀ ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_blPoly8 ha₀ 0 0 1 (fun y => 0) (fun y => 2 * a₀ ^ 2 * y ^ 2 - 2 * a₀ ^ 2) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivR, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 1 1) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun y => a₀ ^ 2 * y ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 1) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 2 0 0 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_blPoly8 ha₀ 2 0 0 (fun y => a₀ ^ 2 * y ^ 2) (fun y => 0) (fun y => 1) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivR, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 1 (0 : ℝ) z
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 1 (0 : ℝ) z
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 2 2) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun y => a₀ ^ 2 * y ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 1) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 1 0 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_blPoly8 ha₀ 0 1 0 (fun y => a₀ ^ 2 * y ^ 2) (fun y => 0) (fun y => 1) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivR, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 1 (0 : ℝ) z
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 3 3) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 4 * y ^ 4 + a₀ ^ 4 * y ^ 2) (w 2)) ((fun y => 2 * a₀ ^ 3 * y ^ 4 - 4 * a₀ ^ 3 * y ^ 2 + 2 * a₀ ^ 3) (w 2)) ((fun y => -a₀ ^ 2 * y ^ 4 + a₀ ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 1 - y ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 1]
      rw [pderiv4_one_blPoly8 ha₀ 0 0 1 (fun y => -a₀ ^ 4 * y ^ 4 + a₀ ^ 4 * y ^ 2) (fun y => 2 * a₀ ^ 3 * y ^ 4 - 4 * a₀ ^ 3 * y ^ 2 + 2 * a₀ ^ 3) (fun y => -a₀ ^ 2 * y ^ 4 + a₀ ^ 2) (fun y => 0) (fun y => 1 - y ^ 2) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivR, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
  · fin_cases μ <;> fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle hd_entry ⊢ <;> try (exfalso; revert hle; decide)
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 0 0) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun R => -R ^ 2 + 2 * R * a₀) (w 1)) ((fun R => 0) (w 1)) ((fun R => -a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_blPoly8 ha₀ 0 0 1 (fun R => -R ^ 2 + 2 * R * a₀) (fun R => 0) (fun R => -a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivY, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 2 (0 : ℝ) z
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 2 (0 : ℝ) z
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 0 3) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun R => -2 * R * a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 2 * R * a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_blPoly8 ha₀ 0 0 1 (fun R => -2 * R * a₀ ^ 2) (fun R => 0) (fun R => 2 * R * a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivY, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 1 1) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun R => R ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 2 0 0 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_blPoly8 ha₀ 2 0 0 (fun R => R ^ 2) (fun R => 0) (fun R => a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivY, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 2 (0 : ℝ) z
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 2 (0 : ℝ) z
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 2 2) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun R => R ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 1 0 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_blPoly8 ha₀ 0 1 0 (fun R => R ^ 2) (fun R => 0) (fun R => a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivY, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
    · simpa [boyerLindquistExtremalKerrMetric4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2] using pderiv4_const 2 (0 : ℝ) z
    · have hfn : (fun w : Vec4 => boyerLindquistExtremalKerrMetric4 a₀ w 3 3) =ᶠ[𝓝 z]
          (fun w : Vec4 => poly8 ((fun R => R ^ 4 + R ^ 2 * a₀ ^ 2 + 2 * R * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => -R ^ 4 - 4 * R * a₀ ^ 3 + a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => -R ^ 2 * a₀ ^ 2 + 2 * R * a₀ ^ 3 - a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
        obtain ⟨hs, h1, hS⟩ := bl_domain_denoms ha₀ hw
        dsimp only [boyerLindquistExtremalKerrMetric4, poly8, blDen, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
        apply sub_eq_zero.mp; field_simp [hs, h1, hS]; ring
      rw [pderiv4_eq_of_eventuallyEq hfn 2]
      rw [pderiv4_two_blPoly8 ha₀ 0 0 1 (fun R => R ^ 4 + R ^ 2 * a₀ ^ 2 + 2 * R * a₀ ^ 3) (fun R => 0) (fun R => -R ^ 4 - 4 * R * a₀ ^ 3 + a₀ ^ 4) (fun R => 0) (fun R => -R ^ 2 * a₀ ^ 2 + 2 * R * a₀ ^ 3 - a₀ ^ 4) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
      dsimp only [blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, poly8, poly8', blDen, blDenDerivY, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
      apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
      ring
  · have h3 : pderiv4 3 (fun w => boyerLindquistExtremalKerrMetric4 a₀ w μ ν) z = 0 :=
      pderiv4_eq_zero_of_indep hd_entry fun t => by
        fin_cases μ <;> fin_cases ν <;>
          simp [boyerLindquistExtremalKerrMetric4, basisVec4_apply]
    rw [h3]; fin_cases μ <;> fin_cases ν <;> rfl

private lemma pderiv4_boyerLindquistExtremalKerrMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (lam μ ν : Fin 4) :
    pderiv4 lam (fun w => boyerLindquistExtremalKerrMetric4 a₀ w μ ν) z =
      blMetricDeriv a₀ z lam μ ν := by
  rcases le_total μ ν with hle | hge
  · exact pderiv4_boyerLindquist_le ha₀ hz lam μ ν hle
  · have hsym : (fun w => boyerLindquistExtremalKerrMetric4 a₀ w μ ν) =
        (fun w => boyerLindquistExtremalKerrMetric4 a₀ w ν μ) := by
      ext w; exact congr_fun (congr_fun (isSymm_boyerLindquistExtremalKerrMetric4 a₀ w) ν) μ
    have hmsym : blMetricDeriv a₀ z lam μ ν = blMetricDeriv a₀ z lam ν μ := by
      fin_cases lam <;> fin_cases μ <;> fin_cases ν <;> rfl
    rw [hsym, hmsym, pderiv4_boyerLindquist_le ha₀ hz lam ν μ hge]

private def blChris4_0 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1; let y := z 2
  !![0, (R ^ 4 * a₀ - R ^ 2 * a₀ ^ 3 * y ^ 2 + R ^ 2 * a₀ ^ 3 - a₀ ^ 5 * y ^ 2) / blDen a₀ 2 0 2 R y, (2 * R * a₀ ^ 3 * y) / blDen a₀ 0 0 2 R y, 0;
     (R ^ 4 * a₀ - R ^ 2 * a₀ ^ 3 * y ^ 2 + R ^ 2 * a₀ ^ 3 - a₀ ^ 5 * y ^ 2) / blDen a₀ 2 0 2 R y, 0, 0, (3 * R ^ 4 * a₀ ^ 2 * y ^ 2 - 3 * R ^ 4 * a₀ ^ 2 + R ^ 2 * a₀ ^ 4 * y ^ 4 - R ^ 2 * a₀ ^ 4 - a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) / blDen a₀ 2 0 2 R y;
     (2 * R * a₀ ^ 3 * y) / blDen a₀ 0 0 2 R y, 0, 0, (2 * R * a₀ ^ 4 * y ^ 3 - 2 * R * a₀ ^ 4 * y) / blDen a₀ 0 0 2 R y;
     0, (3 * R ^ 4 * a₀ ^ 2 * y ^ 2 - 3 * R ^ 4 * a₀ ^ 2 + R ^ 2 * a₀ ^ 4 * y ^ 4 - R ^ 2 * a₀ ^ 4 - a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) / blDen a₀ 2 0 2 R y, (2 * R * a₀ ^ 4 * y ^ 3 - 2 * R * a₀ ^ 4 * y) / blDen a₀ 0 0 2 R y, 0]

private def blChris4_1 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1; let y := z 2
  !![(R ^ 4 * a₀ - 2 * R ^ 3 * a₀ ^ 2 - R ^ 2 * a₀ ^ 3 * y ^ 2 + R ^ 2 * a₀ ^ 3 + 2 * R * a₀ ^ 4 * y ^ 2 - a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 3 R y, 0, 0, (R ^ 4 * a₀ ^ 2 * y ^ 2 - R ^ 4 * a₀ ^ 2 - 2 * R ^ 3 * a₀ ^ 3 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 3 - R ^ 2 * a₀ ^ 4 * y ^ 4 + 2 * R ^ 2 * a₀ ^ 4 * y ^ 2 - R ^ 2 * a₀ ^ 4 + 2 * R * a₀ ^ 5 * y ^ 4 - 2 * R * a₀ ^ 5 * y ^ 2 - a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 3 R y;
     0, (-R * a₀ - a₀ ^ 2 * y ^ 2) / blDen a₀ 1 0 1 R y, (a₀ ^ 2 * y) / blDen a₀ 0 0 1 R y, 0;
     0, (a₀ ^ 2 * y) / blDen a₀ 0 0 1 R y, (-R ^ 3 + 2 * R ^ 2 * a₀ - R * a₀ ^ 2) / blDen a₀ 0 1 1 R y, 0;
     (R ^ 4 * a₀ ^ 2 * y ^ 2 - R ^ 4 * a₀ ^ 2 - 2 * R ^ 3 * a₀ ^ 3 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 3 - R ^ 2 * a₀ ^ 4 * y ^ 4 + 2 * R ^ 2 * a₀ ^ 4 * y ^ 2 - R ^ 2 * a₀ ^ 4 + 2 * R * a₀ ^ 5 * y ^ 4 - 2 * R * a₀ ^ 5 * y ^ 2 - a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 3 R y, 0, 0, (R ^ 7 * y ^ 2 - R ^ 7 - 2 * R ^ 6 * a₀ * y ^ 2 + 2 * R ^ 6 * a₀ + 2 * R ^ 5 * a₀ ^ 2 * y ^ 4 - R ^ 5 * a₀ ^ 2 * y ^ 2 - R ^ 5 * a₀ ^ 2 - 3 * R ^ 4 * a₀ ^ 3 * y ^ 4 + 2 * R ^ 4 * a₀ ^ 3 * y ^ 2 + R ^ 4 * a₀ ^ 3 + R ^ 3 * a₀ ^ 4 * y ^ 6 - R ^ 3 * a₀ ^ 4 * y ^ 4 + 2 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 4 - 3 * R ^ 2 * a₀ ^ 5 * y ^ 6 + 5 * R ^ 2 * a₀ ^ 5 * y ^ 4 - 3 * R ^ 2 * a₀ ^ 5 * y ^ 2 + R ^ 2 * a₀ ^ 5 + 3 * R * a₀ ^ 6 * y ^ 6 - 5 * R * a₀ ^ 6 * y ^ 4 + 2 * R * a₀ ^ 6 * y ^ 2 - a₀ ^ 7 * y ^ 6 + 2 * a₀ ^ 7 * y ^ 4 - a₀ ^ 7 * y ^ 2) / blDen a₀ 0 0 3 R y]

private def blChris4_2 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1; let y := z 2
  !![(-2 * R * a₀ ^ 3 * y ^ 3 + 2 * R * a₀ ^ 3 * y) / blDen a₀ 0 0 3 R y, 0, 0, (2 * R ^ 3 * a₀ ^ 2 * y ^ 3 - 2 * R ^ 3 * a₀ ^ 2 * y + 2 * R * a₀ ^ 4 * y ^ 3 - 2 * R * a₀ ^ 4 * y) / blDen a₀ 0 0 3 R y;
     0, (a₀ ^ 2 * y ^ 3 - a₀ ^ 2 * y) / blDen a₀ 2 0 1 R y, (R) / blDen a₀ 0 0 1 R y, 0;
     0, (R) / blDen a₀ 0 0 1 R y, (R ^ 2 * y + a₀ ^ 2 * y) / blDen a₀ 0 1 1 R y, 0;
     (2 * R ^ 3 * a₀ ^ 2 * y ^ 3 - 2 * R ^ 3 * a₀ ^ 2 * y + 2 * R * a₀ ^ 4 * y ^ 3 - 2 * R * a₀ ^ 4 * y) / blDen a₀ 0 0 3 R y, 0, 0, (-R ^ 6 * y ^ 3 + R ^ 6 * y - 2 * R ^ 4 * a₀ ^ 2 * y ^ 5 + R ^ 4 * a₀ ^ 2 * y ^ 3 + R ^ 4 * a₀ ^ 2 * y + 4 * R ^ 3 * a₀ ^ 3 * y ^ 5 - 8 * R ^ 3 * a₀ ^ 3 * y ^ 3 + 4 * R ^ 3 * a₀ ^ 3 * y - R ^ 2 * a₀ ^ 4 * y ^ 7 - R ^ 2 * a₀ ^ 4 * y ^ 5 + 2 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 2 * R * a₀ ^ 5 * y ^ 7 - 2 * R * a₀ ^ 5 * y ^ 5 - 2 * R * a₀ ^ 5 * y ^ 3 + 2 * R * a₀ ^ 5 * y - a₀ ^ 6 * y ^ 7 + a₀ ^ 6 * y ^ 5) / blDen a₀ 0 0 3 R y]

private def blChris4_3 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1; let y := z 2
  !![0, (R ^ 2 * a₀ ^ 2 - a₀ ^ 4 * y ^ 2) / blDen a₀ 2 0 2 R y, (2 * R * a₀ ^ 2 * y) / blDen a₀ 0 1 2 R y, 0;
     (R ^ 2 * a₀ ^ 2 - a₀ ^ 4 * y ^ 2) / blDen a₀ 2 0 2 R y, 0, 0, (R ^ 5 - 2 * R ^ 4 * a₀ + 2 * R ^ 3 * a₀ ^ 2 * y ^ 2 - R ^ 2 * a₀ ^ 3 * y ^ 2 - R ^ 2 * a₀ ^ 3 + R * a₀ ^ 4 * y ^ 4 - a₀ ^ 5 * y ^ 4 + a₀ ^ 5 * y ^ 2) / blDen a₀ 2 0 2 R y;
     (2 * R * a₀ ^ 2 * y) / blDen a₀ 0 1 2 R y, 0, 0, (-R ^ 4 * y - 2 * R ^ 2 * a₀ ^ 2 * y ^ 3 + 2 * R * a₀ ^ 3 * y ^ 3 - 2 * R * a₀ ^ 3 * y - a₀ ^ 4 * y ^ 5) / blDen a₀ 0 1 2 R y;
     0, (R ^ 5 - 2 * R ^ 4 * a₀ + 2 * R ^ 3 * a₀ ^ 2 * y ^ 2 - R ^ 2 * a₀ ^ 3 * y ^ 2 - R ^ 2 * a₀ ^ 3 + R * a₀ ^ 4 * y ^ 4 - a₀ ^ 5 * y ^ 4 + a₀ ^ 5 * y ^ 2) / blDen a₀ 2 0 2 R y, (-R ^ 4 * y - 2 * R ^ 2 * a₀ ^ 2 * y ^ 3 + 2 * R * a₀ ^ 3 * y ^ 3 - 2 * R * a₀ ^ 3 * y - a₀ ^ 4 * y ^ 5) / blDen a₀ 0 1 2 R y, 0]

private def blChris4 (a₀ : ℝ) (z : Vec4) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![blChris4_0 a₀ z, blChris4_1 a₀ z, blChris4_2 a₀ z, blChris4_3 a₀ z]

private lemma blChris4_symm (a₀ : ℝ) (z : Vec4) (σ μ ν : Fin 4) :
    blChris4 a₀ z σ μ ν = blChris4 a₀ z σ ν μ := by
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;> rfl

private lemma christoffel4_boyerLindquistExtremalKerrMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (σ μ ν : Fin 4) :
    christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z σ μ ν = blChris4 a₀ z σ μ ν := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  unfold christoffel4
  rw [inv_boyerLindquistExtremalKerrMetric4 ha₀ hz]
  simp_rw [pderiv4_boyerLindquistExtremalKerrMetric4 ha₀ hz]
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;>
    (simp only [Fin.sum_univ_four, blInvMat4, blMetricDeriv, blMetricDeriv_1, blMetricDeriv_2, blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, Matrix.zero_apply, blDen,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
     try (generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
          apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
          ring))

private def blChrisDeriv_1_0_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-2 * R ^ 6 * a₀ + 6 * R ^ 4 * a₀ ^ 3 * y ^ 2 - 4 * R ^ 4 * a₀ ^ 3 - 6 * R ^ 3 * a₀ ^ 4 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 4 + 6 * R ^ 2 * a₀ ^ 5 * y ^ 2 + 2 * R * a₀ ^ 6 * y ^ 4 - 6 * R * a₀ ^ 6 * y ^ 2 + 2 * a₀ ^ 7 * y ^ 4) / blDen a₀ 3 0 3 R y, (-6 * R ^ 2 * a₀ ^ 3 * y + 2 * a₀ ^ 5 * y ^ 3) / blDen a₀ 0 0 3 R y, 0]

private def blChrisDeriv_1_0_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-2 * R ^ 6 * a₀ + 6 * R ^ 4 * a₀ ^ 3 * y ^ 2 - 4 * R ^ 4 * a₀ ^ 3 - 6 * R ^ 3 * a₀ ^ 4 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 4 + 6 * R ^ 2 * a₀ ^ 5 * y ^ 2 + 2 * R * a₀ ^ 6 * y ^ 4 - 6 * R * a₀ ^ 6 * y ^ 2 + 2 * a₀ ^ 7 * y ^ 4) / blDen a₀ 3 0 3 R y, 0, 0, (-6 * R ^ 6 * a₀ ^ 2 * y ^ 2 + 6 * R ^ 6 * a₀ ^ 2 + 2 * R ^ 4 * a₀ ^ 4 * y ^ 4 - 6 * R ^ 4 * a₀ ^ 4 * y ^ 2 + 4 * R ^ 4 * a₀ ^ 4 - 10 * R ^ 3 * a₀ ^ 5 * y ^ 4 + 12 * R ^ 3 * a₀ ^ 5 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 5 + 6 * R ^ 2 * a₀ ^ 6 * y ^ 4 - 6 * R ^ 2 * a₀ ^ 6 * y ^ 2 - 2 * R * a₀ ^ 7 * y ^ 6 - 4 * R * a₀ ^ 7 * y ^ 4 + 6 * R * a₀ ^ 7 * y ^ 2 + 2 * a₀ ^ 8 * y ^ 6 - 2 * a₀ ^ 8 * y ^ 4) / blDen a₀ 3 0 3 R y]

private def blChrisDeriv_1_0_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-6 * R ^ 2 * a₀ ^ 3 * y + 2 * a₀ ^ 5 * y ^ 3) / blDen a₀ 0 0 3 R y, 0, 0, (-6 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 4 * y + 2 * a₀ ^ 6 * y ^ 5 - 2 * a₀ ^ 6 * y ^ 3) / blDen a₀ 0 0 3 R y]

private def blChrisDeriv_1_0_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-6 * R ^ 6 * a₀ ^ 2 * y ^ 2 + 6 * R ^ 6 * a₀ ^ 2 + 2 * R ^ 4 * a₀ ^ 4 * y ^ 4 - 6 * R ^ 4 * a₀ ^ 4 * y ^ 2 + 4 * R ^ 4 * a₀ ^ 4 - 10 * R ^ 3 * a₀ ^ 5 * y ^ 4 + 12 * R ^ 3 * a₀ ^ 5 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 5 + 6 * R ^ 2 * a₀ ^ 6 * y ^ 4 - 6 * R ^ 2 * a₀ ^ 6 * y ^ 2 - 2 * R * a₀ ^ 7 * y ^ 6 - 4 * R * a₀ ^ 7 * y ^ 4 + 6 * R * a₀ ^ 7 * y ^ 2 + 2 * a₀ ^ 8 * y ^ 6 - 2 * a₀ ^ 8 * y ^ 4) / blDen a₀ 3 0 3 R y, (-6 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 4 * y + 2 * a₀ ^ 6 * y ^ 5 - 2 * a₀ ^ 6 * y ^ 3) / blDen a₀ 0 0 3 R y, 0]

private def blChrisDeriv_1_0 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_1_0_r0 a₀ z, blChrisDeriv_1_0_r1 a₀ z, blChrisDeriv_1_0_r2 a₀ z, blChrisDeriv_1_0_r3 a₀ z]

private def blChrisDeriv_1_1_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-2 * R ^ 5 * a₀ + 6 * R ^ 4 * a₀ ^ 2 + 8 * R ^ 3 * a₀ ^ 3 * y ^ 2 - 4 * R ^ 3 * a₀ ^ 3 - 16 * R ^ 2 * a₀ ^ 4 * y ^ 2 - 2 * R * a₀ ^ 5 * y ^ 4 + 8 * R * a₀ ^ 5 * y ^ 2 + 2 * a₀ ^ 6 * y ^ 4) / blDen a₀ 0 0 4 R y, 0, 0, (-2 * R ^ 5 * a₀ ^ 2 * y ^ 2 + 2 * R ^ 5 * a₀ ^ 2 + 6 * R ^ 4 * a₀ ^ 3 * y ^ 2 - 6 * R ^ 4 * a₀ ^ 3 + 8 * R ^ 3 * a₀ ^ 4 * y ^ 4 - 12 * R ^ 3 * a₀ ^ 4 * y ^ 2 + 4 * R ^ 3 * a₀ ^ 4 - 16 * R ^ 2 * a₀ ^ 5 * y ^ 4 + 16 * R ^ 2 * a₀ ^ 5 * y ^ 2 - 2 * R * a₀ ^ 6 * y ^ 6 + 10 * R * a₀ ^ 6 * y ^ 4 - 8 * R * a₀ ^ 6 * y ^ 2 + 2 * a₀ ^ 7 * y ^ 6 - 2 * a₀ ^ 7 * y ^ 4) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_1_1_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (2 * R ^ 3 * a₀ + 3 * R ^ 2 * a₀ ^ 2 * y ^ 2 - R ^ 2 * a₀ ^ 2 - 2 * R * a₀ ^ 3 * y ^ 2 + a₀ ^ 4 * y ^ 4 + a₀ ^ 4 * y ^ 2) / blDen a₀ 2 0 2 R y, (-2 * R * a₀ ^ 2 * y) / blDen a₀ 0 0 2 R y, 0]

private def blChrisDeriv_1_1_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-2 * R * a₀ ^ 2 * y) / blDen a₀ 0 0 2 R y, (-R ^ 4 - 3 * R ^ 2 * a₀ ^ 2 * y ^ 2 + R ^ 2 * a₀ ^ 2 + 4 * R * a₀ ^ 3 * y ^ 2 - a₀ ^ 4 * y ^ 2) / blDen a₀ 0 1 2 R y, 0]

private def blChrisDeriv_1_1_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-2 * R ^ 5 * a₀ ^ 2 * y ^ 2 + 2 * R ^ 5 * a₀ ^ 2 + 6 * R ^ 4 * a₀ ^ 3 * y ^ 2 - 6 * R ^ 4 * a₀ ^ 3 + 8 * R ^ 3 * a₀ ^ 4 * y ^ 4 - 12 * R ^ 3 * a₀ ^ 4 * y ^ 2 + 4 * R ^ 3 * a₀ ^ 4 - 16 * R ^ 2 * a₀ ^ 5 * y ^ 4 + 16 * R ^ 2 * a₀ ^ 5 * y ^ 2 - 2 * R * a₀ ^ 6 * y ^ 6 + 10 * R * a₀ ^ 6 * y ^ 4 - 8 * R * a₀ ^ 6 * y ^ 2 + 2 * a₀ ^ 7 * y ^ 6 - 2 * a₀ ^ 7 * y ^ 4) / blDen a₀ 0 0 4 R y, 0, 0, (R ^ 8 * y ^ 2 - R ^ 8 + 5 * R ^ 6 * a₀ ^ 2 * y ^ 4 - 6 * R ^ 6 * a₀ ^ 2 * y ^ 2 + R ^ 6 * a₀ ^ 2 - 6 * R ^ 5 * a₀ ^ 3 * y ^ 4 + 8 * R ^ 5 * a₀ ^ 3 * y ^ 2 - 2 * R ^ 5 * a₀ ^ 3 + 7 * R ^ 4 * a₀ ^ 4 * y ^ 6 - 2 * R ^ 4 * a₀ ^ 4 * y ^ 4 - 11 * R ^ 4 * a₀ ^ 4 * y ^ 2 + 6 * R ^ 4 * a₀ ^ 4 - 12 * R ^ 3 * a₀ ^ 5 * y ^ 4 + 16 * R ^ 3 * a₀ ^ 5 * y ^ 2 - 4 * R ^ 3 * a₀ ^ 5 + 3 * R ^ 2 * a₀ ^ 6 * y ^ 8 - 18 * R ^ 2 * a₀ ^ 6 * y ^ 6 + 31 * R ^ 2 * a₀ ^ 6 * y ^ 4 - 16 * R ^ 2 * a₀ ^ 6 * y ^ 2 - 6 * R * a₀ ^ 7 * y ^ 8 + 16 * R * a₀ ^ 7 * y ^ 6 - 18 * R * a₀ ^ 7 * y ^ 4 + 8 * R * a₀ ^ 7 * y ^ 2 + 3 * a₀ ^ 8 * y ^ 8 - 5 * a₀ ^ 8 * y ^ 6 + 2 * a₀ ^ 8 * y ^ 4) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_1_1 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_1_1_r0 a₀ z, blChrisDeriv_1_1_r1 a₀ z, blChrisDeriv_1_1_r2 a₀ z, blChrisDeriv_1_1_r3 a₀ z]

private def blChrisDeriv_1_2_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(10 * R ^ 2 * a₀ ^ 3 * y ^ 3 - 10 * R ^ 2 * a₀ ^ 3 * y - 2 * a₀ ^ 5 * y ^ 5 + 2 * a₀ ^ 5 * y ^ 3) / blDen a₀ 0 0 4 R y, 0, 0, (-6 * R ^ 4 * a₀ ^ 2 * y ^ 3 + 6 * R ^ 4 * a₀ ^ 2 * y + 6 * R ^ 2 * a₀ ^ 4 * y ^ 5 - 16 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 10 * R ^ 2 * a₀ ^ 4 * y + 2 * a₀ ^ 6 * y ^ 5 - 2 * a₀ ^ 6 * y ^ 3) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_1_2_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-4 * R ^ 2 * a₀ ^ 2 * y ^ 3 + 4 * R ^ 2 * a₀ ^ 2 * y + 2 * R * a₀ ^ 3 * y ^ 3 - 2 * R * a₀ ^ 3 * y - 2 * a₀ ^ 4 * y ^ 5 + 2 * a₀ ^ 4 * y ^ 3) / blDen a₀ 3 0 2 R y, (-R ^ 2 + a₀ ^ 2 * y ^ 2) / blDen a₀ 0 0 2 R y, 0]

private def blChrisDeriv_1_2_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-R ^ 2 + a₀ ^ 2 * y ^ 2) / blDen a₀ 0 0 2 R y, (2 * R * a₀ ^ 2 * y ^ 3 - 2 * R * a₀ ^ 2 * y) / blDen a₀ 0 1 2 R y, 0]

private def blChrisDeriv_1_2_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-6 * R ^ 4 * a₀ ^ 2 * y ^ 3 + 6 * R ^ 4 * a₀ ^ 2 * y + 6 * R ^ 2 * a₀ ^ 4 * y ^ 5 - 16 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 10 * R ^ 2 * a₀ ^ 4 * y + 2 * a₀ ^ 6 * y ^ 5 - 2 * a₀ ^ 6 * y ^ 3) / blDen a₀ 0 0 4 R y, 0, 0, (-2 * R ^ 5 * a₀ ^ 2 * y ^ 5 + 4 * R ^ 5 * a₀ ^ 2 * y ^ 3 - 2 * R ^ 5 * a₀ ^ 2 * y - 12 * R ^ 4 * a₀ ^ 3 * y ^ 5 + 24 * R ^ 4 * a₀ ^ 3 * y ^ 3 - 12 * R ^ 4 * a₀ ^ 3 * y - 4 * R ^ 3 * a₀ ^ 4 * y ^ 7 + 8 * R ^ 3 * a₀ ^ 4 * y ^ 5 - 4 * R ^ 3 * a₀ ^ 4 * y ^ 3 + 2 * R ^ 2 * a₀ ^ 5 * y ^ 7 - 14 * R ^ 2 * a₀ ^ 5 * y ^ 5 + 22 * R ^ 2 * a₀ ^ 5 * y ^ 3 - 10 * R ^ 2 * a₀ ^ 5 * y - 2 * R * a₀ ^ 6 * y ^ 9 + 4 * R * a₀ ^ 6 * y ^ 7 - 2 * R * a₀ ^ 6 * y ^ 5 + 2 * a₀ ^ 7 * y ^ 9 - 2 * a₀ ^ 7 * y ^ 7 - 2 * a₀ ^ 7 * y ^ 5 + 2 * a₀ ^ 7 * y ^ 3) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_1_2 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_1_2_r0 a₀ z, blChrisDeriv_1_2_r1 a₀ z, blChrisDeriv_1_2_r2 a₀ z, blChrisDeriv_1_2_r3 a₀ z]

private def blChrisDeriv_1_3_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-4 * R ^ 4 * a₀ ^ 2 + 2 * R ^ 3 * a₀ ^ 3 + 6 * R ^ 2 * a₀ ^ 4 * y ^ 2 - 6 * R * a₀ ^ 5 * y ^ 2 + 2 * a₀ ^ 6 * y ^ 4) / blDen a₀ 3 0 3 R y, (-6 * R ^ 2 * a₀ ^ 2 * y + 2 * a₀ ^ 4 * y ^ 3) / blDen a₀ 0 1 3 R y, 0]

private def blChrisDeriv_1_3_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-4 * R ^ 4 * a₀ ^ 2 + 2 * R ^ 3 * a₀ ^ 3 + 6 * R ^ 2 * a₀ ^ 4 * y ^ 2 - 6 * R * a₀ ^ 5 * y ^ 2 + 2 * a₀ ^ 6 * y ^ 4) / blDen a₀ 3 0 3 R y, 0, 0, (-R ^ 7 + 3 * R ^ 6 * a₀ - 3 * R ^ 5 * a₀ ^ 2 * y ^ 2 - 3 * R ^ 4 * a₀ ^ 3 * y ^ 2 + 4 * R ^ 4 * a₀ ^ 3 - 3 * R ^ 3 * a₀ ^ 4 * y ^ 4 + 6 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 4 + 3 * R ^ 2 * a₀ ^ 5 * y ^ 4 - 6 * R ^ 2 * a₀ ^ 5 * y ^ 2 - R * a₀ ^ 6 * y ^ 6 - 2 * R * a₀ ^ 6 * y ^ 4 + 6 * R * a₀ ^ 6 * y ^ 2 + a₀ ^ 7 * y ^ 6 - 2 * a₀ ^ 7 * y ^ 4) / blDen a₀ 3 0 3 R y]

private def blChrisDeriv_1_3_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-6 * R ^ 2 * a₀ ^ 2 * y + 2 * a₀ ^ 4 * y ^ 3) / blDen a₀ 0 1 3 R y, 0, 0, (-6 * R ^ 2 * a₀ ^ 3 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 3 * y + 2 * a₀ ^ 5 * y ^ 5 - 2 * a₀ ^ 5 * y ^ 3) / blDen a₀ 0 1 3 R y]

private def blChrisDeriv_1_3_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-R ^ 7 + 3 * R ^ 6 * a₀ - 3 * R ^ 5 * a₀ ^ 2 * y ^ 2 - 3 * R ^ 4 * a₀ ^ 3 * y ^ 2 + 4 * R ^ 4 * a₀ ^ 3 - 3 * R ^ 3 * a₀ ^ 4 * y ^ 4 + 6 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 4 + 3 * R ^ 2 * a₀ ^ 5 * y ^ 4 - 6 * R ^ 2 * a₀ ^ 5 * y ^ 2 - R * a₀ ^ 6 * y ^ 6 - 2 * R * a₀ ^ 6 * y ^ 4 + 6 * R * a₀ ^ 6 * y ^ 2 + a₀ ^ 7 * y ^ 6 - 2 * a₀ ^ 7 * y ^ 4) / blDen a₀ 3 0 3 R y, (-6 * R ^ 2 * a₀ ^ 3 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 3 * y + 2 * a₀ ^ 5 * y ^ 5 - 2 * a₀ ^ 5 * y ^ 3) / blDen a₀ 0 1 3 R y, 0]

private def blChrisDeriv_1_3 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_1_3_r0 a₀ z, blChrisDeriv_1_3_r1 a₀ z, blChrisDeriv_1_3_r2 a₀ z, blChrisDeriv_1_3_r3 a₀ z]

private def blChrisDeriv_2_0_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-6 * R ^ 4 * a₀ ^ 3 * y + 2 * R ^ 2 * a₀ ^ 5 * y ^ 3 - 6 * R ^ 2 * a₀ ^ 5 * y + 2 * a₀ ^ 7 * y ^ 3) / blDen a₀ 2 0 3 R y, (2 * R ^ 3 * a₀ ^ 3 - 6 * R * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 3 R y, 0]

private def blChrisDeriv_2_0_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-6 * R ^ 4 * a₀ ^ 3 * y + 2 * R ^ 2 * a₀ ^ 5 * y ^ 3 - 6 * R ^ 2 * a₀ ^ 5 * y + 2 * a₀ ^ 7 * y ^ 3) / blDen a₀ 2 0 3 R y, 0, 0, (6 * R ^ 6 * a₀ ^ 2 * y - 2 * R ^ 4 * a₀ ^ 4 * y ^ 3 + 12 * R ^ 4 * a₀ ^ 4 * y - 4 * R ^ 2 * a₀ ^ 6 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 6 * y - 2 * a₀ ^ 8 * y ^ 3) / blDen a₀ 2 0 3 R y]

private def blChrisDeriv_2_0_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(2 * R ^ 3 * a₀ ^ 3 - 6 * R * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 3 R y, 0, 0, (6 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 4 - 2 * R * a₀ ^ 6 * y ^ 4 + 6 * R * a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 3 R y]

private def blChrisDeriv_2_0_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (6 * R ^ 6 * a₀ ^ 2 * y - 2 * R ^ 4 * a₀ ^ 4 * y ^ 3 + 12 * R ^ 4 * a₀ ^ 4 * y - 4 * R ^ 2 * a₀ ^ 6 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 6 * y - 2 * a₀ ^ 8 * y ^ 3) / blDen a₀ 2 0 3 R y, (6 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 4 - 2 * R * a₀ ^ 6 * y ^ 4 + 6 * R * a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 3 R y, 0]

private def blChrisDeriv_2_0 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_2_0_r0 a₀ z, blChrisDeriv_2_0_r1 a₀ z, blChrisDeriv_2_0_r2 a₀ z, blChrisDeriv_2_0_r3 a₀ z]

private def blChrisDeriv_2_1_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-8 * R ^ 4 * a₀ ^ 3 * y + 16 * R ^ 3 * a₀ ^ 4 * y + 4 * R ^ 2 * a₀ ^ 5 * y ^ 3 - 8 * R ^ 2 * a₀ ^ 5 * y - 8 * R * a₀ ^ 6 * y ^ 3 + 4 * a₀ ^ 7 * y ^ 3) / blDen a₀ 0 0 4 R y, 0, 0, (2 * R ^ 6 * a₀ ^ 2 * y - 4 * R ^ 5 * a₀ ^ 3 * y - 8 * R ^ 4 * a₀ ^ 4 * y ^ 3 + 10 * R ^ 4 * a₀ ^ 4 * y + 16 * R ^ 3 * a₀ ^ 5 * y ^ 3 - 16 * R ^ 3 * a₀ ^ 5 * y + 2 * R ^ 2 * a₀ ^ 6 * y ^ 5 - 12 * R ^ 2 * a₀ ^ 6 * y ^ 3 + 8 * R ^ 2 * a₀ ^ 6 * y - 4 * R * a₀ ^ 7 * y ^ 5 + 8 * R * a₀ ^ 7 * y ^ 3 + 2 * a₀ ^ 8 * y ^ 5 - 4 * a₀ ^ 8 * y ^ 3) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_2_1_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-2 * R ^ 2 * a₀ ^ 2 * y + 2 * R * a₀ ^ 3 * y) / blDen a₀ 1 0 2 R y, (R ^ 2 * a₀ ^ 2 - a₀ ^ 4 * y ^ 2) / blDen a₀ 0 0 2 R y, 0]

private def blChrisDeriv_2_1_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (R ^ 2 * a₀ ^ 2 - a₀ ^ 4 * y ^ 2) / blDen a₀ 0 0 2 R y, (-2 * R ^ 5 * y + 4 * R ^ 4 * a₀ * y - 4 * R ^ 3 * a₀ ^ 2 * y ^ 3 + 8 * R ^ 2 * a₀ ^ 3 * y ^ 3 - 4 * R ^ 2 * a₀ ^ 3 * y - 4 * R * a₀ ^ 4 * y ^ 3 + 2 * R * a₀ ^ 4 * y) / blDen a₀ 0 2 2 R y, 0]

private def blChrisDeriv_2_1_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(2 * R ^ 6 * a₀ ^ 2 * y - 4 * R ^ 5 * a₀ ^ 3 * y - 8 * R ^ 4 * a₀ ^ 4 * y ^ 3 + 10 * R ^ 4 * a₀ ^ 4 * y + 16 * R ^ 3 * a₀ ^ 5 * y ^ 3 - 16 * R ^ 3 * a₀ ^ 5 * y + 2 * R ^ 2 * a₀ ^ 6 * y ^ 5 - 12 * R ^ 2 * a₀ ^ 6 * y ^ 3 + 8 * R ^ 2 * a₀ ^ 6 * y - 4 * R * a₀ ^ 7 * y ^ 5 + 8 * R * a₀ ^ 7 * y ^ 3 + 2 * a₀ ^ 8 * y ^ 5 - 4 * a₀ ^ 8 * y ^ 3) / blDen a₀ 0 0 4 R y, 0, 0, (2 * R ^ 9 * y - 4 * R ^ 8 * a₀ * y + 4 * R ^ 7 * a₀ ^ 2 * y ^ 3 + 4 * R ^ 7 * a₀ ^ 2 * y - 4 * R ^ 6 * a₀ ^ 3 * y ^ 3 - 8 * R ^ 6 * a₀ ^ 3 * y + 2 * R ^ 5 * a₀ ^ 4 * y ^ 5 + 10 * R ^ 5 * a₀ ^ 4 * y - 12 * R ^ 4 * a₀ ^ 5 * y ^ 5 + 12 * R ^ 4 * a₀ ^ 5 * y ^ 3 - 12 * R ^ 4 * a₀ ^ 5 * y + 20 * R ^ 3 * a₀ ^ 6 * y ^ 5 - 28 * R ^ 3 * a₀ ^ 6 * y ^ 3 + 16 * R ^ 3 * a₀ ^ 6 * y - 16 * R ^ 2 * a₀ ^ 7 * y ^ 5 + 20 * R ^ 2 * a₀ ^ 7 * y ^ 3 - 8 * R ^ 2 * a₀ ^ 7 * y + 10 * R * a₀ ^ 8 * y ^ 5 - 8 * R * a₀ ^ 8 * y ^ 3 - 4 * a₀ ^ 9 * y ^ 5 + 4 * a₀ ^ 9 * y ^ 3) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_2_1 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_2_1_r0 a₀ z, blChrisDeriv_2_1_r1 a₀ z, blChrisDeriv_2_1_r2 a₀ z, blChrisDeriv_2_1_r3 a₀ z]

private def blChrisDeriv_2_2_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-6 * R ^ 3 * a₀ ^ 3 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 3 + 6 * R * a₀ ^ 5 * y ^ 4 - 10 * R * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 4 R y, 0, 0, (6 * R ^ 5 * a₀ ^ 2 * y ^ 2 - 2 * R ^ 5 * a₀ ^ 2 - 6 * R ^ 3 * a₀ ^ 4 * y ^ 4 + 16 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 4 - 6 * R * a₀ ^ 6 * y ^ 4 + 10 * R * a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_2_2_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (3 * R ^ 2 * a₀ ^ 2 * y ^ 2 - R ^ 2 * a₀ ^ 2 + a₀ ^ 4 * y ^ 4 + a₀ ^ 4 * y ^ 2) / blDen a₀ 2 0 2 R y, (-2 * R * a₀ ^ 2 * y) / blDen a₀ 0 0 2 R y, 0]

private def blChrisDeriv_2_2_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-2 * R * a₀ ^ 2 * y) / blDen a₀ 0 0 2 R y, (R ^ 4 * y ^ 2 + R ^ 4 + 3 * R ^ 2 * a₀ ^ 2 * y ^ 4 + R ^ 2 * a₀ ^ 2 + 3 * a₀ ^ 4 * y ^ 4 - a₀ ^ 4 * y ^ 2) / blDen a₀ 0 2 2 R y, 0]

private def blChrisDeriv_2_2_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(6 * R ^ 5 * a₀ ^ 2 * y ^ 2 - 2 * R ^ 5 * a₀ ^ 2 - 6 * R ^ 3 * a₀ ^ 4 * y ^ 4 + 16 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 4 - 6 * R * a₀ ^ 6 * y ^ 4 + 10 * R * a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 4 R y, 0, 0, (-3 * R ^ 8 * y ^ 2 + R ^ 8 - 7 * R ^ 6 * a₀ ^ 2 * y ^ 4 - 2 * R ^ 6 * a₀ ^ 2 * y ^ 2 + R ^ 6 * a₀ ^ 2 + 20 * R ^ 5 * a₀ ^ 3 * y ^ 4 - 24 * R ^ 5 * a₀ ^ 3 * y ^ 2 + 4 * R ^ 5 * a₀ ^ 3 - 5 * R ^ 4 * a₀ ^ 4 * y ^ 6 - 8 * R ^ 4 * a₀ ^ 4 * y ^ 4 + R ^ 4 * a₀ ^ 4 * y ^ 2 + 10 * R ^ 3 * a₀ ^ 5 * y ^ 6 + 14 * R ^ 3 * a₀ ^ 5 * y ^ 4 - 26 * R ^ 3 * a₀ ^ 5 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 5 - R ^ 2 * a₀ ^ 6 * y ^ 8 - 6 * R ^ 2 * a₀ ^ 6 * y ^ 6 - R ^ 2 * a₀ ^ 6 * y ^ 4 + 2 * R * a₀ ^ 7 * y ^ 8 + 2 * R * a₀ ^ 7 * y ^ 6 + 6 * R * a₀ ^ 7 * y ^ 4 - 10 * R * a₀ ^ 7 * y ^ 2 - a₀ ^ 8 * y ^ 8 - a₀ ^ 8 * y ^ 6) / blDen a₀ 0 0 4 R y]

private def blChrisDeriv_2_2 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_2_2_r0 a₀ z, blChrisDeriv_2_2_r1 a₀ z, blChrisDeriv_2_2_r2 a₀ z, blChrisDeriv_2_2_r3 a₀ z]

private def blChrisDeriv_2_3_r0 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (-6 * R ^ 2 * a₀ ^ 4 * y + 2 * a₀ ^ 6 * y ^ 3) / blDen a₀ 2 0 3 R y, (2 * R ^ 3 * a₀ ^ 2 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 2 + 10 * R * a₀ ^ 4 * y ^ 4 - 6 * R * a₀ ^ 4 * y ^ 2) / blDen a₀ 0 2 3 R y, 0]

private def blChrisDeriv_2_3_r1 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(-6 * R ^ 2 * a₀ ^ 4 * y + 2 * a₀ ^ 6 * y ^ 3) / blDen a₀ 2 0 3 R y, 0, 0, (6 * R ^ 4 * a₀ ^ 3 * y - 2 * R ^ 2 * a₀ ^ 5 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 5 * y - 2 * a₀ ^ 7 * y ^ 3) / blDen a₀ 2 0 3 R y]

private def blChrisDeriv_2_3_r2 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![(2 * R ^ 3 * a₀ ^ 2 * y ^ 2 + 2 * R ^ 3 * a₀ ^ 2 + 10 * R * a₀ ^ 4 * y ^ 4 - 6 * R * a₀ ^ 4 * y ^ 2) / blDen a₀ 0 2 3 R y, 0, 0, (-R ^ 6 * y ^ 2 - R ^ 6 - 3 * R ^ 4 * a₀ ^ 2 * y ^ 4 - 3 * R ^ 4 * a₀ ^ 2 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 3 * y ^ 4 + 4 * R ^ 3 * a₀ ^ 3 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 3 - 3 * R ^ 2 * a₀ ^ 4 * y ^ 6 - 3 * R ^ 2 * a₀ ^ 4 * y ^ 4 + 6 * R * a₀ ^ 5 * y ^ 6 - 12 * R * a₀ ^ 5 * y ^ 4 + 6 * R * a₀ ^ 5 * y ^ 2 - a₀ ^ 6 * y ^ 8 - a₀ ^ 6 * y ^ 6) / blDen a₀ 0 2 3 R y]

private def blChrisDeriv_2_3_r3 (a₀ : ℝ) (z : Vec4) : Fin 4 → ℝ :=
  let R := z 1; let y := z 2
  ![0, (6 * R ^ 4 * a₀ ^ 3 * y - 2 * R ^ 2 * a₀ ^ 5 * y ^ 3 + 6 * R ^ 2 * a₀ ^ 5 * y - 2 * a₀ ^ 7 * y ^ 3) / blDen a₀ 2 0 3 R y, (-R ^ 6 * y ^ 2 - R ^ 6 - 3 * R ^ 4 * a₀ ^ 2 * y ^ 4 - 3 * R ^ 4 * a₀ ^ 2 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 3 * y ^ 4 + 4 * R ^ 3 * a₀ ^ 3 * y ^ 2 - 2 * R ^ 3 * a₀ ^ 3 - 3 * R ^ 2 * a₀ ^ 4 * y ^ 6 - 3 * R ^ 2 * a₀ ^ 4 * y ^ 4 + 6 * R * a₀ ^ 5 * y ^ 6 - 12 * R * a₀ ^ 5 * y ^ 4 + 6 * R * a₀ ^ 5 * y ^ 2 - a₀ ^ 6 * y ^ 8 - a₀ ^ 6 * y ^ 6) / blDen a₀ 0 2 3 R y, 0]

private def blChrisDeriv_2_3 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![blChrisDeriv_2_3_r0 a₀ z, blChrisDeriv_2_3_r1 a₀ z, blChrisDeriv_2_3_r2 a₀ z, blChrisDeriv_2_3_r3 a₀ z]

private def blChrisDeriv (a₀ : ℝ) (z : Vec4) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![fun _ => 0,
    ![blChrisDeriv_1_0 a₀ z, blChrisDeriv_1_1 a₀ z, blChrisDeriv_1_2 a₀ z, blChrisDeriv_1_3 a₀ z],
    ![blChrisDeriv_2_0 a₀ z, blChrisDeriv_2_1 a₀ z, blChrisDeriv_2_2 a₀ z, blChrisDeriv_2_3 a₀ z],
    fun _ => 0]

set_option maxHeartbeats 800000 in
private lemma pderiv4_one_blChris4_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (σ μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 1 (fun w => blChris4 a₀ w σ μ ν) z = blChrisDeriv a₀ z 1 σ μ ν := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle ⊢ <;>
    try (exfalso; revert hle; decide)
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 0 1) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 5 * y ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => -a₀ ^ 3 * y ^ 2 + a₀ ^ 3) (w 2)) ((fun y => 0) (w 2)) ((fun y => a₀) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 2 0 2 (fun y => -a₀ ^ 5 * y ^ 2) (fun y => 0) (fun y => -a₀ ^ 3 * y ^ 2 + a₀ ^ 3) (fun y => 0) (fun y => a₀) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 0 2) =
        (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => 2 * a₀ ^ 3 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 2 (fun y => 0) (fun y => 2 * a₀ ^ 3 * y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 1 3) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => a₀ ^ 4 * y ^ 4 - a₀ ^ 4) (w 2)) ((fun y => 0) (w 2)) ((fun y => 3 * a₀ ^ 2 * y ^ 2 - 3 * a₀ ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 2 0 2 (fun y => -a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) (fun y => 0) (fun y => a₀ ^ 4 * y ^ 4 - a₀ ^ 4) (fun y => 0) (fun y => 3 * a₀ ^ 2 * y ^ 2 - 3 * a₀ ^ 2) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 2 3) =
        (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => 2 * a₀ ^ 4 * y ^ 3 - 2 * a₀ ^ 4 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 2 (fun y => 0) (fun y => 2 * a₀ ^ 4 * y ^ 3 - 2 * a₀ ^ 4 * y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 0 0) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 5 * y ^ 2) (w 2)) ((fun y => 2 * a₀ ^ 4 * y ^ 2) (w 2)) ((fun y => -a₀ ^ 3 * y ^ 2 + a₀ ^ 3) (w 2)) ((fun y => -2 * a₀ ^ 2) (w 2)) ((fun y => a₀) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 3 (fun y => -a₀ ^ 5 * y ^ 2) (fun y => 2 * a₀ ^ 4 * y ^ 2) (fun y => -a₀ ^ 3 * y ^ 2 + a₀ ^ 3) (fun y => -2 * a₀ ^ 2) (fun y => a₀) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 0 3) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) (w 2)) ((fun y => 2 * a₀ ^ 5 * y ^ 4 - 2 * a₀ ^ 5 * y ^ 2) (w 2)) ((fun y => -a₀ ^ 4 * y ^ 4 + 2 * a₀ ^ 4 * y ^ 2 - a₀ ^ 4) (w 2)) ((fun y => -2 * a₀ ^ 3 * y ^ 2 + 2 * a₀ ^ 3) (w 2)) ((fun y => a₀ ^ 2 * y ^ 2 - a₀ ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 3 (fun y => -a₀ ^ 6 * y ^ 4 + a₀ ^ 6 * y ^ 2) (fun y => 2 * a₀ ^ 5 * y ^ 4 - 2 * a₀ ^ 5 * y ^ 2) (fun y => -a₀ ^ 4 * y ^ 4 + 2 * a₀ ^ 4 * y ^ 2 - a₀ ^ 4) (fun y => -2 * a₀ ^ 3 * y ^ 2 + 2 * a₀ ^ 3) (fun y => a₀ ^ 2 * y ^ 2 - a₀ ^ 2) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 1 1) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 2 * y ^ 2) (w 2)) ((fun y => -a₀) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 1 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 1 0 1 (fun y => -a₀ ^ 2 * y ^ 2) (fun y => -a₀) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 1 2) =
        (fun w : Vec4 => poly8 ((fun y => a₀ ^ 2 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 1 (fun y => a₀ ^ 2 * y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 2 2) =
        (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => -a₀ ^ 2) (w 2)) ((fun y => 2 * a₀) (w 2)) ((fun y => -1) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 1 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 1 1 (fun y => 0) (fun y => -a₀ ^ 2) (fun y => 2 * a₀) (fun y => -1) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 3 3) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 7 * y ^ 6 + 2 * a₀ ^ 7 * y ^ 4 - a₀ ^ 7 * y ^ 2) (w 2)) ((fun y => 3 * a₀ ^ 6 * y ^ 6 - 5 * a₀ ^ 6 * y ^ 4 + 2 * a₀ ^ 6 * y ^ 2) (w 2)) ((fun y => -3 * a₀ ^ 5 * y ^ 6 + 5 * a₀ ^ 5 * y ^ 4 - 3 * a₀ ^ 5 * y ^ 2 + a₀ ^ 5) (w 2)) ((fun y => a₀ ^ 4 * y ^ 6 - a₀ ^ 4 * y ^ 4 + 2 * a₀ ^ 4 * y ^ 2 - 2 * a₀ ^ 4) (w 2)) ((fun y => -3 * a₀ ^ 3 * y ^ 4 + 2 * a₀ ^ 3 * y ^ 2 + a₀ ^ 3) (w 2)) ((fun y => 2 * a₀ ^ 2 * y ^ 4 - a₀ ^ 2 * y ^ 2 - a₀ ^ 2) (w 2)) ((fun y => -2 * a₀ * y ^ 2 + 2 * a₀) (w 2)) ((fun y => y ^ 2 - 1) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 3 (fun y => -a₀ ^ 7 * y ^ 6 + 2 * a₀ ^ 7 * y ^ 4 - a₀ ^ 7 * y ^ 2) (fun y => 3 * a₀ ^ 6 * y ^ 6 - 5 * a₀ ^ 6 * y ^ 4 + 2 * a₀ ^ 6 * y ^ 2) (fun y => -3 * a₀ ^ 5 * y ^ 6 + 5 * a₀ ^ 5 * y ^ 4 - 3 * a₀ ^ 5 * y ^ 2 + a₀ ^ 5) (fun y => a₀ ^ 4 * y ^ 6 - a₀ ^ 4 * y ^ 4 + 2 * a₀ ^ 4 * y ^ 2 - 2 * a₀ ^ 4) (fun y => -3 * a₀ ^ 3 * y ^ 4 + 2 * a₀ ^ 3 * y ^ 2 + a₀ ^ 3) (fun y => 2 * a₀ ^ 2 * y ^ 4 - a₀ ^ 2 * y ^ 2 - a₀ ^ 2) (fun y => -2 * a₀ * y ^ 2 + 2 * a₀) (fun y => y ^ 2 - 1) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 0 0) =
        (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => -2 * a₀ ^ 3 * y ^ 3 + 2 * a₀ ^ 3 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 3 (fun y => 0) (fun y => -2 * a₀ ^ 3 * y ^ 3 + 2 * a₀ ^ 3 * y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 0 3) =
        (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => 2 * a₀ ^ 4 * y ^ 3 - 2 * a₀ ^ 4 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 2 * a₀ ^ 2 * y ^ 3 - 2 * a₀ ^ 2 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 3 (fun y => 0) (fun y => 2 * a₀ ^ 4 * y ^ 3 - 2 * a₀ ^ 4 * y) (fun y => 0) (fun y => 2 * a₀ ^ 2 * y ^ 3 - 2 * a₀ ^ 2 * y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 1 1) =
        (fun w : Vec4 => poly8 ((fun y => a₀ ^ 2 * y ^ 3 - a₀ ^ 2 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 2 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 2 0 1 (fun y => a₀ ^ 2 * y ^ 3 - a₀ ^ 2 * y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 1 2) =
        (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => 1) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 1 (fun y => 0) (fun y => 1) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 2 2) =
        (fun w : Vec4 => poly8 ((fun y => a₀ ^ 2 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 1 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 1 1 (fun y => a₀ ^ 2 * y) (fun y => 0) (fun y => y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 3 3) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 6 * y ^ 7 + a₀ ^ 6 * y ^ 5) (w 2)) ((fun y => 2 * a₀ ^ 5 * y ^ 7 - 2 * a₀ ^ 5 * y ^ 5 - 2 * a₀ ^ 5 * y ^ 3 + 2 * a₀ ^ 5 * y) (w 2)) ((fun y => -a₀ ^ 4 * y ^ 7 - a₀ ^ 4 * y ^ 5 + 2 * a₀ ^ 4 * y ^ 3) (w 2)) ((fun y => 4 * a₀ ^ 3 * y ^ 5 - 8 * a₀ ^ 3 * y ^ 3 + 4 * a₀ ^ 3 * y) (w 2)) ((fun y => -2 * a₀ ^ 2 * y ^ 5 + a₀ ^ 2 * y ^ 3 + a₀ ^ 2 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => -y ^ 3 + y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 0 3 (fun y => -a₀ ^ 6 * y ^ 7 + a₀ ^ 6 * y ^ 5) (fun y => 2 * a₀ ^ 5 * y ^ 7 - 2 * a₀ ^ 5 * y ^ 5 - 2 * a₀ ^ 5 * y ^ 3 + 2 * a₀ ^ 5 * y) (fun y => -a₀ ^ 4 * y ^ 7 - a₀ ^ 4 * y ^ 5 + 2 * a₀ ^ 4 * y ^ 3) (fun y => 4 * a₀ ^ 3 * y ^ 5 - 8 * a₀ ^ 3 * y ^ 3 + 4 * a₀ ^ 3 * y) (fun y => -2 * a₀ ^ 2 * y ^ 5 + a₀ ^ 2 * y ^ 3 + a₀ ^ 2 * y) (fun y => 0) (fun y => -y ^ 3 + y) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 0 1) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 4 * y ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => a₀ ^ 2) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 2 0 2 (fun y => -a₀ ^ 4 * y ^ 2) (fun y => 0) (fun y => a₀ ^ 2) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 0 2) =
        (fun w : Vec4 => poly8 ((fun y => 0) (w 2)) ((fun y => 2 * a₀ ^ 2 * y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 1 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 1 2 (fun y => 0) (fun y => 2 * a₀ ^ 2 * y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 1 3) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 5 * y ^ 4 + a₀ ^ 5 * y ^ 2) (w 2)) ((fun y => a₀ ^ 4 * y ^ 4) (w 2)) ((fun y => -a₀ ^ 3 * y ^ 2 - a₀ ^ 3) (w 2)) ((fun y => 2 * a₀ ^ 2 * y ^ 2) (w 2)) ((fun y => -2 * a₀) (w 2)) ((fun y => 1) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 2 0 2 (fun y => -a₀ ^ 5 * y ^ 4 + a₀ ^ 5 * y ^ 2) (fun y => a₀ ^ 4 * y ^ 4) (fun y => -a₀ ^ 3 * y ^ 2 - a₀ ^ 3) (fun y => 2 * a₀ ^ 2 * y ^ 2) (fun y => -2 * a₀) (fun y => 1) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 2 3) =
        (fun w : Vec4 => poly8 ((fun y => -a₀ ^ 4 * y ^ 5) (w 2)) ((fun y => 2 * a₀ ^ 3 * y ^ 3 - 2 * a₀ ^ 3 * y) (w 2)) ((fun y => -2 * a₀ ^ 2 * y ^ 3) (w 2)) ((fun y => 0) (w 2)) ((fun y => -y) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) ((fun y => 0) (w 2)) (w 1) / blDen a₀ 0 1 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_one_blPoly8 ha₀ 0 1 2 (fun y => -a₀ ^ 4 * y ^ 5) (fun y => 2 * a₀ ^ 3 * y ^ 3 - 2 * a₀ ^ 3 * y) (fun y => -2 * a₀ ^ 2 * y ^ 3) (fun y => 0) (fun y => -y) (fun y => 0) (fun y => 0) (fun y => 0) (fun y => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivR]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 1 (0 : ℝ) z

set_option maxHeartbeats 800000 in
private lemma pderiv4_two_blChris4_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (σ μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 2 (fun w => blChris4 a₀ w σ μ ν) z = blChrisDeriv a₀ z 2 σ μ ν := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hle ⊢ <;> try (exfalso; revert hle; decide)
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 0 1) =
        (fun w : Vec4 => poly8 ((fun R => R ^ 4 * a₀ + R ^ 2 * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => -R ^ 2 * a₀ ^ 3 - a₀ ^ 5) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 2 0 2 (fun R => R ^ 4 * a₀ + R ^ 2 * a₀ ^ 3) (fun R => 0) (fun R => -R ^ 2 * a₀ ^ 3 - a₀ ^ 5) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 0 2) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => 2 * R * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 2 (fun R => 0) (fun R => 2 * R * a₀ ^ 3) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 1 3) =
        (fun w : Vec4 => poly8 ((fun R => -3 * R ^ 4 * a₀ ^ 2 - R ^ 2 * a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 3 * R ^ 4 * a₀ ^ 2 + a₀ ^ 6) (w 1)) ((fun R => 0) (w 1)) ((fun R => R ^ 2 * a₀ ^ 4 - a₀ ^ 6) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 2 0 2 (fun R => -3 * R ^ 4 * a₀ ^ 2 - R ^ 2 * a₀ ^ 4) (fun R => 0) (fun R => 3 * R ^ 4 * a₀ ^ 2 + a₀ ^ 6) (fun R => 0) (fun R => R ^ 2 * a₀ ^ 4 - a₀ ^ 6) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 0 2 3) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => -2 * R * a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 2 * R * a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 2 (fun R => 0) (fun R => -2 * R * a₀ ^ 4) (fun R => 0) (fun R => 2 * R * a₀ ^ 4) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 0 0) =
        (fun w : Vec4 => poly8 ((fun R => R ^ 4 * a₀ - 2 * R ^ 3 * a₀ ^ 2 + R ^ 2 * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => -R ^ 2 * a₀ ^ 3 + 2 * R * a₀ ^ 4 - a₀ ^ 5) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 3 (fun R => R ^ 4 * a₀ - 2 * R ^ 3 * a₀ ^ 2 + R ^ 2 * a₀ ^ 3) (fun R => 0) (fun R => -R ^ 2 * a₀ ^ 3 + 2 * R * a₀ ^ 4 - a₀ ^ 5) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 0 3) =
        (fun w : Vec4 => poly8 ((fun R => -R ^ 4 * a₀ ^ 2 + 2 * R ^ 3 * a₀ ^ 3 - R ^ 2 * a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => R ^ 4 * a₀ ^ 2 - 2 * R ^ 3 * a₀ ^ 3 + 2 * R ^ 2 * a₀ ^ 4 - 2 * R * a₀ ^ 5 + a₀ ^ 6) (w 1)) ((fun R => 0) (w 1)) ((fun R => -R ^ 2 * a₀ ^ 4 + 2 * R * a₀ ^ 5 - a₀ ^ 6) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 3 (fun R => -R ^ 4 * a₀ ^ 2 + 2 * R ^ 3 * a₀ ^ 3 - R ^ 2 * a₀ ^ 4) (fun R => 0) (fun R => R ^ 4 * a₀ ^ 2 - 2 * R ^ 3 * a₀ ^ 3 + 2 * R ^ 2 * a₀ ^ 4 - 2 * R * a₀ ^ 5 + a₀ ^ 6) (fun R => 0) (fun R => -R ^ 2 * a₀ ^ 4 + 2 * R * a₀ ^ 5 - a₀ ^ 6) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 1 1) =
        (fun w : Vec4 => poly8 ((fun R => -R * a₀) (w 1)) ((fun R => 0) (w 1)) ((fun R => -a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 1 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 1 0 1 (fun R => -R * a₀) (fun R => 0) (fun R => -a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 1 2) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 1 (fun R => 0) (fun R => a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 2 2) =
        (fun w : Vec4 => poly8 ((fun R => -R ^ 3 + 2 * R ^ 2 * a₀ - R * a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 1 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 1 1 (fun R => -R ^ 3 + 2 * R ^ 2 * a₀ - R * a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 1 3 3) =
        (fun w : Vec4 => poly8 ((fun R => -R ^ 7 + 2 * R ^ 6 * a₀ - R ^ 5 * a₀ ^ 2 + R ^ 4 * a₀ ^ 3 - 2 * R ^ 3 * a₀ ^ 4 + R ^ 2 * a₀ ^ 5) (w 1)) ((fun R => 0) (w 1)) ((fun R => R ^ 7 - 2 * R ^ 6 * a₀ - R ^ 5 * a₀ ^ 2 + 2 * R ^ 4 * a₀ ^ 3 + 2 * R ^ 3 * a₀ ^ 4 - 3 * R ^ 2 * a₀ ^ 5 + 2 * R * a₀ ^ 6 - a₀ ^ 7) (w 1)) ((fun R => 0) (w 1)) ((fun R => 2 * R ^ 5 * a₀ ^ 2 - 3 * R ^ 4 * a₀ ^ 3 - R ^ 3 * a₀ ^ 4 + 5 * R ^ 2 * a₀ ^ 5 - 5 * R * a₀ ^ 6 + 2 * a₀ ^ 7) (w 1)) ((fun R => 0) (w 1)) ((fun R => R ^ 3 * a₀ ^ 4 - 3 * R ^ 2 * a₀ ^ 5 + 3 * R * a₀ ^ 6 - a₀ ^ 7) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 3 (fun R => -R ^ 7 + 2 * R ^ 6 * a₀ - R ^ 5 * a₀ ^ 2 + R ^ 4 * a₀ ^ 3 - 2 * R ^ 3 * a₀ ^ 4 + R ^ 2 * a₀ ^ 5) (fun R => 0) (fun R => R ^ 7 - 2 * R ^ 6 * a₀ - R ^ 5 * a₀ ^ 2 + 2 * R ^ 4 * a₀ ^ 3 + 2 * R ^ 3 * a₀ ^ 4 - 3 * R ^ 2 * a₀ ^ 5 + 2 * R * a₀ ^ 6 - a₀ ^ 7) (fun R => 0) (fun R => 2 * R ^ 5 * a₀ ^ 2 - 3 * R ^ 4 * a₀ ^ 3 - R ^ 3 * a₀ ^ 4 + 5 * R ^ 2 * a₀ ^ 5 - 5 * R * a₀ ^ 6 + 2 * a₀ ^ 7) (fun R => 0) (fun R => R ^ 3 * a₀ ^ 4 - 3 * R ^ 2 * a₀ ^ 5 + 3 * R * a₀ ^ 6 - a₀ ^ 7) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 0 0) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => 2 * R * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => -2 * R * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 3 (fun R => 0) (fun R => 2 * R * a₀ ^ 3) (fun R => 0) (fun R => -2 * R * a₀ ^ 3) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 0 3) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => -2 * R ^ 3 * a₀ ^ 2 - 2 * R * a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 2 * R ^ 3 * a₀ ^ 2 + 2 * R * a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 3 (fun R => 0) (fun R => -2 * R ^ 3 * a₀ ^ 2 - 2 * R * a₀ ^ 4) (fun R => 0) (fun R => 2 * R ^ 3 * a₀ ^ 2 + 2 * R * a₀ ^ 4) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 1 1) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => -a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 2 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 2 0 1 (fun R => 0) (fun R => -a₀ ^ 2) (fun R => 0) (fun R => a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 1 2) =
        (fun w : Vec4 => poly8 ((fun R => R) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 1 (fun R => R) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 2 2) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => R ^ 2 + a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 1 1 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 1 1 (fun R => 0) (fun R => R ^ 2 + a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 2 3 3) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => R ^ 6 + R ^ 4 * a₀ ^ 2 + 4 * R ^ 3 * a₀ ^ 3 + 2 * R * a₀ ^ 5) (w 1)) ((fun R => 0) (w 1)) ((fun R => -R ^ 6 + R ^ 4 * a₀ ^ 2 - 8 * R ^ 3 * a₀ ^ 3 + 2 * R ^ 2 * a₀ ^ 4 - 2 * R * a₀ ^ 5) (w 1)) ((fun R => 0) (w 1)) ((fun R => -2 * R ^ 4 * a₀ ^ 2 + 4 * R ^ 3 * a₀ ^ 3 - R ^ 2 * a₀ ^ 4 - 2 * R * a₀ ^ 5 + a₀ ^ 6) (w 1)) ((fun R => 0) (w 1)) ((fun R => -R ^ 2 * a₀ ^ 4 + 2 * R * a₀ ^ 5 - a₀ ^ 6) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 0 3 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 0 3 (fun R => 0) (fun R => R ^ 6 + R ^ 4 * a₀ ^ 2 + 4 * R ^ 3 * a₀ ^ 3 + 2 * R * a₀ ^ 5) (fun R => 0) (fun R => -R ^ 6 + R ^ 4 * a₀ ^ 2 - 8 * R ^ 3 * a₀ ^ 3 + 2 * R ^ 2 * a₀ ^ 4 - 2 * R * a₀ ^ 5) (fun R => 0) (fun R => -2 * R ^ 4 * a₀ ^ 2 + 4 * R ^ 3 * a₀ ^ 3 - R ^ 2 * a₀ ^ 4 - 2 * R * a₀ ^ 5 + a₀ ^ 6) (fun R => 0) (fun R => -R ^ 2 * a₀ ^ 4 + 2 * R * a₀ ^ 5 - a₀ ^ 6) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 0 1) =
        (fun w : Vec4 => poly8 ((fun R => R ^ 2 * a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => -a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 2 0 2 (fun R => R ^ 2 * a₀ ^ 2) (fun R => 0) (fun R => -a₀ ^ 4) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 0 2) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => 2 * R * a₀ ^ 2) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 1 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 1 2 (fun R => 0) (fun R => 2 * R * a₀ ^ 2) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 1 3) =
        (fun w : Vec4 => poly8 ((fun R => R ^ 5 - 2 * R ^ 4 * a₀ - R ^ 2 * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => 2 * R ^ 3 * a₀ ^ 2 - R ^ 2 * a₀ ^ 3 + a₀ ^ 5) (w 1)) ((fun R => 0) (w 1)) ((fun R => R * a₀ ^ 4 - a₀ ^ 5) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 2 0 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 2 0 2 (fun R => R ^ 5 - 2 * R ^ 4 * a₀ - R ^ 2 * a₀ ^ 3) (fun R => 0) (fun R => 2 * R ^ 3 * a₀ ^ 2 - R ^ 2 * a₀ ^ 3 + a₀ ^ 5) (fun R => 0) (fun R => R * a₀ ^ 4 - a₀ ^ 5) (fun R => 0) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z
  · have hfn : (fun w : Vec4 => blChris4 a₀ w 3 2 3) =
        (fun w : Vec4 => poly8 ((fun R => 0) (w 1)) ((fun R => -R ^ 4 - 2 * R * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => -2 * R ^ 2 * a₀ ^ 2 + 2 * R * a₀ ^ 3) (w 1)) ((fun R => 0) (w 1)) ((fun R => -a₀ ^ 4) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) ((fun R => 0) (w 1)) (w 2) / blDen a₀ 0 1 2 (w 1) (w 2)) := by
      ext w; dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8]; congr 1; ring
    rw [hfn, pderiv4_two_blPoly8 ha₀ 0 1 2 (fun R => 0) (fun R => -R ^ 4 - 2 * R * a₀ ^ 3) (fun R => 0) (fun R => -2 * R ^ 2 * a₀ ^ 2 + 2 * R * a₀ ^ 3) (fun R => 0) (fun R => -a₀ ^ 4) (fun R => 0) (fun R => 0) (fun R => 0) (by dsimp [poly8]; fun_prop) hz]
    dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3, poly8, poly8', blDen, blDenDerivY]
    generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
    apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
    ring
  · simpa [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3] using pderiv4_const 2 (0 : ℝ) z

private lemma blChris4_congr_12 {a₀ : ℝ} {w z : Vec4} (h1 : w 1 = z 1) (h2 : w 2 = z 2)
    (σ μ ν : Fin 4) : blChris4 a₀ w σ μ ν = blChris4 a₀ z σ μ ν := by
  fin_cases σ <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
     dsimp only [blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, v4_0, v4_1, v4_2, v4_3]
     rw [h1, h2])

private lemma pderiv4_blChris4_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (lam σ μ ν : Fin 4) (hle : μ ≤ ν) :
    pderiv4 lam (fun w => blChris4 a₀ w σ μ ν) z = blChrisDeriv a₀ z lam σ μ ν := by
  have hchr_eq : ∀ σ' μ' ν', (fun w => blChris4 a₀ w σ' μ' ν') =ᶠ[𝓝 z]
      (fun w => christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) w σ' μ' ν') := fun σ' μ' ν' => by
    filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
    exact (christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hw σ' μ' ν').symm
  have hd_chr : DifferentiableAt ℝ (fun w => blChris4 a₀ w σ μ ν) z := by
    have hc := (contDiffOn_christoffel4 (isOpen_blExtremalKerrDomain4 a₀)
      (contDiffOn_boyerLindquistExtremalKerrMetric4 ha₀)
      (fun w hw => by
        rw [det_boyerLindquistExtremalKerrMetric4 ha₀ hw]
        exact neg_ne_zero.mpr (pow_ne_zero 2 (bl_domain_denoms ha₀ hw).2.2))
      σ μ ν).contDiffAt ((isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz)
    exact (hc.differentiableAt (by simp)).congr_of_eventuallyEq (hchr_eq σ μ ν)
  fin_cases lam <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hd_chr ⊢
  · have h0 : pderiv4 0 (fun w => blChris4 a₀ w σ μ ν) z = 0 :=
      pderiv4_eq_zero_of_indep hd_chr fun t =>
        blChris4_congr_12 (by simp [basisVec4_apply]) (by simp [basisVec4_apply]) σ μ ν
    rw [h0]; rfl
  · exact pderiv4_one_blChris4_le ha₀ hz σ μ ν hle
  · exact pderiv4_two_blChris4_le ha₀ hz σ μ ν hle
  · have h3 : pderiv4 3 (fun w => blChris4 a₀ w σ μ ν) z = 0 :=
      pderiv4_eq_zero_of_indep hd_chr fun t =>
        blChris4_congr_12 (by simp [basisVec4_apply]) (by simp [basisVec4_apply]) σ μ ν
    rw [h3]; rfl

private lemma pderiv4_blChris4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (lam σ μ ν : Fin 4) :
    pderiv4 lam (fun w => blChris4 a₀ w σ μ ν) z = blChrisDeriv a₀ z lam σ μ ν := by
  rcases le_total μ ν with hle | hge
  · exact pderiv4_blChris4_le ha₀ hz lam σ μ ν hle
  · have hsym : (fun w => blChris4 a₀ w σ μ ν) = (fun w => blChris4 a₀ w σ ν μ) :=
      funext fun w => blChris4_symm a₀ w σ μ ν
    have hdsym : blChrisDeriv a₀ z lam σ μ ν = blChrisDeriv a₀ z lam σ ν μ := by
      fin_cases lam <;> fin_cases σ <;> fin_cases μ <;> fin_cases ν <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> rfl
    rw [hsym, hdsym, pderiv4_blChris4_le ha₀ hz lam σ ν μ hge]

/-- Ordered basis of 2-forms `[(0, 1), (2, 3), (0, 2), (3, 1), (0, 3), (1, 2)]`. -/
private def bivectorPair4 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (2, 3)
  | 2 => (0, 2)
  | 3 => (3, 1)
  | 4 => (0, 3)
  | 5 => (1, 2)

private def bivectorEmbed4 : Matrix (Fin 4 × Fin 4) (Fin 6) ℝ :=
  fun p k =>
    if p = bivectorPair4 k then 1
    else if (p.2, p.1) = bivectorPair4 k then -1
    else 0

private def bivectorProj4 : Matrix (Fin 6) (Fin 4 × Fin 4) ℝ :=
  fun k p => (1 / 2 : ℝ) * bivectorEmbed4 p k

private lemma bivectorProj4_mul_embed4 : bivectorProj4 * bivectorEmbed4 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [bivectorProj4, bivectorEmbed4, bivectorPair4] <;> norm_num

private def blM6_r0 (a₀ : ℝ) (z : Vec4) : Fin 6 → ℝ :=
  let R := z 1; let y := z 2
  ![(2 * R ^ 5 * a₀ - 7 * R ^ 3 * a₀ ^ 3 * y ^ 2 + 3 * R ^ 3 * a₀ ^ 3 + 3 * R * a₀ ^ 5 * y ^ 4 - 9 * R * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 4 R y, (6 * R ^ 6 * a₀ ^ 2 * y - 5 * R ^ 4 * a₀ ^ 4 * y ^ 3 + 15 * R ^ 4 * a₀ ^ 4 * y + 6 * R ^ 3 * a₀ ^ 5 * y ^ 3 - 6 * R ^ 3 * a₀ ^ 5 * y + R ^ 2 * a₀ ^ 6 * y ^ 5 - 8 * R ^ 2 * a₀ ^ 6 * y ^ 3 + 9 * R ^ 2 * a₀ ^ 6 * y - 2 * R * a₀ ^ 7 * y ^ 5 + 2 * R * a₀ ^ 7 * y ^ 3 + a₀ ^ 8 * y ^ 5 - 3 * a₀ ^ 8 * y ^ 3) / blDen a₀ 0 0 4 R y, (9 * R ^ 4 * a₀ ^ 3 * y - 6 * R ^ 3 * a₀ ^ 4 * y - 3 * R ^ 2 * a₀ ^ 5 * y ^ 3 + 9 * R ^ 2 * a₀ ^ 5 * y + 2 * R * a₀ ^ 6 * y ^ 3 - 3 * a₀ ^ 7 * y ^ 3) / blDen a₀ 0 0 4 R y, (3 * R ^ 5 * a₀ ^ 2 * y ^ 2 - 3 * R ^ 5 * a₀ ^ 2 - 9 * R ^ 3 * a₀ ^ 4 * y ^ 4 + 12 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 3 * R ^ 3 * a₀ ^ 4 - 9 * R * a₀ ^ 6 * y ^ 4 + 9 * R * a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 4 R y, 0, 0]

private def blM6_r1 (a₀ : ℝ) (z : Vec4) : Fin 6 → ℝ :=
  let R := z 1; let y := z 2
  ![(-6 * R ^ 4 * a₀ ^ 2 * y + 12 * R ^ 3 * a₀ ^ 3 * y + 5 * R ^ 2 * a₀ ^ 4 * y ^ 3 - 9 * R ^ 2 * a₀ ^ 4 * y - 4 * R * a₀ ^ 5 * y ^ 3 - a₀ ^ 6 * y ^ 5 + 3 * a₀ ^ 6 * y ^ 3) / blDen a₀ 2 0 4 R y, (2 * R ^ 5 * a₀ - 7 * R ^ 3 * a₀ ^ 3 * y ^ 2 + 3 * R ^ 3 * a₀ ^ 3 + 3 * R * a₀ ^ 5 * y ^ 4 - 9 * R * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 4 R y, (3 * R ^ 3 * a₀ ^ 2 - 9 * R * a₀ ^ 4 * y ^ 2) / blDen a₀ 0 0 4 R y, (-9 * R ^ 4 * a₀ ^ 3 * y ^ 3 + 9 * R ^ 4 * a₀ ^ 3 * y + 12 * R ^ 3 * a₀ ^ 4 * y ^ 3 - 12 * R ^ 3 * a₀ ^ 4 * y + 3 * R ^ 2 * a₀ ^ 5 * y ^ 5 - 12 * R ^ 2 * a₀ ^ 5 * y ^ 3 + 9 * R ^ 2 * a₀ ^ 5 * y - 4 * R * a₀ ^ 6 * y ^ 5 + 4 * R * a₀ ^ 6 * y ^ 3 + 3 * a₀ ^ 7 * y ^ 5 - 3 * a₀ ^ 7 * y ^ 3) / blDen a₀ 2 0 4 R y, 0, 0]

private def blM6_r2 (a₀ : ℝ) (z : Vec4) : Fin 6 → ℝ :=
  let R := z 1; let y := z 2
  ![(-9 * R ^ 4 * a₀ ^ 3 * y ^ 3 + 9 * R ^ 4 * a₀ ^ 3 * y + 12 * R ^ 3 * a₀ ^ 4 * y ^ 3 - 12 * R ^ 3 * a₀ ^ 4 * y + 3 * R ^ 2 * a₀ ^ 5 * y ^ 5 - 12 * R ^ 2 * a₀ ^ 5 * y ^ 3 + 9 * R ^ 2 * a₀ ^ 5 * y - 4 * R * a₀ ^ 6 * y ^ 5 + 4 * R * a₀ ^ 6 * y ^ 3 + 3 * a₀ ^ 7 * y ^ 5 - 3 * a₀ ^ 7 * y ^ 3) / blDen a₀ 2 0 4 R y, (3 * R ^ 5 * a₀ ^ 2 * y ^ 2 - 3 * R ^ 5 * a₀ ^ 2 - 9 * R ^ 3 * a₀ ^ 4 * y ^ 4 + 12 * R ^ 3 * a₀ ^ 4 * y ^ 2 - 3 * R ^ 3 * a₀ ^ 4 - 9 * R * a₀ ^ 6 * y ^ 4 + 9 * R * a₀ ^ 6 * y ^ 2) / blDen a₀ 0 0 4 R y, (-R ^ 5 * a₀ + 5 * R ^ 3 * a₀ ^ 3 * y ^ 2 - 3 * R ^ 3 * a₀ ^ 3 - 6 * R * a₀ ^ 5 * y ^ 4 + 9 * R * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 4 R y, (3 * R ^ 6 * a₀ ^ 2 * y ^ 3 - 3 * R ^ 6 * a₀ ^ 2 * y - 7 * R ^ 4 * a₀ ^ 4 * y ^ 5 + 19 * R ^ 4 * a₀ ^ 4 * y ^ 3 - 12 * R ^ 4 * a₀ ^ 4 * y + 12 * R ^ 3 * a₀ ^ 5 * y ^ 5 - 24 * R ^ 3 * a₀ ^ 5 * y ^ 3 + 12 * R ^ 3 * a₀ ^ 5 * y + 2 * R ^ 2 * a₀ ^ 6 * y ^ 7 - 12 * R ^ 2 * a₀ ^ 6 * y ^ 5 + 19 * R ^ 2 * a₀ ^ 6 * y ^ 3 - 9 * R ^ 2 * a₀ ^ 6 * y - 4 * R * a₀ ^ 7 * y ^ 7 + 8 * R * a₀ ^ 7 * y ^ 5 - 4 * R * a₀ ^ 7 * y ^ 3 + 2 * a₀ ^ 8 * y ^ 7 - 5 * a₀ ^ 8 * y ^ 5 + 3 * a₀ ^ 8 * y ^ 3) / blDen a₀ 2 0 4 R y, 0, 0]

private def blM6_r3 (a₀ : ℝ) (z : Vec4) : Fin 6 → ℝ :=
  let R := z 1; let y := z 2
  ![(3 * R ^ 3 * a₀ ^ 2 - 9 * R * a₀ ^ 4 * y ^ 2) / blDen a₀ 0 0 4 R y, (9 * R ^ 4 * a₀ ^ 3 * y - 6 * R ^ 3 * a₀ ^ 4 * y - 3 * R ^ 2 * a₀ ^ 5 * y ^ 3 + 9 * R ^ 2 * a₀ ^ 5 * y + 2 * R * a₀ ^ 6 * y ^ 3 - 3 * a₀ ^ 7 * y ^ 3) / blDen a₀ 0 0 4 R y, (3 * R ^ 4 * a₀ ^ 2 * y - 6 * R ^ 3 * a₀ ^ 3 * y - 7 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 9 * R ^ 2 * a₀ ^ 4 * y + 2 * R * a₀ ^ 5 * y ^ 3 + 2 * a₀ ^ 6 * y ^ 5 - 3 * a₀ ^ 6 * y ^ 3) / blDen a₀ 0 1 4 R y, (-R ^ 5 * a₀ + 5 * R ^ 3 * a₀ ^ 3 * y ^ 2 - 3 * R ^ 3 * a₀ ^ 3 - 6 * R * a₀ ^ 5 * y ^ 4 + 9 * R * a₀ ^ 5 * y ^ 2) / blDen a₀ 0 0 4 R y, 0, 0]

private def blM6_r4 (a₀ : ℝ) (z : Vec4) : Fin 6 → ℝ :=
  let R := z 1; let y := z 2
  ![0, 0, 0, 0, (-R ^ 3 * a₀ + 3 * R * a₀ ^ 3 * y ^ 2) / blDen a₀ 0 0 3 R y, (-3 * R ^ 2 * a₀ ^ 2 * y + a₀ ^ 4 * y ^ 3) / blDen a₀ 2 1 2 R y]

private def blM6_r5 (a₀ : ℝ) (z : Vec4) : Fin 6 → ℝ :=
  let R := z 1; let y := z 2
  ![0, 0, 0, 0, (-3 * R ^ 4 * a₀ ^ 2 * y ^ 3 + 3 * R ^ 4 * a₀ ^ 2 * y + 6 * R ^ 3 * a₀ ^ 3 * y ^ 3 - 6 * R ^ 3 * a₀ ^ 3 * y + R ^ 2 * a₀ ^ 4 * y ^ 5 - 4 * R ^ 2 * a₀ ^ 4 * y ^ 3 + 3 * R ^ 2 * a₀ ^ 4 * y - 2 * R * a₀ ^ 5 * y ^ 5 + 2 * R * a₀ ^ 5 * y ^ 3 + a₀ ^ 6 * y ^ 5 - a₀ ^ 6 * y ^ 3) / blDen a₀ 0 0 4 R y, (-R ^ 3 * a₀ + 3 * R * a₀ ^ 3 * y ^ 2) / blDen a₀ 0 0 3 R y]

private def blM6 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![blM6_r0 a₀ z, blM6_r1 a₀ z, blM6_r2 a₀ z, blM6_r3 a₀ z, blM6_r4 a₀ z, blM6_r5 a₀ z]

private lemma mixedRiemannMat4_skew_right (g : Sym2Field4) (x : Vec4)
    (p : Fin 4 × Fin 4) (μ ν : Fin 4) :
    mixedRiemannMat4 g x p (ν, μ) = -mixedRiemannMat4 g x p (μ, ν) := by
  have hr : ∀ σ : Fin 4, riemann4 g x p.1 σ ν μ = -riemann4 g x p.1 σ μ ν := fun σ => by
    unfold riemann4
    have hsum : (∑ lam : Fin 4,
        (christoffel4 g x p.1 ν lam * christoffel4 g x lam μ σ -
         christoffel4 g x p.1 μ lam * christoffel4 g x lam ν σ)) =
      -(∑ lam : Fin 4,
        (christoffel4 g x p.1 μ lam * christoffel4 g x lam ν σ -
         christoffel4 g x p.1 ν lam * christoffel4 g x lam μ σ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; ring
  unfold mixedRiemannMat4
  simp_rw [hr, mul_neg, Finset.sum_neg_distrib]; ring

private lemma mixedRiemannMat4_diag_right (g : Sym2Field4) (x : Vec4)
    (p : Fin 4 × Fin 4) (μ : Fin 4) :
    mixedRiemannMat4 g x p (μ, μ) = 0 := by
  have h := mixedRiemannMat4_skew_right g x p μ μ
  linarith

private lemma forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := fun i => by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

set_option maxHeartbeats 800000 in
private lemma mixedRiemannMat4_boyerLindquist_bivector_0 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (β : Fin 4) (j : Fin 6) :
    mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z (0, β) (bivectorPair4 j) =
      (1 / 2 : ℝ) * ∑ i : Fin 6, bivectorEmbed4 (0, β) i * blM6 a₀ z i j := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  have hchr_ev : ∀ σ' μ' ν',
      (fun w => christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) w σ' μ' ν') =ᶠ[𝓝 z]
      (fun w => blChris4 a₀ w σ' μ' ν') := fun σ' μ' ν' => by
    filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
    exact christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hw σ' μ' ν'
  have hriem_eq : ∀ σ' μ' ν',
      riemann4 (boyerLindquistExtremalKerrMetric4 a₀) z 0 σ' μ' ν' =
        blChrisDeriv a₀ z μ' 0 ν' σ' - blChrisDeriv a₀ z ν' 0 μ' σ' +
        ∑ lam : Fin 4, (blChris4 a₀ z 0 μ' lam * blChris4 a₀ z lam ν' σ' -
          blChris4 a₀ z 0 ν' lam * blChris4 a₀ z lam μ' σ') := by
    intro σ' μ' ν'
    unfold riemann4
    rw [pderiv4_eq_of_eventuallyEq (hchr_ev 0 ν' σ') μ',
      pderiv4_eq_of_eventuallyEq (hchr_ev 0 μ' σ') ν',
      pderiv4_blChris4 ha₀ hz μ' 0 ν' σ', pderiv4_blChris4 ha₀ hz ν' 0 μ' σ']
    congr 1; refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 0 μ' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam ν' σ',
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 0 ν' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam μ' σ']
  unfold mixedRiemannMat4
  rw [inv_boyerLindquistExtremalKerrMetric4 ha₀ hz]
  revert β j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, Fin.sum_univ_six]
     dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
     simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
       zero_mul, one_mul, add_zero, zero_add]
     try simp_rw [hriem_eq]
     try simp only [Fin.sum_univ_four]
     try dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, blM6, blM6_r0, blM6_r1, blM6_r2, blM6_r3, blM6_r4, blM6_r5, blDen,
      Matrix.of_apply, Matrix.zero_apply, v4_0, v4_1, v4_2, v4_3, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
     try (generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
          apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
          ring))

set_option maxHeartbeats 800000 in
private lemma mixedRiemannMat4_boyerLindquist_bivector_1 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (β : Fin 4) (j : Fin 6) :
    mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z (1, β) (bivectorPair4 j) =
      (1 / 2 : ℝ) * ∑ i : Fin 6, bivectorEmbed4 (1, β) i * blM6 a₀ z i j := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  have hchr_ev : ∀ σ' μ' ν',
      (fun w => christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) w σ' μ' ν') =ᶠ[𝓝 z]
      (fun w => blChris4 a₀ w σ' μ' ν') := fun σ' μ' ν' => by
    filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
    exact christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hw σ' μ' ν'
  have hriem_eq : ∀ σ' μ' ν',
      riemann4 (boyerLindquistExtremalKerrMetric4 a₀) z 1 σ' μ' ν' =
        blChrisDeriv a₀ z μ' 1 ν' σ' - blChrisDeriv a₀ z ν' 1 μ' σ' +
        ∑ lam : Fin 4, (blChris4 a₀ z 1 μ' lam * blChris4 a₀ z lam ν' σ' -
          blChris4 a₀ z 1 ν' lam * blChris4 a₀ z lam μ' σ') := by
    intro σ' μ' ν'
    unfold riemann4
    rw [pderiv4_eq_of_eventuallyEq (hchr_ev 1 ν' σ') μ',
      pderiv4_eq_of_eventuallyEq (hchr_ev 1 μ' σ') ν',
      pderiv4_blChris4 ha₀ hz μ' 1 ν' σ', pderiv4_blChris4 ha₀ hz ν' 1 μ' σ']
    congr 1; refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 1 μ' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam ν' σ',
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 1 ν' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam μ' σ']
  unfold mixedRiemannMat4
  rw [inv_boyerLindquistExtremalKerrMetric4 ha₀ hz]
  revert β j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, Fin.sum_univ_six]
     dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
     simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
       zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
     try simp_rw [hriem_eq]
     try simp only [Fin.sum_univ_four]
     try dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, blM6, blM6_r0, blM6_r1, blM6_r2, blM6_r3, blM6_r4, blM6_r5, blDen,
      Matrix.of_apply, Matrix.zero_apply, v4_0, v4_1, v4_2, v4_3, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
     try (generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
          apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
          ring))

set_option maxHeartbeats 800000 in
private lemma mixedRiemannMat4_boyerLindquist_bivector_2 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (β : Fin 4) (j : Fin 6) :
    mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z (2, β) (bivectorPair4 j) =
      (1 / 2 : ℝ) * ∑ i : Fin 6, bivectorEmbed4 (2, β) i * blM6 a₀ z i j := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  have hchr_ev : ∀ σ' μ' ν',
      (fun w => christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) w σ' μ' ν') =ᶠ[𝓝 z]
      (fun w => blChris4 a₀ w σ' μ' ν') := fun σ' μ' ν' => by
    filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
    exact christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hw σ' μ' ν'
  have hriem_eq : ∀ σ' μ' ν',
      riemann4 (boyerLindquistExtremalKerrMetric4 a₀) z 2 σ' μ' ν' =
        blChrisDeriv a₀ z μ' 2 ν' σ' - blChrisDeriv a₀ z ν' 2 μ' σ' +
        ∑ lam : Fin 4, (blChris4 a₀ z 2 μ' lam * blChris4 a₀ z lam ν' σ' -
          blChris4 a₀ z 2 ν' lam * blChris4 a₀ z lam μ' σ') := by
    intro σ' μ' ν'
    unfold riemann4
    rw [pderiv4_eq_of_eventuallyEq (hchr_ev 2 ν' σ') μ',
      pderiv4_eq_of_eventuallyEq (hchr_ev 2 μ' σ') ν',
      pderiv4_blChris4 ha₀ hz μ' 2 ν' σ', pderiv4_blChris4 ha₀ hz ν' 2 μ' σ']
    congr 1; refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 2 μ' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam ν' σ',
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 2 ν' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam μ' σ']
  unfold mixedRiemannMat4
  rw [inv_boyerLindquistExtremalKerrMetric4 ha₀ hz]
  revert β j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, Fin.sum_univ_six]
     dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
     simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
       zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
     try simp_rw [hriem_eq]
     try simp only [Fin.sum_univ_four]
     try dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, blM6, blM6_r0, blM6_r1, blM6_r2, blM6_r3, blM6_r4, blM6_r5, blDen,
      Matrix.of_apply, Matrix.zero_apply, v4_0, v4_1, v4_2, v4_3, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
     try (generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
          apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
          ring))

set_option maxHeartbeats 800000 in
private lemma mixedRiemannMat4_boyerLindquist_bivector_3 {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (β : Fin 4) (j : Fin 6) :
    mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z (3, β) (bivectorPair4 j) =
      (1 / 2 : ℝ) * ∑ i : Fin 6, bivectorEmbed4 (3, β) i * blM6 a₀ z i j := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  have hchr_ev : ∀ σ' μ' ν',
      (fun w => christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) w σ' μ' ν') =ᶠ[𝓝 z]
      (fun w => blChris4 a₀ w σ' μ' ν') := fun σ' μ' ν' => by
    filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with w hw
    exact christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hw σ' μ' ν'
  have hriem_eq : ∀ σ' μ' ν',
      riemann4 (boyerLindquistExtremalKerrMetric4 a₀) z 3 σ' μ' ν' =
        blChrisDeriv a₀ z μ' 3 ν' σ' - blChrisDeriv a₀ z ν' 3 μ' σ' +
        ∑ lam : Fin 4, (blChris4 a₀ z 3 μ' lam * blChris4 a₀ z lam ν' σ' -
          blChris4 a₀ z 3 ν' lam * blChris4 a₀ z lam μ' σ') := by
    intro σ' μ' ν'
    unfold riemann4
    rw [pderiv4_eq_of_eventuallyEq (hchr_ev 3 ν' σ') μ',
      pderiv4_eq_of_eventuallyEq (hchr_ev 3 μ' σ') ν',
      pderiv4_blChris4 ha₀ hz μ' 3 ν' σ', pderiv4_blChris4 ha₀ hz ν' 3 μ' σ']
    congr 1; refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 3 μ' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam ν' σ',
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz 3 ν' lam,
        christoffel4_boyerLindquistExtremalKerrMetric4 ha₀ hz lam μ' σ']
  unfold mixedRiemannMat4
  rw [inv_boyerLindquistExtremalKerrMetric4 ha₀ hz]
  revert β j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, Fin.sum_univ_six]
     dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
     simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
       zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
     try simp_rw [hriem_eq]
     try simp only [Fin.sum_univ_four]
     try dsimp only [bivectorPair4, bivectorEmbed4, blInvMat4, blChris4, blChris4_0, blChris4_1, blChris4_2, blChris4_3, blChrisDeriv, blChrisDeriv_1_0, blChrisDeriv_1_1, blChrisDeriv_1_2, blChrisDeriv_1_3, blChrisDeriv_2_0, blChrisDeriv_2_1, blChrisDeriv_2_2, blChrisDeriv_2_3, blChrisDeriv_1_0_r0, blChrisDeriv_1_0_r1, blChrisDeriv_1_0_r2, blChrisDeriv_1_0_r3, blChrisDeriv_1_1_r0, blChrisDeriv_1_1_r1, blChrisDeriv_1_1_r2, blChrisDeriv_1_1_r3, blChrisDeriv_1_2_r0, blChrisDeriv_1_2_r1, blChrisDeriv_1_2_r2, blChrisDeriv_1_2_r3, blChrisDeriv_1_3_r0, blChrisDeriv_1_3_r1, blChrisDeriv_1_3_r2, blChrisDeriv_1_3_r3, blChrisDeriv_2_0_r0, blChrisDeriv_2_0_r1, blChrisDeriv_2_0_r2, blChrisDeriv_2_0_r3, blChrisDeriv_2_1_r0, blChrisDeriv_2_1_r1, blChrisDeriv_2_1_r2, blChrisDeriv_2_1_r3, blChrisDeriv_2_2_r0, blChrisDeriv_2_2_r1, blChrisDeriv_2_2_r2, blChrisDeriv_2_2_r3, blChrisDeriv_2_3_r0, blChrisDeriv_2_3_r1, blChrisDeriv_2_3_r2, blChrisDeriv_2_3_r3, blM6, blM6_r0, blM6_r1, blM6_r2, blM6_r3, blM6_r4, blM6_r5, blDen,
      Matrix.of_apply, Matrix.zero_apply, v4_0, v4_1, v4_2, v4_3, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
     try (generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
          apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
          ring))

private lemma mixedRiemannMat4_boyerLindquist_bivector {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) (α β : Fin 4) (j : Fin 6) :
    mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z (α, β) (bivectorPair4 j) =
      (1 / 2 : ℝ) * ∑ i : Fin 6, bivectorEmbed4 (α, β) i * blM6 a₀ z i j := by
  fin_cases α
  · exact mixedRiemannMat4_boyerLindquist_bivector_0 ha₀ hz β j
  · exact mixedRiemannMat4_boyerLindquist_bivector_1 ha₀ hz β j
  · exact mixedRiemannMat4_boyerLindquist_bivector_2 ha₀ hz β j
  · exact mixedRiemannMat4_boyerLindquist_bivector_3 ha₀ hz β j

private lemma mixedRiemannMat4_boyerLindquist_eq {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) :
    mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z =
      bivectorEmbed4 * blM6 a₀ z * bivectorProj4 := by
  have hcol : ∀ (α β μ ν : Fin 4),
      (bivectorEmbed4 * blM6 a₀ z * bivectorProj4) (α, β) (ν, μ) =
        -(bivectorEmbed4 * blM6 a₀ z * bivectorProj4) (α, β) (μ, ν) := by
    intro α β μ ν
    have hproj : ∀ k : Fin 6, bivectorProj4 k (ν, μ) = -bivectorProj4 k (μ, ν) := fun k => by
      fin_cases k <;> fin_cases μ <;> fin_cases ν <;>
        simp [bivectorProj4, bivectorEmbed4, bivectorPair4]
    simp only [Matrix.mul_apply, hproj, mul_neg, Finset.sum_neg_distrib]
  ext ⟨α, β⟩ ⟨μ, ν⟩
  fin_cases μ <;> fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [mixedRiemannMat4_diag_right]; symm
    have := hcol α β 0 0; linarith
  · have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 0
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 2
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 4
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [show ((1 : Fin 4), (0 : Fin 4)) = ((1 : Fin 4), (0 : Fin 4)) from rfl,
      mixedRiemannMat4_skew_right, hcol α β 0 1]
    congr 1
    have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 0
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [mixedRiemannMat4_diag_right]; symm
    have := hcol α β 1 1; linarith
  · have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 5
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [show ((1 : Fin 4), (3 : Fin 4)) = ((1 : Fin 4), (3 : Fin 4)) from rfl,
      mixedRiemannMat4_skew_right, hcol α β 3 1]
    congr 1
    have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 3
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [show ((2 : Fin 4), (0 : Fin 4)) = ((2 : Fin 4), (0 : Fin 4)) from rfl,
      mixedRiemannMat4_skew_right, hcol α β 0 2]
    congr 1
    have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 2
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [show ((2 : Fin 4), (1 : Fin 4)) = ((2 : Fin 4), (1 : Fin 4)) from rfl,
      mixedRiemannMat4_skew_right, hcol α β 1 2]
    congr 1
    have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 5
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [mixedRiemannMat4_diag_right]; symm
    have := hcol α β 2 2; linarith
  · have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 1
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [show ((3 : Fin 4), (0 : Fin 4)) = ((3 : Fin 4), (0 : Fin 4)) from rfl,
      mixedRiemannMat4_skew_right, hcol α β 0 3]
    congr 1
    have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 4
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 3
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [show ((3 : Fin 4), (2 : Fin 4)) = ((3 : Fin 4), (2 : Fin 4)) from rfl,
      mixedRiemannMat4_skew_right, hcol α β 2 3]
    congr 1
    have h := mixedRiemannMat4_boyerLindquist_bivector ha₀ hz α β 1
    dsimp [bivectorPair4] at h; rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, bivectorProj4, bivectorEmbed4,
      bivectorPair4, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]; ring
  · rw [mixedRiemannMat4_diag_right]; symm
    have := hcol α β 3 3; linarith

/-! #### 2.2 Rational Carter bivector diagonalization and closed-form Weyl traces -/

def kerrWeylAlpha (a₀ R y : ℝ) : ℝ :=
  a₀ * R * (R ^ 2 - 3 * a₀ ^ 2 * y ^ 2) / (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ 3

def kerrWeylBeta (a₀ R y : ℝ) : ℝ :=
  a₀ ^ 2 * y * (a₀ ^ 2 * y ^ 2 - 3 * R ^ 2) / (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ 3

private lemma kerrWeylAlpha_sq_add_beta_sq {a₀ R y : ℝ} (hSig : R ^ 2 + a₀ ^ 2 * y ^ 2 ≠ 0) :
    (kerrWeylAlpha a₀ R y) ^ 2 + (kerrWeylBeta a₀ R y) ^ 2 =
      a₀ ^ 2 / (R ^ 2 + a₀ ^ 2 * y ^ 2) ^ 3 := by
  unfold kerrWeylAlpha kerrWeylBeta
  generalize hS : R ^ 2 + a₀ ^ 2 * y ^ 2 = S at hSig ⊢
  apply sub_eq_zero.mp
  field_simp [hSig]
  rw [← hS]
  ring

private def blMcanon (α β : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![2 * α, -2 * β, 0,  0,  0,  0;
     2 * β,  2 * α, 0,  0,  0,  0;
     0,      0,    -α, -β,  0,  0;
     0,      0,     β, -α,  0,  0;
     0,      0,     0,  0, -α, -β;
     0,      0,     0,  0,  β, -α]

private lemma trace_blMcanon_pows (α β : ℝ) :
    Matrix.trace (blMcanon α β ^ 2) = 12 * (α ^ 2 - β ^ 2) ∧
    Matrix.trace (blMcanon α β ^ 3) = 12 * (α ^ 3 - 3 * α * β ^ 2) ∧
    (1 / 2 : ℝ) * (Matrix.trace (blMcanon α β ^ 2)) ^ 2 - Matrix.trace (blMcanon α β ^ 4) =
      36 * (α ^ 2 + β ^ 2) ^ 2 := by
  have h2 : blMcanon α β ^ 2 = blMcanon α β * blMcanon α β := sq _
  have h3 : blMcanon α β ^ 3 = (blMcanon α β * blMcanon α β) * blMcanon α β := by
    rw [pow_succ, sq]
  have h4 : blMcanon α β ^ 4 =
      ((blMcanon α β * blMcanon α β) * blMcanon α β) * blMcanon α β := by
    rw [pow_succ, h3]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]; dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blMcanon,
      Matrix.of_apply, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
    simp only [Fin.sum_univ_six, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]; ring
  · rw [h3]; dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blMcanon,
      Matrix.of_apply, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
    simp only [Fin.sum_univ_six, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]; ring
  · rw [h2, h4]; dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blMcanon,
      Matrix.of_apply, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
    simp only [Fin.sum_univ_six, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]; ring

private def blQ6 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 6) (Fin 6) ℝ :=
  let R := z 1; let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let Om := 1 - y ^ 2
  !![(R ^ 2 + a₀ ^ 2) / Sig, 0,         0,                  -a₀ * Del / Sig,      0,         0;
     0,                      1 / Sig,   -a₀ / Sig,          0,                    0,         0;
     0,                      -a₀ * Om / Sig, (R ^ 2 + a₀ ^ 2) / Sig, 0,           0,         0;
     a₀ / Sig,               0,         0,                  -Del / (Sig * Om),    0,         0;
     0,                      0,         0,                  0,                    1 / Sig,   0;
     0,                      0,         0,                  0,                    0,         -Del * Om / Sig ^ 2]

private def blQ6inv (a₀ : ℝ) (z : Vec4) : Matrix (Fin 6) (Fin 6) ℝ :=
  let R := z 1; let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let Om := 1 - y ^ 2
  !![1,               0,            0, -a₀ * Om,                      0,   0;
     0,               R ^ 2 + a₀ ^ 2, a₀, 0,                          0,   0;
     0,               a₀ * Om,      1, 0,                             0,   0;
     a₀ * Om / Del,   0,            0, -(R ^ 2 + a₀ ^ 2) * Om / Del,  0,   0;
     0,               0,            0, 0,                             Sig, 0;
     0,               0,            0, 0,                             0,   -Sig ^ 2 / (Del * Om)]

set_option maxHeartbeats 800000 in
private lemma blQ6inv_mul_blQ6 {a₀ : ℝ} (ha₀ : 0 < a₀) {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    blQ6inv a₀ z * blQ6 a₀ z = 1 := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
     dsimp only [blQ6inv, blQ6, Matrix.of_apply, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
     simp only [Fin.reduceEq, ↓reduceIte]
     try (generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
          apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
          ring))

set_option maxHeartbeats 800000 in
private lemma blM6_eq_conj_blMcanon {a₀ : ℝ} (ha₀ : 0 < a₀) {z : Vec4}
    (hz : z ∈ blExtremalKerrDomain4 a₀) :
    blM6 a₀ z =
      blQ6 a₀ z * blMcanon (kerrWeylAlpha a₀ (z 1) (z 2)) (kerrWeylBeta a₀ (z 1) (z 2)) *
        blQ6inv a₀ z := by
  obtain ⟨hsub, h1my, hSig⟩ := bl_domain_denoms ha₀ hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
     dsimp only [blM6, blM6_r0, blM6_r1, blM6_r2, blM6_r3, blM6_r4, blM6_r5,
      blDen, blQ6, blQ6inv, blMcanon, kerrWeylAlpha, kerrWeylBeta,
      Matrix.of_apply, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
     try (generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
          apply sub_eq_zero.mp; field_simp [hsub, h1my, hSig]; try rw [← hS]
          ring))

/-- Exact closed-form evaluation of `curvatureTrace4 2`, `curvatureTrace4 3`, and
`(1/2) (curvatureTrace4 2)² - curvatureTrace4 4` on exterior Boyer–Lindquist extremal Kerr. -/
theorem curvatureTrace4_boyerLindquistExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀)
    {z : Vec4} (hz : z ∈ blExtremalKerrDomain4 a₀) :
    let α := kerrWeylAlpha a₀ (z 1) (z 2)
    let β := kerrWeylBeta a₀ (z 1) (z 2)
    curvatureTrace4 2 (boyerLindquistExtremalKerrMetric4 a₀) z = 12 * (α ^ 2 - β ^ 2) ∧
    curvatureTrace4 3 (boyerLindquistExtremalKerrMetric4 a₀) z =
      12 * (α ^ 3 - 3 * α * β ^ 2) ∧
    (1 / 2 : ℝ) * (curvatureTrace4 2 (boyerLindquistExtremalKerrMetric4 a₀) z) ^ 2 -
      curvatureTrace4 4 (boyerLindquistExtremalKerrMetric4 a₀) z =
      36 * a₀ ^ 4 / ((z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2) ^ 6 := by
  dsimp only
  obtain ⟨_, _, hSig⟩ := bl_domain_denoms ha₀ hz
  have htr : ∀ {m : ℕ}, 1 ≤ m →
      curvatureTrace4 m (boyerLindquistExtremalKerrMetric4 a₀) z =
        Matrix.trace (blMcanon (kerrWeylAlpha a₀ (z 1) (z 2)) (kerrWeylBeta a₀ (z 1) (z 2)) ^ m) := by
    intro m hm
    unfold curvatureTrace4
    rw [mixedRiemannMat4_boyerLindquist_eq ha₀ hz,
      trace_factor_pow_eq bivectorEmbed4 (blM6 a₀ z) bivectorProj4 bivectorProj4_mul_embed4 hm,
      blM6_eq_conj_blMcanon ha₀ hz,
      trace_factor_pow_eq (blQ6 a₀ z) _ (blQ6inv a₀ z) (blQ6inv_mul_blQ6 ha₀ hz) hm]
  obtain ⟨hp2, hp3, hp4⟩ :=
    trace_blMcanon_pows (kerrWeylAlpha a₀ (z 1) (z 2)) (kerrWeylBeta a₀ (z 1) (z 2))
  refine ⟨by rw [htr (by decide), hp2], by rw [htr (by decide), hp3], ?_⟩
  rw [htr (by decide), htr (by decide), hp4, kerrWeylAlpha_sq_add_beta_sq hSig]
  generalize hS : (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 = S at hSig ⊢
  field_simp [hSig]

end TruthMines.BlackHoleUniqueness
