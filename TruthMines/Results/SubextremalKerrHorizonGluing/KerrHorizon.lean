module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPolarVacuum
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The Kerr horizon generator

Differentiate the helical isometry on the entire positive-radius domain. Only the
evaluation of the norm gradient and the surface gravity requires a horizon cut.
-/
@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

lemma pullbackSym2_4_apply (Φ : Vec4 → Vec4) (g_K : Sym2Field4) (w : Vec4) (i j : Fin 4) :
    pullbackSym2_4 Φ g_K w i j =
      ∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ w) α β * pderiv4 i (fun z => Φ z α) w * pderiv4 j (fun z => Φ z β) w := by
  simp only [pullbackSym2_4, jacobianMat4, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => by ring

/-- On `{r = r_+(M, a)}` (`0 < M`, `|a| ≤ M`), the lowered horizon Killing covector
`g_K(z) *ᵥ ξ_ℋ(z)` is purely radial: `(0, Σ(a, r_+, y) / (2 M r_+), 0, 0)`. -/
lemma kerrHorizonKilling_covector_on_horizon (isNorth : Bool) {M a : ℝ}
    (hM : 0 < M) (ha : |a| ≤ M) (v X Y : ℝ) (α : Fin 4) :
    let rPlus := kerrOuterHorizonRadius M a
    let z := mkVec4 v rPlus X Y
    let y := stereoY isNorth X Y
    (∑ β : Fin 4,
      kerrIngoingPolarMetric4 isNorth M a z α β * horizonKillingPolarVec4 M a z β) =
      if α = 1 then kerrSigma a rPlus y / (2 * M * rPlus) else 0 := by
  intro rPlus z y
  have hrP_pos : 0 < rPlus := kerrOuterHorizonRadius_pos hM
  have hrP_ne : rPlus ≠ 0 := hrP_pos.ne'
  have hM_ne : M ≠ 0 := hM.ne'
  have hDelta : kerrDelta M a rPlus = 0 := kerrDelta_outerHorizonRadius ha
  have hr2_add_a2 : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus := by
    unfold kerrDelta at hDelta; linarith
  have hSig_pos : 0 < kerrSigma a rPlus y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hrP_pos, sq_nonneg (a * y)]
  have hSig_ne : kerrSigma a rPlus y ≠ 0 := hSig_pos.ne'
  have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hs_eq : 1 - y ^ 2 = 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 :=
    one_sub_stereoY_sq isNorth X Y
  have hy2_eq : y ^ 2 = 1 - 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by
    linarith [hs_eq]
  have hSig_eq : kerrSigma a rPlus y =
      2 * M * rPlus - 4 * a ^ 2 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by
    unfold kerrSigma; rw [hy2_eq]; linear_combination hr2_add_a2
  fin_cases α
  · -- `α = 0`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    change -(1 - 2 * M * rPlus / kerrSigma a rPlus y) * 1 + 1 * 0 +
      (-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-(a / (2 * M * rPlus)) * Y) +
      (-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (a / (2 * M * rPlus) * X) = 0
    apply sub_eq_zero.mp
    field_simp [hSig_ne, hp_ne, hM_ne, hrP_ne]
    rw [hSig_eq]
    field_simp [hp_ne]; ring
  · -- `α = 1`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    change 1 * 1 + 0 * 0 +
      (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (-(a / (2 * M * rPlus)) * Y) +
      (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (a / (2 * M * rPlus) * X) =
      kerrSigma a rPlus y / (2 * M * rPlus)
    rw [hSig_eq]
    field_simp [hp_ne, hM_ne, hrP_ne]; ring
  · -- `α = 2`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    set Q := if isNorth = true then
        -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
      else
        -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
    change (-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 +
      (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 +
      (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
          (((rPlus ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a rPlus * (1 - y ^ 2)) /
              kerrSigma a rPlus y +
            2 * X ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) +
        32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (-(a / (2 * M * rPlus)) * Y) +
      (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
        16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (a / (2 * M * rPlus) * X) = 0
    rw [hDelta, hr2_add_a2]
    field_simp [hSig_ne, hp_ne, hM_ne, hrP_ne]; ring
  · -- `α = 3`:
    dsimp [z, y, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4,
      horizonKillingPolarVec4, kerrHorizonAngularVelocity]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_one, mkVec4_two, mkVec4_three]
    set Q := if isNorth = true then
        -((1 + y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
      else
        -((1 - y) * a ^ 2 * (kerrSigma a rPlus y + 2 * M * rPlus)) / kerrSigma a rPlus y
    change (-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * rPlus / kerrSigma a rPlus y)) /
        (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 +
      (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 +
      (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
        16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (-(a / (2 * M * rPlus)) * Y) +
      (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
          (((rPlus ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a rPlus * (1 - y ^ 2)) /
              kerrSigma a rPlus y +
            2 * Y ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) -
        32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
        (a / (2 * M * rPlus) * X) = 0
    rw [hDelta, hr2_add_a2]
    field_simp [hSig_ne, hp_ne, hM_ne, hrP_ne]; ring

/-- Finite-time horizon symmetry flow `R_t(v, r, X, Y) = (v + t, r, X cos(Ω t) - Y sin(Ω t), X sin(Ω t) + Y cos(Ω t))`. -/
private def horizonFlow4 (Ω t : ℝ) (z : Vec4) : Vec4 :=
  mkVec4 (z 0 + t) (z 1)
    (z 2 * Real.cos (Ω * t) - z 3 * Real.sin (Ω * t))
    (z 2 * Real.sin (Ω * t) + z 3 * Real.cos (Ω * t))

private lemma pullback_horizonFlow4_kerrIngoingPolarMetric4
    (isNorth : Bool) (M a Ω t : ℝ) (z : Vec4) :
    pullbackSym2_4 (horizonFlow4 Ω t) (kerrIngoingPolarMetric4 isNorth M a) z =
      kerrIngoingPolarMetric4 isNorth M a z := by
  set c := Real.cos (Ω * t) with hc_def
  set s := Real.sin (Ω * t) with hs_def
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Ω * t)
  have hJ : jacobianMat4 (horizonFlow4 Ω t) z =
      !![1, 0, 0,  0;
         0, 1, 0,  0;
         0, 0, c, -s;
         0, 0, s,  c] := by
    have hlin2 : ∀ d : Fin 4,
        pderiv4 d (fun w : Vec4 => w 2 * c - w 3 * s) z =
          pderiv4 d (fun w => w 2) z * c - pderiv4 d (fun w => w 3) z * s := fun d => by
      rw [pderiv4_sub ((differentiableAt_coord4 2 z).mul_const c)
          ((differentiableAt_coord4 3 z).mul_const s) d,
        pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const c) d,
        pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const s) d,
        pderiv4_const, pderiv4_const]; ring
    have hlin3 : ∀ d : Fin 4,
        pderiv4 d (fun w : Vec4 => w 2 * s + w 3 * c) z =
          pderiv4 d (fun w => w 2) z * s + pderiv4 d (fun w => w 3) z * c := fun d => by
      rw [pderiv4_add ((differentiableAt_coord4 2 z).mul_const s)
          ((differentiableAt_coord4 3 z).mul_const c) d,
        pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const s) d,
        pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const c) d,
        pderiv4_const, pderiv4_const]; ring
    have hlin0 : ∀ d : Fin 4, pderiv4 d (fun w : Vec4 => w 0 + t) z = pderiv4 d (fun w => w 0) z :=
      fun d => by
        rw [pderiv4_add (differentiableAt_coord4 0 z) (differentiableAt_const t) d, pderiv4_const]
        ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [jacobianMat4, horizonFlow4, ← hc_def, ← hs_def, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
      (try rw [hlin0]) <;> (try rw [hlin2]) <;> (try rw [hlin3]) <;>
      simp [pderiv4_coord]
  set w := horizonFlow4 Ω t z
  have hw1 : w 1 = z 1 := by simp [w, horizonFlow4]
  have hw2 : w 2 = z 2 * c - z 3 * s := by simp [w, horizonFlow4, ← hc_def, ← hs_def]
  have hw3 : w 3 = z 2 * s + z 3 * c := by simp [w, horizonFlow4, ← hc_def, ← hs_def]
  have hρ_eq : (w 2) ^ 2 + (w 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [hw2, hw3]; linear_combination ((z 2) ^ 2 + (z 3) ^ 2) * hcs
  have hy_eq : stereoY isNorth (w 2) (w 3) = stereoY isNorth (z 2) (z 3) := by
    unfold stereoY; rw [hρ_eq]
  set D := kerrIngoingPolarData4 M a with hD_def
  have hF02 : D.F02 (z 1) (stereoY isNorth (z 2) (z 3)) = 0 := rfl
  have hH23 : D.H23 (z 1) (stereoY isNorth (z 2) (z 3)) = 0 := rfl
  have hp_ne : 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero (z 2) (z 3)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [hcs]
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  have hgw : kerrIngoingPolarMetric4 isNorth M a w =
      let p := 1 + ((z 2) ^ 2 + (z 3) ^ 2)
      let y := stereoY isNorth (z 2) (z 3)
      let Q := if isNorth then D.Qpos (z 1) y else D.Qneg (z 1) y
      !![D.F00 (z 1) y, D.F01 (z 1) y, (-4 * w 3 * D.H03 (z 1) y) / p ^ 2, (4 * w 2 * D.H03 (z 1) y) / p ^ 2;
         D.F01 (z 1) y, D.F11 (z 1) y, (-4 * w 3 * D.H13 (z 1) y) / p ^ 2, (4 * w 2 * D.H13 (z 1) y) / p ^ 2;
         (-4 * w 3 * D.H03 (z 1) y) / p ^ 2, (-4 * w 3 * D.H13 (z 1) y) / p ^ 2,
           (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (w 2) ^ 2 / p) * Q), (8 * w 2 * w 3 / p ^ 3) * Q;
         (4 * w 2 * D.H03 (z 1) y) / p ^ 2, (4 * w 2 * D.H13 (z 1) y) / p ^ 2,
           (8 * w 2 * w 3 / p ^ 3) * Q, (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (w 3) ^ 2 / p) * Q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
      simp only [← hD_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      (try rw [hρ_eq]) <;> (try rw [hy_eq]) <;> (try rw [hw1]) <;>
      (try rw [hF02]) <;> (try rw [hH23]) <;> ring
  have hgz : kerrIngoingPolarMetric4 isNorth M a z =
      let p := 1 + ((z 2) ^ 2 + (z 3) ^ 2)
      let y := stereoY isNorth (z 2) (z 3)
      let Q := if isNorth then D.Qpos (z 1) y else D.Qneg (z 1) y
      !![D.F00 (z 1) y, D.F01 (z 1) y, (-4 * z 3 * D.H03 (z 1) y) / p ^ 2, (4 * z 2 * D.H03 (z 1) y) / p ^ 2;
         D.F01 (z 1) y, D.F11 (z 1) y, (-4 * z 3 * D.H13 (z 1) y) / p ^ 2, (4 * z 2 * D.H13 (z 1) y) / p ^ 2;
         (-4 * z 3 * D.H03 (z 1) y) / p ^ 2, (-4 * z 3 * D.H13 (z 1) y) / p ^ 2,
           (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (z 2) ^ 2 / p) * Q), (8 * z 2 * z 3 / p ^ 3) * Q;
         (4 * z 2 * D.H03 (z 1) y) / p ^ 2, (4 * z 2 * D.H13 (z 1) y) / p ^ 2,
           (8 * z 2 * z 3 / p ^ 3) * Q, (4 / p ^ 2) * (D.H33 (z 1) y + (2 * (z 3) ^ 2 / p) * Q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [kerrIngoingPolarMetric4, stereoSym2OfPolarData4] <;>
      simp only [← hD_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      (try rw [hF02]) <;> (try rw [hH23]) <;> ring
  unfold pullbackSym2_4
  change (jacobianMat4 (horizonFlow4 Ω t) z).transpose * kerrIngoingPolarMetric4 isNorth M a w *
      jacobianMat4 (horizonFlow4 Ω t) z = kerrIngoingPolarMetric4 isNorth M a z
  rw [hJ, hgw, hgz]
  dsimp only
  generalize 1 + ((z 2) ^ 2 + (z 3) ^ 2) = P at hp_ne ⊢
  generalize (if isNorth then D.Qpos (z 1) (stereoY isNorth (z 2) (z 3))
    else D.Qneg (z 1) (stereoY isNorth (z 2) (z 3))) = Q
  generalize stereoY isNorth (z 2) (z 3) = Ys
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      hw2, hw3, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;>
    field_simp [hp_ne] <;>
    ring_nf <;>
    simp only [hc4, hc2] <;>
    ring


theorem isKilling_horizonGenerator (isNorth : Bool) (M a : ℝ) :
    IsKillingField4 (horizonKillingPolarVec4 M a) (kerrIngoingPolarMetric4 isNorth M a)
      kerrPositiveRadiusDomain4 := by
  intro z hz_dom
  let g_K : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := kerrIngoingPolarMetric4 isNorth M a
  let ξ := horizonKillingPolarVec4 M a
  let Ω := kerrHorizonAngularVelocity M a
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M a
  have hopen := hvac.isOpen_domain
  have hgK_diff : ∀ α β : Fin 4, ∀ w ∈ kerrPositiveRadiusDomain4,
      DifferentiableAt ℝ (fun u => g_K u α β) w := fun α β w hw =>
    ((hvac.smooth α β).contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
  -- Step 1: Differentiate `t ↦ pullbackSym2_4 (horizonFlow4 Ω t) g_K z α ρ = g_K z α ρ` at `t = 0`:
  have hkilling : ∀ α ρ : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun u => g_K u α ρ) z * ξ z μ) +
        (∑ μ : Fin 4, g_K z μ ρ * pderiv4 α (fun u => ξ u μ) z) +
        (∑ μ : Fin 4, g_K z α μ * pderiv4 ρ (fun u => ξ u μ) z) = 0 := by
    intro α ρ
    have hp_ξ : ∀ d μ : Fin 4,
        pderiv4 d (fun u => ξ u μ) z =
          if μ = 2 ∧ d = 3 then -Ω else if μ = 3 ∧ d = 2 then Ω else 0 := by
      intro d μ
      fin_cases μ <;> fin_cases d <;>
        dsimp [ξ, horizonKillingPolarVec4, Ω] <;>
        (try exact pderiv4_const _ _ _) <;>
        (rw [pderiv4_mul (differentiableAt_const _) (differentiableAt_coord4 _ z),
          pderiv4_const, pderiv4_coord]; simp)
    have hflow_deriv : HasDerivAt (fun t : ℝ => horizonFlow4 Ω t z) (ξ z) 0 := by
      have hfn : (fun t : ℝ => horizonFlow4 Ω t z) = fun t : ℝ =>
          (z 0 + id t) • basisVec4 0 + (z 1) • basisVec4 1 +
            (z 2 * Real.cos (Ω * id t) - z 3 * Real.sin (Ω * id t)) • basisVec4 2 +
            (z 2 * Real.sin (Ω * id t) + z 3 * Real.cos (Ω * id t)) • basisVec4 3 := by
        ext t i; fin_cases i <;> simp [horizonFlow4, id, basisVec4_apply]
      rw [hfn]
      have harg : HasDerivAt (fun t : ℝ => Ω * id t) Ω 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul Ω).congr_deriv (by ring)
      have h0 := ((hasDerivAt_id (0 : ℝ)).const_add (z 0)).smul_const (basisVec4 0)
      have h1 := hasDerivAt_const (0 : ℝ) ((z 1) • basisVec4 1)
      have h2 := ((harg.cos.const_mul (z 2)).sub (harg.sin.const_mul (z 3))).smul_const (basisVec4 2)
      have h3 := ((harg.sin.const_mul (z 2)).add (harg.cos.const_mul (z 3))).smul_const (basisVec4 3)
      exact (((h0.add h1).add h2).add h3).congr_deriv (by
        ext i; fin_cases i <;> simp [ξ, horizonKillingPolarVec4, Ω, id, basisVec4_apply] <;> ring)
    have hJ_flow : ∀ t : ℝ, jacobianMat4 (horizonFlow4 Ω t) z =
        !![1, 0, 0,                  0;
           0, 1, 0,                  0;
           0, 0, Real.cos (Ω * t), -Real.sin (Ω * t);
           0, 0, Real.sin (Ω * t),  Real.cos (Ω * t)] := by
      intro t
      have hlin2 : ∀ d : Fin 4,
          pderiv4 d (fun w : Vec4 => w 2 * Real.cos (Ω * t) - w 3 * Real.sin (Ω * t)) z =
            pderiv4 d (fun w => w 2) z * Real.cos (Ω * t) -
              pderiv4 d (fun w => w 3) z * Real.sin (Ω * t) := fun d => by
        rw [pderiv4_sub ((differentiableAt_coord4 2 z).mul_const _)
            ((differentiableAt_coord4 3 z).mul_const _) d,
          pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const _) d,
          pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const _) d,
          pderiv4_const, pderiv4_const]; ring
      have hlin3 : ∀ d : Fin 4,
          pderiv4 d (fun w : Vec4 => w 2 * Real.sin (Ω * t) + w 3 * Real.cos (Ω * t)) z =
            pderiv4 d (fun w => w 2) z * Real.sin (Ω * t) +
              pderiv4 d (fun w => w 3) z * Real.cos (Ω * t) := fun d => by
        rw [pderiv4_add ((differentiableAt_coord4 2 z).mul_const _)
            ((differentiableAt_coord4 3 z).mul_const _) d,
          pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_const _) d,
          pderiv4_mul (differentiableAt_coord4 3 z) (differentiableAt_const _) d,
          pderiv4_const, pderiv4_const]; ring
      have hlin0 : ∀ d : Fin 4, pderiv4 d (fun w : Vec4 => w 0 + t) z = pderiv4 d (fun w => w 0) z :=
        fun d => by
          rw [pderiv4_add (differentiableAt_coord4 0 z) (differentiableAt_const t) d, pderiv4_const]
          ring
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [jacobianMat4, horizonFlow4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
        (try rw [hlin0]) <;> (try rw [hlin2]) <;> (try rw [hlin3]) <;>
        simp [pderiv4_coord]
    have hJ_deriv : ∀ μ d : Fin 4,
        HasDerivAt (fun t : ℝ => jacobianMat4 (horizonFlow4 Ω t) z μ d)
          (pderiv4 d (fun u => ξ u μ) z) 0 := by
      intro μ d
      have harg : HasDerivAt (fun t : ℝ => Ω * id t) Ω 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul Ω).congr_deriv (by ring)
      have hfn : (fun t : ℝ => jacobianMat4 (horizonFlow4 Ω t) z μ d) =
          fun t : ℝ =>
            (!![1, 0, 0,                     0;
                0, 1, 0,                     0;
                0, 0, Real.cos (Ω * id t), -Real.sin (Ω * id t);
                0, 0, Real.sin (Ω * id t),  Real.cos (Ω * id t)] : Matrix (Fin 4) (Fin 4) ℝ) μ d := by
        ext t; rw [hJ_flow t]; rfl
      rw [hfn, hp_ξ d μ]
      fin_cases μ <;> fin_cases d <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, ↓reduceIte,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      all_goals
        first
        | exact hasDerivAt_const 0 _
        | exact harg.cos.congr_deriv (by simp [id])
        | exact harg.sin.neg.congr_deriv (by simp [id])
        | exact harg.sin.congr_deriv (by simp [id])
    have hflow0 : horizonFlow4 Ω 0 z = z := by
      ext i; fin_cases i <;> simp [horizonFlow4]
    have hg_t_deriv : ∀ μ ν : Fin 4,
        HasDerivAt (fun t : ℝ => g_K (horizonFlow4 Ω t z) μ ν)
          (∑ lam : Fin 4, pderiv4 lam (fun u => g_K u μ ν) z * ξ z lam) 0 := by
      intro μ ν
      have hd_z : DifferentiableAt ℝ (fun u => g_K u μ ν) (horizonFlow4 Ω 0 z) := by
        rw [hflow0]; exact hgK_diff μ ν z hz_dom
      have hc := hd_z.hasFDerivAt.comp_hasDerivAt 0 hflow_deriv
      rw [hflow0] at hc
      refine hc.congr_deriv ?_
      have hvec : ξ z = ∑ lam : Fin 4, (ξ z lam) • basisVec4 lam := by
        ext i; fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
      conv_lhs => rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      simp [pderiv4, map_smul, smul_eq_mul, mul_comm]
    have hJ0 : ∀ μ d : Fin 4, jacobianMat4 (horizonFlow4 Ω 0) z μ d = if μ = d then 1 else 0 := by
      intro μ d
      rw [hJ_flow 0]
      fin_cases μ <;> fin_cases d <;> simp
    have hpb_fn : (fun t : ℝ => pullbackSym2_4 (horizonFlow4 Ω t) g_K z α ρ) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          (g_K (horizonFlow4 Ω t z) μ ν * jacobianMat4 (horizonFlow4 Ω t) z μ α) *
            jacobianMat4 (horizonFlow4 Ω t) z ν ρ := by
      ext t; exact pullbackSym2_4_apply (horizonFlow4 Ω t) g_K z α ρ
    have hpb_const : (fun t : ℝ => pullbackSym2_4 (horizonFlow4 Ω t) g_K z α ρ) =
        fun _ : ℝ => g_K z α ρ :=
      funext fun t => congr_fun (congr_fun (pullback_horizonFlow4_kerrIngoingPolarMetric4
        isNorth M a Ω t z) α) ρ
    have hderiv_sum : HasDerivAt
        (fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          (g_K (horizonFlow4 Ω t z) μ ν * jacobianMat4 (horizonFlow4 Ω t) z μ α) *
            jacobianMat4 (horizonFlow4 Ω t) z ν ρ)
        ((∑ μ : Fin 4, pderiv4 μ (fun u => g_K u α ρ) z * ξ z μ) +
         (∑ μ : Fin 4, g_K z μ ρ * pderiv4 α (fun u => ξ u μ) z) +
         (∑ μ : Fin 4, g_K z α μ * pderiv4 ρ (fun u => ξ u μ) z)) 0 := by
      have h1 := HasDerivAt.sum fun μ (_ : μ ∈ Finset.univ) =>
        HasDerivAt.sum fun ν (_ : ν ∈ Finset.univ) =>
          ((hg_t_deriv μ ν).fun_mul (hJ_deriv μ α)).fun_mul (hJ_deriv ν ρ)
      refine h1.congr_deriv ?_
      fin_cases α <;> fin_cases ρ <;> simp [Fin.sum_univ_four, hflow0, hJ0] <;> ring
    have hderiv_zero : HasDerivAt (fun _ : ℝ => g_K z α ρ) 0 0 := hasDerivAt_const 0 _
    rw [← hpb_fn, hpb_const] at hderiv_sum
    exact hderiv_sum.unique hderiv_zero
  intro α ρ
  unfold lieDerivMetric4
  simpa only [mul_comm] using hkilling α ρ

/-- **Global Polar Geometric Surface-Gravity Theorem (`∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ`)**:
Holds across BOTH North and South stereographic charts of `S²`, including at the North and South
poles `(X, Y) = (0, 0)`, for all `0 < M` and `|a| ≤ M`. -/
theorem covDerivVec4_horizonKillingPolarVec4_on_horizon (isNorth : Bool) {M a : ℝ}
    (hM : 0 < M) (ha : |a| ≤ M) (v X Y : ℝ) :
    let rPlus := kerrOuterHorizonRadius M a
    let z := mkVec4 v rPlus X Y
    covDerivVec4 (kerrIngoingPolarMetric4 isNorth M a)
      (horizonKillingPolarVec4 M a) (horizonKillingPolarVec4 M a) z =
      kerrSurfaceGravity M a • horizonKillingPolarVec4 M a z := by
  intro rPlus z
  let g_K : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := kerrIngoingPolarMetric4 isNorth M a
  let ξ := horizonKillingPolarVec4 M a
  let Ω := kerrHorizonAngularVelocity M a
  have hrP_pos : 0 < rPlus := kerrOuterHorizonRadius_pos hM
  have hz_dom : z ∈ kerrPositiveRadiusDomain4 := by show 0 < z 1; simp [z, hrP_pos]
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M a
  have hopen := hvac.isOpen_domain
  have hsym_z : (g_K z).IsSymm := (hvac.lorentzian z hz_dom).isSymm
  have hdet_z : (g_K z).det ≠ 0 :=
    (hvac.lorentzian z hz_dom).det_neg.ne
  have hgK_diff : ∀ α β : Fin 4, ∀ w ∈ kerrPositiveRadiusDomain4,
      DifferentiableAt ℝ (fun u => g_K u α β) w := fun α β w hw =>
    ((hvac.smooth α β).contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
  have hξ_cd : ContDiff ℝ (⊤ : ℕ∞) ξ := by
    have hfn : ξ = fun w =>
        (1 : ℝ) • basisVec4 0 + (-Ω * w 3) • basisVec4 2 + (Ω * w 2) • basisVec4 3 := by
      ext w i; fin_cases i <;> simp [ξ, horizonKillingPolarVec4, Ω, basisVec4_apply]
    rw [hfn]
    exact ((contDiff_const.add
      ((contDiff_const.mul (coordCLM4 3).contDiff).smul contDiff_const)).add
      ((contDiff_const.mul (coordCLM4 2).contDiff).smul contDiff_const))
  have hξ_diff : ∀ μ : Fin 4, ∀ w : Vec4, DifferentiableAt ℝ (fun u => ξ u μ) w := fun μ w =>
    (((coordCLM4 μ).contDiff.comp hξ_cd).differentiable (by simp) w)
  have hkilling : ∀ α ρ : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun u => g_K u α ρ) z * ξ z μ) +
        (∑ μ : Fin 4, g_K z μ ρ * pderiv4 α (fun u => ξ u μ) z) +
        (∑ μ : Fin 4, g_K z α μ * pderiv4 ρ (fun u => ξ u μ) z) = 0 := by
    intro α ρ
    simpa only [lieDerivMetric4, mul_comm] using
      isKilling_horizonGenerator isNorth M a z hz_dom α ρ
  -- Step 2: 5-line Killing Koszul contraction `2 * ∑ σ, g_{ρσ} (∇_ξ ξ)^σ = - ∂_ρ (g(ξ, ξ))`:
  have hkoszul : ∀ ρ : Fin 4,
      2 * (∑ σ : Fin 4, g_K z ρ σ * covDerivVec4 g_K ξ ξ z σ) =
        -pderiv4 ρ (killingNorm4 ξ g_K) z := by
    intro ρ
    have hG_inv : g_K z * (g_K z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_z)
    have hchris_low :
        2 * (∑ σ : Fin 4, g_K z ρ σ *
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K z σ α β * ξ z α * ξ z β)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 α (fun u => g_K u β ρ) z +
            pderiv4 β (fun u => g_K u α ρ) z -
            pderiv4 ρ (fun u => g_K u α β) z) * ξ z α * ξ z β := by
      have hterm : ∀ σ α β : Fin 4,
          2 * (g_K z ρ σ * (christoffel4 g_K z σ α β * ξ z α * ξ z β)) =
            ∑ lam : Fin 4, (g_K z ρ σ * (g_K z)⁻¹ σ lam) *
              ((pderiv4 α (fun u => g_K u β lam) z +
                pderiv4 β (fun u => g_K u α lam) z -
                pderiv4 lam (fun u => g_K u α β) z) * ξ z α * ξ z β) := by
        intro σ α β
        dsimp only [christoffel4]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam _ => ?_
        ring
      calc 2 * (∑ σ : Fin 4, g_K z ρ σ *
              (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K z σ α β * ξ z α * ξ z β))
          = ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              2 * (g_K z ρ σ * (christoffel4 g_K z σ α β * ξ z α * ξ z β)) := by
            simp only [Finset.mul_sum]
        _ = ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ lam : Fin 4,
              (g_K z ρ σ * (g_K z)⁻¹ σ lam) *
                ((pderiv4 α (fun u => g_K u β lam) z +
                  pderiv4 β (fun u => g_K u α lam) z -
                  pderiv4 lam (fun u => g_K u α β) z) * ξ z α * ξ z β) := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => hterm σ α β
        _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ lam : Fin 4,
              (∑ σ : Fin 4, g_K z ρ σ * (g_K z)⁻¹ σ lam) *
                ((pderiv4 α (fun u => g_K u β lam) z +
                  pderiv4 β (fun u => g_K u α lam) z -
                  pderiv4 lam (fun u => g_K u α β) z) * ξ z α * ξ z β) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ => (Finset.sum_mul _ _ _).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            have hmul : ∀ lam : Fin 4,
                (∑ σ : Fin 4, g_K z ρ σ * (g_K z)⁻¹ σ lam) = if ρ = lam then 1 else 0 :=
              fun lam => by
                have h := congr_fun (congr_fun hG_inv ρ) lam
                simpa [Matrix.mul_apply, Matrix.one_apply] using h
            simp [hmul]
    have hcov_exp : 2 * (∑ σ : Fin 4, g_K z ρ σ * covDerivVec4 g_K ξ ξ z σ) =
        2 * (∑ σ : Fin 4, ∑ α : Fin 4, g_K z ρ σ * ξ z α * pderiv4 α (fun u => ξ u σ) z) +
          2 * (∑ σ : Fin 4, g_K z ρ σ *
            (∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g_K z σ α β * ξ z α * ξ z β)) := by
      dsimp [covDerivVec4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by ring
    have hp_norm : pderiv4 ρ (killingNorm4 ξ g_K) z =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 ρ (fun u => g_K u α β) z * ξ z α * ξ z β +
           g_K z α β * pderiv4 ρ (fun u => ξ u α) z * ξ z β +
           g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z) := by
      have hfn : killingNorm4 ξ g_K = fun u => ∑ α : Fin 4, ∑ β : Fin 4,
          g_K u α β * ξ u α * ξ u β := by ext u; rfl
      rw [hfn, pderiv4_sum Finset.univ
        (f := fun α u => ∑ β : Fin 4, g_K u α β * ξ u α * ξ u β)
        (fun α _ => DifferentiableAt.fun_sum fun β _ =>
          ((hgK_diff α β z hz_dom).mul (hξ_diff α z)).mul (hξ_diff β z)) ρ]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderiv4_sum Finset.univ
        (f := fun β u => g_K u α β * ξ u α * ξ u β)
        (fun β _ => ((hgK_diff α β z hz_dom).mul (hξ_diff α z)).mul (hξ_diff β z)) ρ]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [pderiv4_mul (f₁ := fun u => g_K u α β * ξ u α) (f₂ := fun u => ξ u β)
          ((hgK_diff α β z hz_dom).mul (hξ_diff α z)) (hξ_diff β z) ρ,
        pderiv4_mul (f₁ := fun u => g_K u α β) (f₂ := fun u => ξ u α)
          (hgK_diff α β z hz_dom) (hξ_diff α z) ρ]
      ring
    -- Contract `hkilling α ρ` with `2 * ξ z α`:
    have hkill_con :
        2 * (∑ α : Fin 4, ξ z α *
          ((∑ β : Fin 4, pderiv4 β (fun u => g_K u α ρ) z * ξ z β) +
           (∑ σ : Fin 4, g_K z σ ρ * pderiv4 α (fun u => ξ u σ) z) +
           (∑ σ : Fin 4, g_K z α σ * pderiv4 ρ (fun u => ξ u σ) z))) = 0 := by
      simp_rw [hkilling _ ρ, mul_zero, Finset.sum_const_zero, mul_zero]
    -- Symmetrize `∂_β g_{αρ} ξ^α ξ^β` and `g_{σρ} = g_{ρσ}`:
    have hsw1 : (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 β (fun u => g_K u α ρ) z * ξ z α * ξ z β) =
        ∑ α : Fin 4, ∑ β : Fin 4, pderiv4 α (fun u => g_K u β ρ) z * ξ z α * ξ z β := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hsw2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * pderiv4 ρ (fun u => ξ u α) z * ξ z β) =
        ∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hsym_z.apply α β]; ring
    have hsym_ρσ : ∀ σ : Fin 4, g_K z σ ρ = g_K z ρ σ := fun σ => hsym_z.apply ρ σ
    rw [hcov_exp, hchris_low, hp_norm]
    have hkill_exp :
        (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 α (fun u => g_K u β ρ) z * ξ z α * ξ z β) +
        (∑ σ : Fin 4, ∑ α : Fin 4, g_K z ρ σ * ξ z α * pderiv4 α (fun u => ξ u σ) z) +
        (∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z) = 0 := by
      have h0 : (∑ α : Fin 4, ξ z α *
          ((∑ β : Fin 4, pderiv4 β (fun u => g_K u α ρ) z * ξ z β) +
           (∑ σ : Fin 4, g_K z σ ρ * pderiv4 α (fun u => ξ u σ) z) +
           (∑ σ : Fin 4, g_K z α σ * pderiv4 ρ (fun u => ξ u σ) z))) = 0 := by linarith
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, hsym_ρσ] at h0
      have ht1 : (∑ x : Fin 4, ∑ i : Fin 4, ξ z x * (pderiv4 i (fun u => g_K u x ρ) z * ξ z i)) =
          ∑ α : Fin 4, ∑ β : Fin 4, pderiv4 α (fun u => g_K u β ρ) z * ξ z α * ξ z β := by
        rw [← hsw1]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
      have ht2 : (∑ x : Fin 4, ∑ i : Fin 4, ξ z x * (g_K z ρ i * pderiv4 x (fun u => ξ u i) z)) =
          ∑ σ : Fin 4, ∑ α : Fin 4, g_K z ρ σ * ξ z α * pderiv4 α (fun u => ξ u σ) z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by ring
      have ht3 : (∑ x : Fin 4, ∑ i : Fin 4, ξ z x * (g_K z x i * pderiv4 ρ (fun u => ξ u i) z)) =
          ∑ α : Fin 4, ∑ β : Fin 4, g_K z α β * ξ z α * pderiv4 ρ (fun u => ξ u β) z :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [ht1, ht2, ht3] at h0
      exact h0
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsw1, hsw2]
    linarith
  -- Step 3: Evaluate `-pderiv4 ρ (killingNorm4 ξ g_K) z` for `ρ = 0, 1, 2, 3`:
  let y := stereoY isNorth X Y
  have hnorm_diff : DifferentiableAt ℝ (killingNorm4 ξ g_K) z := by
    have hfn : killingNorm4 ξ g_K = fun u => ∑ α : Fin 4, ∑ β : Fin 4,
        g_K u α β * ξ u α * ξ u β := by ext u; rfl
    rw [hfn]
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hgK_diff α β z hz_dom).mul (hξ_diff α z)).mul (hξ_diff β z)
  have hp_norm_eval : ∀ ρ : Fin 4,
      -pderiv4 ρ (killingNorm4 ξ g_K) z =
        if ρ = 1 then 2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus))
        else 0 := by
    intro ρ
    fin_cases ρ
    · -- `ρ = 0`:
      simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_eq_zero]
      refine pderiv4_eq_of_hasDerivAt hnorm_diff ?_
      have hline : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 0)) = fun _ => 0 := by
        ext t
        have hzt : z + t • basisVec4 0 = mkVec4 (v + t) rPlus X Y := by
          ext i; fin_cases i <;> simp [z, basisVec4_apply]
        rw [hzt]
        exact killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha (v + t) X Y
      rw [hline]; exact hasDerivAt_const 0 0
    · -- `ρ = 1` (`∂_r` at `r = r_+`):
      simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
      have hM_ne : M ≠ 0 := hM.ne'
      have hrP_ne : rPlus ≠ 0 := hrP_pos.ne'
      have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
      have hDelta : kerrDelta M a rPlus = 0 := kerrDelta_outerHorizonRadius ha
      have hr2_add_a2 : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus := by
        unfold kerrDelta at hDelta; linarith
      have hSigP_pos : 0 < kerrSigma a rPlus y := by
        unfold kerrSigma; nlinarith [sq_pos_of_pos hrP_pos, sq_nonneg (a * y)]
      have hSigP_ne : kerrSigma a rPlus y ≠ 0 := hSigP_pos.ne'
      have hs_eq : 1 - y ^ 2 = 4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 :=
        one_sub_stereoY_sq isNorth X Y
      let P : ℝ → ℝ := fun r =>
        -(kerrSigma a r y - 2 * M * r) - 4 * M * a * r * Ω * (1 - y ^ 2) +
          (1 - y ^ 2) * Ω ^ 2 * ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2))
      have hnorm_r : ∀ r : ℝ, 0 < r →
          killingNorm4 ξ g_K (mkVec4 v r X Y) = P r / kerrSigma a r y := by
        intro r hr
        have hSig_r : kerrSigma a r y ≠ 0 :=
          ne_of_gt (by unfold kerrSigma; nlinarith [sq_pos_of_pos hr, sq_nonneg (a * y)])
        dsimp [killingNorm4, quadForm4, bilinForm4, g_K, kerrIngoingPolarMetric4,
          stereoSym2OfPolarData4, kerrIngoingPolarData4, ξ, horizonKillingPolarVec4]
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mkVec4_one, mkVec4_two, mkVec4_three]
        set Q := if isNorth = true then
            -((1 + stereoY isNorth X Y) * a ^ 2 * (kerrSigma a r (stereoY isNorth X Y) + 2 * M * r)) /
              kerrSigma a r (stereoY isNorth X Y)
          else
            -((1 - stereoY isNorth X Y) * a ^ 2 * (kerrSigma a r (stereoY isNorth X Y) + 2 * M * r)) /
              kerrSigma a r (stereoY isNorth X Y)
        change (-(1 - 2 * M * r / kerrSigma a r y) * 1 * 1 + 1 * 1 * 0 +
          (-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 * (-Ω * Y) +
          (-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * 1 * (Ω * X)) +
          (1 * 0 * 1 + 0 * 0 * 0 + (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 * (-Ω * Y) +
            (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * 0 * (Ω * X)) +
          ((-4 * poleSign isNorth * X * 0 - 4 * Y * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (-Ω * Y) * 1 +
            (-4 * Y * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (-Ω * Y) * 0 +
            (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
              (((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) / kerrSigma a r y +
                2 * X ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) +
              32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) * (-Ω * Y) * (-Ω * Y) +
            (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
              16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
              (-Ω * Y) * (Ω * X)) +
          ((-4 * poleSign isNorth * Y * 0 + 4 * X * (-2 * M * a * r / kerrSigma a r y)) /
            (1 + (X ^ 2 + Y ^ 2)) ^ 2 * (Ω * X) * 1 +
            (4 * X * (-a) / (1 + (X ^ 2 + Y ^ 2)) ^ 2) * (Ω * X) * 0 +
            (8 * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 3 * Q -
              16 * poleSign isNorth * (X ^ 2 - Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) *
              (Ω * X) * (-Ω * Y) +
            (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2 *
              (((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) / kerrSigma a r y +
                2 * Y ^ 2 / (1 + (X ^ 2 + Y ^ 2)) * Q) -
              32 * poleSign isNorth * X * Y / (1 + (X ^ 2 + Y ^ 2)) ^ 4 * 0) * (Ω * X) * (Ω * X)) =
          P r / kerrSigma a r y
        dsimp [P]
        rw [hs_eq]
        field_simp [hSig_r, hp_ne]; ring
      have hP_rP : P rPlus = 0 := by
        have h0 := killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha v X Y
        have h1 := hnorm_r rPlus hrP_pos
        dsimp only at h0
        change killingNorm4 ξ g_K (mkVec4 v rPlus X Y) = 0 at h0
        rw [h1, div_eq_zero_iff] at h0
        exact h0.resolve_right hSigP_ne
      have hP_deriv : HasDerivAt P
          (-2 * (rPlus - M) * (kerrSigma a rPlus y / (2 * M * rPlus)) ^ 2) rPlus := by
        have hP_poly : P = fun r =>
            -(r ^ 2 + a ^ 2 * y ^ 2 - 2 * M * id r) - 4 * M * a * id r * (Ω * (1 - y ^ 2)) +
              ((1 - y ^ 2) * Ω ^ 2) *
                ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * (r ^ 2 - 2 * M * id r + a ^ 2) * (1 - y ^ 2)) := by
          ext r; dsimp [P, kerrSigma, kerrDelta, id]; ring
        rw [hP_poly]
        have hr1 : HasDerivAt (fun r => id r) 1 rPlus := hasDerivAt_id rPlus
        have hr2 : HasDerivAt (fun r => r ^ 2) (2 * rPlus ^ 1) rPlus := hasDerivAt_pow 2 rPlus
        have ht1 : HasDerivAt (fun r => -(r ^ 2 + a ^ 2 * y ^ 2 - 2 * M * id r))
            (-(2 * rPlus ^ 1 - 2 * M * 1)) rPlus :=
          ((hr2.add_const (a ^ 2 * y ^ 2)).sub (hr1.const_mul (2 * M))).neg
        have ht2 : HasDerivAt (fun r => 4 * M * a * id r * (Ω * (1 - y ^ 2)))
            (4 * M * a * 1 * (Ω * (1 - y ^ 2))) rPlus :=
          ((hr1.const_mul (4 * M * a)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r => by ring)).mul_const (Ω * (1 - y ^ 2))
        have hra2 : HasDerivAt (fun r => r ^ 2 + a ^ 2) (2 * rPlus ^ 1) rPlus :=
          hr2.add_const (a ^ 2)
        have ht3a : HasDerivAt (fun r => (r ^ 2 + a ^ 2) ^ 2)
            (2 * (rPlus ^ 2 + a ^ 2) ^ 1 * (2 * rPlus ^ 1)) rPlus := hra2.pow 2
        have hdel : HasDerivAt (fun r => r ^ 2 - 2 * M * id r + a ^ 2)
            (2 * rPlus ^ 1 - 2 * M * 1) rPlus :=
          (hr2.sub (hr1.const_mul (2 * M))).add_const (a ^ 2)
        have ht3b : HasDerivAt (fun r => a ^ 2 * (r ^ 2 - 2 * M * id r + a ^ 2) * (1 - y ^ 2))
            (a ^ 2 * (2 * rPlus ^ 1 - 2 * M * 1) * (1 - y ^ 2)) rPlus :=
          (hdel.const_mul (a ^ 2)).mul_const (1 - y ^ 2)
        have hd := (ht1.sub ht2).add ((ht3a.sub ht3b).const_mul ((1 - y ^ 2) * Ω ^ 2))
        refine hd.congr_deriv ?_
        have hΩ_eq : Ω = a / (2 * M * rPlus) := rfl
        have ha2 : a ^ 2 = 2 * M * rPlus - rPlus ^ 2 := by linarith [hr2_add_a2]
        have ha4 : a ^ 4 = (2 * M * rPlus - rPlus ^ 2) ^ 2 := by
          rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
        rw [hΩ_eq]
        dsimp [kerrSigma, id]
        field_simp [hM_ne, hrP_ne]
        ring_nf
        simp only [ha4, ha2]
        ring
      have hSig_deriv : HasDerivAt (fun r => kerrSigma a r y) (2 * rPlus) rPlus := by
        unfold kerrSigma
        exact ((hasDerivAt_pow 2 rPlus).add_const (a ^ 2 * y ^ 2)).congr_deriv (by ring)
      have hquot_deriv : HasDerivAt (fun r => P r / kerrSigma a r y)
          (-(2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus)))) rPlus := by
        have hkap : kerrSurfaceGravity M a = (rPlus - M) / (2 * M * rPlus) := by
          unfold kerrSurfaceGravity
          have hsq : Real.sqrt (M ^ 2 - a ^ 2) = rPlus - M := by
            dsimp [rPlus]; unfold kerrOuterHorizonRadius; ring
          rw [hsq]
        refine (hP_deriv.div hSig_deriv hSigP_ne).congr_deriv ?_
        rw [hP_rP, hkap]
        field_simp [hSigP_ne, hM_ne, hrP_ne]; ring
      have hev_line : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => P (rPlus + id t) / kerrSigma a (rPlus + id t) y := by
        filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hrP_pos)] with t ht
        have hzt : z + t • basisVec4 1 = mkVec4 v (rPlus + id t) X Y := by
          ext i; fin_cases i <;> simp [z, id, basisVec4_apply]
        rw [hzt]
        exact hnorm_r (rPlus + id t) (by dsimp [id]; linarith)
      have hcomp_t : HasDerivAt (fun t : ℝ => P (rPlus + id t) / kerrSigma a (rPlus + id t) y)
          (-(2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus)))) 0 := by
        have hsh : HasDerivAt (fun t : ℝ => rPlus + id t) 1 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add rPlus).congr_deriv (by ring)
        have hq0 : HasDerivAt (fun r => P r / kerrSigma a r y)
            (-(2 * kerrSurfaceGravity M a * (kerrSigma a rPlus y / (2 * M * rPlus))))
            (rPlus + id (0 : ℝ)) := by simpa [id] using hquot_deriv
        exact (hq0.comp 0 hsh).congr_deriv (by ring)
      have hp1 := pderiv4_eq_of_hasDerivAt hnorm_diff (hcomp_t.congr_of_eventuallyEq hev_line)
      rw [hp1, neg_neg]
    · -- `ρ = 2`:
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_eq_zero]
      refine pderiv4_eq_of_hasDerivAt hnorm_diff ?_
      have hline : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 2)) = fun _ => 0 := by
        ext t
        have hzt : z + t • basisVec4 2 = mkVec4 v rPlus (X + t) Y := by
          ext i; fin_cases i <;> simp [z, basisVec4_apply]
        rw [hzt]
        exact killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha v (X + t) Y
      rw [hline]; exact hasDerivAt_const 0 0
    · -- `ρ = 3`:
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_eq_zero]
      refine pderiv4_eq_of_hasDerivAt hnorm_diff ?_
      have hline : (fun t : ℝ => killingNorm4 ξ g_K (z + t • basisVec4 3)) = fun _ => 0 := by
        ext t
        have hzt : z + t • basisVec4 3 = mkVec4 v rPlus X (Y + t) := by
          ext i; fin_cases i <;> simp [z, basisVec4_apply]
        rw [hzt]
        exact killingNorm4_horizonKillingPolarVec4_on_horizon isNorth hM ha v X (Y + t)
      rw [hline]; exact hasDerivAt_const 0 0
  -- Step 4: Invert `g_K z` to conclude `covDerivVec4 g_K ξ ξ z = κ_ℋ • ξ z`:
  have hlow_eq : ∀ ρ : Fin 4,
      ∑ σ : Fin 4, g_K z ρ σ * covDerivVec4 g_K ξ ξ z σ =
        ∑ σ : Fin 4, g_K z ρ σ * (kerrSurfaceGravity M a • ξ z) σ := by
    intro ρ
    have hlhs := hkoszul ρ
    rw [hp_norm_eval ρ] at hlhs
    have hrhs := kerrHorizonKilling_covector_on_horizon isNorth hM ha v X Y ρ
    dsimp only at hrhs
    change ∑ β : Fin 4, g_K z ρ β * ξ z β =
      if ρ = 1 then kerrSigma a rPlus y / (2 * M * rPlus) else 0 at hrhs
    have hmul : ∑ σ : Fin 4, g_K z ρ σ * (kerrSurfaceGravity M a • ξ z) σ =
        kerrSurfaceGravity M a * (∑ σ : Fin 4, g_K z ρ σ * ξ z σ) := by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hmul, hrhs]
    split_ifs at hlhs ⊢ <;> linarith
  have hinv_left : (g_K z)⁻¹ * g_K z = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_z)
  ext τ
  have hτ : ∀ (W : Vec4),
      W τ = ∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * (∑ σ : Fin 4, g_K z ρ σ * W σ) := fun W => by
    calc W τ = ∑ σ : Fin 4, (if τ = σ then (1 : ℝ) else 0) * W σ := by simp
      _ = ∑ σ : Fin 4, (∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * g_K z ρ σ) * W σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have h : ∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * g_K z ρ σ = if τ = σ then 1 else 0 := by
            have h0 := congr_fun (congr_fun hinv_left τ) σ
            simpa [Matrix.mul_apply, Matrix.one_apply] using h0
          rw [h]
      _ = ∑ ρ : Fin 4, (g_K z)⁻¹ τ ρ * (∑ σ : Fin 4, g_K z ρ σ * W σ) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hτ (covDerivVec4 g_K ξ ξ z), hτ (kerrSurfaceGravity M a • ξ z)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hlow_eq ρ]

end TruthMines.SubextremalKerrHorizonGluing

namespace TruthMines.Results.SubextremalKerrHorizonGluing

open TruthMines.SubextremalKerrHorizonGluing

theorem polarVacuum (b : Bool) (M a : ℝ) :
    SatisfiesEinsteinVacuum4 (kerrIngoingPolarMetric4 b M a) kerrPositiveRadiusDomain4 := by
  have h := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b M a
  exact ⟨h.isOpen_domain, h.smooth, fun z hz => signature_of_legacy (h.lorentzian z hz),
    h.ricci_zero⟩

theorem polarTransition (M a : ℝ) (z : Vec4) (_hz : z ∈ kerrPositiveRadiusDomain4)
    (hne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (kerrIngoingPolarMetric4 false M a) z =
      kerrIngoingPolarMetric4 true M a z :=
  pullback_stereoTransition4_kerrIngoingPolarMetric4 M a hne

theorem targetHorizon {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    IsSubextremalKerrTargetHorizon4 M a where
  vacuum b := polarVacuum b M a
  transition_compat := polarTransition M a
  killing_generator b := isKilling_horizonGenerator b M a
  positive_surface_gravity := kerrSurfaceGravity_pos hM ha
  horizon_null_generator b := killingNorm4_horizonKillingPolarVec4_on_horizon b hM ha.le
  geometric_surface_gravity b := covDerivVec4_horizonKillingPolarVec4_on_horizon b hM ha.le

end TruthMines.Results.SubextremalKerrHorizonGluing
