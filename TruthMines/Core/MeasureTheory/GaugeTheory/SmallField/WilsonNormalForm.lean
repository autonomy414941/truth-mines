/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.FinCases
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.FourFactorBCH
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.MatrixTrace
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.SUNPathLog

/-!
# Small-field normal form of the Wilson action on the periodic four-torus

All holonomies and action values are those of the existing
`Lattice4DWilson` module. The tangent coordinates are traceless
Hermitian link matrices and the plaquette orientation is fixed by
`plaquetteHolonomy`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator BigOperators Matrix

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- Exponentiate a traceless Hermitian link field into the native
finite-volume Wilson configuration. -/
noncomputable def exponentialGaugeConfig (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t : ℝ) : GaugeConfig N L :=
  fun e => sunExp (B e) (hB e) (htr e) t

/-- The four skew Lie-algebra directions in the order of the actual
Wilson plaquette product. The last two links are traversed backwards. -/
noncomputable def plaquetteSkewGenerators (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
  ![Complex.I • B (p.1.1, p.1.2.1),
    Complex.I • B (shiftSite p.1.1 p.1.2.1, p.1.2.2),
    -(Complex.I • B (shiftSite p.1.1 p.1.2.2, p.1.2.1)),
    -(Complex.I • B (p.1.1, p.1.2.2))]

/-- The linear plaquette curvature, the skew form of the oriented lattice
coboundary of the link increments. -/
noncomputable def plaquetteLinearCurvature (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin 4, plaquetteSkewGenerators B p j

/-- The second-order non-Abelian correction to plaquette curvature. -/
noncomputable def plaquetteBCHCorrection (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : Matrix (Fin N) (Fin N) ℂ :=
  let A := plaquetteSkewGenerators B p
  commutatorQuadraticFour (A 0) (A 1) (A 2) (A 3)

/-- Sum of the local operator norms on a plaquette boundary. -/
noncomputable def plaquetteExpBudget (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : ℝ :=
  ∑ j : Fin 4, ‖plaquetteSkewGenerators B p j‖

/-- The small-field Wilson normal-form statement, keeping the
logarithmic curvature and action comparison in one interface. The
logarithm is the standard complex functional calculus. -/
def WilsonSmallFieldNormalForm [NeZero N] [∀ μ, NeZero (L μ)] (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t β : ℝ) : Prop :=
  let U := exponentialGaugeConfig B hB htr t
  (∀ p : Plaquette4D L, |t| * plaquetteExpBudget B p ≤ 1 / 2 →
    let u := (plaquetteHolonomy U p).1
    let W := cfc Complex.log u
    NormedSpace.exp W = u ∧ Wᴴ = -W ∧ W.trace = 0 ∧
      ‖W - t • plaquetteLinearCurvature B p - t ^ 2 • plaquetteBCHCorrection B p‖ ≤
        3 * (|t| * plaquetteExpBudget B p) ^ 3) ∧
  |wilsonAction β U - β * t ^ 2 / (2 * (N : ℝ)) *
        ∑ p : Plaquette4D L, TruthMines.Core.LinearAlgebra.hsNormSq (plaquetteLinearCurvature B p)| ≤
    |β| * |t| ^ 3 * ∑ p : Plaquette4D L, (plaquetteExpBudget B p) ^ 3

private noncomputable def linkSelfAdjoint
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ e, (B e).IsHermitian)
    (e : Link4D L) : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) :=
  ⟨B e, hB e⟩

private noncomputable def plaquetteFactors
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ e, (B e).IsHermitian)
    (t : ℝ) (p : Plaquette4D L) : Fin 4 → selfAdjoint (Matrix (Fin N) (Fin N) ℂ) :=
  ![t • linkSelfAdjoint B hB (p.1.1, p.1.2.1),
    t • linkSelfAdjoint B hB (shiftSite p.1.1 p.1.2.1, p.1.2.2),
    (-t) • linkSelfAdjoint B hB (shiftSite p.1.1 p.1.2.2, p.1.2.1),
    (-t) • linkSelfAdjoint B hB (p.1.1, p.1.2.2)]

private theorem sunExp_neg_time (B : Matrix (Fin N) (Fin N) ℂ)
    (hB : B.IsHermitian) (htr : B.trace = 0) (t : ℝ) :
    sunExp B hB htr (-t) = (sunExp B hB htr t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change TruthMines.Core.LinearAlgebra.unitaryExp B (-t) * TruthMines.Core.LinearAlgebra.unitaryExp B t = 1
  rw [← TruthMines.Core.LinearAlgebra.unitaryExp_add, neg_add_cancel, TruthMines.Core.LinearAlgebra.unitaryExp_zero]

private theorem plaquetteHolonomy_eq_four_exp
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ e, (B e).IsHermitian)
    (htr : ∀ e, (B e).trace = 0) (t : ℝ) (p : Plaquette4D L) :
    let F := plaquetteFactors B hB t p
    (plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1 =
      ((selfAdjoint.expUnitary (F 0) * selfAdjoint.expUnitary (F 1) *
        selfAdjoint.expUnitary (F 2) * selfAdjoint.expUnitary (F 3) :
        unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) := by
  unfold plaquetteHolonomy exponentialGaugeConfig
  rw [← sunExp_neg_time, ← sunExp_neg_time]
  simp [plaquetteFactors, sunExp, linkSelfAdjoint, TruthMines.Core.LinearAlgebra.unitaryExp,
    smul_comm Complex.I t, neg_smul]

private theorem factor_skew_eq_smul
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ e, (B e).IsHermitian)
    (t : ℝ) (p : Plaquette4D L) (j : Fin 4) :
    Complex.I • (plaquetteFactors B hB t p j : Matrix (Fin N) (Fin N) ℂ) =
      t • plaquetteSkewGenerators B p j := by
  fin_cases j <;> simp [plaquetteFactors, plaquetteSkewGenerators, linkSelfAdjoint,
    selfAdjoint.val_smul, smul_comm Complex.I t, neg_smul, smul_neg]

private theorem factor_norm_eq_smul_norm
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ e, (B e).IsHermitian)
    (t : ℝ) (p : Plaquette4D L) (j : Fin 4) :
    ‖(plaquetteFactors B hB t p j : Matrix (Fin N) (Fin N) ℂ)‖ =
      |t| * ‖plaquetteSkewGenerators B p j‖ := by
  have h := congrArg norm (factor_skew_eq_smul B hB t p j)
  simpa [norm_smul] using h

private theorem commutatorQuadraticFour_smul {A : Type*} [Ring A] [Algebra ℝ A]
    (t : ℝ) (a b c d : A) :
    commutatorQuadraticFour (t • a) (t • b) (t • c) (t • d) =
      t ^ 2 • commutatorQuadraticFour a b c d := by
  simp only [commutatorQuadraticFour, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
    smul_sub, pow_two]
  module

/-- The actual oriented Wilson plaquette has a convergent principal
logarithm, a skew-adjoint curvature, and an explicit cubic error. -/
theorem plaquette_principal_log_bch (hN : 2 ≤ N)
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t : ℝ) (p : Plaquette4D L)
    (hs : |t| * plaquetteExpBudget B p ≤ 1 / 2) :
    let u := (plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1
    let W := cfc Complex.log u
    NormedSpace.exp W = u ∧ Wᴴ = -W ∧
      ‖W - t • plaquetteLinearCurvature B p - t ^ 2 • plaquetteBCHCorrection B p‖ ≤
        3 * (|t| * plaquetteExpBudget B p) ^ 3 := by
  let _ : NeZero N := ⟨by omega⟩
  let M := Matrix (Fin N) (Fin N) ℂ
  let F := plaquetteFactors B hB t p
  let U : unitary M := selfAdjoint.expUnitary (F 0) * selfAdjoint.expUnitary (F 1) *
    selfAdjoint.expUnitary (F 2) * selfAdjoint.expUnitary (F 3)
  have hval : (plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1 = (U : M) :=
    plaquetteHolonomy_eq_four_exp B hB htr t p
  have hbudget : ‖(F 0 : M)‖ + ‖(F 1 : M)‖ + ‖(F 2 : M)‖ + ‖(F 3 : M)‖ =
      |t| * plaquetteExpBudget B p := by
    simp only [F, factor_norm_eq_smul_norm, plaquetteExpBudget, Fin.sum_univ_four]
    ring
  obtain ⟨hexp, hbch⟩ := four_factor_principal_log_bch (F 0) (F 1) (F 2) (F 3) (hbudget ▸ hs)
  have hchord : ‖(U : M) - 1‖ ≤ |t| * plaquetteExpBudget B p :=
    (ordered_four_expUnitary_bounds (F 0) (F 1) (F 2) (F 3)).1.trans_eq hbudget
  have hskew := star_cfc_log_of_unitary U (by linarith)
  change (cfc Complex.log (U : M))ᴴ = -cfc Complex.log (U : M) at hskew
  change NormedSpace.exp (cfc Complex.log (U : M)) = (U : M) at hexp
  change ‖cfc Complex.log (U : M) -
    (Complex.I • (F 0 : M) + Complex.I • (F 1 : M) + Complex.I • (F 2 : M) +
      Complex.I • (F 3 : M)) -
    commutatorQuadraticFour (Complex.I • (F 0 : M)) (Complex.I • (F 1 : M))
      (Complex.I • (F 2 : M)) (Complex.I • (F 3 : M))‖ ≤
    3 * (‖(F 0 : M)‖ + ‖(F 1 : M)‖ + ‖(F 2 : M)‖ + ‖(F 3 : M)‖) ^ 3 at hbch
  rw [hbudget] at hbch
  simp only [F, factor_skew_eq_smul, ← smul_add, commutatorQuadraticFour_smul] at hbch
  simpa only [hval, plaquetteLinearCurvature, plaquetteBCHCorrection,
    Fin.sum_univ_four] using And.intro hexp (And.intro hskew hbch)

private theorem factor_budget
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ e, (B e).IsHermitian)
    (t : ℝ) (p : Plaquette4D L) :
    let F := plaquetteFactors B hB t p
    ‖(F 0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(F 1 : Matrix (Fin N) (Fin N) ℂ)‖ +
      ‖(F 2 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(F 3 : Matrix (Fin N) (Fin N) ℂ)‖ =
        |t| * plaquetteExpBudget B p := by
  simp only [factor_norm_eq_smul_norm, plaquetteExpBudget, Fin.sum_univ_four]
  ring

private theorem plaquette_chord (hN : 2 ≤ N)
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ e, (B e).IsHermitian)
    (htr : ∀ e, (B e).trace = 0) (t : ℝ) (p : Plaquette4D L) :
    ‖(plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1 - 1‖ ≤
      |t| * plaquetteExpBudget B p := by
  let _ : NeZero N := ⟨by omega⟩
  let F := plaquetteFactors B hB t p
  rw [plaquetteHolonomy_eq_four_exp B hB htr t p, ← factor_budget B hB t p]
  exact (ordered_four_expUnitary_bounds (F 0) (F 1) (F 2) (F 3)).1

private theorem plaquette_log_trace (hN : 2 ≤ N)
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t : ℝ) (p : Plaquette4D L)
    (hs : |t| * plaquetteExpBudget B p ≤ 1 / 2) :
    (cfc Complex.log (plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1).trace = 0 := by
  let V (r : ℝ) := plaquetteHolonomy (exponentialGaugeConfig B hB htr (r * t)) p
  have h0 : V 0 = 1 := by
    apply Subtype.ext
    simp [V, plaquetteHolonomy, exponentialGaugeConfig, sunExp, TruthMines.Core.LinearAlgebra.unitaryExp_zero]
  have hpath : Continuous V := by
    refine (continuous_plaquetteHolonomy p).comp (continuous_pi fun e => ?_)
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    change Continuous (fun r : ℝ => TruthMines.Core.LinearAlgebra.unitaryExp (B e) (r * t))
    have he : Continuous (TruthMines.Core.LinearAlgebra.unitaryExp (B e)) := by
      have h := TruthMines.Core.LinearAlgebra.continuous_unitaryExpCurve (1 : Matrix (Fin N) (Fin N) ℂ) (B e)
      change Continuous (fun s : ℝ => (1 : Matrix (Fin N) (Fin N) ℂ) *
        TruthMines.Core.LinearAlgebra.unitaryExp (B e) s) at h
      simpa only [one_mul] using h
    exact he.comp (continuous_id.mul continuous_const)
  have hball (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : ‖(V r).1 - 1‖ < 2 := by
    have hm : |r * t| ≤ |t| := by
      rw [abs_mul, abs_of_nonneg hr.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (abs_nonneg t)
    have hch := plaquette_chord hN B hB htr (r * t) p
    have hmono := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ plaquetteExpBudget B p by unfold plaquetteExpBudget; positivity)
    exact hch.trans_lt (by linarith)
  have h := trace_cfc_log_eq_zero_of_sun_path V h0 hpath.continuousOn hball
  simpa [V] using h

private theorem hsNormSq_real_smul {N : ℕ} (t : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (t • M) = t ^ 2 * TruthMines.Core.LinearAlgebra.hsNormSq M := by
  have h : (t : ℂ) • M = t • M := by
    calc
      _ = (t • (1 : ℂ)) • M := by simp [Complex.real_smul]
      _ = _ := by rw [smul_assoc, one_smul]
  rw [← h, TruthMines.Core.LinearAlgebra.hsNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The one-plaquette weak-field action estimate, valid without a
logarithm smallness cut. The explicit error is cubic in the local
time-scaled operator-norm budget. -/
theorem wilson_plaquette_quadratic_remainder (hN : 2 ≤ N)
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t : ℝ) (p : Plaquette4D L) :
    let u := (plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1
    |1 - u.trace.re / (N : ℝ) -
        t ^ 2 / (2 * (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (plaquetteLinearCurvature B p)| ≤
      (|t| * plaquetteExpBudget B p) ^ 3 := by
  let _ : NeZero N := ⟨by omega⟩
  let M := Matrix (Fin N) (Fin N) ℂ
  let F := plaquetteFactors B hB t p
  let U : unitary M := selfAdjoint.expUnitary (F 0) * selfAdjoint.expUnitary (F 1) *
    selfAdjoint.expUnitary (F 2) * selfAdjoint.expUnitary (F 3)
  let a : M := Complex.I • (F 0 : M)
  let b : M := Complex.I • (F 1 : M)
  let c : M := Complex.I • (F 2 : M)
  let d : M := Complex.I • (F 3 : M)
  let ell := a + b + c + d
  let q := orderedQuadraticFour a b c d
  let R := (U : M) - 1 - ell - q
  have hU : (plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1 = (U : M) :=
    plaquetteHolonomy_eq_four_exp B hB htr t p
  have hrem : ‖R‖ ≤ (|t| * plaquetteExpBudget B p) ^ 3 := by
    have h := (ordered_four_expUnitary_bounds (F 0) (F 1) (F 2) (F 3)).2.2.2
    change ‖R‖ ≤ (‖(F 0 : M)‖ + ‖(F 1 : M)‖ + ‖(F 2 : M)‖ + ‖(F 3 : M)‖) ^ 3 at h
    rwa [factor_budget B hB t p] at h
  have hell : ell = t • plaquetteLinearCurvature B p := by
    simp only [ell, a, b, c, d, F, factor_skew_eq_smul, plaquetteLinearCurvature,
      Fin.sum_univ_four, smul_add]
  have hell_skew : ellᴴ = -ell := by
    let H : selfAdjoint M := F 0 + F 1 + F 2 + F 3
    have heq : ell = Complex.I • (H : M) := by
      simp [ell, a, b, c, d, H, smul_add]
    have HH : star (H : M) = (H : M) := H.2
    change star ell = -ell
    rw [heq, star_smul, HH]
    simp
  have hz := re_trace_eq_zero_of_skew hell_skew
  have htq : q.trace = (1 / 2 : ℝ) • (ell ^ 2).trace := by
    have hcomm (X Y : Matrix (Fin N) (Fin N) ℂ) : (X * Y - Y * X).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
    have hC : (commutatorQuadraticFour a b c d).trace = 0 := by
      unfold commutatorQuadraticFour
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_add, hcomm a b, hcomm a c, hcomm b c,
        hcomm a d, hcomm b d, hcomm c d]
      simp
    have h := congrArg (fun X : M => X.trace) (orderedQuadraticFour_sub_half_square a b c d)
    change (q - (1 / 2 : ℝ) • ell ^ 2).trace = (commutatorQuadraticFour a b c d).trace at h
    rw [hC, Matrix.trace_sub, Matrix.trace_smul, sub_eq_zero] at h
    exact h
  have htq_re : q.trace.re = -(1 / 2 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ell := by
    rw [htq]
    simp [Complex.real_smul, Complex.mul_re, re_trace_sq_eq_neg_hsNormSq_of_skew hell_skew]
  have hR : R.trace.re = (U : M).trace.re - (N : ℝ) + (1 / 2 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ell := by
    change (((U : M) - 1 - ell - q).trace).re = _
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one]
    simp [hz, htq_re]
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnorm : |R.trace.re| / (N : ℝ) ≤ ‖R‖ :=
    (div_le_iff₀ hNp).2 (by simpa [mul_comm] using abs_re_trace_le_dim_mul_l2_opNorm R)
  have hh :
      1 - (U : M).trace.re / (N : ℝ) -
        t ^ 2 / (2 * (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (plaquetteLinearCurvature B p) =
          -(R.trace.re / (N : ℝ)) := by
    rw [hR, hell, hsNormSq_real_smul]
    field_simp
    ring
  rw [hU]
  dsimp only
  rw [hh, abs_neg, abs_div, abs_of_nonneg hNp.le]
  exact hnorm.trans hrem

/-- The quadratic curvature comparison for the canonical Wilson
action. This is the periodic, normalized SU(N) version of the
classical cubic-error plaquette estimate. -/
theorem wilsonAction_quadratic_remainder (hN : 2 ≤ N) [∀ μ, NeZero (L μ)]
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t β : ℝ) :
    |wilsonAction β (exponentialGaugeConfig B hB htr t) - β * t ^ 2 / (2 * (N : ℝ)) *
        ∑ p : Plaquette4D L, TruthMines.Core.LinearAlgebra.hsNormSq (plaquetteLinearCurvature B p)| ≤
      |β| * |t| ^ 3 * ∑ p : Plaquette4D L, (plaquetteExpBudget B p) ^ 3 := by
  let err (p : Plaquette4D L) :=
    1 - (plaquetteHolonomy (exponentialGaugeConfig B hB htr t) p).1.trace.re / (N : ℝ) -
       t ^ 2 / (2 * (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (plaquetteLinearCurvature B p)
  have he : wilsonAction β (exponentialGaugeConfig B hB htr t) -
      β * t ^ 2 / (2 * (N : ℝ)) *
        ∑ p : Plaquette4D L, TruthMines.Core.LinearAlgebra.hsNormSq (plaquetteLinearCurvature B p) =
      β * ∑ p : Plaquette4D L, err p := by
    simp only [err, wilsonAction, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    ring
  rw [he, abs_mul]
  calc
    _ ≤ |β| * ∑ p : Plaquette4D L, |err p| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |β| * ∑ p : Plaquette4D L, (|t| * plaquetteExpBudget B p) ^ 3 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => wilson_plaquette_quadratic_remainder hN B hB htr t p)
        (abs_nonneg _)
    _ = _ := by simp [mul_pow, Finset.mul_sum, mul_assoc]

/-- Full small-field normal form on the native SU(N) Wilson lattice:
principal logarithmic curvature and the quadratic action comparison. -/
theorem wilson_small_field_normal_form (hN : 2 ≤ N) [NeZero N] [∀ μ, NeZero (L μ)]
    (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t β : ℝ) :
    WilsonSmallFieldNormalForm B hB htr t β := by
  refine ⟨?_, wilsonAction_quadratic_remainder hN B hB htr t β⟩
  intro p hs
  obtain ⟨he, hskew, hbch⟩ := plaquette_principal_log_bch hN B hB htr t p hs
  exact ⟨he, hskew, plaquette_log_trace hN B hB htr t p hs, hbch⟩

end TruthMines.Core.MeasureTheory.GaugeTheory
