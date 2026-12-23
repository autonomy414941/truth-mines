module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Discriminant normalization of the local Néron height

The local Tate series changes by `log |u|` under an admissible change of
coordinates. Subtracting one twelfth of the logarithm of the discriminant
therefore gives the model-independent normalization, as in Silverman,
*The Arithmetic of Elliptic Curves*, Appendix C.18, Remark 18.1.1.
Only actual nonidentity elliptic points are in the domain of the normalized
function. This result does not assert continuity or the analytic theory of
Néron functions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open TateKummer

open WeierstrassCurve MvPolynomial
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K]

/-- The homogeneous x-coordinate map induced by an admissible Weierstrass change. -/
def variableChangeKummerRep (C : VariableChange K) (X : Fin 2 → K) : Fin 2 → K :=
  ![(C.u : K) ^ 2 * X 0 + C.r * X 1, X 1]

/-- Native Kummer doubling is equivariant under coordinate change with scale `u^6`. -/
theorem duplicationLift_variableChange (C : VariableChange K) (W : WeierstrassCurve K) (X : Fin 2 → K) :
    duplicationLift W (variableChangeKummerRep C X) = (C.u : K) ^ 6 • variableChangeKummerRep C (duplicationLift (C • W) X) := by
  have hu : (C.u : K) ≠ 0 := Units.ne_zero C.u
  rw [duplicationLift_eq, duplicationLift_eq]
  ext i : 1
  fin_cases i <;>
    simp [variableChangeKummerRep, variableChange_b₂, variableChange_b₄, variableChange_b₆,
      variableChange_b₈, Units.val_inv_eq_inv_val] <;> field_simp [hu] <;> ring

private theorem variableChangeKummerRep_smul (C : VariableChange K) (a : K) (X : Fin 2 → K) :
    variableChangeKummerRep C (a • X) = a • variableChangeKummerRep C X := by
  ext i : 1
  fin_cases i <;> simp [variableChangeKummerRep]
  ring

private theorem pointChange_scalar (C : VariableChange K) (W : WeierstrassCurve K)
    [DecidableEq K] (P : (C • W).toAffine.Point) :
    ∃ a : K, a ≠ 0 ∧ variableChangeKummerRep C P.xRep = a • (variableChangePointEquiv C W P).xRep := by
  match P with
  | 0 =>
    refine ⟨(C.u : K)^2, pow_ne_zero _ (Units.ne_zero _), ?_⟩
    ext i : 1
    fin_cases i <;> simp [variableChangeKummerRep]
  | .some _ _ _ =>
    refine ⟨1, one_ne_zero, ?_⟩
    ext i : 1
    fin_cases i <;> simp [variableChangeKummerRep, variableChangePointEquiv, variableChangePointFun, variableChangeX]

private theorem variableChangeKummerRep_ne_zero (C : VariableChange K) {X : Fin 2 → K} (hX : X ≠ 0) :
    variableChangeKummerRep C X ≠ 0 := by
  intro h
  have h₁ : X 1 = 0 := by simpa [variableChangeKummerRep] using congrFun h (1 : Fin 2)
  have h₀ : X 0 = 0 := by
    have hz := congrFun h (0 : Fin 2)
    simp [variableChangeKummerRep, h₁, Units.ne_zero C.u] at hz
    exact hz
  exact hX (funext (fun i ↦ by fin_cases i <;> assumption))

private def changeLog (v : AbsoluteValue K ℝ) (C : VariableChange K) (X : Fin 2 → K) : ℝ :=
  Real.log (radius v (variableChangeKummerRep C X)) - Real.log (radius v X)

private theorem changeLog_smul (v : AbsoluteValue K ℝ) (C : VariableChange K) {a : K} (ha : a ≠ 0)
    {X : Fin 2 → K} (hX : X ≠ 0) :
    changeLog v C (a • X) = changeLog v C X := by
  rw [changeLog, variableChangeKummerRep_smul, logRadius_smul v ha (variableChangeKummerRep_ne_zero C hX),
    logRadius_smul v ha hX, changeLog]
  ring

private def deltaLog (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (X : Fin 2 → K) : ℝ :=
  Real.log (radius v (duplicationLift W X)) - 4 * Real.log (radius v X)

private theorem deltaLog_smul (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) {a : K}
    (ha : a ≠ 0) {X : Fin 2 → K} (hX : X ≠ 0) (hδ : duplicationLift W X ≠ 0) :
    deltaLog v W (a • X) = deltaLog v W X := by
  rw [deltaLog, duplicationLift_smul, logRadius_smul v (pow_ne_zero 4 ha) hδ, v.map_pow, Real.log_pow,
    logRadius_smul v ha hX, deltaLog]
  push_cast
  ring

/-- The distortion of a point is computed by any nonzero rescaling of its
native homogeneous x-representative. -/
theorem logDuplicationRatio_eq_of_scaled_representative (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (P : W.toAffine.Point) {X : Fin 2 → K}
    (hX : ∃ a : K, a ≠ 0 ∧ X = a • P.xRep) :
    logDuplicationRatio v W P = Real.log (radius v (duplicationLift W X)) -
      4 * Real.log (radius v X) := by
  obtain ⟨a, ha, rfl⟩ := hX
  rw [logDuplicationRatio_eq_log_radius_duplicationLift]
  exact (deltaLog_smul v W ha P.xRep_ne_zero (duplicationLift_xRep_ne_zero P)).symm

private theorem deltaLog_variableChange (v : AbsoluteValue K ℝ) (C : VariableChange K)
    (W : WeierstrassCurve K) (X : Fin 2 → K) (hδ : duplicationLift (C • W) X ≠ 0) :
    deltaLog v W (variableChangeKummerRep C X) =
      6 * Real.log (v (C.u : K)) + deltaLog v (C • W) X +
        changeLog v C (duplicationLift (C • W) X) - 4 * changeLog v C X := by
  rw [deltaLog, duplicationLift_variableChange,
    logRadius_smul v (pow_ne_zero 6 (Units.ne_zero C.u)) (variableChangeKummerRep_ne_zero C hδ),
    v.map_pow, Real.log_pow, deltaLog, changeLog, changeLog]
  push_cast
  ring

private theorem deltaLog_eq_logDuplicationRatio (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    deltaLog v W P.xRep = logDuplicationRatio v W P :=
  (logDuplicationRatio_eq_log_radius_duplicationLift v W P).symm

private theorem logDuplicationRatio_variableChange (v : AbsoluteValue K ℝ) (C : VariableChange K)
    (W : WeierstrassCurve K) [DecidableEq K] (P : (C • W).toAffine.Point) :
    logDuplicationRatio v W (variableChangePointEquiv C W P) =
      6 * Real.log (v (C.u : K)) + logDuplicationRatio v (C • W) P +
        changeLog v C (((2 : ℕ) • P).xRep) - 4 * changeLog v C P.xRep := by
  let Q := variableChangePointEquiv C W P
  obtain ⟨a, ha, hQ⟩ := pointChange_scalar C W P
  have hR := deltaLog_smul v W ha Q.xRep_ne_zero (duplicationLift_xRep_ne_zero Q)
  obtain ⟨b, hb, hP⟩ := duplicationLift_eq_smul_xRep P
  have hG := changeLog_smul v C hb ((2 : ℕ) • P).xRep_ne_zero
  change variableChangeKummerRep C P.xRep = a • Q.xRep at hQ
  rw [← deltaLog_eq_logDuplicationRatio, ← deltaLog_eq_logDuplicationRatio, ← hR, ← hQ,
    deltaLog_variableChange v C W P.xRep (duplicationLift_xRep_ne_zero P)]
  rw [hP, hG]


private theorem changeLog_bounded (v : AbsoluteValue K ℝ) (C : VariableChange K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : Fin 2 → K, X ≠ 0 → |changeLog v C X| ≤ M := by
  let a := v ((C.u : K)^2)
  let b := v C.r
  let L := max 1 ((1 + b) / a)
  let U := max 1 (a + b)
  let M := max L U
  have ha : 0 < a := v.pos_iff.mpr (pow_ne_zero 2 (Units.ne_zero _))
  have hb : 0 ≤ b := v.nonneg _
  have hM : 1 ≤ M := (le_max_left .. : 1 ≤ L).trans (le_max_left ..)
  have hMpos : 0 < M := by linarith
  refine ⟨Real.log M, Real.log_nonneg hM, fun X hX ↦ ?_⟩
  let R := radius v X
  let S := radius v (variableChangeKummerRep C X)
  have hR : 0 < R := radius_pos v hX
  have hS : 0 < S := radius_pos v (variableChangeKummerRep_ne_zero C hX)
  have hX₀ : v (X 0) ≤ R := by simp [R, radius_fin_two]
  have hX₁ : v (X 1) ≤ R := by simp [R, radius_fin_two]
  have hY₁ : v (X 1) ≤ S := by simp [S, radius_fin_two, variableChangeKummerRep]
  have hY₀ : v (variableChangeKummerRep C X 0) ≤ S := by simp [S, radius_fin_two]
  have hu : S ≤ U * R := by
    dsimp only [S]
    rw [radius_fin_two]
    change max (v ((C.u : K)^2 * X 0 + C.r * X 1)) (v (X 1)) ≤ U * R
    refine max_le ?_ (hX₁.trans (le_mul_of_one_le_left hR.le (le_max_left ..)))
    calc
      _ ≤ a * v (X 0) + b * v (X 1) := calc
        _ ≤ v ((C.u : K)^2 * X 0) + v (C.r * X 1) := v.add_le _ _
        _ = _ := by rw [v.map_mul ((C.u : K)^2) (X 0), v.map_mul C.r (X 1)]
      _ ≤ a * R + b * R :=
        add_le_add (mul_le_mul_of_nonneg_left hX₀ ha.le) (mul_le_mul_of_nonneg_left hX₁ hb)
      _ = (a + b) * R := by ring
      _ ≤ U * R := mul_le_mul_of_nonneg_right (le_max_right ..) hR.le
  have hl : R ≤ L * S := by
    have he : (C.u : K)^2 * X 0 = variableChangeKummerRep C X 0 - C.r * X 1 := by simp [variableChangeKummerRep]
    have hback : a * v (X 0) ≤ (1 + b) * S := calc
      _ = v ((C.u : K)^2 * X 0) := by simp [a,v.map_mul]
      _ ≤ v (variableChangeKummerRep C X 0) + b * v (X 1) := by
        rw [he, sub_eq_add_neg]
        simpa [b,v.map_mul] using v.add_le (variableChangeKummerRep C X 0) (-(C.r * X 1))
      _ ≤ S + b * S := add_le_add hY₀ (mul_le_mul_of_nonneg_left hY₁ hb)
      _ = (1 + b) * S := by ring
    have hX₀' : v (X 0) ≤ ((1 + b) * S) / a :=
      (le_div_iff₀ ha).mpr (by simpa only [mul_comm a] using hback)
    dsimp only [R]
    rw [radius_fin_two]
    refine max_le (hX₀'.trans ?_) (hY₁.trans (le_mul_of_one_le_left hS.le (le_max_left ..)))
    calc
      _ = ((1 + b) / a) * S := by ring
      _ ≤ L * S := mul_le_mul_of_nonneg_right (le_max_right ..) hS.le
  have hl' : R / M ≤ S := (div_le_iff₀ hMpos).mpr
    (by simpa only [mul_comm S] using hl.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hS.le))
  have hu' : S ≤ M * R := hu.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hR.le)
  have hlogl := Real.log_le_log (by positivity : 0 < R / M) hl'
  have hlogu := Real.log_le_log hS hu'
  rw [Real.log_div hR.ne' hMpos.ne'] at hlogl
  rw [Real.log_mul hMpos.ne' hR.ne'] at hlogu
  change |Real.log S - Real.log R| ≤ Real.log M
  exact abs_le.mpr ⟨by linarith only [hlogl], by linarith only [hlogu]⟩


open Filter Topology

private theorem localHeight_eq_series (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [DecidableEq K] (P : W.toAffine.Point) :
    localNumberFieldNeronTateHeight v W P =
      (1/2 : ℝ) * (Real.log (radius v P.xRep) + ∑' n, localTateSeriesTerm v W P n) := rfl

private theorem tateSeries_variableChange (v : AbsoluteValue K ℝ) (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K] (P : (C • W).toAffine.Point) :
    (∑' n, localTateSeriesTerm v W (variableChangePointEquiv C W P) n) =
      (∑' n, localTateSeriesTerm v (C • W) P n) + 2 * Real.log (v (C.u : K)) - changeLog v C P.xRep := by
  let Q := variableChangePointEquiv C W P
  let l := Real.log (v (C.u : K))
  let B := fun n : ℕ ↦ (1/4 : ℝ)^n * changeLog v C (((2^n) • P).xRep)
  let c := fun n : ℕ ↦ (1/4 : ℝ)^(n+1) * (6*l)
  have hterm (n : ℕ) :
      localTateSeriesTerm v W Q n = localTateSeriesTerm v (C • W) P n + c n + (B (n+1) - B n) := by
    have hQ : (2 ^ n : ℕ) • Q = variableChangePointEquiv C W ((2 ^ n) • P) := by
      simp [Q]
    have hP : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n) • P) := by
      rw [pow_succ, mul_nsmul]
    rw [localTateSeriesTerm, hQ, logDuplicationRatio_variableChange, localTateSeriesTerm]
    dsimp [B, c, l]
    rw [hP]
    simp only [pow_succ]
    ring
  have hTel (n : ℕ) : (∑ j ∈ Finset.range n, (B (j+1) - B j)) = B n - B 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hSum (n : ℕ) :
      (∑ j ∈ Finset.range n, localTateSeriesTerm v W Q j) =
        (∑ j ∈ Finset.range n, localTateSeriesTerm v (C • W) P j) +
          (∑ j ∈ Finset.range n, c j) + (B n - B 0) := by
    simp only [hterm, Finset.sum_add_distrib, hTel]
  have hc : HasSum c (2*l) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) < 1)).mul_right ((1/4:ℝ) * (6*l))
    convert h using 1
    · funext n
      simp only [c, pow_succ, mul_assoc]
    · norm_num
      ring
  have hB : Tendsto B atTop (𝓝 0) := by
    obtain ⟨M, hM, hM'⟩ := changeLog_bounded v C
    have hg : Tendsto (fun n : ℕ ↦ M * (1/4 : ℝ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
          (by norm_num : (1/4:ℝ) < 1)).const_mul M
    refine squeeze_zero_norm (fun n ↦ ?_) hg
    dsimp [B]
    rw [abs_mul, abs_of_nonneg (by positivity), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM' _ ((2 ^ n) • P).xRep_ne_zero) (by positivity)
  have hL := (summable_localTateSeriesTerm v W Q).hasSum.tendsto_sum_nat
  have hR := ((summable_localTateSeriesTerm v (C • W) P).hasSum.tendsto_sum_nat.add
    hc.tendsto_sum_nat).add (hB.sub_const (B 0))
  simp_rw [hSum] at hL
  have hfinal := tendsto_nhds_unique hL hR
  simpa only [B, l, Q, pow_zero, one_mul, one_nsmul, zero_sub, zero_add, sub_eq_add_neg] using hfinal

/-- Unit scale with an integral horizontal translation preserves the
one-step Kummer radius defect at a nonarchimedean place. -/
theorem logDuplicationRatio_eq_of_unitScaleTranslation {F : Type*}
    [NontriviallyNormedField F] [IsUltrametricDist F]
    (C : VariableChange F) (W : WeierstrassCurve F) [DecidableEq F]
    (hU : (C.u : F) = 1) (hR : ‖C.r‖ ≤ 1) (P : (C • W).toAffine.Point) :
    logDuplicationRatio (NormedField.toAbsoluteValue F) W (variableChangePointEquiv C W P) =
      logDuplicationRatio (NormedField.toAbsoluteValue F) (C • W) P := by
  let v := NormedField.toAbsoluteValue F
  have hRad (x y : F) : max ‖x+C.r*y‖ ‖y‖ = max ‖x‖ ‖y‖ := by
    have hrY : ‖C.r*y‖ ≤ ‖y‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hR
    refine le_antisymm ?_ ?_
    · apply max_le _ (le_max_right _ _)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (le_max_left _ _) (hrY.trans (le_max_right _ _)))
    · apply max_le _ (le_max_right _ _)
      calc
        ‖x‖ = ‖(x+C.r*y) + -(C.r*y)‖ := by simp
        _ ≤ max ‖x+C.r*y‖ ‖-(C.r*y)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max ‖x+C.r*y‖ ‖y‖ := max_le_max_left _ (by simpa only [norm_neg] using hrY)
  have hL (X : Fin 2 → F) : changeLog v C X = 0 := by
    rw [changeLog, radius_fin_two, radius_fin_two]
    change Real.log (max ‖(C.u : F)^2 * X 0 + C.r*X 1‖ ‖X 1‖) -
      Real.log (max ‖X 0‖ ‖X 1‖) = 0
    rw [hU,one_pow,one_mul,hRad,sub_self]
  change logDuplicationRatio v W (variableChangePointEquiv C W P) =
    logDuplicationRatio v (C • W) P
  have huv : v (C.u : F) = 1 := by rw [hU,map_one]
  rw [logDuplicationRatio_variableChange,huv,Real.log_one,hL,hL]
  simp

/-- The Weierstrass-normalized Tate series changes by `log |u|` under the
actual change of point coordinates. -/
theorem localTateHeight_variableChange (v : AbsoluteValue K ℝ) (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K] (P : (C • W).toAffine.Point)
    (hP : P ≠ 0) :
    localNumberFieldNeronTateHeight v W (variableChangePointEquiv C W P) =
      localNumberFieldNeronTateHeight v (C • W) P + Real.log (v (C.u : K)) := by
  have hX : variableChangeKummerRep C P.xRep = (variableChangePointEquiv C W P).xRep := by
    match P with
    | 0 => contradiction
    | .some _ _ _ =>
      ext i : 1
      fin_cases i <;> simp [variableChangeKummerRep, variableChangePointEquiv, variableChangePointFun, variableChangeX]
  rw [localHeight_eq_series, localHeight_eq_series, tateSeries_variableChange, changeLog, hX]
  ring

private theorem localNeronHeight_discriminant_normalization_invariant (v : AbsoluteValue K ℝ)
    (C : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (P : (C • W).toAffine.Point) (hP : P ≠ 0) :
    localNumberFieldNeronTateHeight v W (variableChangePointEquiv C W P) - Real.log (v W.Δ) / 12 =
      localNumberFieldNeronTateHeight v (C • W) P - Real.log (v (C • W).Δ) / 12 := by
  have hΔ : W.Δ ≠ 0 := by simpa only [coe_Δ'] using Units.ne_zero W.Δ'
  rw [localTateHeight_variableChange v C W P hP, variableChange_Δ, Units.val_inv_eq_inv_val, v.map_mul,
    v.map_pow, map_inv₀, Real.log_mul (pow_ne_zero _ (inv_ne_zero (v.ne_zero_iff.mpr (Units.ne_zero C.u))))
      (v.ne_zero_iff.mpr hΔ), Real.log_pow, Real.log_inv]
  push_cast
  ring


/-- The discriminant-normalized local Tate expression on the nonidentity points
of a nonsingular elliptic curve. This module proves its algebraic identities;
it does not prove continuity, the pole asymptotic, or analytic uniqueness. -/
def localNeronHeight (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [W.IsElliptic] [DecidableEq K] (P : {P : W.toAffine.Point // P ≠ 0}) : ℝ :=
  localNumberFieldNeronTateHeight v W P.val - Real.log (v W.Δ) / 12

/-- The normalized local height is unchanged by any admissible change of
Weierstrass coordinates. -/
theorem localNeronHeight_variableChange (v : AbsoluteValue K ℝ) (C : VariableChange K)
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (P : {P : (C • W).toAffine.Point // P ≠ 0}) :
    localNeronHeight v W ⟨variableChangePointEquiv C W P.val, by
      intro h
      exact P.property ((variableChangePointEquiv C W).injective (by simpa only [map_zero] using h))⟩ =
      localNeronHeight v (C • W) P :=
  localNeronHeight_discriminant_normalization_invariant v C W P.val P.property

/-- Removing the first duplication term shifts the local Tate correction
to the double, including when the double is the identity. -/
theorem localTateSeries_sum_double (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [W.IsElliptic] [DecidableEq K] (P : W.toAffine.Point) :
    (∑' n, localTateSeriesTerm v W ((2 : ℕ) • P) n) =
      4 * (∑' n, localTateSeriesTerm v W P n) - logDuplicationRatio v W P := by
  have hshift (n : ℕ) : localTateSeriesTerm v W P (n + 1) =
      (1 / 4 : ℝ) * localTateSeriesTerm v W ((2 : ℕ) • P) n := by
    have hP : (2 ^ (n + 1) : ℕ) • P = (2 ^ n : ℕ) • ((2 : ℕ) • P) := by
      rw [pow_succ', mul_nsmul]
    rw [localTateSeriesTerm, localTateSeriesTerm, hP]
    simp only [pow_succ]
    ring
  have hs := (summable_localTateSeriesTerm v W P).tsum_eq_zero_add
  simp_rw [hshift] at hs
  rw [tsum_mul_left] at hs
  simp only [localTateSeriesTerm, Nat.zero_add, pow_zero, one_nsmul, pow_one] at hs
  simp only [localTateSeriesTerm]
  linarith only [hs]

/-- Silverman's duplication identity (Appendix C.18, Proposition 18.1(iii)),
written with a multiplicative absolute value instead of its negative logarithm. -/
theorem localNeronHeight_double_affine (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [W.IsElliptic] [DecidableEq K] {x y : K} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some x y h ≠ 0) :
    localNeronHeight v W ⟨(2 : ℕ) • Affine.Point.some x y h, h₂⟩ =
      4 * localNeronHeight v W ⟨Affine.Point.some x y h, by simp⟩ -
        Real.log (v (2 * y + W.a₁ * x + W.a₃)) + Real.log (v W.Δ) / 4 := by
  let P : W.toAffine.Point := Affine.Point.some x y h
  obtain ⟨a, ha, hδ⟩ := duplicationLift_eq_smul_xRep P
  have hr := xRep_snd_of_ne_zero h₂
  have hA' := congrFun hδ (1 : Fin 2)
  rw [duplicationLift_eq] at hA'
  have hA : (2 * y + W.a₁ * x + W.a₃) ^ 2 = a := by
    rw [← Affine.den_duplication_eq h.1]
    simpa [P, hr] using hA'
  have hd := deltaLog_eq_logDuplicationRatio v W P
  rw [deltaLog, hδ, logRadius_smul v ha ((2 : ℕ) • P).xRep_ne_zero, ← hA, v.map_pow, Real.log_pow] at hd
  norm_num at hd
  change localNeronHeight v W ⟨(2 : ℕ) • P, h₂⟩ =
    4 * localNeronHeight v W ⟨P, by simp [P]⟩ -
      Real.log (v (2 * y + W.a₁ * x + W.a₃)) + Real.log (v W.Δ) / 4
  simp only [localNeronHeight, localHeight_eq_series]
  rw [localTateSeries_sum_double v W P]
  linarith only [hd]


open TruthMines.Core.NumberTheory.Arith in
/-- The degree-normalized global height is the sum of the model-independent
local Néron heights (Silverman, Appendix C.18, Theorem 18.2). -/
theorem numberFieldNeronTateHeight_eq_sum_localNeronHeight [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) :
    numberFieldNeronTateHeight W P.val / (Module.finrank ℚ K : ℝ) =
      ∑ᶠ v : Place K, v.weight * localNeronHeight v.abv W P := by
  rw [numberFieldNeronTateHeight_div_degree_eq_sum_places]
  have h₁ : (fun v : Place K ↦
      v.weight * localNumberFieldNeronTateHeight v.abv W P.val).HasFiniteSupport :=
    (hasFiniteSupport_localNumberFieldNeronTateHeight_places P.val).subset
      (fun v hv hz ↦ hv (by simp [hz]))
  have h₂ : (fun v : Place K ↦ v.weight * (Real.log (v.abv W.Δ) / 12)).HasFiniteSupport :=
    (Place.hasFiniteSupport_log W.Δ).subset (fun v hv hz ↦ hv (by simp [hz]))
  have h₀ : (∑ᶠ v : Place K, v.weight * (Real.log (v.abv W.Δ) / 12)) = 0 := calc
    _ = (∑ᶠ v : Place K, v.weight * Real.log (v.abv W.Δ)) / 12 := by
      simp only [div_eq_mul_inv, finsum_mul, mul_assoc]
    _ = 0 := by simp [Place.product_formula]
  simp only [localNeronHeight, mul_sub]
  rw [finsum_sub_distrib h₁ h₂, h₀, sub_zero]

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
