module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RealPart
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.MangoldtPositivity
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.NumberTheory.LSeries.Deriv

/-!
# High derivatives of the actual Dirichlet logarithmic derivative

The analytic remainder of the disc partial-fraction expansion gives geometric decay of
the normalized high derivatives. The principal pole is retained with its exact sign;
the same normalized derivative is the actual logarithmically weighted Dirichlet series.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Metric Set Filter
open scoped BigOperators Topology Classical LSeries.notation

/-- The right-line evaluation point for zero detection. -/
noncomputable def densityEvaluationPoint (η t : ℝ) : ℂ := ((1+η:ℝ):ℂ)+I*(t:ℂ)

@[simp] theorem densityEvaluationPoint_re (η t : ℝ) :
    (densityEvaluationPoint η t).re = 1+η := by simp [densityEvaluationPoint,Complex.mul_re]

@[simp] theorem densityEvaluationPoint_im (η t : ℝ) :
    (densityEvaluationPoint η t).im = t := by simp [densityEvaluationPoint,Complex.mul_im]

/-- Normalization that turns the kth derivative of a simple pole into a (k+1)st power. -/
noncomputable def densityDerivativeScale (η : ℝ) (k : ℕ) : ℂ :=
  (η:ℂ)^(k+1)/(k.factorial:ℂ)*(-1)^k

/-- The normalized kth derivative of the ordinary (not pole-removed) logarithmic derivative. -/
noncomputable def densityLogDerivative {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (η t : ℝ) (k : ℕ) : ℂ :=
  densityDerivativeScale η k * iteratedDeriv k (logDeriv (LFunction χ)) (densityEvaluationPoint η t)

private theorem normalizedPoleDeriv (η : ℝ) (k : ℕ) (a s w : ℂ) :
    densityDerivativeScale η k * iteratedDeriv k (fun z : ℂ => a/(z-w)) s =
      a*((η:ℂ)/(s-w))^(k+1) := by
  have hfun : (fun z : ℂ => a/(z-w)) = (fun z => a*(z-w)⁻¹) := by funext z; rw [div_eq_mul_inv]
  rw [hfun,iteratedDeriv_const_mul_field]
  have h := congrFun (iter_deriv_inv_linear_sub k (1:ℂ) w) s
  simp only [one_mul,one_pow,mul_one] at h
  rw [← iteratedDeriv_eq_iterate] at h
  rw [h,densityDerivativeScale,show (-1-(k:ℤ))=-((k+1:ℕ):ℤ) by push_cast; ring,
    zpow_neg,zpow_natCast,div_pow]
  have hfac : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hsign : (-1:ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = a*((η:ℂ)^(k+1)/(s-w)^(k+1))*
        ((-1:ℂ)^k*(-1)^k)*((k.factorial:ℂ)⁻¹*(k.factorial:ℂ)) := by ring
    _ = _ := by rw [hsign,inv_mul_cancel₀ hfac,mul_one,mul_one]

/-- The differentiated right-disc expansion with the exact principal pole correction.
The constant is independent of the conductor, the ordinate, the scale and the order. -/
theorem density_logDeriv_disk_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
      (η t : ℝ), 0 < η → η ≤ 1/2 → ∀ k : ℕ,
      ‖densityLogDerivative χ η t k -
        (∑ w ∈ dirichletRightDiskZeros χ t,
          (analyticOrderNatAt (poleFreeLFunction χ) w:ℂ)*
            ((η:ℂ)/(densityEvaluationPoint η t-w))^(k+1)) +
        (if χ = 1 then ((η:ℂ)/(densityEvaluationPoint η t-1))^(k+1) else 0)‖ ≤
          C*Real.log ((N:ℝ)*(|t|+2))*η*(4*η)^k := by
  classical
  let d := Real.log (30/29:ℝ)
  have hd : 0 < d := Real.log_pos (by norm_num)
  let C := 12*224*(1+Real.log 14/d)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N _ χ η t hη hη' k
  let s := densityEvaluationPoint η t
  let c := dirichletZeroCenter t
  let f := poleFreeLFunction χ
  let S := dirichletRightDiskZeros χ t
  let m := analyticOrderNatAt f
  let lg := Real.log ((N:ℝ)*(|t|+2))
  let B := dirichletWindowLog N t
  have hs : 1 < s.re := by simp [s]; linarith
  have hsc : ‖s-c‖ ≤ 1 := by
    have he : s-c = ((η-1:ℝ):ℂ) := by
      apply Complex.ext
      · simp [s,c,densityEvaluationPoint,dirichletZeroCenter]; ring
      · simp [s,c,densityEvaluationPoint,dirichletZeroCenter]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : η-1 ≤ 0)]
    linarith
  have hfc : f c ≠ 0 := poleFreeLFunction_ne_zero_of_one_le_re χ (by simp [c])
  have hmem (w : ℂ) : w ∈ S ↔ w ∈ closedBall c (7/4) ∧ f w = 0 :=
    mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) hfc
  have hβ (w : ℂ) (hw : w ∈ S) : w.re < 1 := lt_of_not_ge fun h =>
    (poleFreeLFunction_ne_zero_of_one_le_re χ h) ((hmem w).mp hw).2
  have hsw (w : ℂ) (hw : w ∈ S) : s-w ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have := hβ w hw
    rw [← he] at this
    linarith)
  have hs1 : s-1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h,Complex.one_re] at hs; linarith)
  obtain ⟨R,hRa,hRb,hReq,hMass⟩ := poleFree_disc_analytic_remainder_right χ t
  change AnalyticOnNhd ℂ R (ball c (7/4)) at hRa
  change (∀ z, ‖z-c‖ ≤ 3/2 → ‖R z‖ ≤
    224*(B+(∑ w ∈ S,(m w:ℝ))*Real.log 14)) at hRb
  change (∀ z ∈ ball c (7/4), f z ≠ 0 → logDeriv f z =
    R z + ∑ w ∈ S,(m w:ℂ)/(z-w)) at hReq
  change (∑ w ∈ S,(m w:ℝ)) ≤ B/d at hMass
  have hRbound (z : ℂ) (hz : ‖z-c‖ ≤ 3/2) : ‖R z‖ ≤ C*lg := by
    calc
      _ ≤ 224*(B+(B/d)*Real.log 14) := (hRb z hz).trans (by gcongr)
      _ = 224*(1+Real.log 14/d)*B := by ring
      _ ≤ 224*(1+Real.log 14/d)*(12*lg) := mul_le_mul_of_nonneg_left (dirichletWindowLog_le_log t) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hball (z : ℂ) (hz : z ∈ closedBall s (1/4)) : z ∈ ball c (7/4) :=
    mem_ball_iff_norm.mpr (by linarith [norm_sub_le_norm_sub_add_norm_sub z s c,mem_closedBall_iff_norm.mp hz])
  have hRdiff : DiffContOnCl ℂ R (ball s (1/4)) := by
    apply DiffContOnCl.mk_ball
    · intro z hz
      exact (hRa z (hball z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
    · intro z hz
      exact (hRa z (hball z hz)).continuousAt.continuousWithinAt
  have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0:ℝ)<1/4) hRdiff (fun z hz => hRbound z (by
      linarith [norm_sub_le_norm_sub_add_norm_sub z s c,mem_sphere_iff_norm.mp hz]))
  let P : ℂ → ℂ := fun z => ∑ w ∈ S,(m w:ℂ)/(z-w)
  let D : ℂ → ℂ := fun z => if χ=1 then (z-1)⁻¹ else 0
  have hPole (w : ℂ) (hw : w ∈ S) : ContDiffAt ℂ k (fun z : ℂ => (m w:ℂ)/(z-w)) s :=
    contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (hsw w hw)
  have hP : ContDiffAt ℂ k P s := by
    dsimp [P]
    convert ContDiffAt.sum (s := S) hPole using 1
  have hD : ContDiffAt ℂ k D s := by
    by_cases hχ : χ=1
    · have hi : ContDiffAt ℂ k (fun z : ℂ => (z-1)⁻¹) s := by
        have ha : AnalyticAt ℂ (fun z : ℂ => z-1) s := by fun_prop
        exact (ha.inv hs1).contDiffAt
      simpa [D,hχ] using hi
    · simp [D,hχ,contDiffAt_const]
  have hRs : ContDiffAt ℂ k R s := (hRa s (mem_ball_iff_norm.mpr (by linarith))).contDiffAt
  have hEq : logDeriv (LFunction χ) =ᶠ[𝓝 s] fun z => R z+P z-D z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr (by linarith) : s ∈ ball c (7/4)),
      (isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz hz'
    have he := hReq z hz (poleFreeLFunction_ne_zero_of_one_le_re χ hz'.le)
    rw [logDeriv_poleFree_eq χ hz'] at he
    exact (eq_sub_iff_add_eq).mpr (by simpa [P,D] using he)
  have hDeriv := hEq.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_sub (hRs.add hP) hD,iteratedDeriv_fun_add hRs hP] at hDeriv
  let scale := densityDerivativeScale η k
  have hPscale : scale*iteratedDeriv k P s =
      ∑ w ∈ S,(m w:ℂ)*((η:ℂ)/(s-w))^(k+1) := by
    dsimp [P]
    rw [iteratedDeriv_fun_sum hPole,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    exact normalizedPoleDeriv η k _ _ _
  have hDscale : scale*iteratedDeriv k D s =
      if χ=1 then ((η:ℂ)/(s-1))^(k+1) else 0 := by
    by_cases hχ : χ=1
    · simp only [D,hχ,ite_true]
      simpa [scale,one_div] using normalizedPoleDeriv η k 1 s 1
    · simp [D,hχ]
  change ‖scale*iteratedDeriv k (logDeriv (LFunction χ)) s -
    (∑ w ∈ S,(m w:ℂ)*((η:ℂ)/(s-w))^(k+1))+
    (if χ=1 then ((η:ℂ)/(s-1))^(k+1) else 0)‖ ≤ _
  rw [hDeriv,← hPscale,← hDscale]
  have he : scale*(iteratedDeriv k R s + iteratedDeriv k P s-iteratedDeriv k D s)-
      scale*iteratedDeriv k P s+scale*iteratedDeriv k D s = scale*iteratedDeriv k R s := by ring
  rw [he,norm_mul]
  have hscale : ‖scale‖ = η^(k+1)/(k.factorial:ℝ) := by
    simp [scale,densityDerivativeScale,norm_pow,abs_of_pos hη]
  rw [hscale]
  calc
    _ ≤ (η^(k+1)/(k.factorial:ℝ))*((k.factorial:ℝ)*(C*lg)/(1/4:ℝ)^k) :=
      mul_le_mul_of_nonneg_left hCauchy (by positivity)
    _ = _ := by
      rw [pow_succ,mul_pow,div_pow]
      have hk : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp
      ring

/-- The normalized ordinary derivative equals the negative of the actual high-moment
Dirichlet series, not a proxy Dirichlet polynomial. -/
theorem density_logDerivative_eq_LSeries {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (η t : ℝ) (hη : 0 < η) (k : ℕ) :
    densityLogDerivative χ η t k =
      -((η:ℂ)^(k+1)/(k.factorial:ℂ) *
        LSeries (LSeries.logMul^[k] (↗χ * ↗ArithmeticFunction.vonMangoldt)) (densityEvaluationPoint η t)) := by
  let s := densityEvaluationPoint η t
  let a : ℕ → ℂ := ↗χ * ↗ArithmeticFunction.vonMangoldt
  have hs : 1 < s.re := by simp [s]; linarith
  have hA : LSeries.abscissaOfAbsConv a ≤ (1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun z hz => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz)
  have hEq : logDeriv (LFunction χ) =ᶠ[𝓝 s] fun z => -LSeries a z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    rw [logDeriv_eq_series χ hz, neg_neg]
  have hDeriv := hEq.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_neg,LSeries_iteratedDeriv k (hA.trans_lt (by exact_mod_cast hs))] at hDeriv
  change densityDerivativeScale η k * iteratedDeriv k (logDeriv (LFunction χ)) s = _
  rw [hDeriv,densityDerivativeScale]
  have hsign : (-1:ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  rw [show (η:ℂ)^(k+1)/(k.factorial:ℂ)*(-1)^k * (-((-1)^k*LSeries (LSeries.logMul^[k] a) s)) =
    -((η:ℂ)^(k+1)/(k.factorial:ℂ)*LSeries (LSeries.logMul^[k] a) s) by
      linear_combination -((η:ℂ)^(k+1)/(k.factorial:ℂ))*LSeries (LSeries.logMul^[k] a) s*hsign]

end TruthMines.Core.NumberTheory.Analytic
