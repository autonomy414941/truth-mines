module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Bessel ratios in the SU(2) Wilson character expansion

The integer-order modified Bessel function of the first kind is normalized by
the cosine integral [DLMF 10.32.3](https://dlmf.nist.gov/10.32.E3).
Its adjacent ratios are means of the same cosine variable under the positive
tilted angular densities. Differentiating a mean gives a positive variance.
Integration by parts recovers the three-term and continued-fraction recurrences
([DLMF 10.29.1](https://dlmf.nist.gov/10.29.E1),
[10.33.1](https://dlmf.nist.gov/10.33.E1)).
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

def angularWeight (n : ℕ) (β θ : ℝ) : ℝ :=
  Real.exp (β * Real.cos θ) * Real.sin θ ^ (2 * n)

def angularMoment (n k : ℕ) (β : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, angularWeight n β θ * Real.cos θ ^ k

def modifiedBesselI (n : ℕ) (β : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ)) / Real.pi

theorem continuous_angularWeight (n : ℕ) (β : ℝ) :
    Continuous (angularWeight n β) := by
  unfold angularWeight
  fun_prop

theorem angularWeight_nonneg (n : ℕ) (β θ : ℝ) : 0 ≤ angularWeight n β θ := by
  rw [angularWeight, pow_mul]
  positivity

theorem hasDerivAt_angularMoment (n k : ℕ) (β : ℝ) :
    HasDerivAt (angularMoment n k) (angularMoment n (k + 1) β) β := by
  let w (θ : ℝ) := Real.sin θ ^ (2 * n) * Real.cos θ ^ k
  have hw_cont : Continuous w := by dsimp [w]; fun_prop
  have hw_abs (θ : ℝ) : |w θ| ≤ 1 := by
    dsimp [w]
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))).trans
        (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
  let F (t θ : ℝ) := Real.exp (t * Real.cos θ) * w θ
  let F' (t θ : ℝ) := Real.exp (t * Real.cos θ) * w θ * Real.cos θ
  have hF (t : ℝ) : Continuous (F t) := by dsimp [F]; fun_prop
  have hF' (t : ℝ) : Continuous (F' t) := by dsimp [F']; fun_prop
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (F := F) (F' := F') (x₀ := β) (s := Metric.ball β 1)
    (bound := fun _ : ℝ => Real.exp (|β| + 1))
    (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF β).intervalIntegrable _ _) ((hF' β).aestronglyMeasurable)
    (Eventually.of_forall fun θ _ t ht => by
      have hball : |t - β| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
      have ht_abs : |t| ≤ |β| + 1 := by
        have hh := abs_add_le (t - β) β
        rw [sub_add_cancel] at hh
        linarith
      have htc : t * Real.cos θ ≤ |t| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg t)
      have he := Real.exp_le_exp.mpr (htc.trans ht_abs)
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ (Real.exp (|β| + 1) * 1) * 1 :=
          mul_le_mul (mul_le_mul he (hw_abs θ) (abs_nonneg _) (Real.exp_nonneg _))
            (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ t _ => by
      dsimp only [F, F']
      convert (((hasDerivAt_id' t).mul_const (Real.cos θ)).exp.mul_const (w θ)) using 1; ring)
  have hF_eq : (fun t => ∫ θ in (0 : ℝ)..Real.pi, F t θ) = angularMoment n k := by
    funext t
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    dsimp [F, w, angularWeight]
    ring
  have hF'_eq : (∫ θ in (0 : ℝ)..Real.pi, F' β θ) = angularMoment n (k + 1) β := by
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    dsimp [F', w, angularWeight]
    rw [pow_succ]
    ring
  have h := hd.2
  rwa [hF_eq, hF'_eq] at h

theorem angularMoment_first_recurrence (n : ℕ) (β : ℝ) :
    (2 * (n : ℝ) + 1) * angularMoment n 1 β = β * angularMoment (n + 1) 0 β := by
  let Φ (θ : ℝ) := Real.exp (β * Real.cos θ) * Real.sin θ ^ (2 * n + 1)
  let A (θ : ℝ) := (2 * (n : ℝ) + 1) * (angularWeight n β θ * Real.cos θ ^ (1 : ℕ))
  let B (θ : ℝ) := β * (angularWeight (n + 1) β θ * Real.cos θ ^ (0 : ℕ))
  have hA : Continuous A := by unfold A; exact continuous_const.mul ((continuous_angularWeight n β).mul (Real.continuous_cos.pow _))
  have hB : Continuous B := by unfold B; exact continuous_const.mul ((continuous_angularWeight (n + 1) β).mul (Real.continuous_cos.pow _))
  have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt Φ (A θ - B θ) θ := by
    intro θ _
    dsimp only [Φ, A, B, angularWeight]
    have he := ((Real.hasDerivAt_cos θ).const_mul β).exp
    have hs := (Real.hasDerivAt_sin θ).pow (2 * n + 1)
    convert he.mul hs using 1 <;>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        pow_zero, mul_one, Nat.mul_succ, pow_succ, Pi.pow_apply]; ring
  have hzero : (∫ θ in (0 : ℝ)..Real.pi, A θ - B θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hA.sub hB).intervalIntegrable _ _)]
    simp [Φ, Real.sin_pi]
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at hzero
  have hAB := sub_eq_zero.mp hzero
  simpa only [A, B, angularMoment, intervalIntegral.integral_const_mul] using hAB

theorem continuous_momentIntegrand (n k : ℕ) (β : ℝ) :
    Continuous (fun θ : ℝ => angularWeight n β θ * Real.cos θ ^ k) :=
  (continuous_angularWeight n β).mul (Real.continuous_cos.pow k)

theorem angularMoment_zero_pos (n : ℕ) (β : ℝ) : 0 < angularMoment n 0 β := by
  apply intervalIntegral.integral_pos Real.pi_pos (continuous_momentIntegrand n 0 β).continuousOn
  · intro θ _
    simpa only [pow_zero, mul_one] using angularWeight_nonneg n β θ
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp [angularWeight, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem angularMoment_first_lt_zeroth (n : ℕ) (β : ℝ) :
    angularMoment n 1 β < angularMoment n 0 β := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos (continuous_momentIntegrand n 1 β).continuousOn (continuous_momentIntegrand n 0 β).continuousOn
  · intro θ _
    simpa only [pow_one, pow_zero, mul_one] using
      mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (angularWeight_nonneg n β θ)
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp [angularWeight, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem angularMoment_sq_add_succ (n : ℕ) (β : ℝ) :
    angularMoment n 2 β + angularMoment (n + 1) 0 β = angularMoment n 0 β := by
  unfold angularMoment
  rw [← intervalIntegral.integral_add
    ((continuous_momentIntegrand n 2 β).intervalIntegrable _ _)
    ((continuous_momentIntegrand (n + 1) 0 β).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [angularWeight, pow_zero, mul_one, Nat.mul_succ, pow_add]
  calc
    _ = (Real.exp (β * Real.cos θ) * Real.sin θ ^ (2*n)) *
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem angularMoment_second_recurrence (n : ℕ) (β : ℝ) :
    (2 * (n : ℝ) + 1) * angularMoment n 0 β =
      (2 * ((n + 1 : ℕ) : ℝ)) * angularMoment (n + 1) 0 β + β * angularMoment (n + 1) 1 β := by
  have dhL := (hasDerivAt_angularMoment n 1 β).const_mul (2 * (n : ℝ) + 1)
  have dhR := (hasDerivAt_id' β).mul (hasDerivAt_angularMoment (n + 1) 0 β)
  have e : (fun x : ℝ => (2 * (n : ℝ) + 1) * angularMoment n 1 x) =
      fun x => x * angularMoment (n + 1) 0 x :=
    funext (angularMoment_first_recurrence n)
  rw [e] at dhL
  have de := dhL.unique dhR
  change (2 * (n : ℝ) + 1) * angularMoment n 2 β =
    1 * angularMoment (n + 1) 0 β + β * angularMoment (n + 1) 1 β at de
  push_cast
  rw [← angularMoment_sq_add_succ n β, mul_add, de]
  ring

def adjacentRatio (n : ℕ) (β : ℝ) : ℝ :=
  angularMoment n 1 β / angularMoment n 0 β

theorem adjacentRatio_pos (n : ℕ) {β : ℝ} (hb : 0 < β) : 0 < adjacentRatio n β := by
  unfold adjacentRatio
  refine div_pos ?_ (angularMoment_zero_pos n β)
  apply (mul_pos_iff_of_pos_left (show 0 < 2 * (n : ℝ) + 1 by positivity)).mp
  rw [angularMoment_first_recurrence]
  exact mul_pos hb (angularMoment_zero_pos (n+1) β)

theorem adjacentRatio_lt_one (n : ℕ) (β : ℝ) : adjacentRatio n β < 1 :=
  (div_lt_one (angularMoment_zero_pos n β)).mpr (angularMoment_first_lt_zeroth n β)

theorem adjacentRatio_eq_cf (n : ℕ) {β : ℝ} :
    adjacentRatio n β = β / (2 * ((n + 1 : ℕ) : ℝ) + β * adjacentRatio (n + 1) β) := by
  have hn : 0 < 2 * (n : ℝ) + 1 := by positivity
  have h0 := angularMoment_zero_pos n β
  have h1 := angularMoment_zero_pos (n+1) β
  have e := angularMoment_second_recurrence n β
  have he : 2 * ((n + 1 : ℕ) : ℝ) + β * adjacentRatio (n+1) β =
      ((2 * (n : ℝ) + 1) * angularMoment n 0 β) / angularMoment (n+1) 0 β := by
    rw [e]
    unfold adjacentRatio
    field_simp
  have hd : 0 < 2 * ((n + 1 : ℕ) : ℝ) + β * adjacentRatio (n+1) β := by
    rw [he]
    positivity
  apply (eq_div_iff hd.ne').mpr
  rw [he]
  calc
    _ = ((2 * (n : ℝ) + 1) * angularMoment n 1 β) / angularMoment (n+1) 0 β := by
      unfold adjacentRatio
      field_simp
    _ = β := by rw [angularMoment_first_recurrence]; field_simp


theorem angularMoment_variance_identity (n : ℕ) (β c : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, angularWeight n β θ * (Real.cos θ - c)^2) =
      angularMoment n 2 β - (2*c) * angularMoment n 1 β + c^2 * angularMoment n 0 β := by
  let a (θ : ℝ) := angularWeight n β θ * Real.cos θ ^ (2 : ℕ)
  let b (θ : ℝ) := (2*c) * (angularWeight n β θ * Real.cos θ ^ (1 : ℕ))
  let d (θ : ℝ) := c^2 * (angularWeight n β θ * Real.cos θ ^ (0 : ℕ))
  have ha : Continuous a := continuous_momentIntegrand n 2 β
  have hb : Continuous b := (continuous_momentIntegrand n 1 β).const_mul _
  have hd : Continuous d := (continuous_momentIntegrand n 0 β).const_mul _
  have h : (∫ θ in (0 : ℝ)..Real.pi, angularWeight n β θ * (Real.cos θ - c)^2) =
      ∫ θ in (0 : ℝ)..Real.pi, a θ - b θ + d θ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [a,b,d,pow_one,pow_zero,mul_one]
    ring
  rw [h]
  change (∫ θ in (0 : ℝ)..Real.pi, (a - b) θ + d θ) = _
  rw [intervalIntegral.integral_add ((ha.sub hb).intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  simp only [a,b,d, angularMoment, intervalIntegral.integral_const_mul]

theorem adjacentRatio_strictMono (n : ℕ) : StrictMonoOn (adjacentRatio n) (Ioi (0 : ℝ)) := by
  have hdiff (β : ℝ) := (hasDerivAt_angularMoment n 1 β).div (hasDerivAt_angularMoment n 0 β)
    (angularMoment_zero_pos n β).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    ((continuous_iff_continuousAt.mpr fun β => (hdiff β).continuousAt).continuousOn)
  intro β hβ
  have hb : 0 < β := mem_Ioi.mp (interior_subset hβ)
  let s := adjacentRatio n β
  have hs : 0 < s := adjacentRatio_pos n hb
  have hp : 0 < ∫ θ in (0 : ℝ)..Real.pi, angularWeight n β θ * (Real.cos θ - s)^2 := by
    have hc : Continuous (fun θ => angularWeight n β θ * (Real.cos θ - s)^2) :=
      (continuous_angularWeight n β).mul ((Real.continuous_cos.sub continuous_const).pow 2)
    apply intervalIntegral.integral_pos Real.pi_pos hc.continuousOn
    · exact fun θ _ => mul_nonneg (angularWeight_nonneg n β θ) (sq_nonneg _)
    · refine ⟨Real.pi/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      simpa [angularWeight, Real.sin_pi_div_two, Real.cos_pi_div_two] using (sq_pos_of_pos hs)
  have hv := angularMoment_variance_identity n β s
  have hm0 := angularMoment_zero_pos n β
  have he : ((angularMoment n 2 β) * (angularMoment n 0 β) - (angularMoment n 1 β)^2) /
      angularMoment n 0 β =
       angularMoment n 2 β - (2*s) * angularMoment n 1 β + s^2 * angularMoment n 0 β := by
    dsimp [s, adjacentRatio]
    field_simp
    ring
  have hwn : 0 < angularMoment n 2 β * angularMoment n 0 β - (angularMoment n 1 β)^2 :=
    (div_pos_iff_of_pos_right hm0).mp (by rwa [he, ← hv])
  rw [(hdiff β).deriv]
  exact div_pos (by simpa only [pow_two] using hwn) (sq_pos_of_pos hm0)

theorem modifiedBesselI_zero_eq_moment (β : ℝ) :
    modifiedBesselI 0 β = angularMoment 0 0 β / Real.pi := by
  simp [modifiedBesselI, angularMoment, angularWeight]

theorem modifiedBesselI_one_eq_moment (β : ℝ) :
    modifiedBesselI 1 β = angularMoment 0 1 β / Real.pi := by
  simp [modifiedBesselI, angularMoment, angularWeight]

theorem modifiedBesselI_three_term (n : ℕ) (β : ℝ) :
    β * (modifiedBesselI n β - modifiedBesselI (n+2) β) =
      2 * ((n+1 : ℕ) : ℝ) * modifiedBesselI (n+1) β := by
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  let c (j : ℕ) (θ : ℝ) := Real.exp (β * Real.cos θ) * Real.cos ((j : ℝ) * θ)
  let b (θ : ℝ) := Real.exp (β * Real.cos θ) * Real.sin (k*θ) * Real.sin θ
  have hC (j) : Continuous (c j) := by dsimp [c]; fun_prop
  have hB : Continuous b := by dsimp [b]; fun_prop
  let Φ (θ : ℝ) := Real.exp (β * Real.cos θ) * Real.sin (k * θ)
  have hder : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt Φ (k * c (n+1) θ - β * b θ) θ := by
    intro θ _
    have he := ((Real.hasDerivAt_cos θ).const_mul β).exp
    have hs : HasDerivAt (fun x : ℝ => Real.sin (k*x)) (Real.cos (k*θ)*k) θ := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin (k*θ)).comp θ ((hasDerivAt_id' θ).const_mul k)
    have hval : k * c (n+1) θ - β * b θ =
        Real.exp (β * Real.cos θ) * (β * -Real.sin θ) * Real.sin (k*θ) +
          Real.exp (β * Real.cos θ) * (Real.cos (k*θ)*k) := by
      dsimp only [c, b]
      ring
    rw [hval]
    exact he.mul hs
  have hcont : Continuous (fun θ => k * c (n+1) θ - β * b θ) :=
    ((hC _).const_mul _).sub (hB.const_mul _)
  have hz : (∫ θ in (0 : ℝ)..Real.pi, k*c (n+1) θ - β*b θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
    have hk : Real.sin (k * Real.pi) = 0 := Real.sin_nat_mul_pi (n+1)
    simp [Φ, hk]
  have hz' : k * (∫ θ in (0 : ℝ)..Real.pi, c (n+1) θ) =
      β * (∫ θ in (0 : ℝ)..Real.pi, b θ) := by
    rw [intervalIntegral.integral_sub ((hC _).const_mul _ |>.intervalIntegrable _ _)
      (hB.const_mul _ |>.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hz
    exact sub_eq_zero.mp hz
  have htrig : (∫ θ in (0 : ℝ)..Real.pi, c n θ - c (n+2) θ) =
      2 * (∫ θ in (0 : ℝ)..Real.pi, b θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have ha : (n : ℝ)*θ = k*θ-θ := by dsimp [k]; push_cast; ring
    have hc : ((n+2 : ℕ):ℝ)*θ = k*θ+θ := by dsimp [k]; push_cast; ring
    dsimp [c,b]
    rw [ha,hc,Real.cos_sub,Real.cos_add]
    ring
  change β * ((∫ θ in (0 : ℝ)..Real.pi, c n θ) / Real.pi -
    (∫ θ in (0 : ℝ)..Real.pi, c (n+2) θ) / Real.pi) =
      2*k*((∫ θ in (0 : ℝ)..Real.pi, c (n+1) θ) / Real.pi)
  rw [← sub_div, ← intervalIntegral.integral_sub ((hC _).intervalIntegrable _ _)
    ((hC _).intervalIntegrable _ _), htrig]
  field_simp [Real.pi_ne_zero]
  nlinarith [hz']

theorem modifiedBesselI_succ_eq_adjacent (n : ℕ) {β : ℝ} (hb : 0 < β) :
    modifiedBesselI (n+1) β = adjacentRatio n β * modifiedBesselI n β := by
  induction n with
  | zero =>
    rw [modifiedBesselI_one_eq_moment, modifiedBesselI_zero_eq_moment, adjacentRatio]
    field_simp [(angularMoment_zero_pos 0 β).ne', Real.pi_ne_zero]
  | succ n ih =>
    have hh : 0 < 2 * ((n + 1 : ℕ) : ℝ) + β * adjacentRatio (n+1) β := by
      calc 0 < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
           _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hb.le (adjacentRatio_pos (n+1) hb).le)
    have hr := (eq_div_iff hh.ne').mp (adjacentRatio_eq_cf n)
    have hc := modifiedBesselI_three_term n β
    have e : β * modifiedBesselI n β =
        (2 * ((n+1 : ℕ) : ℝ) + β * adjacentRatio (n+1) β) * modifiedBesselI (n+1) β := by
      calc
        _ = (adjacentRatio n β * (2 * ((n+1 : ℕ) : ℝ) + β * adjacentRatio (n+1) β)) *
              modifiedBesselI n β := congrArg (fun t : ℝ => t * modifiedBesselI n β) hr.symm
        _ = (2 * ((n+1 : ℕ) : ℝ) + β * adjacentRatio (n+1) β) *
              (adjacentRatio n β * modifiedBesselI n β) := by ring
        _ = _ := by rw [← ih]
    apply mul_left_cancel₀ hb.ne'
    nlinarith only [hc,e]

theorem modifiedBesselI_pos (n : ℕ) {β : ℝ} (hb : 0 < β) :
    0 < modifiedBesselI n β := by
  induction n with
  | zero =>
    rw [modifiedBesselI_zero_eq_moment]
    exact div_pos (angularMoment_zero_pos 0 β) Real.pi_pos
  | succ n ih =>
    rw [modifiedBesselI_succ_eq_adjacent n hb]
    exact mul_pos (adjacentRatio_pos n hb) ih

def normalizedRatio (m : ℕ) (β : ℝ) : ℝ :=
  ∏ k ∈ Finset.range m, adjacentRatio (k+1) β

theorem normalizedRatio_eq_I (m : ℕ) {β : ℝ} (hb : 0 < β) :
    normalizedRatio m β = modifiedBesselI (m+1) β / modifiedBesselI 1 β := by
  induction m with
  | zero =>
    simp [normalizedRatio, (modifiedBesselI_pos 1 hb).ne']
  | succ m ih =>
    unfold normalizedRatio at *
    rw [Finset.prod_range_succ, ih, modifiedBesselI_succ_eq_adjacent (m+1) hb]
    ring

theorem normalizedRatio_pos (m : ℕ) {β : ℝ} (hb : 0 < β) :
    0 < normalizedRatio m β :=
  Finset.prod_pos fun k _ => adjacentRatio_pos (k+1) hb

theorem normalizedRatio_succ_lt (m : ℕ) {β : ℝ} (hb : 0 < β) :
    normalizedRatio (m+1) β < normalizedRatio m β := by
  rw [show normalizedRatio (m+1) β = normalizedRatio m β * adjacentRatio (m+1) β from Finset.prod_range_succ _ _]
  exact mul_lt_of_lt_one_right (normalizedRatio_pos m hb) (adjacentRatio_lt_one (m+1) β)

theorem normalizedRatio_strictMono (m : ℕ) (hm : 0 < m) :
    StrictMonoOn (normalizedRatio m) (Ioi (0 : ℝ)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  intro x hx y hy hxy
  have hle (j : ℕ) : normalizedRatio j x ≤ normalizedRatio j y := by
    induction j with
    | zero => simp [normalizedRatio]
    | succ j ih =>
      change (∏ i ∈ Finset.range (j+1), adjacentRatio (i+1) x) ≤ ∏ i ∈ Finset.range (j+1), adjacentRatio (i+1) y
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (adjacentRatio_strictMono (j+1) hx hy hxy).le
        (adjacentRatio_pos (j+1) hx).le (normalizedRatio_pos j hy).le
  have hlt := adjacentRatio_strictMono (k+1) hx hy hxy
  change (∏ j ∈ Finset.range (k+1), adjacentRatio (j+1) x) < ∏ j ∈ Finset.range (k+1), adjacentRatio (j+1) y
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  exact (mul_lt_mul_of_pos_left hlt (normalizedRatio_pos k hx)).trans_le
    (mul_le_mul_of_nonneg_right (hle k) (adjacentRatio_pos (k+1) hy).le)

/-- The spin-zero normalized coefficient is always one. -/
@[simp] theorem normalizedRatio_spin_zero (β : ℝ) : normalizedRatio 0 β = 1 := by
  simp [normalizedRatio]

@[simp] theorem adjacentRatio_beta_zero (n : ℕ) : adjacentRatio n 0 = 0 := by
  rw [adjacentRatio_eq_cf n]
  exact zero_div _

theorem adjacentRatio_nonneg (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ adjacentRatio n β := by
  rcases hβ.eq_or_lt with rfl | h
  · simp
  · exact (adjacentRatio_pos n h).le

theorem normalizedRatio_beta_zero {m : ℕ} (hm : m ≠ 0) :
    normalizedRatio m 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp [normalizedRatio]

theorem normalizedRatio_monoOn_nonneg (m : ℕ) :
    MonotoneOn (normalizedRatio m) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  obtain rfl | hm := eq_or_ne m 0
  · simp
  obtain rfl | hlt := hxy.eq_or_lt
  · rfl
  rcases (show 0 ≤ x from hx).eq_or_lt with he | hpos
  · rw [← he, normalizedRatio_beta_zero hm]
    exact (normalizedRatio_pos m (he.trans_lt hlt)).le
  · exact (normalizedRatio_strictMono m (Nat.pos_of_ne_zero hm) hpos
      (hpos.trans hlt) hlt).le


theorem adjacentRatio_monoOn_nonneg (n : ℕ) :
    MonotoneOn (adjacentRatio n) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  obtain rfl | hlt := hxy.eq_or_lt
  · rfl
  rcases (show 0 ≤ x from hx).eq_or_lt with h | hpos
  · rw [← h, adjacentRatio_beta_zero]
    exact adjacentRatio_nonneg n hy
  · exact (adjacentRatio_strictMono n hpos (hpos.trans hlt) hlt).le

/-- Increasing the coupling by `δ` changes the adjacent ratio by at most
`δ / (2(n+1))`. This follows from monotonicity of the next denominator. -/
theorem adjacentRatio_increment_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    adjacentRatio n y - adjacentRatio n x ≤ (y-x) / (2 * ((n+1 : ℕ) : ℝ)) := by
  let a : ℝ := 2 * ((n+1 : ℕ) : ℝ)
  let dx := a + x * adjacentRatio (n+1) x
  let dy := a + y * adjacentRatio (n+1) y
  have ha : 0 < a := by dsimp [a]; positivity
  have hy := hx.trans hxy
  have hxn := adjacentRatio_nonneg (n+1) hx
  have hyn := adjacentRatio_nonneg (n+1) hy
  have hdx : 0 < dx := ha.trans_le (le_add_of_nonneg_right (mul_nonneg hx hxn))
  have hdy : a ≤ dy := le_add_of_nonneg_right (mul_nonneg hy hyn)
  have hdxy : dx ≤ dy := add_le_add (le_refl _)
    (mul_le_mul hxy (adjacentRatio_monoOn_nonneg (n+1) hx hy hxy) hxn hy)
  rw [adjacentRatio_eq_cf n (β := y), adjacentRatio_eq_cf n (β := x)]
  change y/dy - x/dx ≤ (y-x)/a
  calc
    _ ≤ y/dy - x/dy := sub_le_sub_left (div_le_div_of_nonneg_left hx hdx hdxy) _
    _ = (y-x)/dy := (sub_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) ha hdy

theorem normalizedRatio_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ normalizedRatio m x :=
  Finset.prod_nonneg fun k _ => adjacentRatio_nonneg (k+1) hx

theorem normalizedRatio_le_one (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    normalizedRatio m x ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show normalizedRatio (m+1) x = normalizedRatio m x * adjacentRatio (m+1) x
        from Finset.prod_range_succ _ _]
      exact (mul_le_of_le_one_right (normalizedRatio_nonneg m hx) (adjacentRatio_lt_one _ _).le).trans ih

/-- The variation of the normalized coefficient when the input coupling
is not exact. Unlike the depth error, this term need not vanish with depth. -/
theorem normalizedRatio_increment_le (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    normalizedRatio m y - normalizedRatio m x ≤ (m : ℝ) * (y-x) / 4 := by
  have hy := hx.trans hxy
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show normalizedRatio (m+1) y = normalizedRatio m y * adjacentRatio (m+1) y
        from Finset.prod_range_succ _ _,
        show normalizedRatio (m+1) x = normalizedRatio m x * adjacentRatio (m+1) x
        from Finset.prod_range_succ _ _]
      have hΔ := sub_nonneg.mpr (normalizedRatio_monoOn_nonneg m hx hy hxy)
      have hδ := sub_nonneg.mpr (adjacentRatio_monoOn_nonneg (m+1) hx hy hxy)
      have h4 : (4 : ℝ) ≤ 2 * (((m+1)+1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hb := (adjacentRatio_increment_le (m+1) hx hxy).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by norm_num) h4)
      calc
        _ = (normalizedRatio m y - normalizedRatio m x) * adjacentRatio (m+1) x +
            normalizedRatio m y * (adjacentRatio (m+1) y - adjacentRatio (m+1) x) := by ring
        _ ≤ (normalizedRatio m y - normalizedRatio m x) +
            (adjacentRatio (m+1) y - adjacentRatio (m+1) x) := add_le_add
          (mul_le_of_le_one_right hΔ (adjacentRatio_lt_one _ _).le)
          (mul_le_of_le_one_left hδ (normalizedRatio_le_one m hy))
        _ ≤ (m : ℝ) * (y-x) / 4 + (y-x) / 4 := add_le_add ih hb
        _ = _ := by push_cast; ring

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
