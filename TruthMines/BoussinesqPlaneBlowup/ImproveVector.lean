import TruthMines.BoussinesqPlaneBlowup.ImproveWeights
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-point problems along a curve in the plane

Let `T = (p, q)` be a curve in the plane and let `U = (u, v)` vanish at both ends of the time
interval. If `T · U'' - T'' · U - β v` and the cross product `T × U` are small relative to a weight,
then so is `U`. The component of `U` along `T`, divided by the length of `T`, solves a scalar
two-point problem.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup

/-- A curve `(p, q)` in the plane with two derivatives. All sizes are at most `M`, the curve stays
away from the origin, and the potential of the radial equation is at least `V`. -/
structure ImproveCurve (τ M : ℝ) (V p p1 p2 q q1 q2 β : ℝ → ℝ) : Prop where
  dp : ∀ t ∈ Icc 0 τ, HasDerivWithinAt p (p1 t) (Icc 0 τ) t
  dp1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt p1 (p2 t) (Icc 0 τ) t
  dq : ∀ t ∈ Icc 0 τ, HasDerivWithinAt q (q1 t) (Icc 0 τ) t
  dq1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt q1 (q2 t) (Icc 0 τ) t
  cp2 : ContinuousOn p2 (Icc 0 τ)
  cq2 : ContinuousOn q2 (Icc 0 τ)
  bp : ∀ t ∈ Icc 0 τ, |p t| ≤ M
  bp1 : ∀ t ∈ Icc 0 τ, |p1 t| ≤ M
  bp2 : ∀ t ∈ Icc 0 τ, |p2 t| ≤ M
  bq : ∀ t ∈ Icc 0 τ, |q t| ≤ M
  bq1 : ∀ t ∈ Icc 0 τ, |q1 t| ≤ M
  bq2 : ∀ t ∈ Icc 0 τ, |q2 t| ≤ M
  bβ : ∀ t ∈ Icc 0 τ, |β t| ≤ M
  low : ∀ t ∈ Icc 0 τ, 1 ≤ M * (p t ^ 2 + q t ^ 2)
  pot : ∀ t ∈ Ico 0 τ, V t * (p t ^ 2 + q t ^ 2) ≤ p t * p2 t + q t * q2 t + β t * q t

theorem improve_abs_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem improve_abs_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem improve_abs_sub {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub _ _).trans (add_le_add ha hb)

/-- A vector is controlled by its components along and across a curve. -/
theorem improve_recover {M p q x y A B : ℝ} (hp : |p| ≤ M) (hq : |q| ≤ M)
    (hm : 1 ≤ M * (p ^ 2 + q ^ 2)) (hA : |p * x + q * y| ≤ A) (hB : |p * y - q * x| ≤ B) :
    |x| ≤ M ^ 2 * (A + B) ∧ |y| ≤ M ^ 2 * (A + B) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hp
  have key : ∀ z, |(p ^ 2 + q ^ 2) * z| ≤ M * A + M * B → |z| ≤ M ^ 2 * (A + B) := fun z hz => by
    have h1 : |z| * 1 ≤ |z| * (M * (p ^ 2 + q ^ 2)) := by gcongr
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p ^ 2 + q ^ 2)] at hz
    calc |z| ≤ M * ((p ^ 2 + q ^ 2) * |z|) := by linarith
      _ ≤ M * (M * A + M * B) := by gcongr
      _ = _ := by ring
  constructor
  · refine key x ?_
    have e : (p ^ 2 + q ^ 2) * x = p * (p * x + q * y) - q * (p * y - q * x) := by ring
    rw [e]; exact improve_abs_sub (improve_abs_mul hp hA) (improve_abs_mul hq hB)
  · refine key y ?_
    have e : (p ^ 2 + q ^ 2) * y = q * (p * x + q * y) + p * (p * y - q * x) := by ring
    rw [e]; exact improve_abs_add (improve_abs_mul hq hA) (improve_abs_mul hp hB)

section Vector

variable {τ M Λ X : ℝ} {V w w1 w2 p p1 p2 q q1 q2 β u u1 u2 v v1 v2 ψ : ℝ → ℝ}

/-- The radial component `T · U / |T|` and its derivative. -/
theorem improve_radial (hτ1 : τ ≤ 1) (hτ : 0 < τ) (hM : 2 ≤ M) (hw : ImproveWeight τ Λ V w w1 w2)
    (hΛ : 1 ≤ Λ) (hΛM : Λ ≤ M) (hc : ImproveCurve τ M V p p1 p2 q q1 q2 β)
    (du : ∀ t ∈ Icc 0 τ, HasDerivWithinAt u (u1 t) (Icc 0 τ) t)
    (du1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt u1 (u2 t) (Icc 0 τ) t)
    (dv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt v (v1 t) (Icc 0 τ) t)
    (dv1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt v1 (v2 t) (Icc 0 τ) t)
    (cu2 : ContinuousOn u2 (Icc 0 τ)) (cv2 : ContinuousOn v2 (Icc 0 τ))
    (u0 : u 0 = 0) (uτ : u τ = 0) (v0 : v 0 = 0) (vτ : v τ = 0)
    (hψ : Continuous ψ) (ψ0 : ∀ t, 0 ≤ ψ t) (hX : ∫ t in (0 : ℝ)..τ, ψ t ≤ X)
    (h0 : ∀ t ∈ Icc 0 τ, |p t * v t - q t * u t| ≤ X * w t)
    (h1 : ∀ t ∈ Icc 0 τ, |(p1 t * v t + p t * v1 t) - (q1 t * u t + q t * u1 t)| ≤ X * w t)
    (hR : ∀ t ∈ Icc 0 τ,
      |p t * u2 t + q t * v2 t - p2 t * u t - q2 t * v t - β t * v t| ≤ ψ t * w t) :
    ∀ t ∈ Icc 0 τ, |p t * u t + q t * v t| ≤ 104 * M ^ 8 * (X * w t) ∧
      |p1 t * u t + p t * u1 t + q1 t * v t + q t * v1 t| ≤ 3796 * M ^ 14 * (X * w t) := by
  have hM0 : 0 < M := by linarith
  have hX0 : 0 ≤ X := (intervalIntegral.integral_nonneg hτ.le fun s _ => ψ0 s).trans hX
  have hpow : ∀ j k : ℕ, j ≤ k → M ^ j ≤ M ^ k := fun j k h => pow_le_pow_right₀ (by linarith) h
  set m : ℝ → ℝ := fun t => p t ^ 2 + q t ^ 2 with hm
  set μ : ℝ → ℝ := fun t => p t * p1 t + q t * q1 t with hμ
  set μ1 : ℝ → ℝ := fun t => p1 t ^ 2 + p t * p2 t + (q1 t ^ 2 + q t * q2 t) with hμ1
  set r : ℝ → ℝ := fun t => (√(m t))⁻¹ with hr
  set Y : ℝ → ℝ := fun t => p t * u t + q t * v t with hY
  set Y1 : ℝ → ℝ := fun t => p1 t * u t + p t * u1 t + q1 t * v t + q t * v1 t with hY1
  set Y2 : ℝ → ℝ := fun t => p2 t * u t + 2 * (p1 t * u1 t) + p t * u2 t + q2 t * v t +
    2 * (q1 t * v1 t) + q t * v2 t with hY2
  set V' : ℝ → ℝ := fun t => (β t * q t + p t * p2 t + q t * q2 t + p1 t ^ 2 + q1 t ^ 2 -
    μ t ^ 2 / m t) / m t with hV'
  have mpos : ∀ t ∈ Icc 0 τ, 0 < m t := fun t ht => by
    have h2 := hc.low t ht
    by_contra h3
    have h4 : M * m t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM0.le (not_lt.mp h3)
    exact absurd (h2.trans h4) (by norm_num)
  have minv : ∀ t ∈ Icc 0 τ, (m t)⁻¹ ≤ M := fun t ht =>
    (inv_le_iff_one_le_mul₀ (mpos t ht)).mpr (hc.low t ht)
  have mup : ∀ t ∈ Icc 0 τ, m t ≤ 2 * M ^ 2 := fun t ht => by
    have h2 := sq_le_sq' (abs_le.mp (hc.bp t ht)).1 (abs_le.mp (hc.bp t ht)).2
    have h3 := sq_le_sq' (abs_le.mp (hc.bq t ht)).1 (abs_le.mp (hc.bq t ht)).2
    simp only [hm]; linarith
  have dm : ∀ t ∈ Icc 0 τ, HasDerivWithinAt m (2 * μ t) (Icc 0 τ) t := fun t ht => by
    refine (((hc.dp t ht).fun_pow 2).fun_add ((hc.dq t ht).fun_pow 2)).congr_deriv ?_
    simp only [hμ]; ring
  have dμ : ∀ t ∈ Icc 0 τ, HasDerivWithinAt μ (μ1 t) (Icc 0 τ) t := fun t ht => by
    refine (((hc.dp t ht).fun_mul (hc.dp1 t ht)).fun_add
      ((hc.dq t ht).fun_mul (hc.dq1 t ht))).congr_deriv ?_
    simp only [hμ1]; ring
  have dr : ∀ t ∈ Icc 0 τ, HasDerivWithinAt r (-(μ t / m t) * r t) (Icc 0 τ) t := fun t ht => by
    have hs : 0 < √(m t) := Real.sqrt_pos.mpr (mpos t ht)
    refine (((dm t ht).sqrt (mpos t ht).ne').fun_inv hs.ne').congr_deriv ?_
    simp only [hr]
    rw [Real.sq_sqrt (mpos t ht).le]
    field_simp
  have dY : ∀ t ∈ Icc 0 τ, HasDerivWithinAt Y (Y1 t) (Icc 0 τ) t := fun t ht => by
    refine (((hc.dp t ht).fun_mul (du t ht)).fun_add
      ((hc.dq t ht).fun_mul (dv t ht))).congr_deriv ?_
    simp only [hY1]; ring
  have dY1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt Y1 (Y2 t) (Icc 0 τ) t := fun t ht => by
    refine ((((hc.dp1 t ht).fun_mul (du t ht)).fun_add ((hc.dp t ht).fun_mul (du1 t ht))).fun_add
      ((hc.dq1 t ht).fun_mul (dv t ht)) |>.fun_add
      ((hc.dq t ht).fun_mul (dv1 t ht))).congr_deriv ?_
    simp only [hY2]; ring
  set y : ℝ → ℝ := fun t => Y t * r t with hy
  set y1 : ℝ → ℝ := fun t => (Y1 t - Y t * (μ t / m t)) * r t with hy1
  set y2 : ℝ → ℝ := fun t => (Y2 t - (Y1 t * (μ t / m t) +
    Y t * ((μ1 t * m t - μ t * (2 * μ t)) / m t ^ 2)) -
    (Y1 t - Y t * (μ t / m t)) * (μ t / m t)) * r t with hy2
  have dy : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y1 t) (Icc 0 τ) t := fun t ht => by
    refine ((dY t ht).fun_mul (dr t ht)).congr_deriv ?_
    simp only [hy1]; ring
  have dy1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y1 (y2 t) (Icc 0 τ) t := fun t ht => by
    refine (((dY1 t ht).fun_sub ((dY t ht).fun_mul
      ((dμ t ht).fun_div (dm t ht) (mpos t ht).ne'))).fun_mul (dr t ht)).congr_deriv ?_
    simp only [hy2]; ring
  have cp : ContinuousOn p (Icc 0 τ) := fun t ht => (hc.dp t ht).continuousWithinAt
  have cp1 : ContinuousOn p1 (Icc 0 τ) := fun t ht => (hc.dp1 t ht).continuousWithinAt
  have cq : ContinuousOn q (Icc 0 τ) := fun t ht => (hc.dq t ht).continuousWithinAt
  have cq1 : ContinuousOn q1 (Icc 0 τ) := fun t ht => (hc.dq1 t ht).continuousWithinAt
  have cu : ContinuousOn u (Icc 0 τ) := fun t ht => (du t ht).continuousWithinAt
  have cu1 : ContinuousOn u1 (Icc 0 τ) := fun t ht => (du1 t ht).continuousWithinAt
  have cv : ContinuousOn v (Icc 0 τ) := fun t ht => (dv t ht).continuousWithinAt
  have cv1 : ContinuousOn v1 (Icc 0 τ) := fun t ht => (dv1 t ht).continuousWithinAt
  have cm : ContinuousOn m (Icc 0 τ) := fun t ht => (dm t ht).continuousWithinAt
  have cr : ContinuousOn r (Icc 0 τ) := fun t ht => (dr t ht).continuousWithinAt
  have cμ : ContinuousOn μ (Icc 0 τ) := fun t ht => (dμ t ht).continuousWithinAt
  have cY : ContinuousOn Y (Icc 0 τ) := fun t ht => (dY t ht).continuousWithinAt
  have cY1 : ContinuousOn Y1 (Icc 0 τ) := fun t ht => (dY1 t ht).continuousWithinAt
  have cμ1 : ContinuousOn μ1 (Icc 0 τ) :=
    ((cp1.pow 2).add (cp.mul hc.cp2)).add ((cq1.pow 2).add (cq.mul hc.cq2))
  have cY2 : ContinuousOn Y2 (Icc 0 τ) :=
    (((((hc.cp2.mul cu).add ((cp1.mul cu1).const_mul 2)).add (cp.mul cu2)).add
      (hc.cq2.mul cv)).add ((cq1.mul cv1).const_mul 2)).add (cq.mul cv2)
  have cq' : ContinuousOn (fun t => μ t / m t) (Icc 0 τ) :=
    cμ.div cm fun t ht => (mpos t ht).ne'
  have cy2 : ContinuousOn y2 (Icc 0 τ) := by
    refine ContinuousOn.mul (((cY2.sub ((cY1.mul cq').add (cY.mul ?_))).sub
      ((cY1.sub (cY.mul cq')).mul cq'))) cr
    exact ((cμ1.mul cm).sub (cμ.mul (cμ.const_mul 2))).div (cm.pow 2)
      fun t ht => pow_ne_zero 2 (mpos t ht).ne'
  -- sizes of the coefficients
  have bμ : ∀ t ∈ Icc 0 τ, |μ t| ≤ 2 * M ^ 2 := fun t ht =>
    (improve_abs_add (improve_abs_mul (hc.bp t ht) (hc.bp1 t ht))
      (improve_abs_mul (hc.bq t ht) (hc.bq1 t ht))).trans (by nlinarith)
  have bdiv : ∀ t ∈ Icc 0 τ, ∀ {a A : ℝ}, |a| ≤ A → |a / m t| ≤ A * M := fun t ht a A ha => by
    rw [div_eq_mul_inv]
    refine improve_abs_mul ha ?_
    rw [abs_of_pos (inv_pos.mpr (mpos t ht))]; exact minv t ht
  have bμm : ∀ t ∈ Icc 0 τ, |μ t / m t| ≤ 2 * M ^ 3 := fun t ht =>
    (bdiv t ht (bμ t ht)).trans (by nlinarith)
  have br : ∀ t ∈ Icc 0 τ, 0 < r t ∧ r t ≤ M := fun t ht => by
    have hs : 0 < √(m t) := Real.sqrt_pos.mpr (mpos t ht)
    refine ⟨inv_pos.mpr hs, ?_⟩
    have h2 : (√(m t))⁻¹ = √((m t)⁻¹) := (Real.sqrt_inv _).symm
    simp only [hr]
    rw [h2]
    refine (Real.sqrt_le_sqrt (minv t ht)).trans ?_
    rw [Real.sqrt_le_left hM0.le]
    nlinarith
  -- the potential
  have hVV : ∀ t ∈ Ico 0 τ, V t ≤ V' t := fun t ht => by
    have ht' := Ico_subset_Icc_self ht
    have hp0 := mpos t ht'
    have h2 : μ t ^ 2 / m t ≤ p1 t ^ 2 + q1 t ^ 2 := by
      rw [div_le_iff₀ hp0]
      simp only [hμ, hm]
      nlinarith [sq_nonneg (p t * q1 t - q t * p1 t)]
    simp only [hV']
    rw [le_div_iff₀ hp0]
    have h3 := hc.pot t ht
    simp only [hm] at h2 ⊢
    linarith
  have bV' : ∀ t ∈ Icc 0 τ, |V' t| ≤ 9 * M ^ 6 := fun t ht => by
    have a1 := improve_abs_mul (hc.bβ t ht) (hc.bq t ht)
    have a2 := improve_abs_mul (hc.bp t ht) (hc.bp2 t ht)
    have a3 := improve_abs_mul (hc.bq t ht) (hc.bq2 t ht)
    have a4 := improve_abs_mul (hc.bp1 t ht) (hc.bp1 t ht)
    have a5 := improve_abs_mul (hc.bq1 t ht) (hc.bq1 t ht)
    have a6 := bdiv t ht (improve_abs_mul (bμ t ht) (bμ t ht))
    rw [← pow_two] at a4 a5 a6
    refine (bdiv t ht (improve_abs_sub (improve_abs_add (improve_abs_add (improve_abs_add
      (improve_abs_add a1 a2) a3) a4) a5) a6)).trans ?_
    have e1 := hpow 3 6 (by norm_num)
    calc _ = 5 * M ^ 3 + 4 * M ^ 6 := by ring
      _ ≤ _ := by linarith
  -- the equation
  have heq : ∀ t ∈ Icc 0 τ, |y2 t - V' t * y t| ≤ (M * ψ t + 25 * M ^ 7 * X) * w t := fun t ht => by
    have hm0 : p t ^ 2 + q t ^ 2 ≠ 0 := (mpos t ht).ne'
    have w0 := hw.pos t ht
    set A := X * w t with hA
    have hA0 : 0 ≤ A := by positivity
    set κ := (p t * q1 t - q t * p1 t) / m t with hκ
    set κ1 := (p t * q2 t - q t * p2 t) / m t - 2 * (κ * (μ t / m t)) with hκ1
    have e : y2 t - V' t * y t = ((p t * u2 t + q t * v2 t - p2 t * u t - q2 t * v t - β t * v t) +
        β t * p t * ((p t * v t - q t * u t) / m t) +
        2 * (((p1 t * v t + p t * v1 t) - (q1 t * u t + q t * u1 t)) * κ +
          (p t * v t - q t * u t) * κ1)) * r t := by
      simp only [hy2, hV', hy, hY2, hY1, hY, hκ1, hκ, hμ1, hμ, hm]
      field_simp
      ring
    have b1 : |κ| ≤ 2 * M ^ 3 := (bdiv t ht (improve_abs_sub (improve_abs_mul (hc.bp t ht)
      (hc.bq1 t ht)) (improve_abs_mul (hc.bq t ht) (hc.bp1 t ht)))).trans (by nlinarith)
    have b2 : |κ1| ≤ 10 * M ^ 6 := by
      have c1 := bdiv t ht (improve_abs_sub (improve_abs_mul (hc.bp t ht)
        (hc.bq2 t ht)) (improve_abs_mul (hc.bq t ht) (hc.bp2 t ht)))
      have c2 := improve_abs_mul (abs_two (α := ℝ)).le (improve_abs_mul b1 (bμm t ht))
      refine (improve_abs_sub c1 c2).trans ?_
      have e1 := hpow 3 6 (by norm_num)
      calc _ = 2 * M ^ 3 + 8 * M ^ 6 := by ring
        _ ≤ _ := by linarith
    have b3 := improve_abs_mul (improve_abs_mul (hc.bβ t ht) (hc.bp t ht)) (bdiv t ht (h0 t ht))
    have b4 := improve_abs_mul (abs_two (α := ℝ)).le (improve_abs_add
      (improve_abs_mul (h1 t ht) b1) (improve_abs_mul (h0 t ht) b2))
    have b5 := improve_abs_mul (improve_abs_add (improve_abs_add (hR t ht) b3) b4)
      (show |r t| ≤ M by rw [abs_of_pos (br t ht).1]; exact (br t ht).2)
    rw [e]
    refine b5.trans ?_
    have e1 := mul_le_mul_of_nonneg_right (hpow 4 7 (by norm_num)) hA0
    calc _ = M * ψ t * w t + 5 * (M ^ 4 * A) + 20 * (M ^ 7 * A) := by rw [hA]; ring
      _ ≤ M * ψ t * w t + 25 * (M ^ 7 * A) := by linarith
      _ = _ := by rw [hA]; ring
  have cψ' : Continuous fun t => M * ψ t + 25 * M ^ 7 * X := by fun_prop
  have ψ0' : ∀ t, 0 ≤ M * ψ t + 25 * M ^ 7 * X := fun t => by have := ψ0 t; positivity
  have hX' : ∫ t in (0 : ℝ)..τ, (M * ψ t + 25 * M ^ 7 * X) ≤ 26 * M ^ 7 * X := by
    have i1 : IntervalIntegrable (fun t => M * ψ t) MeasureTheory.volume 0 τ :=
      (by fun_prop : Continuous fun t => M * ψ t).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have e1 := mul_le_mul_of_nonneg_right (hpow 1 7 (by norm_num)) hX0
    have e2 : τ * (25 * M ^ 7 * X) ≤ 1 * (25 * M ^ 7 * X) := by gcongr
    have e3 : M * ∫ t in (0 : ℝ)..τ, ψ t ≤ M * X := by gcongr
    rw [pow_one] at e1
    linarith
  have y0 : y 0 = 0 := by simp only [hy, hY, u0, v0]; ring
  have yτ : y τ = 0 := by simp only [hy, hY, uτ, vτ]; ring
  have g0 := improve_two_point hτ1 hτ hw hVV dy dy1 y0 yτ cψ' ψ0' hX' heq
  have g1 := improve_two_point_deriv hτ1 hτ hw hΛ hVV bV' dy dy1 cy2 y0 yτ cψ' ψ0' hX' heq
  intro t ht
  have w0 := hw.pos t ht
  have hA0 : 0 ≤ X * w t := by positivity
  have hs0 : 0 < √(m t) := Real.sqrt_pos.mpr (mpos t ht)
  have hs : |√(m t)| ≤ 2 * M := by
    rw [abs_of_pos hs0, Real.sqrt_le_left (by linarith)]
    have := mup t ht
    nlinarith
  have hrs : r t * √(m t) = 1 := inv_mul_cancel₀ hs0.ne'
  have eY : Y t = y t * √(m t) := by
    simp only [hy]; rw [mul_assoc, hrs, mul_one]
  have eY1 : Y1 t = y1 t * √(m t) + Y t * (μ t / m t) := by
    simp only [hy1]; rw [mul_assoc, hrs, mul_one]; ring
  have bY : |Y t| ≤ 104 * M ^ 8 * (X * w t) := by
    rw [eY]; refine (improve_abs_mul (g0 t ht) hs).trans (le_of_eq (by ring))
  refine ⟨bY, ?_⟩
  change |Y1 t| ≤ _
  rw [eY1]
  refine (improve_abs_add (improve_abs_mul (g1 t ht) hs) (improve_abs_mul bY (bμm t ht))).trans ?_
  have e1 := mul_le_mul_of_nonneg_right (hpow 8 14 (by norm_num)) hA0
  have e2 := mul_le_mul_of_nonneg_right (hpow 9 14 (by norm_num)) hA0
  have e3 := mul_le_mul_of_nonneg_right (hpow 11 14 (by norm_num)) hA0
  have e4 : Λ * (M ^ 8 * (X * w t)) ≤ M * (M ^ 8 * (X * w t)) := by gcongr
  calc _ = 624 * (Λ * (M ^ 8 * (X * w t))) + 2808 * (M ^ 14 * (X * w t)) +
        156 * (M ^ 8 * (X * w t)) + 208 * (M ^ 11 * (X * w t)) := by ring
    _ ≤ 624 * (M * (M ^ 8 * (X * w t))) + 2808 * (M ^ 14 * (X * w t)) +
        156 * (M ^ 8 * (X * w t)) + 208 * (M ^ 11 * (X * w t)) := by linarith
    _ = 624 * (M ^ 9 * (X * w t)) + 2808 * (M ^ 14 * (X * w t)) +
        156 * (M ^ 8 * (X * w t)) + 208 * (M ^ 11 * (X * w t)) := by ring
    _ ≤ 3796 * (M ^ 14 * (X * w t)) := by linarith
    _ = _ := by ring

/-- **Weighted bounds for a vector two-point problem.** -/
theorem improve_vector (hτ1 : τ ≤ 1) (hτ : 0 < τ) (hM : 2 ≤ M) (hw : ImproveWeight τ Λ V w w1 w2)
    (hΛ : 1 ≤ Λ) (hΛM : Λ ≤ M) (hc : ImproveCurve τ M V p p1 p2 q q1 q2 β)
    (du : ∀ t ∈ Icc 0 τ, HasDerivWithinAt u (u1 t) (Icc 0 τ) t)
    (du1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt u1 (u2 t) (Icc 0 τ) t)
    (dv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt v (v1 t) (Icc 0 τ) t)
    (dv1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt v1 (v2 t) (Icc 0 τ) t)
    (cu2 : ContinuousOn u2 (Icc 0 τ)) (cv2 : ContinuousOn v2 (Icc 0 τ))
    (u0 : u 0 = 0) (uτ : u τ = 0) (v0 : v 0 = 0) (vτ : v τ = 0)
    (hψ : Continuous ψ) (ψ0 : ∀ t, 0 ≤ ψ t) (hX : ∫ t in (0 : ℝ)..τ, ψ t ≤ X)
    (h0 : ∀ t ∈ Icc 0 τ, |p t * v t - q t * u t| ≤ X * w t)
    (h1 : ∀ t ∈ Icc 0 τ, |(p1 t * v t + p t * v1 t) - (q1 t * u t + q t * u1 t)| ≤ X * w t)
    (h2 : ∀ t ∈ Icc 0 τ, |(p2 t * v t + 2 * (p1 t * v1 t) + p t * v2 t) -
      (q2 t * u t + 2 * (q1 t * u1 t) + q t * u2 t)| ≤ ψ t * w t)
    (hR : ∀ t ∈ Icc 0 τ,
      |p t * u2 t + q t * v2 t - p2 t * u t - q2 t * v t - β t * v t| ≤ ψ t * w t) :
    ∀ t ∈ Icc 0 τ, (|u t| ≤ M ^ 34 * X * w t ∧ |v t| ≤ M ^ 34 * X * w t) ∧
      (|u1 t| ≤ M ^ 34 * X * w t ∧ |v1 t| ≤ M ^ 34 * X * w t) ∧
      |u2 t| ≤ M ^ 34 * (ψ t + X) * w t ∧ |v2 t| ≤ M ^ 34 * (ψ t + X) * w t := by
  intro t ht
  obtain ⟨b0, b1⟩ := improve_radial hτ1 hτ hM hw hΛ hΛM hc du du1 dv dv1 cu2 cv2 u0 uτ v0 vτ hψ ψ0
    hX h0 h1 hR t ht
  have hM0 : 0 < M := by linarith
  have hX0 : 0 ≤ X := (intervalIntegral.integral_nonneg hτ.le fun s _ => ψ0 s).trans hX
  have hpow : ∀ j k : ℕ, j ≤ k → M ^ j ≤ M ^ k := fun j k h => pow_le_pow_right₀ (by linarith) h
  have w0 := hw.pos t ht
  set A := X * w t with hA
  have hA0 : 0 ≤ A := by positivity
  set Ψ := ψ t * w t with hΨ
  have hΨ0 : 0 ≤ Ψ := mul_nonneg (ψ0 t) w0.le
  have hAp : ∀ j k : ℕ, j ≤ k → M ^ j * A ≤ M ^ k * A := fun j k h =>
    mul_le_mul_of_nonneg_right (hpow j k h) hA0
  have hAn : ∀ j : ℕ, (2 : ℝ) ^ j ≤ M ^ j := fun j => pow_le_pow_left₀ (by norm_num) hM j
  -- the vector itself
  have c0 := improve_recover (hc.bp t ht) (hc.bq t ht) (hc.low t ht) b0 (h0 t ht)
  have e0 : M ^ 2 * (104 * M ^ 8 * A + A) ≤ 105 * M ^ 10 * A := by
    have := hAp 2 10 (by norm_num)
    calc _ = 104 * (M ^ 10 * A) + M ^ 2 * A := by ring
      _ ≤ 105 * (M ^ 10 * A) := by linarith
      _ = _ := by ring
  have d0 : |u t| ≤ 105 * M ^ 10 * A := c0.1.trans e0
  have d0' : |v t| ≤ 105 * M ^ 10 * A := c0.2.trans e0
  -- the first derivative
  have a1 : |p t * u1 t + q t * v1 t| ≤ 4006 * M ^ 14 * A := by
    have e : p t * u1 t + q t * v1 t =
        (p1 t * u t + p t * u1 t + q1 t * v t + q t * v1 t) - p1 t * u t - q1 t * v t := by ring
    rw [e]
    refine (improve_abs_sub (improve_abs_sub b1 (improve_abs_mul (hc.bp1 t ht) d0))
      (improve_abs_mul (hc.bq1 t ht) d0')).trans ?_
    have := hAp 11 14 (by norm_num)
    calc _ = 3796 * (M ^ 14 * A) + 210 * (M ^ 11 * A) := by ring
      _ ≤ 4006 * (M ^ 14 * A) := by linarith
      _ = _ := by ring
  have a1' : |p t * v1 t - q t * u1 t| ≤ 211 * M ^ 14 * A := by
    have e : p t * v1 t - q t * u1 t =
        ((p1 t * v t + p t * v1 t) - (q1 t * u t + q t * u1 t)) - p1 t * v t + q1 t * u t := by ring
    rw [e]
    refine (improve_abs_add (improve_abs_sub (h1 t ht) (improve_abs_mul (hc.bp1 t ht) d0'))
      (improve_abs_mul (hc.bq1 t ht) d0)).trans ?_
    have i1 := hAp 11 14 (by norm_num)
    have i2 := hAp 0 14 (by norm_num)
    rw [pow_zero, one_mul] at i2
    calc _ = A + 210 * (M ^ 11 * A) := by ring
      _ ≤ 211 * (M ^ 14 * A) := by linarith
      _ = _ := by ring
  have c1 := improve_recover (hc.bp t ht) (hc.bq t ht) (hc.low t ht) a1 a1'
  have e1 : M ^ 2 * (4006 * M ^ 14 * A + 211 * M ^ 14 * A) = 4217 * M ^ 16 * A := by ring
  rw [e1] at c1
  -- the second derivative
  have a2 : |p t * u2 t + q t * v2 t| ≤ Ψ + 315 * M ^ 17 * A := by
    have e : p t * u2 t + q t * v2 t = (p t * u2 t + q t * v2 t - p2 t * u t - q2 t * v t -
        β t * v t) + p2 t * u t + q2 t * v t + β t * v t := by ring
    rw [e]
    refine (improve_abs_add (improve_abs_add (improve_abs_add (hR t ht)
      (improve_abs_mul (hc.bp2 t ht) d0)) (improve_abs_mul (hc.bq2 t ht) d0'))
      (improve_abs_mul (hc.bβ t ht) d0')).trans ?_
    have i1 := hAp 11 17 (by norm_num)
    calc _ = Ψ + 315 * (M ^ 11 * A) := by ring
      _ ≤ Ψ + 315 * (M ^ 17 * A) := by linarith
      _ = _ := by ring
  have a2' : |p t * v2 t - q t * u2 t| ≤ Ψ + 17078 * M ^ 17 * A := by
    have e : p t * v2 t - q t * u2 t = ((p2 t * v t + 2 * (p1 t * v1 t) + p t * v2 t) -
        (q2 t * u t + 2 * (q1 t * u1 t) + q t * u2 t)) - p2 t * v t - 2 * (p1 t * v1 t) +
        q2 t * u t + 2 * (q1 t * u1 t) := by ring
    rw [e]
    refine (improve_abs_add (improve_abs_add (improve_abs_sub (improve_abs_sub (h2 t ht)
      (improve_abs_mul (hc.bp2 t ht) d0')) (improve_abs_mul (abs_two (α := ℝ)).le
      (improve_abs_mul (hc.bp1 t ht) c1.2))) (improve_abs_mul (hc.bq2 t ht) d0))
      (improve_abs_mul (abs_two (α := ℝ)).le (improve_abs_mul (hc.bq1 t ht) c1.1))).trans ?_
    have i1 := hAp 11 17 (by norm_num)
    calc _ = Ψ + 210 * (M ^ 11 * A) + 16868 * (M ^ 17 * A) := by ring
      _ ≤ Ψ + 17078 * (M ^ 17 * A) := by linarith
      _ = _ := by ring
  have c2 := improve_recover (hc.bp t ht) (hc.bq t ht) (hc.low t ht) a2 a2'
  -- numbers are absorbed into powers of `M`
  have k1 : ∀ {c : ℝ} {i j : ℕ}, c ≤ 2 ^ j → i + j ≤ 34 → c * M ^ i * A ≤ M ^ 34 * A :=
    fun {c i j} hcj hij => by
      calc c * M ^ i * A ≤ M ^ j * M ^ i * A := by
            gcongr; exact hcj.trans (hAn j)
        _ = M ^ (j + i) * A := by rw [pow_add]
        _ ≤ _ := hAp _ _ (by omega)
  have f0 : 105 * M ^ 10 * A ≤ M ^ 34 * X * w t := by
    rw [mul_assoc (M ^ 34)]; exact k1 (j := 7) (by norm_num) (by norm_num)
  have f1 : 4217 * M ^ 16 * A ≤ M ^ 34 * X * w t := by
    rw [mul_assoc (M ^ 34)]; exact k1 (j := 13) (by norm_num) (by norm_num)
  have f2 : M ^ 2 * (Ψ + 315 * M ^ 17 * A + (Ψ + 17078 * M ^ 17 * A)) ≤
      M ^ 34 * (ψ t + X) * w t := by
    have i1 : 17393 * M ^ 19 * A ≤ M ^ 34 * A := k1 (j := 15) (by norm_num) (by norm_num)
    have i2 : 2 * M ^ 2 * Ψ ≤ M ^ 34 * Ψ := by
      calc 2 * M ^ 2 * Ψ ≤ M * M ^ 2 * Ψ := by gcongr
        _ = M ^ 3 * Ψ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hpow 3 34 (by norm_num)) hΨ0
    calc _ = 2 * M ^ 2 * Ψ + 17393 * M ^ 19 * A := by ring
      _ ≤ M ^ 34 * Ψ + M ^ 34 * A := add_le_add i2 i1
      _ = _ := by rw [hΨ, hA]; ring
  exact ⟨⟨d0.trans f0, d0'.trans f0⟩, ⟨c1.1.trans f1, c1.2.trans f1⟩, c2.1.trans f2, c2.2.trans f2⟩

end Vector

end TruthMines.BoussinesqPlaneBlowup
