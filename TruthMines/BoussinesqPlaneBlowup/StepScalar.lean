import TruthMines.BoussinesqPlaneBlowup.ImproveVector
import TruthMines.BoussinesqPlaneBlowup.ImproveWeights

/-!
# The amplitude equation at one label

A scalar two-point problem whose potential is at least `-1/8` in the length of the vector `(p, q)`. The
solution and its two derivatives are bounded by the residual.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ M X β : ℝ} {p p1 p2 q q1 q2 y y1 y2 : ℝ → ℝ}

/-- Two powers of a number that is at least two. -/
theorem two_pow_mul_le {M : ℝ} (hM : 2 ≤ M) (a b : ℕ) {k : ℝ} (hk : k ≤ 2 ^ a) :
    k * M ^ b ≤ M ^ (a + b) := by
  rw [pow_add]
  have h1 : (2 : ℝ) ^ a ≤ M ^ a := pow_le_pow_left₀ (by norm_num) hM a
  have h2 : 0 ≤ M ^ b := pow_nonneg (by linarith) b
  exact mul_le_mul_of_nonneg_right (hk.trans h1) h2

/-- **Stability of the amplitude equation at one label.** -/
theorem step_two_point (hτ1 : τ ≤ 1) (hτ : 0 < τ) (hM : 2 ≤ M) (hX : 0 ≤ X)
    (hc : ImproveCurve τ M (fun _ => -(1 / 8)) p p1 p2 q q1 q2 fun _ => β)
    (dy : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y1 t) (Icc 0 τ) t)
    (dy1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y1 (y2 t) (Icc 0 τ) t) (cy2 : ContinuousOn y2 (Icc 0 τ))
    (y0 : y 0 = 0) (yτ : y τ = 0)
    (hR : ∀ t ∈ Icc 0 τ, |(p t ^ 2 + q t ^ 2) * y2 t + 2 * (p t * p1 t + q t * q1 t) * y1 t -
      β * q t * y t| ≤ X) :
    ∀ t ∈ Icc 0 τ, |y t| ≤ M ^ 40 * X ∧ |y1 t| ≤ M ^ 40 * X ∧ |y2 t| ≤ M ^ 40 * X := by
  have hw := improve_flat_weight hτ1
  have hM0 : 0 ≤ M := by linarith
  have cy : ContinuousOn y (Icc 0 τ) := fun t ht => (dy t ht).continuousWithinAt
  have cy1 : ContinuousOn y1 (Icc 0 τ) := fun t ht => (dy1 t ht).continuousWithinAt
  have cp : ContinuousOn p (Icc 0 τ) := fun t ht => (hc.dp t ht).continuousWithinAt
  have cp1 : ContinuousOn p1 (Icc 0 τ) := fun t ht => (hc.dp1 t ht).continuousWithinAt
  have cq : ContinuousOn q (Icc 0 τ) := fun t ht => (hc.dq t ht).continuousWithinAt
  have cq1 : ContinuousOn q1 (Icc 0 τ) := fun t ht => (hc.dq1 t ht).continuousWithinAt
  have wb : ∀ t ∈ Icc 0 τ, 7 / 8 ≤ Real.cos ((τ - t) / 2) ∧ Real.cos ((τ - t) / 2) ≤ 1 := fun t ht =>
    ⟨(improve_half_bounds (by linarith [ht.2]) (by linarith [ht.1])).2.2, Real.cos_le_one _⟩
  have key := improve_radial (u := fun t => y t * p t) (u1 := fun t => y1 t * p t + y t * p1 t)
    (u2 := fun t => (y2 t * p t + y1 t * p1 t) + (y1 t * p1 t + y t * p2 t))
    (v := fun t => y t * q t) (v1 := fun t => y1 t * q t + y t * q1 t)
    (v2 := fun t => (y2 t * q t + y1 t * q1 t) + (y1 t * q1 t + y t * q2 t))
    (ψ := fun _ => 2 * X) (X := 2 * X) hτ1 hτ hM hw le_rfl (by linarith) hc
    (fun t ht => (dy t ht).mul (hc.dp t ht))
    (fun t ht => ((dy1 t ht).mul (hc.dp t ht)).add ((dy t ht).mul (hc.dp1 t ht)))
    (fun t ht => (dy t ht).mul (hc.dq t ht))
    (fun t ht => ((dy1 t ht).mul (hc.dq t ht)).add ((dy t ht).mul (hc.dq1 t ht)))
    (((cy2.mul cp).add (cy1.mul cp1)).add ((cy1.mul cp1).add (cy.mul hc.cp2)))
    (((cy2.mul cq).add (cy1.mul cq1)).add ((cy1.mul cq1).add (cy.mul hc.cq2)))
    (by simp only [y0, zero_mul]) (by simp only [yτ, zero_mul]) (by simp only [y0, zero_mul])
    (by simp only [yτ, zero_mul]) continuous_const (fun _ => by positivity)
    (by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      nlinarith)
    (fun t ht => by
      rw [show p t * (y t * q t) - q t * (y t * p t) = 0 by ring, abs_zero]
      have := (wb t ht).1; positivity)
    (fun t ht => by
      rw [show (p1 t * (y t * q t) + p t * (y1 t * q t + y t * q1 t)) -
        (q1 t * (y t * p t) + q t * (y1 t * p t + y t * p1 t)) = 0 by ring, abs_zero]
      have := (wb t ht).1; positivity)
    (fun t ht => by
      have h1 := hR t ht
      have h2 := (wb t ht).1
      rw [show p t * ((y2 t * p t + y1 t * p1 t) + (y1 t * p1 t + y t * p2 t)) +
        q t * ((y2 t * q t + y1 t * q1 t) + (y1 t * q1 t + y t * q2 t)) - p2 t * (y t * p t) -
        q2 t * (y t * q t) - β * (y t * q t) = (p t ^ 2 + q t ^ 2) * y2 t +
          2 * (p t * p1 t + q t * q1 t) * y1 t - β * q t * y t by ring]
      nlinarith)
  intro t ht
  obtain ⟨k0, k1⟩ := key t ht
  have w1 := (wb t ht).2
  have hlow := hc.low t ht
  set r := p t ^ 2 + q t ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have undo : ∀ {z B : ℝ}, |r * z| ≤ B → |z| ≤ M * B := fun {z B} hz => by
    rw [abs_mul, abs_of_nonneg hr0] at hz
    calc |z| = 1 * |z| := (one_mul _).symm
      _ ≤ (M * r) * |z| := mul_le_mul_of_nonneg_right hlow (abs_nonneg _)
      _ = M * (r * |z|) := by ring
      _ ≤ M * B := mul_le_mul_of_nonneg_left hz hM0
  have hMn : ∀ n : ℕ, 0 ≤ M ^ n := fun n => pow_nonneg hM0 n
  have hXw : 2 * X * Real.cos ((τ - t) / 2) ≤ 2 * X := by nlinarith
  have b0 : |y t| ≤ M ^ 17 * X := by
    have h1 : |r * y t| ≤ 208 * M ^ 8 * X := by
      have h2 : r * y t = p t * (y t * p t) + q t * (y t * q t) := by rw [hr]; ring
      rw [h2]
      refine k0.trans ((mul_le_mul_of_nonneg_left hXw (by have := hMn 8; positivity)).trans (le_of_eq ?_))
      ring
    refine (undo h1).trans ?_
    calc M * (208 * M ^ 8 * X) = (208 * M ^ 9) * X := by ring
      _ ≤ M ^ (8 + 9) * X := mul_le_mul_of_nonneg_right (two_pow_mul_le hM 8 9 (by norm_num)) hX
  have hpp : |p t * p1 t + q t * q1 t| ≤ 2 * M ^ 2 :=
    (improve_abs_add (improve_abs_mul (hc.bp t ht) (hc.bp1 t ht))
      (improve_abs_mul (hc.bq t ht) (hc.bq1 t ht))).trans (le_of_eq (by ring))
  have b1 : |y1 t| ≤ M ^ 30 * X := by
    have h1 : |r * y1 t| ≤ 7592 * M ^ 14 * X + 2 * (2 * M ^ 2) * (M ^ 17 * X) := by
      have h2 : r * y1 t = (p1 t * (y t * p t) + p t * (y1 t * p t + y t * p1 t) +
          q1 t * (y t * q t) + q t * (y1 t * q t + y t * q1 t)) -
          2 * (p t * p1 t + q t * q1 t) * y t := by rw [hr]; ring
      rw [h2]
      refine improve_abs_sub ?_ (improve_abs_mul (improve_abs_mul (le_of_eq (by norm_num)) hpp) b0)
      refine k1.trans ((mul_le_mul_of_nonneg_left hXw (by have := hMn 14; positivity)).trans (le_of_eq ?_))
      ring
    refine (undo h1).trans ?_
    calc M * (7592 * M ^ 14 * X + 2 * (2 * M ^ 2) * (M ^ 17 * X)) =
          (7592 * M ^ 15 + 4 * M ^ 20) * X := by ring
      _ ≤ (M ^ (13 + 15) + M ^ (2 + 20)) * X := by
          refine mul_le_mul_of_nonneg_right (add_le_add (two_pow_mul_le hM 13 15 (by norm_num))
            (two_pow_mul_le hM 2 20 (by norm_num))) hX
      _ ≤ M ^ 30 * X := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          have h3 : M ^ (2 + 20) ≤ M ^ 28 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h4 := two_pow_mul_le hM 1 28 (k := 2) (by norm_num)
          have h5 : M ^ (1 + 28) ≤ M ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
          norm_num at h3 h4 h5 ⊢
          linarith
  have b2 : |y2 t| ≤ M ^ 40 * X := by
    have h1 : |r * y2 t| ≤ X + 2 * (2 * M ^ 2) * (M ^ 30 * X) + M * M * (M ^ 17 * X) := by
      have h2 : r * y2 t = ((r * y2 t + 2 * (p t * p1 t + q t * q1 t) * y1 t - β * q t * y t) -
          2 * (p t * p1 t + q t * q1 t) * y1 t) + β * q t * y t := by ring
      rw [h2]
      exact improve_abs_add (improve_abs_sub (hR t ht)
        (improve_abs_mul (improve_abs_mul (le_of_eq (by norm_num)) hpp) b1))
        (improve_abs_mul (improve_abs_mul (hc.bβ t ht) (hc.bq t ht)) b0)
    refine (undo h1).trans ?_
    calc M * (X + 2 * (2 * M ^ 2) * (M ^ 30 * X) + M * M * (M ^ 17 * X)) =
          (M ^ 1 + 4 * M ^ 33 + M ^ 20) * X := by ring
      _ ≤ (M ^ 35 + M ^ (2 + 33) + M ^ 35) * X := by
          refine mul_le_mul_of_nonneg_right (add_le_add (add_le_add ?_
            (two_pow_mul_le hM 2 33 (by norm_num))) ?_) hX
          · exact pow_le_pow_right₀ (by linarith) (by norm_num)
          · exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = 3 * M ^ 35 * X := by ring
      _ ≤ M ^ (2 + 35) * X := mul_le_mul_of_nonneg_right (two_pow_mul_le hM 2 35 (by norm_num)) hX
      _ ≤ M ^ 40 * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hX
  exact ⟨b0.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hX),
    b1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hX), b2⟩

end TruthMines.BoussinesqPlaneBlowup
