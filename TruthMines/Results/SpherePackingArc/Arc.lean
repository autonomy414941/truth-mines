module

public import TruthMines.Results.SpherePackingArc.Strip

/-!
# Exponential cancellation on a complex Gaussian arc

The finite-configuration replacement for the lattice-specific step in
Peng and Wu, *Sphere packing and a strict asymptotic bound for the Hermite
constant*, §11. The region includes a compact subarc at sufficiently large
fixed height, with a neighborhood of that subarc.
-/

public section
noncomputable section

namespace SpherePackingArc


private lemma height {a d R : ℝ} (ha : 0 < a) (ha' : a ≤ 1/256)
    (hR : R = a^2 + d^2) (hd : 0 < d) (hd' : d ≤ a^2/2) :
    80 + (7/2)/a ≤ 4 * (a/R) := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have hd1 : d ≤ a/8 := by nlinarith
  have hr : R ≤ (65/64) * a^2 := by nlinarith
  have hs : (80*a + 7/2) * R ≤ 4 * a^2 := by
    refine (mul_le_mul (show 80*a + 7/2 ≤ 61/16 by linarith) hr hR0.le
      (by norm_num)).trans ?_
    nlinarith [sq_nonneg a]
  field_simp
  linarith

private lemma strip_cost {a d R : ℝ} {w : ℂ} (hR : 0 < R) (hd : 0 < d)
    (hl : Real.exp (-(7/2)/a) ≤ d) (hh : 80 + (7/2)/a ≤ 4 * (a/R))
    (hx : w.re = a/R) (hy : w.im = d/R) :
    cost w ≤ d^2 / (8*R) := by
  have h : 32 * Real.exp (4*(12-w.re)) ≤ d := by
    calc
      _ ≤ Real.exp 32 * Real.exp (4*(12-w.re)) := by
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 32])
          (Real.exp_pos _).le
      _ ≤ Real.exp (-(7/2)/a) := by
        rw [← Real.exp_add, Real.exp_le_exp, hx, neg_div]
        linarith
      _ ≤ _ := hl
  have hy0 : 0 < w.im := hy.trans_gt (div_pos hd hR)
  unfold cost
  refine (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (Real.exp_pos _).le).trans ?_
  have he : Real.exp (4*(12-w.re)) ≤ d/32 := by linarith
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*w.im)).trans ?_
  rw [hy]
  exact le_of_eq (by field_simp; ring)

private lemma multiplier {a d R : ℝ} {w : ℂ} (ha : 0 < a) (hR : R = a^2+d^2)
    (hn : ‖w‖^2 = R⁻¹) (hc : cost w ≤ d^2/(8*R)) (hr : R ≤ 1) :
    a * ‖w‖ * Real.exp (cost w) ≤ Real.exp (-d^2/8) := by
  have hp : 0 < R := by rw [hR]; positivity
  have h₁ : a * ‖w‖ ≤ Real.exp (-d^2/(2*R)) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [mul_pow, hn, sq (Real.exp _), ← Real.exp_add]
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  refine (add_le_add_right hc _).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg d)]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exponential gain over the absolute-value estimate, uniform in the number
of points after normalizing the sum per point and dividing by real control.
For an arbitrary family this control can be as large as its cardinality.
The periodic application uses separation to rule out exponential control
via the one-sided gap bound. -/
theorem boundary_arc (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2 * m)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 256)
    (hlo : Real.exp (-(7 / 2) / a) ≤ 1 - b) (hhi : 1 - b ≤ a ^ 2 / 2) :
    a ^ m * ‖theta X (a + b * Complex.I)‖ ≤
      2 * control X m * Fintype.card ι * Real.exp (-(m : ℝ) * (1 - b) ^ 2 / 8) := by

  by_cases hm : m = 0
  · subst m
    have h := theta_real X 0 (a + b * Complex.I) (by simpa using ha)
      (by simp; linarith)
    simpa using h
  let d := 1-b
  let R := a^2+d^2
  let z : ℂ := a + b * Complex.I
  let w := (z - Complex.I)⁻¹
  have hd0 : 0 < d := (Real.exp_pos _).trans_le hlo
  have hd1 : d ≤ a^2/2 := hhi
  have hR : 0 < R := by unfold R; positivity
  have hr : R ≤ 1 := by
    have hd2 : d ≤ 1/4 := by nlinarith
    dsimp [R]
    nlinarith
  have hre : (z - Complex.I).re = a := by simp [z]
  have him : (z - Complex.I).im = -d := by simp [z, d]
  have hs : Complex.normSq (z - Complex.I) = R := by
    rw [Complex.normSq_apply, hre, him]
    unfold R
    ring
  have hx : w.re = a/R := by unfold w; rw [Complex.inv_re, hre, hs]
  have hy : w.im = d/R := by unfold w; rw [Complex.inv_im, him, neg_neg, hs]
  have hn : ‖w‖^2 = R⁻¹ := by
    unfold w
    rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, hs]
  have hh := height ha ha' (show R = a^2+d^2 from rfl) hd0 hd1
  have h₁ : 12 ≤ w.re := by rw [hx]; linarith [show 0 < (7/2)/a by positivity]
  have h₂ : 0 ≤ w.im := (hy.trans_gt (div_pos hd0 hR)).le
  have h₃ : w.im ≤ 1/2 := by
    rw [hy, div_le_iff₀ hR]
    dsimp [R]
    nlinarith
  have hcost := strip_cost hR hd0 hlo hh hx hy
  have hb := multiplier ha (show R = a^2+d^2 from rfl) hn hcost hr
  have hw : 0 < ‖w‖ := by linarith [w.re_le_norm]
  have hz : argument w = z := by unfold argument w; rw [inv_inv, add_sub_cancel]
  have hstrip := strip_estimate X hd hm h₁ h₂ h₃
  rw [hz, Real.exp_nat_mul] at hstrip
  have hM := control_pos X m
  calc
    _ = (a * ‖w‖)^m * (‖w‖⁻¹ ^ m * ‖theta X z‖) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ hw.ne']
    _ ≤ (a * ‖w‖)^m *
        (2 * control X m * Fintype.card ι * Real.exp (cost w)^m) :=
      mul_le_mul_of_nonneg_left hstrip (by positivity)
    _ = 2 * control X m * Fintype.card ι * (a * ‖w‖ * Real.exp (cost w))^m := by
      rw [mul_pow (a * ‖w‖)]
      ring
    _ ≤ 2 * control X m * Fintype.card ι * Real.exp (-d^2/8)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb m) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul]
      dsimp [d]
      ring_nf

end SpherePackingArc
