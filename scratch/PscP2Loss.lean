import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Audit of the curvature-loss estimate (Lemmas 4.6-4.8, Theorem 4.3, Appendix B.2) of
"Positive scalar curvature and higher A-hat genera" (Ma-Wang-Xie-Yu-Zhu, arXiv:2612.11678v1).
The geometry of the graph metric enters only through the hypothesis `hS` of `one_component_loss`;
nothing here is a formalization of scalar curvature or of the Gromov-Lawson conjecture. -/

open Real

namespace PscP2

/-- `Φ` of P2 (4.8) with `T = K - ω`, `x = tan (A θ)`, `A = 20`. -/
noncomputable def phi (K T x : ℝ) : ℝ := T * x + K ^ 2 / T * x ^ 5
/-- `∂Φ/∂ω`. -/
noncomputable def phiW (K T x : ℝ) : ℝ := x * (K ^ 2 / T ^ 2 * x ^ 4 - 1)
/-- `∂Φ/∂θ`. -/
noncomputable def phiTh (K T x : ℝ) : ℝ := 20 * (1 + x ^ 2) * (T + 5 * K ^ 2 / T * x ^ 4)

theorem le_phiTh {K T x : ℝ} (hT : 0 < T) : 20 * T ≤ phiTh K T x := by
  have h1 : 0 ≤ 5 * K ^ 2 / T * x ^ 4 := by positivity
  have h2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h3 : 0 ≤ x ^ 2 * (T + 5 * K ^ 2 / T * x ^ 4) := by positivity
  unfold phiTh; nlinarith

/-- P2 (B.46): `|Φ_ω| / Φ_θ ≤ 1 / (2 A T)`, used in the gradient bound of Appendix C. -/
theorem abs_phiW_le {K T x : ℝ} (hT : 0 < T) : |phiW K T x| * (40 * T) ≤ phiTh K T x := by
  have e2 : phiTh K T x = 20 * T * (1 + x ^ 2) * (1 + 5 * (K ^ 2 / T ^ 2 * x ^ 4)) := by
    unfold phiTh; field_simp
  have hm : 0 ≤ K ^ 2 / T ^ 2 * x ^ 4 := by positivity
  rw [e2]; unfold phiW; rw [abs_mul]
  set m := K ^ 2 / T ^ 2 * x ^ 4
  have h1 : |m - 1| ≤ 1 + 5 * m := by rw [abs_le]; constructor <;> linarith
  have h2 : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have h3 : 2 * |x| * |m - 1| ≤ (1 + x ^ 2) * (1 + 5 * m) :=
    mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 20 * T)]

/-- P2 (B.52)-(B.53): the coefficient of `ε`. -/
theorem eps_coeff {n K T x : ℝ} (hn : 1 ≤ n) (hK : K = 10 ^ 10 * n) (hT : K ≤ T) :
    -(101 * T) ≤ phi K T x ^ 2 + 2 * phiW K T x * phi K T x - n * phiW K T x ^ 2
      - 5 * phiTh K T x - T := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hT0 : 0 < T := by linarith
  have hk0 : 0 < K / T := by positivity
  have hk1 : K / T ≤ 1 := by rw [div_le_one hT0]; exact hT
  obtain ⟨k, hk⟩ : ∃ k, k = K / T := ⟨_, rfl⟩
  rw [← hk] at hk0 hk1
  have hu : 0 ≤ x ^ 2 := sq_nonneg x
  have e1 : phi K T x ^ 2 = T ^ 2 * (x ^ 2 * (1 + (k * x ^ 2) ^ 2) ^ 2) := by
    unfold phi; rw [hk]; field_simp
  have e2 : phiW K T x * phi K T x = T * (x ^ 2 * (((k * x ^ 2) ^ 2) ^ 2 - 1)) := by
    unfold phi phiW; rw [hk]; field_simp; ring
  have e3 : phiW K T x ^ 2 = x ^ 2 * ((k * x ^ 2) ^ 2 - 1) ^ 2 := by
    unfold phiW; rw [hk]; field_simp
  have e4 : phiTh K T x = 20 * T * ((1 + x ^ 2) * (1 + 5 * (k * x ^ 2) ^ 2)) := by
    unfold phiTh; rw [hk]; field_simp
  rw [mul_assoc 2, e1, e2, e3, e4]
  have hsu : k * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left hu hk1
  have hs0 : 0 ≤ k * x ^ 2 := by positivity
  generalize k * x ^ 2 = s at *
  generalize x ^ 2 = u at *
  have hZ : 0 ≤ u * (1 + s ^ 2) ^ 2 := by positivity
  have h1 : -(u * (1 + s ^ 2) ^ 2) ≤ u * ((s ^ 2) ^ 2 - 1) := by
    have : 0 ≤ u * (2 * (s ^ 2) ^ 2 + 2 * s ^ 2) := by positivity
    nlinarith
  have h2 : u * (s ^ 2 - 1) ^ 2 ≤ u * (1 + s ^ 2) ^ 2 := by
    have : 0 ≤ u * (4 * s ^ 2) := by positivity
    nlinarith
  have h3 : (1 + u) * (1 + 5 * s ^ 2) - 1 ≤ 15 / 2 * (u * (1 + s ^ 2) ^ 2) := by
    have a1 : s ^ 2 ≤ s * u := by nlinarith
    have a2 : 2 * (s * u) ≤ u * (1 + s ^ 2) := by nlinarith [mul_nonneg hu (sq_nonneg (s - 1))]
    have a3 : 0 ≤ u * s ^ 2 := by positivity
    have a4 : 0 ≤ u * (s ^ 2) ^ 2 := by positivity
    nlinarith
  generalize u * (1 + s ^ 2) ^ 2 = Z at *
  generalize u * ((s ^ 2) ^ 2 - 1) = P at *
  generalize u * (s ^ 2 - 1) ^ 2 = Q at *
  generalize (1 + u) * (1 + 5 * s ^ 2) = W at *
  have b1 : T * -Z ≤ T * P := mul_le_mul_of_nonneg_left h1 hT0.le
  have b2 : n * Q ≤ n * Z := mul_le_mul_of_nonneg_left h2 (by linarith)
  have b3 : T * (W - 1) ≤ T * (15 / 2 * Z) := mul_le_mul_of_nonneg_left h3 hT0.le
  have b4 : 0 ≤ (T ^ 2 - 752 * T - n) * Z := by
    refine mul_nonneg ?_ hZ
    have : 10 ^ 10 * n ≤ T := by linarith
    nlinarith
  nlinarith

/-- P2 (B.54)-(B.59) after dividing by `T² / K`. -/
theorem r_coeff_core {s k a e : ℝ} (hs : 0 ≤ s) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    0 ≤ 4 * (s * (s ^ 4 - 1)) - e * (s * (s ^ 2 - 1) ^ 2)
      + (5 - 160 * a) * ((k + s) * (1 + 5 * s ^ 2)) + 1250000000 * a ^ 2 := by
  have hQ0 : 0 ≤ (k + s) * (1 + 5 * s ^ 2) := by positivity
  have hsq : 0 ≤ s * (s ^ 2 - 1) ^ 2 := by positivity
  have heq : e * (s * (s ^ 2 - 1) ^ 2) ≤ 1 / 10 * (s * (s ^ 2 - 1) ^ 2) :=
    mul_le_mul_of_nonneg_right he1 hsq
  rcases le_or_gt s 25 with h | h
  · have hQ : (k + s) * (1 + 5 * s ^ 2) ≤ 26 * 3126 := by
      have : s ^ 2 ≤ 625 := by nlinarith
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have h1 : -(41 / 10 * ((k + s) * (1 + 5 * s ^ 2))) ≤
        4 * (s * (s ^ 4 - 1)) - 1 / 10 * (s * (s ^ 2 - 1) ^ 2) := by
      have c1 : 0 ≤ s ^ 5 := by positivity
      have c2 : 0 ≤ s ^ 3 := by positivity
      have c3 : 0 ≤ k * (1 + 5 * s ^ 2) := by positivity
      nlinarith
    have h2 : 0 ≤ (9 / 10 - 160 * a + 8000 * a ^ 2) * ((k + s) * (1 + 5 * s ^ 2)) := by
      refine mul_nonneg ?_ hQ0
      nlinarith [sq_nonneg (a - 1 / 100)]
    have h3 : a ^ 2 * ((k + s) * (1 + 5 * s ^ 2)) ≤ a ^ 2 * (26 * 3126) :=
      mul_le_mul_of_nonneg_left hQ (sq_nonneg a)
    nlinarith [sq_nonneg a]
  · have hs3 : 0 < s ^ 3 := by positivity
    have h1 : (k + s) * (1 + 5 * s ^ 2) ≤ 156 / 25 * s ^ 3 := by
      have d1 : k + s ≤ 26 / 25 * s := by linarith
      have d2 : 1 + 5 * s ^ 2 ≤ 6 * s ^ 2 := by nlinarith
      calc _ ≤ 26 / 25 * s * (6 * s ^ 2) := mul_le_mul d1 d2 (by positivity) (by positivity)
        _ = _ := by ring
    have h2 : 3 * (s * (s ^ 4 - 1)) ≤ 4 * (s * (s ^ 4 - 1)) - 1 / 10 * (s * (s ^ 2 - 1) ^ 2) := by
      have d3 : 0 ≤ s * (s ^ 2 - 1) := by refine mul_nonneg hs ?_; nlinarith
      nlinarith [mul_nonneg d3 (by nlinarith : (0 : ℝ) ≤ s ^ 2 + 1),
        mul_nonneg d3 (by nlinarith : (0 : ℝ) ≤ (s ^ 2 + 1) - 1 / 10 * (s ^ 2 - 1))]
    have h3 : -(155 * ((k + s) * (1 + 5 * s ^ 2))) ≤
        (5 - 160 * a) * ((k + s) * (1 + 5 * s ^ 2)) := by nlinarith
    have h4 : 1000 * s ^ 3 ≤ 3 * (s * (s ^ 4 - 1)) := by
      have d4 : 625 * s ^ 3 ≤ s ^ 5 := by
        have : (625 : ℝ) ≤ s ^ 2 := by nlinarith
        calc 625 * s ^ 3 ≤ s ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_right this hs3.le
          _ = _ := by ring
      have d5 : s ≤ s ^ 3 := by
        have : (1 : ℝ) ≤ s ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hs]
      nlinarith
    nlinarith [sq_nonneg a]

/-- P2 (B.57), (B.59): the coefficient of `r²`. -/
theorem r_coeff {n K T x a : ℝ} (hn : 1 ≤ n) (hK : K = 10 ^ 10 * n) (hT : K ≤ T)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    -(T ^ 2 * a ^ 2 / (8 * n)) ≤ 4 * (phiW K T x * phi K T x) - n * phiW K T x ^ 2
      + (1 / 4 - 8 * a) * phiTh K T x := by
  have hn0 : 0 < n := by linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hT0 : 0 < T := by linarith
  have he : n / T ≤ 1 / 10 := by
    rw [div_le_iff₀ hT0]; linarith
  have h := r_coeff_core (s := K / T * x ^ 2) (k := K / T) (a := a) (e := n / T)
    (by positivity) (by positivity) (by rw [div_le_one hT0]; exact hT) ha0 ha1 (by positivity) he
  have key : 4 * (phiW K T x * phi K T x) - n * phiW K T x ^ 2
      + (1 / 4 - 8 * a) * phiTh K T x + T ^ 2 * a ^ 2 / (8 * n) =
      T ^ 2 / K * (4 * (K / T * x ^ 2 * ((K / T * x ^ 2) ^ 4 - 1))
        - n / T * (K / T * x ^ 2 * ((K / T * x ^ 2) ^ 2 - 1) ^ 2)
      + (5 - 160 * a) * ((K / T + K / T * x ^ 2) * (1 + 5 * (K / T * x ^ 2) ^ 2))
      + 1250000000 * a ^ 2) := by
    have hnK : T ^ 2 * a ^ 2 / (8 * n) = T ^ 2 / K * (1250000000 * a ^ 2) := by
      rw [hK]; field_simp; ring
    rw [hnK]; unfold phi phiW phiTh; field_simp; ring
  have : 0 ≤ T ^ 2 / K := by positivity
  linarith [mul_nonneg this h]

/-- `phiTh`, `phiW` are the partial derivatives of `Φ (θ, ω)`; chain rule along a curve. -/
theorem hasDerivAt_phi {K : ℝ} {th w : ℝ → ℝ} {th' w' t : ℝ} (hth : HasDerivAt th th' t)
    (hw : HasDerivAt w w' t) (hc : cos (20 * th t) ≠ 0) (hT : K - w t ≠ 0) :
    HasDerivAt (fun s => phi K (K - w s) (tan (20 * th s)))
      (phiTh K (K - w t) (tan (20 * th t)) * th' + phiW K (K - w t) (tan (20 * th t)) * w') t := by
  have h1 : HasDerivAt (fun s => tan (20 * th s)) ((1 + tan (20 * th t) ^ 2) * (20 * th')) t := by
    have h := (hasDerivAt_tan hc).comp t (hth.const_mul 20)
    have e : 1 / cos (20 * th t) ^ 2 = 1 + tan (20 * th t) ^ 2 := by
      rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq (20 * th t)]
    rw [e] at h; exact h
  have h2 : HasDerivAt (fun s => K - w s) (-w') t := by simpa using hw.const_sub K
  have h3 := (h2.mul h1).add (((hasDerivAt_const t (K ^ 2)).div h2 hT).mul (h1.pow 5))
  refine h3.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.div_apply]
  unfold phiTh phiW
  generalize tan (20 * th t) = x
  generalize K - w t = T at hT ⊢
  field_simp
  push_cast
  ring

/-- P2 (B.33)-(B.34), (B.44): the graph inequality after the two square completions. -/
theorem square_completion {m A c h S X W : ℝ} (hm : 0 < m)
    (hS : h ^ 2 - 2 * (A * X + c * (W - h - X)) + X ^ 2 + W ^ 2 / m ≤ S) :
    h ^ 2 - (A - c) ^ 2 - m * c ^ 2 + 2 * c * h ≤ S := by
  have h1 : W ^ 2 / m = (W - m * c) ^ 2 / m + 2 * c * W - m * c ^ 2 := by field_simp; ring
  have h2 : 0 ≤ (W - m * c) ^ 2 / m := by positivity
  nlinarith [sq_nonneg (X - (A - c))]


/-- P2 (B.36)-(B.38), for `v = (1 + χ² z²)^(-1/2)`. -/
theorem exponent_increase {e chi z v r T : ℝ} (he0 : 0 < e) (hz : 0 ≤ z)
    (hc0 : 0 ≤ chi) (hc1 : chi ≤ 1) (hcz : z ≤ 1 / 4 → chi = √e)
    (hv : v = 1 / √(1 + (chi * z) ^ 2)) (hr : r = chi * v * z) (hT : 1 ≤ T) :
    0 < v ∧ v ≤ 1 ∧ (T - log v) ^ 2 - T ^ 2 ≤ (6 * (r ^ 2 * z) + e / 8) * T ∧
      r ^ 2 / 4 - e / 64 ≤ r ^ 2 * z := by
  have hp : 0 < 1 + (chi * z) ^ 2 := by positivity
  have hsq : 0 < √(1 + (chi * z) ^ 2) := sqrt_pos.mpr hp
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv2 : v ^ 2 * (1 + (chi * z) ^ 2) = 1 := by
    rw [hv, div_pow, sq_sqrt hp.le]; field_simp
  have hr2 : r ^ 2 = 1 - v ^ 2 := by rw [hr]; linarith [hv2, (by ring :
    v ^ 2 * (1 + (chi * z) ^ 2) = v ^ 2 + (chi * v * z) ^ 2)]
  have hv1 : v ≤ 1 := by nlinarith [sq_nonneg r]
  have hvi : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0.ne'
  have hvi1 : 1 ≤ v⁻¹ := (one_le_inv₀ hv0).mpr hv1
  have hvis : v⁻¹ ^ 2 = 1 + (chi * z) ^ 2 := by
    have : v⁻¹ = √(1 + (chi * z) ^ 2) := by rw [hv]; simp
    rw [this, sq_sqrt hp.le]
  have hlog : 2 * T * (-log v) + (log v) ^ 2 ≤ 2 * T * (v⁻¹ - 1) := by
    have hl : 0 ≤ -log v := by linarith [log_nonpos hv0.le hv1]
    have h1 := quadratic_le_exp_of_nonneg hl
    rw [exp_neg, exp_log hv0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * T)
    have h3 : (log v) ^ 2 ≤ T * (log v) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hT
    linarith [(by ring : 2 * T * (1 + -log v + (-log v) ^ 2 / 2)
      = 2 * T + 2 * T * (-log v) + T * (log v) ^ 2)]
  have hsmall : z ≤ 1 / 4 → (chi * z) ^ 2 ≤ e / 16 := by
    intro h
    rw [hcz h, mul_pow, sq_sqrt he0.le]
    have : z ^ 2 ≤ 1 / 16 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this he0.le]
  have hvm : 2 * (v⁻¹ - 1) ≤ 6 * (r ^ 2 * z) + e / 8 := by
    rcases le_or_gt z (1 / 4) with h | h
    · have h1 := hsmall h
      have h2 : 0 ≤ r ^ 2 * z := by positivity
      nlinarith [sq_nonneg (v⁻¹ - 1)]
    · have h1 : v⁻¹ ≤ 1 + z := by
        have : (chi * z) ^ 2 ≤ z ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg z) (by nlinarith)
        nlinarith
      have h2 : 2 * (v⁻¹ - 1) = (2 * v⁻¹ - 1) * r ^ 2 - (1 - v) ^ 2 := by
        rw [hr2]; linear_combination (2 * v) * hvi
      have h3 : (2 * v⁻¹ - 1) * r ^ 2 ≤ 6 * z * r ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
      nlinarith [sq_nonneg (1 - v)]
  refine ⟨hv0, hv1, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hvm (by linarith : 0 ≤ T)]
  · rcases le_or_gt z (1 / 4) with h | h
    · have h1 : r ^ 2 ≤ e / 16 := by
        have : r ^ 2 = v ^ 2 * (chi * z) ^ 2 := by rw [hr]; ring
        rw [this]; nlinarith [hsmall h, sq_nonneg (chi * z)]
      have : 0 ≤ r ^ 2 * z := by positivity
      linarith
    · nlinarith [sq_nonneg r]


/-- P2 (B.45)-(B.47): expanding the square and separating the factors `ε` and `r²`. -/
theorem collect_terms {e r z b P W Q n : ℝ} (he : 0 < e) (hr : 0 < r) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hbr : b ≤ r) (hQ : 0 ≤ Q) (U : ℝ) (hU : |U| ≤ 4 * b) :
    e * (P ^ 2 + 2 * W * P - n * W ^ 2 - 4 * Q) + r ^ 2 * (4 * (W * P) - n * W ^ 2)
      - 8 * (r * b) * Q + 2 * (r ^ 2 * z) * Q ≤
    (√(r ^ 2 + e) * P) ^ 2 - (r ^ 2 / √(r ^ 2 + e) * P - √(r ^ 2 + e) * W) ^ 2
      - (n - 1) * (√(r ^ 2 + e) * W) ^ 2 + 2 * (√(r ^ 2 + e) * W) * (√(r ^ 2 + e) * P)
      - 2 * √(r ^ 2 + e) * Q * (U - r * z) := by
  have hp : 0 < r ^ 2 + e := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = √(r ^ 2 + e) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact sqrt_pos.mpr hp
  have hq2 : q ^ 2 = r ^ 2 + e := by rw [hq]; exact sq_sqrt hp.le
  have hqr : r ≤ q := by nlinarith
  rw [← hq]
  have h1 : (r ^ 2 / q * P - q * W) ^ 2
      = (r ^ 2 / q) ^ 2 * P ^ 2 - 2 * r ^ 2 * (W * P) + q ^ 2 * W ^ 2 := by field_simp; ring
  have h2 : (r ^ 2 / q) ^ 2 ≤ r ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : r ^ 2 * r ^ 2 ≤ r ^ 2 * q ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
    nlinarith
  have h3 : (r ^ 2 / q) ^ 2 * P ^ 2 ≤ r ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg P)
  have h4 : q * U ≤ 4 * (r * b) + 2 * e := by
    have g1 : q * U ≤ q * (4 * b) :=
      mul_le_mul_of_nonneg_left ((le_abs_self U).trans hU) hq0.le
    have g2 : 2 * (r * (q - r)) ≤ e := by nlinarith [sq_nonneg (q - r)]
    have g3 : (q - r) * b ≤ (q - r) * r := mul_le_mul_of_nonneg_left hbr (by linarith)
    nlinarith
  have h5 : r ^ 2 * z ≤ q * (r * z) := by
    have : 0 ≤ r * z := by positivity
    nlinarith
  have h6 : q * U * Q ≤ (4 * (r * b) + 2 * e) * Q := mul_le_mul_of_nonneg_right h4 hQ
  have h7 : r ^ 2 * z * Q ≤ q * (r * z) * Q := mul_le_mul_of_nonneg_right h5 hQ
  rw [h1]
  have e1 : (q * P) ^ 2 = r ^ 2 * P ^ 2 + e * P ^ 2 := by rw [mul_pow, hq2]; ring
  have e2 : (q * W) ^ 2 = r ^ 2 * W ^ 2 + e * W ^ 2 := by rw [mul_pow, hq2]; ring
  have e3 : 2 * (q * W) * (q * P) = 2 * (r ^ 2 + e) * (W * P) := by rw [← hq2]; ring
  have e4 : 2 * q * Q * (U - r * z) = 2 * (q * U * Q) - 2 * (q * (r * z) * Q) := by ring
  rw [e1, e2, e3, e4, hq2]
  nlinarith

/-- P2 (B.48)-(B.51): combining the two coefficient bounds with the change of `(K - ω)²`. -/
theorem pointwise_loss {n T T' b e r0 z F W P Q : ℝ} (hn : 2 ≤ n) (hT : 10 ^ 10 ≤ T)
    (he0 : 0 < e) (hrpos : 0 < r0) (hz : 0 < z) (hQ : 20 * T ≤ Q)
    (hE : -(101 * T) ≤ F - 5 * Q - T)
    (hR : -(T ^ 2 * (b / r0) ^ 2 / (8 * n)) ≤
      4 * (W * P) - n * W ^ 2 + (1 / 4 - 8 * (b / r0)) * Q)
    (hexp : T' ^ 2 - T ^ 2 ≤ (6 * (r0 ^ 2 * z) + e / 8) * T)
    (hrz : r0 ^ 2 / 4 - e / 64 ≤ r0 ^ 2 * z) :
    -((b ^ 2 / (8 * n) + 100 * e) * T ^ 2) ≤
      e * (F - 4 * Q) + r0 ^ 2 * (4 * (W * P) - n * W ^ 2)
      - 8 * (r0 * b) * Q + 2 * (r0 ^ 2 * z) * Q - (T' ^ 2 - T ^ 2) := by
  have hT0 : 0 < T := by linarith
  have g1 := mul_le_mul_of_nonneg_left hE he0.le
  have g2 := mul_le_mul_of_nonneg_left hR (sq_nonneg r0)
  have g3 : r0 ^ 2 * (T ^ 2 * (b / r0) ^ 2 / (8 * n)) = b ^ 2 / (8 * n) * T ^ 2 := by
    field_simp
  have g4 : r0 ^ 2 * ((1 / 4 - 8 * (b / r0)) * Q) = r0 ^ 2 / 4 * Q - 8 * (r0 * b) * Q := by
    field_simp
  have g5 : 0 ≤ r0 ^ 2 * z := by positivity
  have g6 : (r0 ^ 2 / 4 - e / 64) * Q ≤ r0 ^ 2 * z * Q :=
    mul_le_mul_of_nonneg_right hrz (by linarith)
  have g7 : r0 ^ 2 * z * (20 * T) ≤ r0 ^ 2 * z * Q := mul_le_mul_of_nonneg_left hQ g5
  have g8 : 0 ≤ r0 ^ 2 * z * T := mul_nonneg g5 hT0.le
  have g9 : 0 ≤ e * Q := mul_nonneg he0.le (by linarith)
  have g10 : 0 ≤ e * T := by positivity
  have g11 : e * (101 * T) ≤ 100 * e * T ^ 2 := by
    have : 101 * T ≤ 100 * T ^ 2 := by nlinarith
    nlinarith
  have g12 : r0 ^ 2 * (4 * (W * P) - n * W ^ 2 + (1 / 4 - 8 * (b / r0)) * Q)
      = r0 ^ 2 * (4 * (W * P) - n * W ^ 2) + r0 ^ 2 * ((1 / 4 - 8 * (b / r0)) * Q) := by ring
  rw [g12, g4, mul_neg, g3] at g2
  have g13 : (b ^ 2 / (8 * n) + 100 * e) * T ^ 2 = b ^ 2 / (8 * n) * T ^ 2 + 100 * e * T ^ 2 := by
    ring
  have g14 : e * (F - 5 * Q - T) = e * (F - 4 * Q) - e * Q - e * T := by ring
  have g15 : (r0 ^ 2 / 4 - e / 64) * Q = r0 ^ 2 / 4 * Q - e * Q / 64 := by ring
  have g16 : r0 ^ 2 * z * (20 * T) = 20 * (r0 ^ 2 * z * T) := by ring
  have g17 : (6 * (r0 ^ 2 * z) + e / 8) * T = 6 * (r0 ^ 2 * z * T) + e * T / 8 := by ring
  have g18 : e * -(101 * T) = -(e * (101 * T)) := by ring
  rw [g14, g18] at g1
  rw [g15] at g6
  rw [g16] at g7
  rw [g17] at hexp
  rw [g13]
  linarith

/-- P2 Lemma 4.6 (iii), eq. (4.9), at a point with `df ≠ 0`, along an integral curve of `U`.
`S` is the change `Sc_ω̂(ĝ) - Sc_ω(g)`. The geometric input is only `hS`, the inequality (B.33) for
the graph metric; `U(𝓗)` is computed from the prescribed equation by the chain rule. -/
theorem one_component_loss {n K e δ Lh chi z v r0 b X UG Uw H' S : ℝ} {r G f w : ℝ → ℝ}
    (hn : 2 ≤ n) (hK : K = 10 ^ 10 * n) (he0 : 0 < e) (hδ : 0 < δ) (hL : 0 < Lh)
    (hz : 0 < z) (hc0 : 0 < chi) (hc1 : chi ≤ 1) (hcz : z ≤ 1 / 4 → chi = √e)
    (hv : v = 1 / √(1 + (chi * z) ^ 2)) (hr0 : r0 = chi * v * z) (hrr : r 0 = r0)
    (dr : HasDerivAt r (r0 * X) 0) (dG : HasDerivAt G UG 0) (df : HasDerivAt f (r0 * z) 0)
    (dw : HasDerivAt w Uw 0) (hθ : |(G 0 - Lh * f 0) / δ| < π / 40) (hw : w 0 ≤ 0)
    (hb : 0 ≤ b) (hbr : b ≤ r0) (hUG : |UG| ≤ 4 * Lh * b)
    (dH : HasDerivAt (fun s => Lh / δ * √(r s ^ 2 + e) *
      phi K (K - w s) (tan (20 * ((G s - Lh * f s) / δ)))) H' 0)
    (hS : (Lh / δ * √(r 0 ^ 2 + e) * phi K (K - w 0) (tan (20 * ((G 0 - Lh * f 0) / δ)))) ^ 2
      - 2 * H' + X ^ 2 + (Lh / δ * √(r 0 ^ 2 + e) *
        phi K (K - w 0) (tan (20 * ((G 0 - Lh * f 0) / δ))) + Uw + X) ^ 2 / (n - 1) ≤ S) :
    -(Lh ^ 2 / δ ^ 2 * (b ^ 2 / (8 * n) + 100 * e) * (K - (w 0 + log v)) ^ 2) ≤
      S - Lh ^ 2 / δ ^ 2 * ((K - (w 0 + log v)) ^ 2 - (K - w 0) ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hK1 : 10 ^ 10 ≤ K := by rw [hK]; linarith
  have hTK : K ≤ K - w 0 := by linarith
  have hT0 : 0 < K - w 0 := by linarith
  have hcos : cos (20 * ((G 0 - Lh * f 0) / δ)) ≠ 0 := by
    have h := abs_lt.mp hθ
    exact (cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩).ne'
  obtain ⟨hv0, hv1, hexp, hrz⟩ := exponent_increase (T := K - w 0) he0 hz.le hc0.le hc1 hcz hv hr0
    (by linarith)
  have hrpos : 0 < r0 := by rw [hr0]; positivity
  have hq : 0 < r0 ^ 2 + e := by positivity
  have dth : HasDerivAt (fun s => (G s - Lh * f s) / δ) ((UG - Lh * (r0 * z)) / δ) 0 :=
    (dG.sub (df.const_mul Lh)).div_const δ
  have dphi := hasDerivAt_phi (K := K) dth dw hcos hT0.ne'
  have dq : HasDerivAt (fun s => √(r s ^ 2 + e)) (r0 ^ 2 / √(r0 ^ 2 + e) * X) 0 := by
    have h := ((dr.pow 2).add_const e).sqrt (by simpa [hrr] using hq.ne')
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, hrr]
    have : √(r0 ^ 2 + e) ≠ 0 := (sqrt_pos.mpr hq).ne'
    field_simp; push_cast; ring
  have hH := dH.unique ((dq.const_mul (Lh / δ)).mul dphi)
  simp only [hrr] at hS hH
  have hQ := le_phiTh (K := K) (x := tan (20 * ((G 0 - Lh * f 0) / δ))) hT0
  have hE := eps_coeff (x := tan (20 * ((G 0 - Lh * f 0) / δ))) (by linarith : 1 ≤ n) hK hTK
  have hR := r_coeff (x := tan (20 * ((G 0 - Lh * f 0) / δ))) (a := b / r0) (by linarith : 1 ≤ n)
    hK hTK (by positivity) (by rw [div_le_one hrpos]; exact hbr)
  have hlogv : log v ≤ 0 := log_nonpos hv0.le hv1
  generalize tan (20 * ((G 0 - Lh * f 0) / δ)) = x at *
  have hC := collect_terms (P := phi K (K - w 0) x) (W := phiW K (K - w 0) x)
    (Q := phiTh K (K - w 0) x) (n := n) he0 hrpos hz.le hb hbr (by linarith) (UG / Lh)
    (by rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith)
  have hsqr := (sqrt_pos.mpr hq).ne'
  generalize √(r0 ^ 2 + e) = q at *
  generalize phi K (K - w 0) x = P at *
  generalize phiW K (K - w 0) x = W at *
  generalize phiTh K (K - w 0) x = Q at *
  have hsc := square_completion (m := n - 1) (A := Lh / δ * (r0 ^ 2 / q * P))
    (c := Lh / δ * (q * W)) (h := Lh / δ * q * P) (X := X)
    (W := Lh / δ * q * P + Uw + X)
    (S := S + 2 * (Lh / δ * q * (Q * ((UG - Lh * (r0 * z)) / δ)))) (by linarith)
    (by rw [hH] at hS; linarith)
  have hmain : Lh ^ 2 / δ ^ 2 * (e * (P ^ 2 + 2 * W * P - n * W ^ 2 - 4 * Q)
      + r0 ^ 2 * (4 * (W * P) - n * W ^ 2) - 8 * (r0 * b) * Q + 2 * (r0 ^ 2 * z) * Q) ≤ S := by
    refine (mul_le_mul_of_nonneg_left hC (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (sub_le_iff_le_add.mpr hsc)
    field_simp
  have hloss : -((b ^ 2 / (8 * n) + 100 * e) * (K - w 0) ^ 2) ≤
      e * (P ^ 2 + 2 * W * P - n * W ^ 2 - 4 * Q) + r0 ^ 2 * (4 * (W * P) - n * W ^ 2)
      - 8 * (r0 * b) * Q + 2 * (r0 ^ 2 * z) * Q
      - ((K - w 0 - log v) ^ 2 - (K - w 0) ^ 2) :=
    pointwise_loss (F := P ^ 2 + 2 * W * P - n * W ^ 2) hn (by linarith) he0 hrpos hz hQ hE hR hexp hrz
  have hTT : (K - w 0) ^ 2 ≤ (K - w 0 - log v) ^ 2 :=
    pow_le_pow_left₀ hT0.le (by linarith only [hlogv]) 2
  have hco : 0 ≤ b ^ 2 / (8 * n) + 100 * e := by positivity
  have h1 := mul_le_mul_of_nonneg_left hTT hco
  have h2 := mul_le_mul_of_nonneg_left ((neg_le_neg h1).trans hloss)
    (by positivity : 0 ≤ Lh ^ 2 / δ ^ 2)
  rw [show K - (w 0 + log v) = K - w 0 - log v by ring]
  rw [mul_sub] at h2
  rw [mul_assoc, ← mul_neg]
  exact h2.trans (sub_le_sub_right hmain _)

/-- P2 (4.28): the trace budget is the fibre dimension `n`, whatever `q` is. -/
theorem telescoping_trace {n q : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (U : ℕ → Fin n → ℝ) (h0 : P 0 = 1)
    (hstep : ∀ i, P (i + 1) = P i - Matrix.vecMulVec (U i) (U i))
    (hpos : (P q).PosSemidef) :
    ∑ i ∈ Finset.range q, ∑ j, (U i j) ^ 2 ≤ n := by
  have h : ∀ m, (P m).trace = n - ∑ i ∈ Finset.range m, ∑ j, (U i j) ^ 2 := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [hstep, Matrix.trace_sub, ih, Finset.sum_range_succ]
      simp [Matrix.trace, Matrix.vecMulVec_apply, pow_two]; ring
  have := hpos.trace_nonneg
  rw [h q] at this; linarith

/-- P2 Lemma 4.8 (iii): one pass over all `q` coordinates, with a loss independent of `q`.
Here `T i = -ω_i`, `S i` is the weighted scalar curvature, `b i = |U_i|_{g₀}`. -/
theorem one_pass {q : ℕ} {n c : ℝ} (hq : 0 < q) (hn : 0 < n) (hc : 0 ≤ c) (S T b : ℕ → ℝ)
    (hT0 : 0 ≤ T 0) (hT : ∀ i, T i ≤ T (i + 1))
    (hstep : ∀ i < q, -(c * (b i ^ 2 / (8 * n) + 100 * (1 / (1000 * q))) * T (i + 1) ^ 2)
      ≤ (S (i + 1) - c * T (i + 1) ^ 2) - (S i - c * T i ^ 2))
    (htr : ∑ i ∈ Finset.range q, b i ^ 2 ≤ n) :
    S 0 - c * T 0 ^ 2 ≤ S q - c / 2 * T q ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hmono : Monotone T := monotone_nat_of_le_succ hT
  have h : ∀ m ≤ q, (S 0 - c * T 0 ^ 2) - c * T q ^ 2 *
      ∑ i ∈ Finset.range m, (b i ^ 2 / (8 * n) + 100 * (1 / (1000 * (q : ℝ))))
      ≤ S m - c * T m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      have h3 : T (m + 1) ^ 2 ≤ T q ^ 2 :=
        pow_le_pow_left₀ (hT0.trans (hmono (Nat.zero_le _))) (hmono hm) 2
      have h4 : 0 ≤ c * (b m ^ 2 / (8 * n) + 100 * (1 / (1000 * (q : ℝ)))) := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      rw [Finset.sum_range_succ, mul_add]; linarith
  have h1 := h q le_rfl
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at h1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 : (q : ℝ) * (100 * (1 / (1000 * q))) = 1 / 10 := by field_simp; norm_num
  have h3 : (∑ i ∈ Finset.range q, b i ^ 2) / (8 * n) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : 0 ≤ c * T q ^ 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  rw [h2, mul_add] at h1
  linarith

/-- P2 (4.32)-(4.34): any number of passes costs at most `K² L² / (8 R²)`. -/
theorem all_passes {c0 K : ℝ} (hc0 : 0 ≤ c0) (S T : ℕ → ℝ) (hTK : T 0 = K)
    (hpass : ∀ k, S k - c0 / 8 ^ (k + 1) * T k ^ 2
      ≤ S (k + 1) - c0 / 8 ^ (k + 1) / 2 * T (k + 1) ^ 2) (k : ℕ) :
    S 0 - K ^ 2 * c0 / 8 ≤ S k := by
  have h : ∀ k, S 0 - K ^ 2 * c0 / 8 ≤ S k - c0 / 8 ^ (k + 1) * T k ^ 2 := by
    intro k
    induction k with
    | zero => rw [hTK]; apply le_of_eq; ring
    | succ k ih =>
      have h1 := hpass k
      have h2 : c0 / 8 ^ (k + 1 + 1) * T (k + 1) ^ 2 ≤ c0 / 8 ^ (k + 1) / 2 * T (k + 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h3 : 0 ≤ c0 / 8 ^ (k + 1) := by positivity
        have h4 : c0 / 8 ^ (k + 1 + 1) = c0 / 8 ^ (k + 1) / 8 := by rw [pow_succ (8 : ℝ) (k + 1)]; field_simp
        rw [h4]; linarith
      linarith
  have h1 := h k
  have h2 : 0 ≤ c0 / 8 ^ (k + 1) * T k ^ 2 := by positivity
  linarith

/-- P2 (4.31): the pass coefficient `L_{k}² / (16 δ_{k+1}²)` equals `8^-(k+1) L² / R²`. -/
theorem pass_coefficient {L R : ℝ} (hR : 0 < R) (k : ℕ) (d2 : ℝ) (hd : d2 = R ^ 2 / 2 ^ (k + 1)) :
    (L / 4 ^ k) ^ 2 / (16 * d2) = L ^ 2 / R ^ 2 / 8 ^ (k + 1) := by
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h8 : (8 : ℝ) ^ k = (2 ^ k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hd, pow_succ (8 : ℝ) k, pow_succ (2 : ℝ) k, h4, h8]; field_simp; ring

end PscP2

#print axioms PscP2.one_component_loss
#print axioms PscP2.telescoping_trace
#print axioms PscP2.one_pass
#print axioms PscP2.all_passes
#print axioms PscP2.pass_coefficient
#print axioms PscP2.abs_phiW_le
