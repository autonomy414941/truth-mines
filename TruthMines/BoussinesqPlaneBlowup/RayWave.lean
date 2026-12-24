import TruthMines.BoussinesqPlaneBlowup.RayCompare
import TruthMines.BoussinesqPlaneBlowup.RayLimit
import TruthMines.BoussinesqPlaneBlowup.TiltReturn

/-!
# Waves on a tilted layer in rescaled time

The amplitude `u` and the rescaled flux `v` of a wave solve `u' = b v`, `v' = a u`, where `a` is close
to `horizontal κ` and `b` is close to `accShear κ ^ (-2)` away from `γ = 0`. We prove the exponential
growth at times below `√δ`, bounds for the wave which starts with zero flux, and compare two waves by
their Wronskian.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- The rescaled time interval. -/
abbrev J : Set ℝ := Icc (0 : ℝ) (23 / 5)

/-- Coefficients of the wave equation which are close to their limits. -/
structure Coef (κ δ : ℝ) (a a' b : ℝ → ℝ) : Prop where
  κl : 19 / 100 ≤ κ
  κu : κ ≤ 23 / 100
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 10 ^ 20
  cb : ContinuousOn b J
  da : ∀ γ ∈ J, HasDerivWithinAt a (a' γ) J γ
  a_near : ∀ γ ∈ J, |a γ - horizontal κ γ| ≤ 1 / 2000
  a'_near : ∀ γ ∈ J, |a' γ - slope κ γ| ≤ 1 / 100
  b_pos : ∀ γ ∈ J, 0 < b γ
  b_le : ∀ γ ∈ J, b γ * accShear κ γ ^ 2 ≤ 101 / 100
  b_in : ∀ γ ∈ Icc 0 (√δ), 3 / 4 ≤ b γ * δ ^ 2 ∧ b γ * δ ^ 2 ≤ 101 / 100
  le_b : ∀ γ ∈ Icc (1 / 100 : ℝ) (23 / 5), 99 / 100 ≤ b γ * accShear κ γ ^ 2
  le_b_inner : ∀ γ ∈ Icc (0 : ℝ) (1 / 100), 1 ≤ b γ * (2 * δ + 101 / 100 * (γ ^ 2 / 2)) ^ 2

namespace Coef

variable {κ δ : ℝ} {a a' b : ℝ → ℝ}

theorem range (h : Coef κ δ a a' b) {γ : ℝ} (hγ : γ ∈ J) : InRange κ γ := ⟨h.κl, h.κu, hγ.1, hγ.2⟩

theorem ca (h : Coef κ δ a a' b) : ContinuousOn a J := fun γ hγ => (h.da γ hγ).continuousWithinAt

theorem sqrt_pos (h : Coef κ δ a a' b) : 0 < √δ := Real.sqrt_pos.mpr h.δ0

theorem sqrt_le (h : Coef κ δ a a' b) : √δ ≤ 1 / 10 ^ 10 := by
  rw [Real.sqrt_le_left (by norm_num)]
  exact h.δ1.trans_eq (by norm_num)

theorem sq_sqrt (h : Coef κ δ a a' b) : √δ * √δ = δ := Real.mul_self_sqrt h.δ0.le

theorem le_sqrt (h : Coef κ δ a a' b) : δ ≤ √δ / 10 := by
  have h1 := h.sq_sqrt
  have h2 := mul_le_mul_of_nonneg_left h.sqrt_le h.sqrt_pos.le
  linarith [h.sqrt_pos]

theorem a_le (h : Coef κ δ a a' b) {γ : ℝ} (hγ : γ ∈ J) : a γ ≤ 8 / 5 := by
  linarith [(abs_le.mp (h.a_near γ hγ)).2, (h.range hγ).horizontal_le]

theorem le_a (h : Coef κ δ a a' b) {γ : ℝ} (hγ : γ ∈ J) : -(8 / 5) ≤ a γ := by
  linarith [(abs_le.mp (h.a_near γ hγ)).1, (h.range hγ).le_horizontal]

theorem le_a_one (h : Coef κ δ a a' b) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) : 1 / 2 ≤ a γ := by
  have hJ : γ ∈ J := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  linarith [(abs_le.mp (h.a_near γ hJ)).1, (h.range hJ).le_horizontal_one hγ.2]

theorem le_a_inner (h : Coef κ δ a a' b) {γ : ℝ} (hγ : γ ∈ Icc 0 (√δ)) : 99 / 100 ≤ a γ := by
  have h1 := hγ.2.trans h.sqrt_le
  have hJ : γ ∈ J := ⟨hγ.1, h1.trans (by norm_num)⟩
  have h2 : γ ^ 2 ≤ (1 / 10 ^ 10) ^ 2 := pow_le_pow_left₀ hγ.1 h1 2
  have h3 := (h.range hJ).one_sub_le_horizontal
  have h4 := (abs_le.mp (h.a_near γ hJ)).1
  norm_num at h2
  linarith

end Coef

/-! ### Early growth -/

section Early

variable {κ δ : ℝ} {a a' b u v : ℝ → ℝ}

/-- On `[0, δ]` the flux recovers from a slightly negative start. -/
theorem flux_first (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu : ∀ γ ∈ J, 0 ≤ u γ)
    (h0 : -(δ / 10) * u 0 ≤ v 0) :
    ∀ γ ∈ Icc 0 δ, (-(δ / 10) + 13 / 20 * γ) * u γ ≤ v γ := by
  have hδ := h.le_sqrt
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  have hsub : Icc 0 δ ⊆ J := Icc_subset_Icc_right (by linarith)
  refine (hs.mono le_rfl (by linarith)).lower (h.cb.mono hsub) (P' := fun _ => 13 / 20)
    (by fun_prop) (fun x _ => ?_) (fun x hx => hu x (hsub hx)) (fun x hx => ?_) (by simpa using h0)
  · have := ((hasDerivAt_id x).const_mul (13 / 20 : ℝ)).const_add (-(δ / 10))
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  · have hx' : x ∈ Icc 0 (√δ) := ⟨hx.1, by linarith [hx.2]⟩
    have h3 := h.le_a_inner hx'
    have h4 := (h.b_in x hx').2
    have h5 : (-(δ / 10) + 13 / 20 * x) ^ 2 ≤ (55 / 100 * δ) ^ 2 := by
      have := hx.1; have := hx.2
      exact sq_le_sq' (by linarith [h.δ0]) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 (h.b_pos x (hsub ⟨hx.1, hx.2.le⟩)).le
    nlinarith

/-- On `[δ, √δ]` the flux dominates `δ u / 2`. -/
theorem flux_second (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu : ∀ γ ∈ J, 0 ≤ u γ)
    (h0 : -(δ / 10) * u 0 ≤ v 0) : ∀ γ ∈ Icc δ (√δ), δ / 2 * u γ ≤ v γ := by
  have hδ := h.le_sqrt
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  have hδ0 := h.δ0
  have hsub : Icc δ (√δ) ⊆ J := Icc_subset_Icc hδ0.le (by linarith)
  refine (hs.mono hδ0.le (by linarith)).lower (h.cb.mono hsub) (P := fun _ => δ / 2)
    (P' := fun _ => 0) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
    (fun x hx => hu x (hsub hx)) (fun x hx => ?_) ?_
  · have hx' : x ∈ Icc 0 (√δ) := ⟨hδ0.le.trans hx.1, hx.2.le⟩
    have h3 := h.le_a_inner hx'
    have h4 := (h.b_in x hx').2
    nlinarith
  · have h3 := flux_first h hs hu h0 δ ⟨hδ0.le, le_rfl⟩
    have h4 := mul_nonneg hδ0.le (hu δ ⟨hδ0.le, by linarith⟩)
    change δ / 2 * u δ ≤ v δ
    nlinarith

theorem flux_nonneg (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu : ∀ γ ∈ J, 0 ≤ u γ)
    (h0 : -(δ / 10) * u 0 ≤ v 0) : ∀ γ ∈ Icc δ 1, 0 ≤ v γ := by
  have hδ := h.le_sqrt
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  have hδ0 := h.δ0
  have hsub : Icc δ 1 ⊆ J := Icc_subset_Icc hδ0.le (by norm_num)
  have key := (hs.mono hδ0.le (by norm_num : (1 : ℝ) ≤ 23 / 5)).lower (h.cb.mono hsub)
    (P := fun _ => 0) (P' := fun _ => 0) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
    (fun x hx => hu x (hsub hx)) (fun x hx => ?_) ?_
  · intro x hx; simpa using key x hx
  · have h3 := h.le_a_one ⟨hδ0.le.trans hx.1, hx.2.le⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    linarith
  · have h3 := flux_second h hs hu h0 δ ⟨le_rfl, by linarith⟩
    have h4 := mul_nonneg hδ0.le (hu δ ⟨hδ0.le, by linarith⟩)
    simp only [zero_mul]
    linarith

theorem amp_mono (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) {y₀ y₁ : ℝ} (h0 : 0 ≤ y₀)
    (h1 : y₁ ≤ 23 / 5) (hv : ∀ γ ∈ Icc y₀ y₁, 0 ≤ v γ) :
    ∀ x ∈ Icc y₀ y₁, ∀ y ∈ Icc y₀ y₁, x ≤ y → u x ≤ u y := by
  intro x hx y hy hxy
  have h2 := (hs.mono (h0.trans hx.1) (hy.2.trans h1)).exp_le (m := 0) (fun z hz => ?_) y
    ⟨hxy, le_rfl⟩
  · simpa using h2
  · rw [zero_mul]
    have hz' : z ∈ Icc y₀ y₁ := ⟨hx.1.trans hz.1, hz.2.le.trans hy.2⟩
    exact mul_nonneg (h.b_pos z ⟨h0.trans hz'.1, hz'.2.trans h1⟩).le (hv z hz')

/-- The amplitude grows by an exponentially large factor on `[√δ / 10, √δ]`. -/
theorem amp_growth (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu : ∀ γ ∈ J, 0 ≤ u γ)
    (h0 : -(δ / 10) * u 0 ≤ v 0) : u (√δ / 10) * Real.exp (27 / (80 * √δ)) ≤ u (√δ) := by
  have hδ := h.le_sqrt
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  have hδ0 := h.δ0
  have key := (hs.mono (y₀ := √δ / 10) (y₁ := √δ) (by linarith) (by linarith)).exp_le
    (m := 3 / (8 * δ)) (fun x hx => ?_) (√δ) ⟨by linarith, le_rfl⟩
  · have e : 3 / (8 * δ) * (√δ - √δ / 10) = 27 / (80 * √δ) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (216 : ℝ) * h.sq_sqrt
    rwa [e] at key
  · have hx0 : δ ≤ x := hδ.trans hx.1
    have hxJ : x ∈ J := ⟨hδ0.le.trans hx0, by linarith [hx.2]⟩
    have h3 := flux_second h hs hu h0 x ⟨hx0, hx.2.le⟩
    have h4 := (h.b_in x ⟨hδ0.le.trans hx0, hx.2.le⟩).1
    have h5 : 3 / (8 * δ) ≤ b x * (δ / 2) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc 3 / (8 * δ) * u x ≤ b x * (δ / 2) * u x := mul_le_mul_of_nonneg_right h5 (hu x hxJ)
      _ = b x * (δ / 2 * u x) := by ring
      _ ≤ b x * v x := mul_le_mul_of_nonneg_left h3 (h.b_pos x hxJ).le

end Early

/-! ### The wave with zero initial flux -/

section Model

variable {κ δ : ℝ} {a a' b u v : ℝ → ℝ}

theorem model_pos_lower (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu0 : u 0 = 1)
    (hv0 : v 0 = 0) : (∀ γ ∈ J, 0 < u γ) ∧ ∀ γ ∈ J, low γ * accShear κ γ * u γ ≤ v γ := by
  have hP : ContinuousOn (fun γ => low γ * accShear κ γ) J := fun γ _ =>
    (hasDerivAt_low_mul κ γ).continuousAt.continuousWithinAt
  have hsub : ∀ γ ∈ Ico (0 : ℝ) (23 / 5), lowRate γ * accShear κ γ + low γ * shearRate κ γ ≤
      a γ - b γ * (low γ * accShear κ γ) ^ 2 := by
    intro γ hγ
    have hγ' := Ico_subset_Icc_self hγ
    have h1 := (h.range hγ').residual
    have h2 := (abs_le.mp (h.a_near γ hγ')).1
    have h3 := mul_le_mul_of_nonneg_right (h.b_le γ hγ') (sq_nonneg (low γ))
    have h4 : b γ * (low γ * accShear κ γ) ^ 2 = b γ * accShear κ γ ^ 2 * low γ ^ 2 := by ring
    rw [h4]
    linarith
  have h0 : low 0 * accShear κ 0 * u 0 ≤ v 0 := by simp [accShear, hv0]
  have hpos := hs.pos h.cb (fun x hx => (h.b_pos x hx).le) hP
    (fun x _ => (hasDerivAt_low_mul κ x).hasDerivWithinAt) hsub h0 (by rw [hu0]; exact one_pos)
  exact ⟨hpos, hs.lower h.cb hP (fun x _ => (hasDerivAt_low_mul κ x).hasDerivWithinAt)
    (fun x hx => (hpos x hx).le) hsub h0⟩

/-- Linear upper bound for the flux after a zero. -/
theorem flux_le (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu : ∀ γ ∈ J, 0 ≤ u γ)
    {y : ℝ} (hy : y ∈ J) (h0 : v y ≤ 0) : ∀ γ ∈ Icc y (23 / 5), v γ ≤ 8 / 5 * (γ - y) * u γ := by
  have hsub : Icc y (23 / 5) ⊆ J := Icc_subset_Icc_left hy.1
  refine (hs.mono hy.1 le_rfl).upper (h.cb.mono hsub) (P' := fun _ => 8 / 5) (by fun_prop)
    (fun x _ => ?_) (fun x hx => hu x (hsub hx)) (fun x hx => ?_) (by simpa using h0)
  · have := ((hasDerivAt_id x).sub_const y).const_mul (8 / 5 : ℝ)
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  · have hx' := hsub (Ico_subset_Icc_self hx)
    have h1 := h.a_le hx'
    have h2 := mul_nonneg (h.b_pos x hx').le (sq_nonneg (8 / 5 * (x - y)))
    linarith

theorem model_abs_le (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu0 : u 0 = 1)
    (hv0 : v 0 = 0) : ∀ γ ∈ J, |v γ| ≤ 8 * u γ := by
  obtain ⟨hpos, hlow⟩ := model_pos_lower h hs hu0 hv0
  intro γ hγ
  have h1 := flux_le h hs (fun x hx => (hpos x hx).le) (y := 0) ⟨le_rfl, by norm_num⟩ hv0.le γ hγ
  have h2 := hlow γ hγ
  have h3 := (hpos γ hγ).le
  have h4 := (h.range hγ).accShear_nonneg
  have h5 := (h.range hγ).accShear_le'
  have h6 := neg_le_low γ
  have h7 : -8 ≤ low γ * accShear κ γ := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith
  · have := mul_nonneg h3 (sub_nonneg.mpr hγ.2)
    nlinarith

theorem model_nearRay (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu0 : u 0 = 1)
    (hv0 : v 0 = 0) : IsNearRay κ δ (fun γ => v γ / u γ) a b := by
  obtain ⟨hpos, -⟩ := model_pos_lower h hs hu0 hv0
  refine ⟨hs.cv.div hs.cu fun x hx => (hpos x hx).ne', fun γ hγ => ?_, by simp [hv0],
    fun γ hγ => (h.a_near γ hγ).trans (by norm_num), fun γ hγ => (h.b_pos γ hγ).le, h.b_le, h.le_b,
    h.le_b_inner⟩
  have hu := (hpos γ (Ico_subset_Icc_self hγ)).ne'
  refine ((hs.dv γ hγ).div (hs.du γ hγ) hu).congr_deriv ?_
  field_simp

/-- The amplitude never falls below one half of an earlier value. -/
theorem model_le_two_mul (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu0 : u 0 = 1)
    (hv0 : v 0 = 0) : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → u x ≤ 2 * u y := by
  obtain ⟨hpos, hlow⟩ := model_pos_lower h hs hu0 hv0
  intro x hx y hy hxy
  have key := (hs.mono hx.1 hy.2).exp_le (m := -(1 / 10)) (fun z hz => ?_) y ⟨hxy, le_rfl⟩
  · have h1 := Real.add_one_le_exp (-(1 / 10) * (y - x))
    have h2 := (hpos x hx)
    have h3 : 1 / 2 ≤ Real.exp (-(1 / 10) * (y - x)) := by linarith [hx.1, hy.2]
    nlinarith
  · have hz' : z ∈ J := ⟨hx.1.trans hz.1, hz.2.le.trans hy.2⟩
    have h1 := hlow z hz'
    have h2 := (hpos z hz').le
    have h3 := (h.b_pos z hz').le
    have hr := h.range hz'
    have h4 : -(1 / 10) ≤ b z * (low z * accShear κ z) := by
      rcases le_total z (5 / 2) with hle | hge
      · have h5 := le_low hle
        have h6 := mul_nonneg h3 (mul_nonneg (by linarith : 0 ≤ low z) hr.accShear_nonneg)
        linarith
      · have h5 : 2 ≤ accShear κ z := le_trans (by nlinarith) hr.le_accShear
        have h6 := neg_le_low z
        have h7 := h.b_le z hz'
        have h8 : b z * accShear κ z ≤ 101 / 200 := by nlinarith [mul_nonneg h3 hr.accShear_nonneg]
        have h9 := mul_nonneg h3 hr.accShear_nonneg
        nlinarith
    calc -(1 / 10) * u z ≤ b z * (low z * accShear κ z) * u z := mul_le_mul_of_nonneg_right h4 h2
      _ = b z * (low z * accShear κ z * u z) := by ring
      _ ≤ b z * v z := mul_le_mul_of_nonneg_left h1 h3

theorem model_flux_pos (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu0 : u 0 = 1)
    (hv0 : v 0 = 0) : ∀ γ ∈ Icc (1 : ℝ) (5 / 2), 1 / 200 * u γ ≤ v γ := by
  obtain ⟨hpos, hlow⟩ := model_pos_lower h hs hu0 hv0
  intro γ hγ
  have hJ : γ ∈ J := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hpos γ hJ).le) (hlow γ hJ)
  have h1 := (h.range hJ).le_accShear
  have h2 := le_low hγ.2
  have h3 : 8 / 25 ≤ accShear κ γ := by nlinarith [hγ.1]
  nlinarith

/-- The wave is exponentially large from time one on. -/
theorem model_large (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu0 : u 0 = 1)
    (hv0 : v 0 = 0) : ∀ γ ∈ Icc (√δ) (23 / 5), Real.exp (27 / (80 * √δ)) ≤ 2 * u γ := by
  obtain ⟨hpos, hlow⟩ := model_pos_lower h hs hu0 hv0
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  intro γ hγ
  have hv : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ v x := fun x hx => by
    have hJ : x ∈ J := ⟨hx.1, by linarith [hx.2]⟩
    refine le_trans ?_ (hlow x hJ)
    exact mul_nonneg (mul_nonneg (by linarith [le_low (γ := x) (by linarith [hx.2])])
      (h.range hJ).accShear_nonneg) (hpos x hJ).le
  have h3 := amp_mono h hs le_rfl (by norm_num) hv 0 ⟨le_rfl, zero_le_one⟩ (√δ / 10)
    ⟨by linarith, by linarith⟩ (by linarith)
  have h4 := amp_growth h hs (fun x hx => (hpos x hx).le)
    (by rw [hu0, hv0]; linarith [h.δ0])
  have h5 := model_le_two_mul h hs hu0 hv0 (√δ) ⟨h2.le, by linarith⟩ γ ⟨h2.le.trans hγ.1, hγ.2⟩ hγ.1
  rw [hu0] at h3
  have h6 : Real.exp (27 / (80 * √δ)) ≤ u (√δ / 10) * Real.exp (27 / (80 * √δ)) :=
    le_mul_of_one_le_left (Real.exp_nonneg _) h3
  linarith

end Model

/-! ### Comparison of two waves -/

theorem wronskian_le {a₁ b₁ u₁ v₁ a₂ b₂ u₂ v₂ : ℝ → ℝ} {L ζ U₁ V₁ U₂ V₂ : ℝ} (hL : 0 ≤ L)
    (h₁ : Sys a₁ b₁ u₁ v₁ 0 L) (h₂ : Sys a₂ b₂ u₂ v₂ 0 L)
    (ha : ∀ x ∈ Icc 0 L, |a₁ x - a₂ x| ≤ ζ) (hb : ∀ x ∈ Icc 0 L, |b₁ x - b₂ x| ≤ ζ)
    (hu₁ : ∀ x ∈ Icc 0 L, |u₁ x| ≤ U₁) (hv₁ : ∀ x ∈ Icc 0 L, |v₁ x| ≤ V₁)
    (hu₂ : ∀ x ∈ Icc 0 L, |u₂ x| ≤ U₂) (hv₂ : ∀ x ∈ Icc 0 L, |v₂ x| ≤ V₂) :
    |(v₁ L * u₂ L - v₂ L * u₁ L) - (v₁ 0 * u₂ 0 - v₂ 0 * u₁ 0)| ≤
      ζ * (U₁ * U₂ + V₁ * V₂) * L := by
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun x => v₁ x * u₂ x - v₂ x * u₁ x)
    (f' := fun x => (a₁ x - a₂ x) * (u₁ x * u₂ x) + (b₂ x - b₁ x) * (v₁ x * v₂ x))
    (C := ζ * (U₁ * U₂ + V₁ * V₂)) ((h₁.cv.mul h₂.cu).sub (h₂.cv.mul h₁.cu))
    (fun x hx => (((h₁.dv x hx).mul (h₂.du x hx)).sub ((h₂.dv x hx).mul (h₁.du x hx))).congr_deriv
      (by ring)) (fun x hx => ?_) L ⟨hL, le_rfl⟩
  · simpa only [Real.norm_eq_abs, sub_zero] using key
  · have hx' := Ico_subset_Icc_self hx
    have hζ : 0 ≤ ζ := (abs_nonneg _).trans (ha x hx')
    have e1 : |(a₁ x - a₂ x) * (u₁ x * u₂ x)| ≤ ζ * (U₁ * U₂) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (ha x hx') (mul_le_mul (hu₁ x hx') (hu₂ x hx') (abs_nonneg _)
        ((abs_nonneg _).trans (hu₁ x hx'))) (by positivity) hζ
    have e2 : |(b₂ x - b₁ x) * (v₁ x * v₂ x)| ≤ ζ * (V₁ * V₂) := by
      rw [abs_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul (hb x hx') (mul_le_mul (hv₁ x hx') (hv₂ x hx') (abs_nonneg _)
        ((abs_nonneg _).trans (hv₁ x hx'))) (by positivity) hζ
    rw [Real.norm_eq_abs, mul_add]
    exact (abs_add_le _ _).trans (add_le_add e1 e2)

end TruthMines.BoussinesqPlaneBlowup.Ray
