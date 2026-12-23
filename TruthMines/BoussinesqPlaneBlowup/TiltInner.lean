import TruthMines.BoussinesqPlaneBlowup.TiltBarrier

/-!
# The ray equation near the start of a stage

For `γ ≤ 1/100` the limit equation is singular. Whatever its nonnegative initial value, the amplitude
is within a few per cent of `γ²/2` at `γ = 1/100`, provided the tilt `δ` is small.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- The algebra behind the supersolution of `inner_upper`. -/
theorem inner_algebra {m l V g : ℝ} (hm : 0 < m) (hl : 0 < l) (hlm : l ≤ 101 / 100 * m)
    (h : V * g * l ^ 2 ≤ 103 / 50 * m * V + V ^ 2) :
    (101 / 100 + V * g) * l ^ 2 < (103 / 100 * m + V) ^ 2 := by
  have h1 : l ^ 2 ≤ (101 / 100 * m) ^ 2 := by gcongr
  have h2 : 0 < m ^ 2 := by positivity
  have h3 : (101 / 100 + V * g) * l ^ 2 = 101 / 100 * l ^ 2 + V * g * l ^ 2 := by ring
  have h4 : (103 / 100 * m + V) ^ 2 = 10609 / 10000 * m ^ 2 + (103 / 50 * m * V + V ^ 2) := by ring
  have h5 : (101 / 100 * m) ^ 2 = 10201 / 10000 * m ^ 2 := by ring
  rw [h3, h4]
  rw [h5] at h1
  linarith

/-- The term `5 δ² / γ` pays for its own derivative. -/
theorem inner_extra {δ γ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 8) (h0 : 0 < γ)
    (h1 : γ ≤ 1 / 100) :
    5 * δ ^ 2 * γ⁻¹ * γ⁻¹ * (2 * δ + 101 / 100 * (γ ^ 2 / 2)) ^ 2 ≤
      103 / 50 * (γ ^ 2 / 2 + 2 * δ) * (5 * δ ^ 2 * γ⁻¹) + (5 * δ ^ 2 * γ⁻¹) ^ 2 := by
  have hγi : 0 < γ⁻¹ := inv_pos.mpr h0
  have hγγ : γ⁻¹ * γ = 1 := inv_mul_cancel₀ h0.ne'
  have hγ2 : γ ^ 2 ≤ 1 / 100 * γ := by nlinarith
  rcases le_total (2 * δ) γ with hc | hc
  · have h2 : 2 * δ + 101 / 100 * (γ ^ 2 / 2) ≤ 101 / 100 * γ := by linarith
    have h3 : γ⁻¹ * (2 * δ + 101 / 100 * (γ ^ 2 / 2)) ≤ 101 / 100 := by
      calc _ ≤ γ⁻¹ * (101 / 100 * γ) := by gcongr
        _ = 101 / 100 * (γ⁻¹ * γ) := by ring
        _ = 101 / 100 := by rw [hγγ, mul_one]
    have h4 : 2 * δ + 101 / 100 * (γ ^ 2 / 2) ≤ 101 / 100 * (γ ^ 2 / 2 + 2 * δ) := by linarith
    calc _ = 5 * δ ^ 2 * γ⁻¹ * (γ⁻¹ * (2 * δ + 101 / 100 * (γ ^ 2 / 2))) *
          (2 * δ + 101 / 100 * (γ ^ 2 / 2)) := by ring
      _ ≤ 5 * δ ^ 2 * γ⁻¹ * (101 / 100) * (101 / 100 * (γ ^ 2 / 2 + 2 * δ)) := by gcongr
      _ = 10201 / 10000 * (γ ^ 2 / 2 + 2 * δ) * (5 * δ ^ 2 * γ⁻¹) := by ring
      _ ≤ 103 / 50 * (γ ^ 2 / 2 + 2 * δ) * (5 * δ ^ 2 * γ⁻¹) := by
          have : 0 ≤ (γ ^ 2 / 2 + 2 * δ) * (5 * δ ^ 2 * γ⁻¹) := by positivity
          linarith
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
  · have h2 : 2 * δ + 101 / 100 * (γ ^ 2 / 2) ≤ 21 / 10 * δ := by linarith
    have h3 : (21 / 10 * δ) ^ 2 ≤ 5 * δ ^ 2 := by
      have : (21 / 10 * δ) ^ 2 = 441 / 100 * δ ^ 2 := by ring
      rw [this]; gcongr; norm_num
    calc _ ≤ 5 * δ ^ 2 * γ⁻¹ * γ⁻¹ * (21 / 10 * δ) ^ 2 := by gcongr
      _ ≤ 5 * δ ^ 2 * γ⁻¹ * γ⁻¹ * (5 * δ ^ 2) := by gcongr
      _ = (5 * δ ^ 2 * γ⁻¹) ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

namespace IsNearRay

variable {κ δ : ℝ} {R a b : ℝ → ℝ}

/-- After a short time the amplitude is at least `97/100` of its quasi-steady value. -/
theorem inner_lower (h : IsNearRay κ δ R a b) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 4) :
    97 / 200 * (1 / 100 : ℝ) ^ 2 ≤ R (1 / 100) := by
  have hsub : Icc (0 : ℝ) (1 / 100) ⊆ Icc 0 (23 / 5) := Icc_subset_Icc_right (by norm_num)
  have hder : ∀ x : ℝ, HasDerivAt (fun γ : ℝ => 97 / 200 * γ ^ 2) (97 / 100 * x) x := fun x => by
    have := ((hasDerivAt_id x).pow 2).const_mul (97 / 200)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp only [id]; ring
    · simp
  refine le_riccati (P := fun γ => 97 / 200 * γ ^ 2) (P' := fun γ => 97 / 100 * γ)
    (h.continuousOn.mono hsub)
    (fun x hx => h.hasDeriv x ⟨hx.1, hx.2.trans (by norm_num)⟩) (by simpa using h.init)
    (by fun_prop) (fun x _ => (hder x).hasDerivWithinAt) ?_ (1 / 100) ⟨by norm_num, le_rfl⟩
  intro γ hγ
  have h0 := hγ.1
  have h1 : γ ≤ 1 / 100 := hγ.2.le
  have hm := hsub ⟨h0, h1⟩
  have ha := (abs_le.mp (h.a_near γ hm)).1
  have hb := h.b_nonneg γ hm
  have hbK := h.b_le γ hm
  have hκγ : κ * γ ≤ 1 / 400 := by nlinarith
  have hκγ0 : 0 ≤ κ * γ := mul_nonneg hκ0 h0
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hK : 97 / 200 * γ ^ 2 ≤ 971 / 1000 * accShear κ γ := by
    have : accShear κ γ = γ ^ 2 * (1 / 2 - κ * γ / 6) := by simp only [accShear]; ring
    rw [this]; nlinarith
  have hK1 : accShear κ γ ≤ 1 / 10000 := by
    have : accShear κ γ = γ ^ 2 * (1 / 2 - κ * γ / 6) := by simp only [accShear]; ring
    rw [this]; nlinarith
  have hK0 : 0 ≤ accShear κ γ := by nlinarith
  have hhor : 1 - 1 / 10000 ≤ horizontal κ γ := by
    simp only [horizontal]; nlinarith
  have hS : b γ * (97 / 200 * γ ^ 2) ^ 2 ≤ 9523 / 10000 := by
    calc b γ * (97 / 200 * γ ^ 2) ^ 2 ≤ b γ * (971 / 1000 * accShear κ γ) ^ 2 := by gcongr
      _ = (971 / 1000) ^ 2 * (b γ * accShear κ γ ^ 2) := by ring
      _ ≤ (971 / 1000) ^ 2 * (101 / 100) := by gcongr
      _ ≤ 9523 / 10000 := by norm_num
  linarith

/-- After a short time the amplitude has forgotten a large initial value. -/
theorem inner_upper (h : IsNearRay κ δ R a b) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 4) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 10 ^ 8) :
    R (1 / 100) ≤ 103 / 100 * ((1 / 100 : ℝ) ^ 2 / 2 + 2 * δ) + 500 * δ ^ 2 := by
  have hsub : Icc (0 : ℝ) (1 / 100) ⊆ Icc 0 (23 / 5) := Icc_subset_Icc_right (by norm_num)
  set U : ℝ → ℝ := fun γ => 103 / 100 * (γ ^ 2 / 2 + 2 * δ) + 5 * δ ^ 2 * γ⁻¹ with hU
  have hder : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt U (103 / 100 * x - 5 * δ ^ 2 * (x ^ 2)⁻¹) x := fun x hx => by
    have h1 := ((((hasDerivAt_id x).pow 2).div_const 2).add_const (2 * δ)).const_mul (103 / 100)
    have h2 := (hasDerivAt_inv hx).const_mul (5 * δ ^ 2)
    refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp only [id]; ring
    · simp [hU]
  -- the supersolution starts above `R`
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ∀ γ ∈ Icc (0 : ℝ) (1 / 100), γ < η → R γ ≤ R 0 + 1 := by
    have hc := h.continuousOn 0 ⟨le_rfl, by norm_num⟩
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨η, hη0, hη⟩ := hc 1 one_pos
    refine ⟨η, hη0, fun γ hγ hlt => ?_⟩
    have := hη (hsub hγ) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hγ.1])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hR0 := h.init
  obtain ⟨s, hs0, hs1, hsη, hsU⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 100 ∧ s < η ∧
      R 0 + 1 ≤ 5 * δ ^ 2 * s⁻¹ := by
    refine ⟨min (1 / 100) (min (η / 2) (5 * δ ^ 2 / (R 0 + 1))), by positivity,
      min_le_left _ _, ?_, ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · have hle : min (1 / 100) (min (η / 2) (5 * δ ^ 2 / (R 0 + 1))) ≤ 5 * δ ^ 2 / (R 0 + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hpos : 0 < min (1 / 100) (min (η / 2) (5 * δ ^ 2 / (R 0 + 1))) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      calc (R 0 + 1) * min (1 / 100) (min (η / 2) (5 * δ ^ 2 / (R 0 + 1)))
          ≤ (R 0 + 1) * (5 * δ ^ 2 / (R 0 + 1)) := by gcongr
        _ = 5 * δ ^ 2 := by field_simp
  have key := riccati_le (P := U) (P' := fun x => 103 / 100 * x - 5 * δ ^ 2 * (x ^ 2)⁻¹)
    (x₀ := s) (x₁ := 1 / 100)
    (h.continuousOn.mono ((Icc_subset_Icc_left hs0.le).trans hsub))
    (fun x hx => h.hasDeriv x ⟨hs0.le.trans hx.1, hx.2.trans (by norm_num)⟩)
    ((hη s ⟨hs0.le, hs1⟩ hsη).trans (hsU.trans (le_add_of_nonneg_left (by positivity))))
    (fun x hx => (hder x (hs0.trans_le hx.1).ne').continuousAt.continuousWithinAt)
    (fun x hx => (hder x (hs0.trans_le hx.1).ne').hasDerivWithinAt) ?_ (1 / 100) ⟨hs1, le_rfl⟩
  · refine key.trans (le_of_eq ?_)
    simp only [hU]; norm_num; ring
  intro γ hγ
  have h0 : 0 < γ := hs0.trans_le hγ.1
  have h1 : γ ≤ 1 / 100 := hγ.2.le
  have hm := hsub ⟨h0.le, h1⟩
  have ha := (abs_le.mp (h.a_near γ hm)).2
  have hb := h.b_nonneg γ hm
  have hbl := h.le_b_inner γ ⟨h0.le, h1⟩
  have hκγ : κ * γ ≤ 1 / 400 := by nlinarith
  have hκγ0 : 0 ≤ κ * γ := mul_nonneg hκ0 h0.le
  have hK0 : 0 ≤ accShear κ γ := by
    have : accShear κ γ = γ ^ 2 * (1 / 2 - κ * γ / 6) := by simp only [accShear]; ring
    rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have hhor : horizontal κ γ ≤ 1 := by
    simp only [horizontal]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - κ * γ) hK0]
  have hm0 : 0 < γ ^ 2 / 2 + 2 * δ := by positivity
  have hℓ0 : 0 < 2 * δ + 101 / 100 * (γ ^ 2 / 2) := by positivity
  have hUℓ := inner_algebra (g := γ⁻¹) hm0 hℓ0 (by linarith) (inner_extra hδ0 hδ h0 h1)
  have hbU : 101 / 100 + 5 * δ ^ 2 * γ⁻¹ * γ⁻¹ < b γ * U γ ^ 2 := by
    have hb1 : 0 < b γ := by
      rcases hb.eq_or_lt with hb0 | hb0
      · rw [← hb0] at hbl; norm_num at hbl
      · exact hb0
    have hc : 0 < 101 / 100 + 5 * δ ^ 2 * γ⁻¹ * γ⁻¹ := by positivity
    calc _ ≤ (101 / 100 + 5 * δ ^ 2 * γ⁻¹ * γ⁻¹) *
          (b γ * (2 * δ + 101 / 100 * (γ ^ 2 / 2)) ^ 2) := le_mul_of_one_le_right hc.le hbl
      _ = b γ * ((101 / 100 + 5 * δ ^ 2 * γ⁻¹ * γ⁻¹) *
          (2 * δ + 101 / 100 * (γ ^ 2 / 2)) ^ 2) := by ring
      _ < b γ * U γ ^ 2 := mul_lt_mul_of_pos_left hUℓ hb1
  have hVγ : 5 * δ ^ 2 * (γ ^ 2)⁻¹ = 5 * δ ^ 2 * γ⁻¹ * γ⁻¹ := by rw [pow_two γ, mul_inv]; ring
  have hγ' : (0 : ℝ) ≤ 103 / 100 * γ := by positivity
  rw [hVγ]
  linarith

end IsNearRay

end TruthMines.BoussinesqPlaneBlowup
