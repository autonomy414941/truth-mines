import TruthMines.BoussinesqPlaneBlowup.TiltInner

/-!
# The sign of the velocity amplitude at the end of a stage

At rotation `κ = 19/100` the amplitude is negative at rescaled time `91/20`. At `κ = 23/100` it stays
above `1/100` on the whole window `[1, 23/5]`. Together with continuity in `κ` this gives a rotation
for which the minimum of the amplitude over the window is any prescribed small negative number, and
then the next layer has a small positive tilt at the moment when its velocity amplitude vanishes.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup

theorem abs_upperBarrier_sq_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 23 / 5) :
    upperBarrier γ ^ 2 ≤ 2 := by
  have h2 : upperBarrier γ ≤ 26 / 25 := by simp only [upperBarrier]; nlinarith
  have h3 : -(1 / 10) ≤ upperBarrier γ := by
    simp only [upperBarrier]; nlinarith [sq_nonneg (γ - 17 / 4)]
  nlinarith

theorem lowerBarrier_ge (γ : ℝ) : 1 / 25 ≤ lowerBarrier γ := by
  simp only [lowerBarrier]; nlinarith [sq_nonneg (γ - 51 / 14)]

theorem lowerBarrier_sq_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 17 / 5) : lowerBarrier γ ^ 2 ≤ 2 := by
  have h2 : lowerBarrier γ ≤ 97 / 100 := by simp only [lowerBarrier]; nlinarith
  nlinarith [lowerBarrier_ge γ]

namespace IsNearRay

variable {δ : ℝ} {R a b : ℝ → ℝ}

/-- With rotation `19/100` the amplitude stays below the upper barrier. -/
theorem le_upperBarrier (h : IsNearRay (19 / 100) δ R a b) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 8) :
    ∀ γ ∈ Icc (1 / 100 : ℝ) (23 / 5), R γ ≤ upperBarrier γ * accShear (19 / 100) γ := by
  have hsub : Icc (1 / 100 : ℝ) (23 / 5) ⊆ Icc 0 (23 / 5) := Icc_subset_Icc_left (by norm_num)
  have hder : ∀ x, HasDerivAt (fun γ => upperBarrier γ * accShear (19 / 100) γ)
      ((-(51 / 100) + 3 / 25 * x) * accShear (19 / 100) x +
        upperBarrier x * shearRate (19 / 100) x) x := fun x =>
    (hasDerivAt_upperBarrier x).mul (hasDerivAt_accShear (19 / 100) x)
  refine riccati_le (h.continuousOn.mono hsub)
    (fun x hx => h.hasDeriv x ⟨(by norm_num : (0 : ℝ) ≤ 1 / 100).trans hx.1, hx.2⟩) ?_
    (fun x _ => (hder x).continuousAt.continuousWithinAt)
    (fun x _ => (hder x).hasDerivWithinAt) ?_
  · refine (h.inner_upper (by norm_num) (by norm_num) hδ0 hδ).trans ?_
    have h1 : 500 * δ ^ 2 ≤ δ := by nlinarith
    have h2 : (51647 / 10 ^ 9 : ℝ) ≤ upperBarrier (1 / 100) * accShear (19 / 100) (1 / 100) := by
      simp only [upperBarrier, accShear]; norm_num
    refine le_trans ?_ h2
    have h3 : δ ≤ 1 / 100000000 := by norm_num at hδ ⊢; linarith
    norm_num; linarith
  · intro γ hγ
    have h0 : 0 ≤ γ := (by norm_num : (0 : ℝ) ≤ 1 / 100).trans hγ.1
    have h1 : γ ≤ 23 / 5 := hγ.2.le
    have ha := (abs_le.mp (h.a_near γ ⟨h0, h1⟩)).2
    have hb := h.le_b γ ⟨hγ.1, h1⟩
    have hres := upperBarrier_residual h0 h1
    have hsq := abs_upperBarrier_sq_le h0 h1
    have hu : 0 ≤ upperBarrier γ ^ 2 := sq_nonneg _
    have h2 : 99 / 100 * upperBarrier γ ^ 2 ≤
        b γ * (upperBarrier γ * accShear (19 / 100) γ) ^ 2 := by
      calc _ ≤ b γ * accShear (19 / 100) γ ^ 2 * upperBarrier γ ^ 2 := by gcongr
        _ = _ := by ring
    linarith

/-- With rotation `19/100` the amplitude is negative at time `91/20`. -/
theorem amplitude_neg (h : IsNearRay (19 / 100) δ R a b) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 8) :
    R (91 / 20) ≤ -(1 / 4) := by
  refine (h.le_upperBarrier hδ0 hδ (91 / 20) (by constructor <;> norm_num)).trans ?_
  simp only [upperBarrier, accShear]; norm_num

/-- With rotation `23/100` the amplitude stays above the lower barrier up to time `17/5`. -/
theorem lowerBarrier_le (h : IsNearRay (23 / 100) δ R a b) :
    ∀ γ ∈ Icc (1 / 100 : ℝ) (17 / 5), lowerBarrier γ * accShear (23 / 100) γ ≤ R γ := by
  have hsub : Icc (1 / 100 : ℝ) (17 / 5) ⊆ Icc 0 (23 / 5) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hder : ∀ x, HasDerivAt (fun γ => lowerBarrier γ * accShear (23 / 100) γ)
      ((-(51 / 100) + 7 / 50 * x) * accShear (23 / 100) x +
        lowerBarrier x * shearRate (23 / 100) x) x := fun x =>
    (hasDerivAt_lowerBarrier x).mul (hasDerivAt_accShear (23 / 100) x)
  refine le_riccati (h.continuousOn.mono hsub)
    (fun x hx => h.hasDeriv x ⟨(by norm_num : (0 : ℝ) ≤ 1 / 100).trans hx.1,
      hx.2.trans (by norm_num)⟩) ?_
    (fun x _ => (hder x).continuousAt.continuousWithinAt)
    (fun x _ => (hder x).hasDerivWithinAt) ?_
  · refine le_trans ?_ (h.inner_lower (by norm_num) (by norm_num))
    simp only [lowerBarrier, accShear]; norm_num
  · intro γ hγ
    have h0 : 0 ≤ γ := (by norm_num : (0 : ℝ) ≤ 1 / 100).trans hγ.1
    have h1 : γ ≤ 17 / 5 := hγ.2.le
    have hm : γ ∈ Icc (0 : ℝ) (23 / 5) := ⟨h0, h1.trans (by norm_num)⟩
    have ha := (abs_le.mp (h.a_near γ hm)).1
    have hb := h.b_le γ hm
    have hres := lowerBarrier_residual h0 h1
    have hsq := lowerBarrier_sq_le h0 h1
    have hu : 0 ≤ lowerBarrier γ ^ 2 := sq_nonneg _
    have h2 : b γ * (lowerBarrier γ * accShear (23 / 100) γ) ^ 2 ≤
        101 / 100 * lowerBarrier γ ^ 2 := by
      calc _ = b γ * accShear (23 / 100) γ ^ 2 * lowerBarrier γ ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith

/-- With rotation `23/100` the amplitude stays above `1/100` on the whole window. -/
theorem amplitude_pos (h : IsNearRay (23 / 100) δ R a b) :
    ∀ γ ∈ Icc (1 : ℝ) (23 / 5), 1 / 100 ≤ R γ := by
  have hearly : ∀ γ ∈ Icc (1 : ℝ) (17 / 5), 1 / 100 ≤ R γ := by
    intro γ hγ
    refine le_trans ?_ (h.lowerBarrier_le γ ⟨(by norm_num : (1 / 100 : ℝ) ≤ 1).trans hγ.1, hγ.2⟩)
    have h1 : 2 / 5 ≤ accShear (23 / 100) γ := by
      have e : accShear (23 / 100) γ = γ ^ 2 * (1 / 2 - 23 / 600 * γ) := by
        simp only [accShear]; ring
      have h2 : 1 ≤ γ ^ 2 := by nlinarith [hγ.1]
      have h3 : (0 : ℝ) ≤ 1 / 2 - 23 / 600 * γ := by linarith [hγ.2]
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3, mul_nonneg (sub_nonneg.mpr hγ.1)
        (sub_nonneg.mpr hγ.2)]
    nlinarith [lowerBarrier_ge γ]
  intro γ hγ
  rcases le_total γ (17 / 5) with hle | hle
  · exact hearly γ ⟨hγ.1, hle⟩
  refine le_riccati (P := fun _ => 1 / 100) (P' := fun _ => 0) (x₀ := 17 / 5) (x₁ := 23 / 5)
    (h.continuousOn.mono (Icc_subset_Icc_left (by norm_num)))
    (fun x hx => h.hasDeriv x ⟨(by norm_num : (0 : ℝ) ≤ 17 / 5).trans hx.1, hx.2⟩)
    (hearly _ ⟨by norm_num, le_rfl⟩) continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) ?_ γ ⟨hle, hγ.2⟩
  intro x hx
  have hm : x ∈ Icc (0 : ℝ) (23 / 5) := ⟨(by norm_num : (0 : ℝ) ≤ 17 / 5).trans hx.1, hx.2.le⟩
  have ha := (abs_le.mp (h.a_near x hm)).1
  have hb := h.b_le x hm
  have hb0 := h.b_nonneg x hm
  have h1 := hx.1
  have h2 : x ≤ 23 / 5 := hx.2.le
  have hK : 1 ≤ accShear (23 / 100) x := by
    simp only [accShear]; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hhor : 1 / 20 ≤ horizontal (23 / 100) x := by
    have c0 : 0 ≤ x - 17 / 5 := by linarith
    have c1 : 0 ≤ 23 / 5 - x := by linarith
    have b0 : 0 ≤ (23 / 5 - x) ^ 4 := by positivity
    have b1 : 0 ≤ (x - 17 / 5) * (23 / 5 - x) ^ 3 := by positivity
    have b2 : 0 ≤ (x - 17 / 5) ^ 2 * (23 / 5 - x) ^ 2 := by positivity
    have b3 : 0 ≤ (x - 17 / 5) ^ 3 * (23 / 5 - x) := by positivity
    have b4 : 0 ≤ (x - 17 / 5) ^ 4 := by positivity
    simp only [horizontal, accShear]
    nlinarith [b0, b1, b2, b3, b4]
  have hb1 : b x ≤ 101 / 100 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hK)]
  nlinarith

end IsNearRay

end TruthMines.BoussinesqPlaneBlowup
