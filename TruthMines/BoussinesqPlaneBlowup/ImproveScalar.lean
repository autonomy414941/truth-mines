import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted estimates for scalar two-point problems

Let `y'' = V y + F` on `[0, τ]`, `y(0) = y(τ) = 0`. If `w` is a positive nondecreasing
supersolution, `w'' ≤ V w`, then `|y| ≤ 2 w ∫ |F| / w`. So `y` is small wherever `w` is small, even
if `F` is not small at other times. We also bound `y'` by `w`.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral

namespace TruthMines.BoussinesqPlaneBlowup

/-- Comparison with a positive supersolution. -/
theorem improve_compare {τ : ℝ} {y y1 y2 D D1 D2 : ℝ → ℝ}
    (hy : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y1 t) (Icc 0 τ) t)
    (hy1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y1 (y2 t) (Icc 0 τ) t)
    (hD : ∀ t ∈ Icc 0 τ, HasDerivWithinAt D (D1 t) (Icc 0 τ) t)
    (cD : ContinuousOn D1 (Icc 0 τ))
    (hD1 : ∀ t ∈ Ico 0 τ, HasDerivWithinAt D1 (D2 t) (Ici t) t)
    (pD : ∀ t ∈ Icc 0 τ, 0 < D t) (h0 : y 0 ≤ D 0) (h1 : y τ ≤ D τ)
    (hc : ∀ t ∈ Ico 0 τ, D t < y t → y t * D2 t ≤ y2 t * D t) :
    ∀ t ∈ Icc 0 τ, y t ≤ D t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, hrD⟩ := hcon
  have cy : ContinuousOn y (Icc 0 τ) := fun t ht => (hy t ht).continuousWithinAt
  have cy1 : ContinuousOn y1 (Icc 0 τ) := fun t ht => (hy1 t ht).continuousWithinAt
  have cDD : ContinuousOn D (Icc 0 τ) := fun t ht => (hD t ht).continuousWithinAt
  have hsubA : Icc 0 r ⊆ Icc 0 τ := Icc_subset_Icc_right hr.2
  have hsubB : Icc r τ ⊆ Icc 0 τ := Icc_subset_Icc_left hr.1
  -- the maximal interval around `r` on which `y > D`
  have hAc : IsCompact {t ∈ Icc 0 r | y t ≤ D t} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (cy.mono hsubA) (cDD.mono hsubA)) (fun t ht => ht.1)
  have hBc : IsCompact {t ∈ Icc r τ | y t ≤ D t} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (cy.mono hsubB) (cDD.mono hsubB)) (fun t ht => ht.1)
  obtain ⟨p, hpA, hpm⟩ := hAc.exists_isGreatest ⟨0, ⟨le_rfl, hr.1⟩, h0⟩
  obtain ⟨q, hqB, hqm⟩ := hBc.exists_isLeast ⟨τ, ⟨hr.2, le_rfl⟩, h1⟩
  have hpr : p < r := lt_of_le_of_ne hpA.1.2 fun h => by
    have := hpA.2; rw [h] at this; exact absurd this (not_le.mpr hrD)
  have hrq : r < q := lt_of_le_of_ne hqB.1.1 fun h => by
    have := hqB.2; rw [← h] at this; exact absurd this (not_le.mpr hrD)
  have hp0 : 0 ≤ p := hpA.1.1
  have hqτ : q ≤ τ := hqB.1.2
  have habove : ∀ t ∈ Ioo p q, D t < y t := by
    intro t ht
    by_contra hle
    push Not at hle
    rcases le_total t r with h | h
    · exact absurd (hpm ⟨⟨hp0.trans ht.1.le, h⟩, hle⟩) (not_le.mpr ht.1)
    · exact absurd (hqm ⟨⟨h, ht.2.le.trans hqτ⟩, hle⟩) (not_le.mpr ht.2)
  -- the quotient and its derivative
  have hquot : ∀ t ∈ Ioo p q, HasDerivAt (fun t => y t / D t)
      ((y1 t * D t - y t * D1 t) / D t ^ 2) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 τ := ⟨hp0.trans_lt ht.1, ht.2.trans_le hqτ⟩
    have hn : Icc 0 τ ∈ nhds t := Icc_mem_nhds ht'.1 ht'.2
    exact ((hy t (Ioo_subset_Icc_self ht')).hasDerivAt hn).fun_div
      ((hD t (Ioo_subset_Icc_self ht')).hasDerivAt hn) (pD t (Ioo_subset_Icc_self ht')).ne'
  have cquot : ContinuousOn (fun t => y t / D t) (Icc 0 τ) :=
    cy.div cDD fun t ht => (pD t ht).ne'
  have hmem : ∀ t ∈ Ioo p q, t ∈ Icc 0 τ := fun t ht =>
    ⟨hp0.trans ht.1.le, ht.2.le.trans hqτ⟩
  have gr : 1 < y r / D r := (one_lt_div (pD r hr)).mpr hrD
  have gp : y p / D p ≤ 1 := (div_le_one (pD p (hsubA hpA.1))).mpr hpA.2
  have gq : y q / D q ≤ 1 := (div_le_one (pD q (hsubB hqB.1))).mpr hqB.2
  obtain ⟨c₁, hc₁, e₁⟩ := exists_hasDerivAt_eq_slope (fun t => y t / D t) _ hpr
    (cquot.mono (Icc_subset_Icc hp0 hr.2)) fun t ht => hquot t ⟨ht.1, ht.2.trans hrq⟩
  obtain ⟨c₂, hc₂, e₂⟩ := exists_hasDerivAt_eq_slope (fun t => y t / D t) _ hrq
    (cquot.mono (Icc_subset_Icc hr.1 hqτ)) fun t ht => hquot t ⟨hpr.trans ht.1, ht.2⟩
  have m₁ : c₁ ∈ Ioo p q := ⟨hc₁.1, hc₁.2.trans hrq⟩
  have m₂ : c₂ ∈ Ioo p q := ⟨hpr.trans hc₂.1, hc₂.2⟩
  have k₁ : 0 < y1 c₁ * D c₁ - y c₁ * D1 c₁ := by
    have h : 0 < (y1 c₁ * D c₁ - y c₁ * D1 c₁) / D c₁ ^ 2 := by
      rw [e₁]; exact div_pos (by linarith) (by linarith)
    have hpos : 0 < D c₁ ^ 2 := pow_pos (pD _ (hmem _ m₁)) 2
    exact (div_pos_iff_of_pos_right hpos).mp h
  have k₂ : y1 c₂ * D c₂ - y c₂ * D1 c₂ < 0 := by
    have h : (y1 c₂ * D c₂ - y c₂ * D1 c₂) / D c₂ ^ 2 < 0 := by
      rw [e₂]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hpos : 0 < D c₂ ^ 2 := pow_pos (pD _ (hmem _ m₂)) 2
    exact lt_of_not_ge fun h' => absurd (div_nonneg h' hpos.le) (not_le.mpr h)
  -- monotonicity of `y' D - y D'`
  have hsub : Icc c₁ c₂ ⊆ Icc 0 τ := Icc_subset_Icc (hmem _ m₁).1 (hmem _ m₂).2
  have hlt : c₁ ≤ c₂ := (hc₁.2.trans hc₂.1).le
  have hmono := image_le_of_deriv_right_le_deriv_boundary
    (f := fun _ => y1 c₁ * D c₁ - y c₁ * D1 c₁) (f' := fun _ => 0) (a := c₁) (b := c₂)
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
    (B := fun t => y1 t * D t - y t * D1 t)
    (B' := fun t => (y2 t * D t + y1 t * D1 t) - (y1 t * D1 t + y t * D2 t)) le_rfl
    (((cy1.mono hsub).mul (cDD.mono hsub)).sub ((cy.mono hsub).mul (cD.mono hsub)))
    (fun t ht => by
      have ht' : t ∈ Ico 0 τ :=
        ⟨(hmem _ m₁).1.trans ht.1, ht.2.trans_le (hmem _ m₂).2⟩
      have hn : Icc 0 τ ∈ nhdsWithin t (Ici t) := Icc_mem_nhdsGE_of_mem ht'
      have ht'' := Ico_subset_Icc_self ht'
      exact (((hy1 t ht'').mono_of_mem_nhdsWithin hn).fun_mul
        ((hD t ht'').mono_of_mem_nhdsWithin hn)).fun_sub
          (((hy t ht'').mono_of_mem_nhdsWithin hn).fun_mul (hD1 t ht')))
    (fun t ht => by
      have ht' : t ∈ Ico 0 τ :=
        ⟨(hmem _ m₁).1.trans ht.1, ht.2.trans_le (hmem _ m₂).2⟩
      have := hc t ht' (habove t ⟨m₁.1.trans_le ht.1, ht.2.trans m₂.2⟩)
      linarith) (right_mem_Icc.mpr hlt)
  linarith

/-- Positive nondecreasing supersolutions of `w'' = V w` with a bounded logarithmic derivative. -/
structure ImproveWeight (τ Λ : ℝ) (V w w1 w2 : ℝ → ℝ) : Prop where
  deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt w (w1 t) (Icc 0 τ) t
  cont : ContinuousOn w1 (Icc 0 τ)
  deriv' : ∀ t ∈ Ico 0 τ, HasDerivWithinAt w1 (w2 t) (Ici t) t
  pos : ∀ t ∈ Icc 0 τ, 0 < w t
  mono : ∀ t ∈ Icc 0 τ, 0 ≤ w1 t
  slope : ∀ t ∈ Icc 0 τ, w1 t ≤ Λ * w t
  super : ∀ t ∈ Ico 0 τ, w2 t ≤ V t * w t

namespace ImproveWeight

variable {τ Λ : ℝ} {V w w1 w2 v v1 v2 : ℝ → ℝ}

theorem add (hw : ImproveWeight τ Λ V w w1 w2) (hv : ImproveWeight τ Λ V v v1 v2) :
    ImproveWeight τ Λ V (fun t => w t + v t) (fun t => w1 t + v1 t) (fun t => w2 t + v2 t) where
  deriv t ht := (hw.deriv t ht).fun_add (hv.deriv t ht)
  cont := hw.cont.add hv.cont
  deriv' t ht := (hw.deriv' t ht).fun_add (hv.deriv' t ht)
  pos t ht := add_pos (hw.pos t ht) (hv.pos t ht)
  mono t ht := add_nonneg (hw.mono t ht) (hv.mono t ht)
  slope t ht := by have := hw.slope t ht; have := hv.slope t ht; linarith
  super t ht := by have := hw.super t ht; have := hv.super t ht; linarith

theorem const_mul (hw : ImproveWeight τ Λ V w w1 w2) {c : ℝ} (hc : 0 < c) :
    ImproveWeight τ Λ V (fun t => c * w t) (fun t => c * w1 t) (fun t => c * w2 t) where
  deriv t ht := (hw.deriv t ht).const_mul c
  cont := continuousOn_const.mul hw.cont
  deriv' t ht := (hw.deriv' t ht).const_mul c
  pos t ht := mul_pos hc (hw.pos t ht)
  mono t ht := mul_nonneg hc.le (hw.mono t ht)
  slope t ht := by nlinarith [mul_le_mul_of_nonneg_left (hw.slope t ht) hc.le]
  super t ht := by nlinarith [mul_le_mul_of_nonneg_left (hw.super t ht) hc.le]

theorem mono_right (hw : ImproveWeight τ Λ V w w1 w2) {V' : ℝ → ℝ}
    (h : ∀ t ∈ Ico 0 τ, V t ≤ V' t) : ImproveWeight τ Λ V' w w1 w2 :=
  { hw with
    super := fun t ht => (hw.super t ht).trans
      (mul_le_mul_of_nonneg_right (h t ht) (hw.pos t (Ico_subset_Icc_self ht)).le) }

theorem mono_slope (hw : ImproveWeight τ Λ V w w1 w2) {Λ' : ℝ} (h : Λ ≤ Λ') :
    ImproveWeight τ Λ' V w w1 w2 :=
  { hw with
    slope := fun t ht => (hw.slope t ht).trans
      (mul_le_mul_of_nonneg_right h (hw.pos t ht).le) }

theorem continuousOn (hw : ImproveWeight τ Λ V w w1 w2) : ContinuousOn w (Icc 0 τ) :=
  fun t ht => (hw.deriv t ht).continuousWithinAt

theorem monotoneOn (hw : ImproveWeight τ Λ V w w1 w2) : MonotoneOn w (Icc 0 τ) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hw.continuousOn (fun t ht => ?_)
    fun t ht => ?_
  · rw [interior_Icc] at ht
    exact ((hw.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [((hw.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact hw.mono t (Ioo_subset_Icc_self ht)

/-- A weight grows at most like `e^(Λ t)`. -/
theorem le_exp (hw : ImproveWeight τ Λ V w w1 w2) {r t : ℝ} (hr : r ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ)
    (hrt : r ≤ t) : w t ≤ w r * Real.exp (Λ * (t - r)) := by
  have hder : ∀ x ∈ Ioo 0 τ, HasDerivAt (fun x => w x * Real.exp (-(Λ * x)))
      (w1 x * Real.exp (-(Λ * x)) + w x * (Real.exp (-(Λ * x)) * -Λ)) x := fun x hx => by
    have h1 := (hw.deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have h2 : HasDerivAt (fun x => Real.exp (-(Λ * x))) (Real.exp (-(Λ * x)) * -Λ) x := by
      have h3 := ((hasDerivAt_id x).const_mul Λ).neg.exp
      simpa using h3
    exact h1.fun_mul h2
  have hanti : AntitoneOn (fun x => w x * Real.exp (-(Λ * x))) (Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
      (hw.continuousOn.mul (by fun_prop)) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      rw [(hder x hx).deriv]
      have h1 := hw.slope x (Ioo_subset_Icc_self hx)
      have h2 := Real.exp_pos (-(Λ * x))
      nlinarith
  have h1 := hanti hr ht hrt
  simp only at h1
  have h2 : Real.exp (Λ * (t - r)) = Real.exp (-(Λ * r)) * Real.exp (Λ * t) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(Λ * t)) * Real.exp (Λ * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc w t = w t * Real.exp (-(Λ * t)) * Real.exp (Λ * t) := by rw [mul_assoc, h3, mul_one]
    _ ≤ w r * Real.exp (-(Λ * r)) * Real.exp (Λ * t) := by gcongr
    _ = _ := by rw [h2]; ring

end ImproveWeight

section TwoPoint

variable {τ Λ X : ℝ} {V V' w w1 w2 y y1 y2 ψ : ℝ → ℝ}

/-- One-sided form of `improve_two_point`. -/
theorem improve_two_point_aux (hτ1 : τ ≤ 1) (hτ : 0 < τ) (hw : ImproveWeight τ Λ V w w1 w2)
    (hV : ∀ t ∈ Ico 0 τ, V t ≤ V' t)
    (hy : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y1 t) (Icc 0 τ) t)
    (hy1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y1 (y2 t) (Icc 0 τ) t)
    (y0 : y 0 = 0) (yτ : y τ = 0) (hψ : Continuous ψ) (ψ0 : ∀ t, 0 ≤ ψ t)
    (hX : ∫ t in (0 : ℝ)..τ, ψ t ≤ X) (hX0 : 0 < X)
    (heq : ∀ t ∈ Ico 0 τ, V' t * y t - ψ t * w t ≤ y2 t) :
    ∀ t ∈ Icc 0 τ, y t ≤ 2 * X * w t := by
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ψ s with hI
  have dI : ∀ t, HasDerivAt I (ψ t) t := fun t =>
    integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
      (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt
  have cI : Continuous I := continuous_iff_continuousAt.mpr fun t => (dI t).continuousAt
  set J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, I s with hJ
  have dJ : ∀ t, HasDerivAt J (I t) t := fun t =>
    integral_hasDerivAt_right (cI.intervalIntegrable _ _)
      (cI.stronglyMeasurableAtFilter _ _) cI.continuousAt
  have I0 : ∀ t ∈ Icc 0 τ, 0 ≤ I t := fun t ht => integral_nonneg ht.1 fun s _ => ψ0 s
  have IX : ∀ t ∈ Icc 0 τ, I t ≤ X := fun t ht =>
    (integral_mono_interval le_rfl ht.1 ht.2 (Filter.Eventually.of_forall ψ0)
      (hψ.intervalIntegrable _ _)).trans hX
  have J0 : ∀ t ∈ Icc 0 τ, 0 ≤ J t := fun t ht =>
    integral_nonneg ht.1 fun s hs => I0 s ⟨hs.1, hs.2.trans ht.2⟩
  have JX : ∀ t ∈ Icc 0 τ, J t ≤ X := fun t ht => by
    have h1 : J t ≤ ∫ _ in (0 : ℝ)..t, X :=
      integral_mono_on ht.1 (cI.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        fun s hs => IX s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have h2 : t ≤ 1 := ht.2.trans hτ1
    nlinarith
  have hcmp := improve_compare (τ := τ) (y := y) (y1 := y1) (y2 := y2)
    (D := fun t => w t * (2 * X - J t)) (D1 := fun t => w1 t * (2 * X - J t) + w t * (0 - I t))
    (D2 := fun t => (w2 t * (2 * X - J t) + w1 t * (0 - I t)) +
      (w1 t * (0 - I t) + w t * (0 - ψ t))) hy hy1
    (fun t ht => (hw.deriv t ht).fun_mul
      (((hasDerivAt_const t (2 * X)).fun_sub (dJ t)).hasDerivWithinAt))
    ((hw.cont.mul (continuousOn_const.sub fun t _ => (dJ t).continuousAt.continuousWithinAt)).add
      (hw.continuousOn.mul (continuousOn_const.sub cI.continuousOn)))
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have hn : Icc 0 τ ∈ nhdsWithin t (Ici t) := Icc_mem_nhdsGE_of_mem ht
      exact ((hw.deriv' t ht).fun_mul
        (((hasDerivAt_const t (2 * X)).fun_sub (dJ t)).hasDerivWithinAt)).fun_add
          (((hw.deriv t ht').mono_of_mem_nhdsWithin hn).fun_mul
            (((hasDerivAt_const t (0 : ℝ)).fun_sub (dI t)).hasDerivWithinAt)))
    (fun t ht => mul_pos (hw.pos t ht) (by have := JX t ht; linarith))
    (by
      have h1 := hw.pos 0 (left_mem_Icc.mpr hτ.le)
      have h2 := JX 0 (left_mem_Icc.mpr hτ.le)
      rw [y0]; exact mul_nonneg h1.le (by linarith))
    (by
      have h1 := hw.pos τ (right_mem_Icc.mpr hτ.le)
      have h2 := JX τ (right_mem_Icc.mpr hτ.le)
      rw [yτ]; exact mul_nonneg h1.le (by linarith))
    (fun t ht hlt => by
      have ht' := Ico_subset_Icc_self ht
      have w0 := hw.pos t ht'
      have a1 : 0 < 2 * X - J t := by have := JX t ht'; linarith
      have a2 := hw.super t ht
      have a3 := hw.mono t ht'
      have a4 := I0 t ht'
      have a5 := ψ0 t
      have a6 := heq t ht
      have a7 := hV t ht
      have hDpos : 0 < w t * (2 * X - J t) := mul_pos w0 a1
      have hypos : 0 < y t := hDpos.trans hlt
      have b1 : V t * y t - ψ t * w t ≤ y2 t := by nlinarith
      have b2 : (w2 t * (2 * X - J t) + w1 t * (0 - I t)) + (w1 t * (0 - I t) + w t * (0 - ψ t)) ≤
          V t * (w t * (2 * X - J t)) - w t * ψ t := by
        have c1 := mul_le_mul_of_nonneg_right a2 a1.le
        have c2 := mul_nonneg a3 a4
        linarith
      calc _ ≤ y t * (V t * (w t * (2 * X - J t)) - w t * ψ t) := by gcongr
        _ ≤ (V t * y t - ψ t * w t) * (w t * (2 * X - J t)) := by
          have c3 := mul_nonneg (mul_nonneg w0.le a5) (sub_nonneg.mpr hlt.le)
          linarith
        _ ≤ _ := by gcongr)
  intro t ht
  refine (hcmp t ht).trans ?_
  have := J0 t ht
  have := hw.pos t ht
  nlinarith

/-- Weighted bound for a two-point problem. -/
theorem improve_two_point (hτ1 : τ ≤ 1) (hτ : 0 < τ) (hw : ImproveWeight τ Λ V w w1 w2)
    (hV : ∀ t ∈ Ico 0 τ, V t ≤ V' t)
    (hy : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y1 t) (Icc 0 τ) t)
    (hy1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y1 (y2 t) (Icc 0 τ) t)
    (y0 : y 0 = 0) (yτ : y τ = 0) (hψ : Continuous ψ) (ψ0 : ∀ t, 0 ≤ ψ t)
    (hX : ∫ t in (0 : ℝ)..τ, ψ t ≤ X)
    (heq : ∀ t ∈ Icc 0 τ, |y2 t - V' t * y t| ≤ ψ t * w t) :
    ∀ t ∈ Icc 0 τ, |y t| ≤ 2 * X * w t := by
  intro t ht
  have w0 := hw.pos t ht
  have hX0 : 0 ≤ X := (integral_nonneg hτ.le fun s _ => ψ0 s).trans hX
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (2 * w t) := by positivity
  have hsplit : 2 * (X + ε / (2 * w t)) * w t = 2 * X * w t + ε := by field_simp
  rw [← hsplit, abs_le]
  constructor
  · have h := improve_two_point_aux (X := X + ε / (2 * w t)) (y := fun s => -y s)
      (y1 := fun s => -y1 s) (y2 := fun s => -y2 s) hτ1 hτ hw hV
      (fun s hs => (hy s hs).fun_neg) (fun s hs => (hy1 s hs).fun_neg) (by simp [y0])
      (by simp [yτ]) hψ ψ0 (by linarith) (by linarith)
      (fun s hs => by have := (abs_le.mp (heq s (Ico_subset_Icc_self hs))).2; linarith) t ht
    linarith
  · exact improve_two_point_aux hτ1 hτ hw hV hy hy1 y0 yτ hψ ψ0 (by linarith) (by linarith)
      (fun s hs => by have := (abs_le.mp (heq s (Ico_subset_Icc_self hs))).1; linarith) t ht

/-- Weighted bound for the derivative in a two-point problem. -/
theorem improve_two_point_deriv (hτ1 : τ ≤ 1) (hτ : 0 < τ) (hw : ImproveWeight τ Λ V w w1 w2)
    (hΛ : 1 ≤ Λ) (hV : ∀ t ∈ Ico 0 τ, V t ≤ V' t) {M : ℝ} (hM : ∀ t ∈ Icc 0 τ, |V' t| ≤ M)
    (hy : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y1 t) (Icc 0 τ) t)
    (hy1 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y1 (y2 t) (Icc 0 τ) t) (cy2 : ContinuousOn y2 (Icc 0 τ))
    (y0 : y 0 = 0) (yτ : y τ = 0) (hψ : Continuous ψ) (ψ0 : ∀ t, 0 ≤ ψ t)
    (hX : ∫ t in (0 : ℝ)..τ, ψ t ≤ X)
    (heq : ∀ t ∈ Icc 0 τ, |y2 t - V' t * y t| ≤ ψ t * w t) :
    ∀ t ∈ Icc 0 τ, |y1 t| ≤ (12 * Λ + 6 * M + 3) * X * w t := by
  have hyb := improve_two_point hτ1 hτ hw hV hy hy1 y0 yτ hψ ψ0 hX heq
  have hX0 : 0 ≤ X := (integral_nonneg hτ.le fun s _ => ψ0 s).trans hX
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr hτ.le))
  have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  intro t ht
  set h := min Λ⁻¹ τ with hh
  have hΛ0 : 0 < Λ := by linarith
  have h0 : 0 < h := lt_min (inv_pos.mpr hΛ0) hτ
  have hhτ : h ≤ τ := min_le_right _ _
  have hhΛ : h ≤ Λ⁻¹ := min_le_left _ _
  set α := min t (τ - h) with hα
  have α0 : 0 ≤ α := le_min ht.1 (by linarith)
  have αt : α ≤ t := min_le_left _ _
  have αh : α + h ≤ τ := by have := min_le_right t (τ - h); linarith
  have tα : t ≤ α + h := by
    rcases le_total t (τ - h) with h1 | h1
    · rw [hα, min_eq_left h1]; linarith
    · rw [hα, min_eq_right h1]; linarith [ht.2]
  have mα : α ∈ Icc 0 τ := ⟨α0, by linarith⟩
  have mαh : α + h ∈ Icc 0 τ := ⟨by linarith, αh⟩
  have hsub : Icc α (α + h) ⊆ Icc 0 τ := Icc_subset_Icc α0 αh
  -- all values of the weight on the short interval are comparable
  have hwα : w (α + h) ≤ 3 * w t := by
    have h1 := hw.le_exp mα mαh (by linarith)
    have h2 : Λ * (α + h - α) ≤ 1 := by
      calc _ = Λ * h := by ring
        _ ≤ Λ * Λ⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hΛ0.ne'
    have h3 := hw.monotoneOn mα ht αt
    have h4 := hw.pos α mα
    calc _ ≤ w α * Real.exp (Λ * (α + h - α)) := h1
      _ ≤ w α * 3 := by gcongr; exact (Real.exp_le_exp.mpr h2).trans hexp
      _ ≤ _ := by linarith
  have hwle : ∀ r ∈ Icc α (α + h), w r ≤ 3 * w t := fun r hr =>
    (hw.monotoneOn (hsub hr) mαh hr.2).trans hwα
  have w0 := hw.pos t ht
  -- a point where the derivative is under control
  obtain ⟨c, hc, ec⟩ := exists_hasDerivAt_eq_slope y y1 (show α < α + h by linarith)
    (fun r hr => ((hy r (hsub hr)).continuousWithinAt).mono hsub)
    (fun r hr => (hy r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds (α0.trans_lt hr.1) (hr.2.trans_le αh)))
  have bc : |y1 c| ≤ 12 * Λ * X * w t := by
    rw [ec, abs_div, show α + h - α = h by ring, abs_of_pos h0]
    rcases le_total Λ⁻¹ τ with h1 | h1
    · have e1 : h = Λ⁻¹ := min_eq_left h1
      have h2 : |y (α + h) - y α| ≤ 12 * X * w t := by
        have h3 := hyb _ mαh
        have h4 := hyb _ mα
        have h5 := hwle α ⟨le_rfl, by linarith⟩
        calc _ ≤ |y (α + h)| + |y α| := abs_sub _ _
          _ ≤ 2 * X * w (α + h) + 2 * X * w α := add_le_add h3 h4
          _ ≤ 2 * X * (3 * w t) + 2 * X * (3 * w t) := by gcongr
          _ = _ := by ring
      rw [div_le_iff₀ h0]
      calc _ ≤ 12 * X * w t := h2
        _ = 12 * Λ * X * w t * Λ⁻¹ := by field_simp
        _ = _ := by rw [e1]
    · have e1 : h = τ := min_eq_right h1
      have e2 : α = 0 := by rw [hα, e1, sub_self]; exact min_eq_right ht.1
      rw [e2, zero_add, e1, y0, yτ, sub_self, abs_zero, zero_div]
      positivity
  -- the variation of the derivative
  have hvar : |y1 t - y1 c| ≤ (6 * M + 3) * X * w t := by
    have hFTC : ∫ r in c..t, y2 r = y1 t - y1 c := by
      have mc : c ∈ Icc α (α + h) := Ioo_subset_Icc_self hc
      refine integral_eq_sub_of_hasDeriv_right ?_ (fun r hr => ?_)
        ((cy2.mono (uIcc_subset_Icc (hsub mc) ht)).intervalIntegrable)
      · intro r hr
        have hr' : r ∈ Icc α (α + h) := by
          rcases le_total c t with hct | hct
          · rw [uIcc_of_le hct] at hr; exact ⟨mc.1.trans hr.1, hr.2.trans tα⟩
          · rw [uIcc_of_ge hct] at hr; exact ⟨αt.trans hr.1, hr.2.trans mc.2⟩
        have hs : uIcc c t ⊆ Icc 0 τ := by
          refine (uIcc_subset_Icc (hsub mc) ht)
        exact ((hy1 r (hsub hr')).continuousWithinAt).mono hs
      · have hr1 : 0 < r := lt_of_le_of_lt (le_min (hsub mc).1 ht.1) hr.1
        have hr2 : r < τ := lt_of_lt_of_le hr.2 (max_le (hsub mc).2 ht.2)
        exact ((hy1 r ⟨hr1.le, hr2.le⟩).hasDerivAt (Icc_mem_nhds hr1 hr2)).hasDerivWithinAt
    rw [← hFTC]
    have hbd : ∀ r ∈ Icc α (α + h), |y2 r| ≤ (2 * M * X + ψ r) * (3 * w t) := fun r hr => by
      have h1 := heq r (hsub hr)
      have h2 := hyb r (hsub hr)
      have h3 := hM r (hsub hr)
      have h4 := hw.pos r (hsub hr)
      calc |y2 r| = |(y2 r - V' r * y r) + V' r * y r| := by ring_nf
        _ ≤ |y2 r - V' r * y r| + |V' r| * |y r| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ ψ r * w r + M * (2 * X * w r) := by gcongr
        _ = (2 * M * X + ψ r) * w r := by ring
        _ ≤ _ := by
          have := ψ0 r
          gcongr
          exact hwle r hr
    have mc : c ∈ Icc α (α + h) := Ioo_subset_Icc_self hc
    have cont3 : Continuous fun r => (2 * M * X + ψ r) * (3 * w t) := by fun_prop
    have h5 : |∫ r in c..t, y2 r| ≤ ∫ r in α..(α + h), (2 * M * X + ψ r) * (3 * w t) := by
      have h6 : |∫ r in c..t, y2 r| ≤ |∫ r in c..t, (2 * M * X + ψ r) * (3 * w t)| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_abs_of_norm_le ?_ (cont3.intervalIntegrable _ _)
        refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
        intro r hr
        refine hbd r ?_
        rcases le_total c t with hct | hct
        · rw [uIoc_of_le hct] at hr; exact ⟨mc.1.trans hr.1.le, hr.2.trans tα⟩
        · rw [uIoc_of_ge hct] at hr; exact ⟨αt.trans hr.1.le, hr.2.trans mc.2⟩
      refine h6.trans ?_
      have hnn : ∀ r, 0 ≤ (2 * M * X + ψ r) * (3 * w t) := fun r => by
        have := ψ0 r; positivity
      rcases le_total c t with hct | hct
      · rw [abs_of_nonneg (integral_nonneg hct fun r _ => hnn r)]
        exact integral_mono_interval mc.1 hct tα (Filter.Eventually.of_forall hnn)
          (cont3.intervalIntegrable _ _)
      · rw [integral_symm, abs_neg, abs_of_nonneg (integral_nonneg hct fun r _ => hnn r)]
        exact integral_mono_interval αt hct mc.2 (Filter.Eventually.of_forall hnn)
          (cont3.intervalIntegrable _ _)
    refine h5.trans ?_
    rw [intervalIntegral.integral_mul_const,
      integral_add (continuous_const.intervalIntegrable _ _) (hψ.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    have h7 : ∫ r in α..(α + h), ψ r ≤ X :=
      (integral_mono_interval α0 (by linarith) αh (Filter.Eventually.of_forall ψ0)
        (hψ.intervalIntegrable _ _)).trans hX
    have h8 : (α + h - α) * (2 * M * X) ≤ 2 * M * X := by
      have h9 : α + h - α ≤ 1 := by linarith
      have h10 : 0 ≤ 2 * M * X := by positivity
      nlinarith
    calc _ ≤ (2 * M * X + X) * (3 * w t) := by gcongr
      _ = _ := by ring
  calc |y1 t| = |(y1 t - y1 c) + y1 c| := by ring_nf
    _ ≤ |y1 t - y1 c| + |y1 c| := abs_add_le _ _
    _ ≤ (6 * M + 3) * X * w t + 12 * Λ * X * w t := add_le_add hvar bc
    _ = _ := by ring

end TwoPoint

end TruthMines.BoussinesqPlaneBlowup
