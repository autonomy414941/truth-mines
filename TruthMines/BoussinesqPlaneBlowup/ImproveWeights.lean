import TruthMines.BoussinesqPlaneBlowup.ImproveScalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit weights

If the potential is at least `s²` on `[t₀, t₁]` and at least `-1/8` elsewhere, there is a weight
that is about `e^(-s (t₁ - t₀))` before `t₀` and at least `1` after `t₁`. Together with a flat
weight of size `N^(-m)` it gives the families used in the proof that the oscillation of a wave is
small at early times.
-/

set_option autoImplicit false

open Set Filter

namespace TruthMines.BoussinesqPlaneBlowup

/-- The function `f` before `c` and `g` from `c` on. -/
noncomputable def improveGlue (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ := if c ≤ t then g t else f t

section Glue

variable {c : ℝ} {f f1 g g1 : ℝ → ℝ}

theorem improveGlue_of_le {t : ℝ} (h : c ≤ t) : improveGlue c f g t = g t := ite_eq_left h

theorem improveGlue_of_lt {t : ℝ} (h : t < c) : improveGlue c f g t = f t :=
  ite_eq_right (not_le.mpr h)

theorem continuous_improveGlue (hf : Continuous f) (hg : Continuous g) (h : f c = g c) :
    Continuous (improveGlue c f g) :=
  Continuous.if_le hg hf continuous_const continuous_id fun x hx => by rw [← hx, h]

theorem improveGlue_right (hf : ∀ t, HasDerivWithinAt f (f1 t) (Ici t) t)
    (hg : ∀ t, HasDerivWithinAt g (g1 t) (Ici t) t) (t : ℝ) :
    HasDerivWithinAt (improveGlue c f g) (improveGlue c f1 g1 t) (Ici t) t := by
  rcases le_or_gt c t with h | h
  · rw [improveGlue_of_le h]
    exact (hg t).congr (fun x hx => improveGlue_of_le (h.trans hx)) (improveGlue_of_le h)
  · rw [improveGlue_of_lt h]
    refine (hf t).congr_of_eventuallyEq ?_ (improveGlue_of_lt h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx
    exact improveGlue_of_lt hx

theorem hasDerivAt_improveGlue (hf : ∀ t, HasDerivAt f (f1 t) t) (hg : ∀ t, HasDerivAt g (g1 t) t)
    (h0 : f c = g c) (h1 : f1 c = g1 c) (t : ℝ) :
    HasDerivAt (improveGlue c f g) (improveGlue c f1 g1 t) t := by
  rcases lt_trichotomy t c with h | h | h
  · rw [improveGlue_of_lt h]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact improveGlue_of_lt hx
  · subst h
    have hr := improveGlue_right (c := t) (fun t => (hf t).hasDerivWithinAt)
      (fun t => (hg t).hasDerivWithinAt) t
    have hl : HasDerivWithinAt (improveGlue t f g) (improveGlue t f1 g1 t) (Iic t) t := by
      rw [improveGlue_of_le le_rfl, ← h1]
      refine (hf t).hasDerivWithinAt.congr (fun x hx => ?_) ?_
      · rcases (show x ≤ t from hx).lt_or_eq with h2 | h2
        · exact improveGlue_of_lt h2
        · rw [h2, improveGlue_of_le le_rfl, h0]
      · rw [improveGlue_of_le le_rfl, h0]
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [improveGlue_of_le h.le]
    refine (hg t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact improveGlue_of_le (le_of_lt hx)

end Glue

section Pieces

theorem improve_hasDerivAt_cos (c t : ℝ) :
    HasDerivAt (fun t => Real.cos ((c - t) / 2)) (Real.sin ((c - t) / 2) / 2) t := by
  have h := (((hasDerivAt_const t c).fun_sub (hasDerivAt_id t)).div_const 2).cos
  refine h.congr_deriv ?_
  simp only [id]; ring

theorem improve_hasDerivAt_sin (c t : ℝ) :
    HasDerivAt (fun t => Real.sin ((c - t) / 2) / 2) (-(Real.cos ((c - t) / 2) / 4)) t := by
  have h := ((((hasDerivAt_const t c).fun_sub (hasDerivAt_id t)).div_const 2).sin).div_const 2
  refine h.congr_deriv ?_
  simp only [id]; ring

theorem improve_half_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Real.sin (x / 2) ∧ Real.sin (x / 2) ≤ 1 / 2 ∧ 7 / 8 ≤ Real.cos (x / 2) := by
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_gt_three]), (Real.sin_le (by linarith)).trans (by linarith), ?_⟩
  have := Real.one_sub_sq_div_two_le_cos (x := x / 2)
  nlinarith

/-- The flat weight. -/
theorem improve_flat_weight {τ : ℝ} (hτ1 : τ ≤ 1) :
    ImproveWeight τ 1 (fun _ => -(1 / 8)) (fun t => Real.cos ((τ - t) / 2))
      (fun t => Real.sin ((τ - t) / 2) / 2) (fun t => -(Real.cos ((τ - t) / 2) / 4)) where
  deriv t _ := (improve_hasDerivAt_cos τ t).hasDerivWithinAt
  cont := by fun_prop
  deriv' t _ := (improve_hasDerivAt_sin τ t).hasDerivWithinAt
  pos t ht := by
    have := improve_half_bounds (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])
    linarith
  mono t ht := by
    have := improve_half_bounds (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])
    linarith
  slope t ht := by
    have := improve_half_bounds (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])
    linarith
  super t ht := by
    have := improve_half_bounds (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])
    linarith

end Pieces

/-- The lower bound for the potential: `s²` on `[t₀, t₁)`, and `-1/8` at other times. -/
noncomputable def improvePotential (t₀ t₁ s t : ℝ) : ℝ :=
  if t₀ ≤ t ∧ t < t₁ then s ^ 2 else -(1 / 8)

theorem improve_neg_le_potential (t₀ t₁ s t : ℝ) : -(1 / 8) ≤ improvePotential t₀ t₁ s t := by
  unfold improvePotential; split_ifs
  · nlinarith [sq_nonneg s]
  · exact le_rfl

/-- A weight that is exponentially small before `t₀`. -/
theorem improve_exists_weight {τ t₀ t₁ s : ℝ} (hτ1 : τ ≤ 1) (h0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁)
    (h1τ : t₁ ≤ τ) (hs : 1 ≤ s) (hS : 1 ≤ s * (t₁ - t₀)) :
    ∃ w w1 w2 : ℝ → ℝ, Continuous w ∧ ImproveWeight τ s (improvePotential t₀ t₁ s) w w1 w2 ∧
      w 0 ≤ 2 * Real.exp (-(s * (t₁ - t₀))) ∧ ∀ t ∈ Icc t₁ τ, 1 ≤ w t := by
  set S := s * (t₁ - t₀) with hSd
  have hlt : t₀ < t₁ := by
    rcases h01.lt_or_eq with h | h
    · exact h
    · rw [h, sub_self, mul_zero] at hSd; linarith
  have hcosh : 0 < Real.cosh S := Real.cosh_pos S
  have hsinh : 0 ≤ Real.sinh S := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsc : Real.sinh S ≤ Real.cosh S := (Real.sinh_lt_cosh S).le
  have hsc' : Real.cosh S / 2 ≤ Real.sinh S := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have e1 : 2 ≤ Real.exp S := by
      have := Real.add_one_le_exp S; linarith
    have e2 : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
    have e3 : 0 < Real.exp (-S) := Real.exp_pos _
    nlinarith
  -- the three pieces and their derivatives
  set A : ℝ → ℝ := fun t => Real.cos ((t₀ - t) / 2) with hA
  set A1 : ℝ → ℝ := fun t => Real.sin ((t₀ - t) / 2) / 2 with hA1
  set A2 : ℝ → ℝ := fun t => -(Real.cos ((t₀ - t) / 2) / 4) with hA2
  set E : ℝ → ℝ := fun t => Real.cosh (s * (t - t₀)) with hE
  set E1 : ℝ → ℝ := fun t => s * Real.sinh (s * (t - t₀)) with hE1
  set E2 : ℝ → ℝ := fun t => s ^ 2 * Real.cosh (s * (t - t₀)) with hE2
  set C : ℝ → ℝ := fun t => Real.cosh S * Real.cos ((t₁ - t) / 2) -
    2 * s * Real.sinh S * Real.sin ((t₁ - t) / 2) with hC
  set C1 : ℝ → ℝ := fun t => Real.cosh S * (Real.sin ((t₁ - t) / 2) / 2) +
    s * Real.sinh S * Real.cos ((t₁ - t) / 2) with hC1
  set C2 : ℝ → ℝ := fun t => -(C t / 4) with hC2
  have dA : ∀ t, HasDerivAt A (A1 t) t := improve_hasDerivAt_cos t₀
  have dA1 : ∀ t, HasDerivAt A1 (A2 t) t := improve_hasDerivAt_sin t₀
  have dlin : ∀ t, HasDerivAt (fun t => s * (t - t₀)) s t := fun t => by
    have := ((hasDerivAt_id t).sub_const t₀).const_mul s
    simpa using this
  have dE : ∀ t, HasDerivAt E (E1 t) t := fun t => by
    refine ((dlin t).cosh).congr_deriv ?_
    simp only [hE1]; ring
  have dE1 : ∀ t, HasDerivAt E1 (E2 t) t := fun t => by
    refine (((dlin t).sinh).const_mul s).congr_deriv ?_
    simp only [hE2]; ring
  have dC : ∀ t, HasDerivAt C (C1 t) t := fun t => by
    have h2 := ((improve_hasDerivAt_cos t₁ t).const_mul (Real.cosh S)).fun_sub
      (((improve_hasDerivAt_sin t₁ t).const_mul 2).const_mul (2 * s * Real.sinh S))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp only [hC1]; ring
    · simp only [hC]; ring
  have dC1 : ∀ t, HasDerivAt C1 (C2 t) t := fun t => by
    have h2 := ((improve_hasDerivAt_sin t₁ t).const_mul (Real.cosh S)).fun_add
      ((improve_hasDerivAt_cos t₁ t).const_mul (s * Real.sinh S))
    refine h2.congr_deriv ?_
    simp only [hC2, hC]; ring
  have m0 : A t₀ = E t₀ := by simp [hA, hE]
  have m0' : A1 t₀ = E1 t₀ := by simp [hA1, hE1]
  have m1 : improveGlue t₀ A E t₁ = C t₁ := by
    rw [improveGlue_of_le h01]; simp [hE, hC, hSd]
  have m1' : improveGlue t₀ A1 E1 t₁ = C1 t₁ := by
    rw [improveGlue_of_le h01]; simp [hE1, hC1, hSd]
  set w : ℝ → ℝ := improveGlue t₁ (improveGlue t₀ A E) C with hw
  set w1 : ℝ → ℝ := improveGlue t₁ (improveGlue t₀ A1 E1) C1 with hw1
  set w2 : ℝ → ℝ := improveGlue t₁ (improveGlue t₀ A2 E2) C2 with hw2
  have dw : ∀ t, HasDerivAt w (w1 t) t :=
    hasDerivAt_improveGlue (hasDerivAt_improveGlue dA dE m0 m0') dC m1 m1'
  have dw1 : ∀ t, HasDerivWithinAt w1 (w2 t) (Ici t) t :=
    improveGlue_right (improveGlue_right (fun t => (dA1 t).hasDerivWithinAt)
      (fun t => (dE1 t).hasDerivWithinAt)) (fun t => (dC1 t).hasDerivWithinAt)
  have cont' : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → Continuous f := fun h =>
    continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have cw1 : Continuous w1 := continuous_improveGlue
    (continuous_improveGlue (cont' dA1) (cont' dE1) m0') (cont' dC1) m1'
  -- values on the three pieces
  have v0 : ∀ t, t < t₀ → w t = A t ∧ w1 t = A1 t ∧ w2 t = A2 t := fun t ht =>
    ⟨by rw [hw, improveGlue_of_lt (ht.trans hlt), improveGlue_of_lt ht],
      by rw [hw1, improveGlue_of_lt (ht.trans hlt), improveGlue_of_lt ht],
      by rw [hw2, improveGlue_of_lt (ht.trans hlt), improveGlue_of_lt ht]⟩
  have v1 : ∀ t, t₀ ≤ t → t < t₁ → w t = E t ∧ w1 t = E1 t ∧ w2 t = E2 t := fun t ht ht' =>
    ⟨by rw [hw, improveGlue_of_lt ht', improveGlue_of_le ht],
      by rw [hw1, improveGlue_of_lt ht', improveGlue_of_le ht],
      by rw [hw2, improveGlue_of_lt ht', improveGlue_of_le ht]⟩
  have v2 : ∀ t, t₁ ≤ t → w t = C t ∧ w1 t = C1 t ∧ w2 t = C2 t := fun t ht =>
    ⟨by rw [hw, improveGlue_of_le ht], by rw [hw1, improveGlue_of_le ht],
      by rw [hw2, improveGlue_of_le ht]⟩
  have p2 : ∀ t ∈ Icc t₁ τ, 0 < C t ∧ 0 ≤ C1 t ∧ C1 t ≤ s * C t := fun t ht => by
    have hb := improve_half_bounds (x := t - t₁) (by linarith [ht.1]) (by linarith [ht.2])
    have e1 : Real.sin ((t₁ - t) / 2) = -Real.sin ((t - t₁) / 2) := by
      rw [← Real.sin_neg]; ring_nf
    have e2 : Real.cos ((t₁ - t) / 2) = Real.cos ((t - t₁) / 2) := by
      rw [← Real.cos_neg]; ring_nf
    simp only [hC, hC1, e1, e2]
    obtain ⟨b1, b2, b3⟩ := hb
    have q1 : 0 ≤ s * Real.sinh S * Real.sin ((t - t₁) / 2) := by positivity
    have q2 : Real.cosh S * (7 / 8) ≤ Real.cosh S * Real.cos ((t - t₁) / 2) := by gcongr
    have q3 : Real.cosh S / 2 * (7 / 8) ≤ s * Real.sinh S * Real.cos ((t - t₁) / 2) := by
      have : Real.cosh S / 2 ≤ s * Real.sinh S := by nlinarith
      gcongr
    have q4 : Real.cosh S * (Real.sin ((t - t₁) / 2) / 2) ≤ Real.cosh S * (1 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hcosh.le
    have q5 : s * Real.sinh S * Real.cos ((t - t₁) / 2) ≤
        s * (Real.cosh S * Real.cos ((t - t₁) / 2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc (by linarith)) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    have q6 : 0 ≤ Real.cosh S * (Real.sin ((t - t₁) / 2) / 2) := by positivity
    have q7 : 0 ≤ s * (s * Real.sinh S * Real.sin ((t - t₁) / 2)) := by positivity
    nlinarith
  have hW : ImproveWeight τ s (improvePotential t₀ t₁ s) w w1 w2 :=
    { deriv := fun t _ => (dw t).hasDerivWithinAt
      cont := cw1.continuousOn
      deriv' := fun t _ => dw1 t
      pos := fun t ht => by
        rcases lt_or_ge t t₀ with h | h
        · rw [(v0 t h).1]
          have := improve_half_bounds (x := t₀ - t) (by linarith) (by linarith [ht.1])
          simp only [hA]; linarith
        · rcases lt_or_ge t t₁ with h' | h'
          · rw [(v1 t h h').1]; exact Real.cosh_pos _
          · rw [(v2 t h').1]; exact (p2 t ⟨h', ht.2⟩).1
      mono := fun t ht => by
        rcases lt_or_ge t t₀ with h | h
        · rw [(v0 t h).2.1]
          have := improve_half_bounds (x := t₀ - t) (by linarith) (by linarith [ht.1])
          simp only [hA1]; linarith
        · rcases lt_or_ge t t₁ with h' | h'
          · rw [(v1 t h h').2.1]
            have : 0 ≤ Real.sinh (s * (t - t₀)) :=
              Real.sinh_nonneg_iff.mpr (mul_nonneg (by linarith) (by linarith))
            simp only [hE1]; positivity
          · rw [(v2 t h').2.1]; exact (p2 t ⟨h', ht.2⟩).2.1
      slope := fun t ht => by
        rcases lt_or_ge t t₀ with h | h
        · rw [(v0 t h).1, (v0 t h).2.1]
          have := improve_half_bounds (x := t₀ - t) (by linarith) (by linarith [ht.1])
          simp only [hA, hA1]; nlinarith
        · rcases lt_or_ge t t₁ with h' | h'
          · rw [(v1 t h h').1, (v1 t h h').2.1]
            have := (Real.sinh_lt_cosh (s * (t - t₀))).le
            simp only [hE, hE1]; gcongr
          · rw [(v2 t h').1, (v2 t h').2.1]; exact (p2 t ⟨h', ht.2⟩).2.2
      super := fun t ht => by
        rcases lt_or_ge t t₀ with h | h
        · rw [(v0 t h).1, (v0 t h).2.2, improvePotential,
            ite_eq_right fun h' => absurd h'.1 (not_le.mpr h)]
          have := improve_half_bounds (x := t₀ - t) (by linarith) (by linarith [ht.1])
          simp only [hA, hA2]; linarith
        · rcases lt_or_ge t t₁ with h' | h'
          · rw [(v1 t h h').1, (v1 t h h').2.2, improvePotential, ite_eq_left ⟨h, h'⟩]
          · rw [(v2 t h').1, (v2 t h').2.2, improvePotential,
              ite_eq_right fun h'' => absurd h''.2 (not_lt.mpr h')]
            have := (p2 t ⟨h', ht.2.le⟩).1
            simp only [hC2]; linarith }
  -- normalization
  refine ⟨fun t => (Real.cosh S)⁻¹ * w t, fun t => (Real.cosh S)⁻¹ * w1 t,
    fun t => (Real.cosh S)⁻¹ * w2 t, continuous_const.mul (cont' dw),
    hW.const_mul (inv_pos.mpr hcosh), ?_, fun t ht => ?_⟩
  · have hw0 : w 0 ≤ 1 := by
      rcases h0.lt_or_eq with h | h
      · rw [(v0 0 h).1]; exact Real.cos_le_one _
      · have h3 := (v1 0 h.symm.le (by linarith)).1
        rw [h3]; simp [hE, ← h]
    have h2 : (Real.cosh S)⁻¹ ≤ 2 * Real.exp (-S) := by
      rw [inv_le_iff_one_le_mul₀ hcosh, Real.cosh_eq]
      have e2 : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
      have e3 : 0 < Real.exp (-S) := Real.exp_pos _
      nlinarith
    calc (Real.cosh S)⁻¹ * w 0 ≤ (Real.cosh S)⁻¹ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact h2
  · have hmem1 : t₁ ∈ Icc 0 τ := ⟨h0.trans h01, h1τ⟩
    have hmem : t ∈ Icc 0 τ := ⟨hmem1.1.trans ht.1, ht.2⟩
    have h2 := hW.monotoneOn hmem1 hmem ht.1
    have h3 : w t₁ = Real.cosh S := by rw [(v2 t₁ le_rfl).1]; simp [hC]
    rw [h3] at h2
    calc (1 : ℝ) = (Real.cosh S)⁻¹ * Real.cosh S := (inv_mul_cancel₀ hcosh.ne').symm
      _ ≤ (Real.cosh S)⁻¹ * w t := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hcosh).le

/-- A family of weights at one label. The force has size `χ` relative to its majorant. -/
structure ImproveFamily (τ Λ N : ℝ) (m₀ : ℕ) (V χ : ℝ → ℝ) (W : ℕ → ℝ → ℝ) : Prop where
  weight : ∀ m, ∃ w1 w2, ImproveWeight τ Λ V (W m) w1 w2
  cont : ∀ m, Continuous (W m)
  gain : ∀ m, ∀ t ∈ Icc 0 τ, N⁻¹ * W m t ≤ W (m + 1) t
  base : ∀ t ∈ Icc 0 τ, 1 / 2 ≤ W 0 t
  init : ∀ m, m ≤ m₀ → W m 0 ≤ 3 * (N ^ m)⁻¹
  force : ∀ m, m ≤ m₀ → ∀ t ∈ Icc 0 τ, χ t ≤ 2 * W m t

/-- Weights for labels near the centre, if the growth `s (t₁ - t₀)` is at least one. -/
theorem improve_exists_family_near_aux {τ t₀ t₁ t₂ s N : ℝ} {m₀ : ℕ} (hτ1 : τ ≤ 1) (h0 : 0 ≤ t₀)
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h2τ : t₂ ≤ τ) (hs : 1 ≤ s) (hS : 1 ≤ s * (t₁ - t₀))
    (hN : 1 ≤ N) (hexp : Real.exp (-(s * (t₁ - t₀))) ≤ (N ^ m₀)⁻¹) :
    ∃ W, ImproveFamily τ s N m₀ (improvePotential t₀ t₁ s)
      (fun t => if t ≤ t₂ then 0 else 1) W := by
  obtain ⟨w, w1, w2, cw, hw, hw0, hwt⟩ := improve_exists_weight hτ1 h0 h01 (h12.trans h2τ) hs hS
  have hflat := (improve_flat_weight hτ1).mono_right
    (fun t _ => improve_neg_le_potential t₀ t₁ s t) |>.mono_slope hs
  have hN0 : 0 < N := by linarith
  have hb : ∀ t ∈ Icc 0 τ, 7 / 8 ≤ Real.cos ((τ - t) / 2) := fun t ht =>
    (improve_half_bounds (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])).2.2
  have hτ0 : 0 ≤ τ := h0.trans (h01.trans (h12.trans h2τ))
  refine ⟨fun m t => w t + (N ^ m)⁻¹ * Real.cos ((τ - t) / 2), ⟨fun m => ?_, fun m => ?_,
    fun m t ht => ?_, fun t ht => ?_, fun m hm => ?_, fun m _ t ht => ?_⟩⟩
  · exact ⟨_, _, hw.add (hflat.const_mul (inv_pos.mpr (pow_pos hN0 m)))⟩
  · fun_prop
  · have h1 := hw.pos t ht
    have h2 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    have h3 : N⁻¹ * w t ≤ 1 * w t := by gcongr
    have h4 : N⁻¹ * ((N ^ m)⁻¹ * Real.cos ((τ - t) / 2)) =
        (N ^ (m + 1))⁻¹ * Real.cos ((τ - t) / 2) := by rw [pow_succ', mul_inv]; ring
    rw [mul_add, h4]; linarith
  · have h1 := hw.pos t ht
    have h2 := hb t ht
    simp only [pow_zero, inv_one, one_mul]; linarith
  · have h1 : (N ^ m₀)⁻¹ ≤ (N ^ m)⁻¹ := by
      gcongr
    have h2 : (N ^ m)⁻¹ * Real.cos ((τ - 0) / 2) ≤ (N ^ m)⁻¹ * 1 := by
      gcongr; exact Real.cos_le_one _
    linarith
  · have h1 := hw.pos t ht
    have h2 := hb t ht
    have h3 : 0 ≤ (N ^ m)⁻¹ * Real.cos ((τ - t) / 2) := by positivity
    split_ifs with h
    · linarith
    · have h4 := hwt t ⟨h12.trans (not_le.mp h).le, ht.2⟩
      linarith

/-- Weights for labels near the centre. -/
theorem improve_exists_family_near {τ t₀ t₁ t₂ s N : ℝ} {m₀ : ℕ} (hτ1 : τ ≤ 1) (h0 : 0 ≤ t₀)
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h2τ : t₂ ≤ τ) (hN : 1 ≤ N)
    (hexp : Real.exp (-(s * (t₁ - t₀))) ≤ (N ^ m₀)⁻¹) :
    ∃ W, ImproveFamily τ (max 1 s) N m₀ (improvePotential t₀ t₁ s)
      (fun t => if t ≤ t₂ then 0 else 1) W := by
  rcases le_or_gt 1 (s * (t₁ - t₀)) with hS | hS
  · have hs : 1 ≤ s := by
      have h1 : t₁ - t₀ ≤ 1 := by linarith
      have h2 : 0 < s := by
        by_contra h
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (sub_nonneg.mpr h01)
        linarith
      nlinarith
    rw [max_eq_right hs]
    exact improve_exists_family_near_aux hτ1 h0 h01 h12 h2τ hs hS hN hexp
  · have hflat := (improve_flat_weight hτ1).mono_right
      (fun t _ => improve_neg_le_potential t₀ t₁ s t) |>.mono_slope (le_max_left 1 s)
    have hN0 : 0 < N := by linarith
    have hb : ∀ t ∈ Icc 0 τ, 7 / 8 ≤ Real.cos ((τ - t) / 2) := fun t ht =>
      (improve_half_bounds (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])).2.2
    have hlow : 1 / 3 ≤ (N ^ m₀)⁻¹ := by
      refine le_trans ?_ hexp
      have h1 : Real.exp (-1) ≤ Real.exp (-(s * (t₁ - t₀))) := Real.exp_le_exp.mpr (by linarith)
      refine le_trans ?_ h1
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    refine ⟨fun _ t => Real.cos ((τ - t) / 2), ⟨fun _ => ⟨_, _, hflat⟩, fun _ => by fun_prop,
      fun _ t ht => ?_, fun t ht => ?_, fun m hm => ?_, fun _ _ t ht => ?_⟩⟩
    · have h1 := hb t ht
      exact mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ hN)
    · linarith [hb t ht]
    · have h1 : (N ^ m₀)⁻¹ ≤ (N ^ m)⁻¹ := by gcongr
      linarith [Real.cos_le_one ((τ - 0) / 2)]
    · have h1 := hb t ht
      split_ifs <;> linarith

/-- Weights for labels away from the centre. -/
theorem improve_exists_family_far {τ N : ℝ} {m₀ : ℕ} (hτ1 : τ ≤ 1) (hN : 1 ≤ N) :
    ∃ W, ImproveFamily τ 1 N m₀ (fun _ => -(1 / 8)) (fun _ => (N ^ m₀)⁻¹) W := by
  have hflat := improve_flat_weight hτ1
  have hN0 : 0 < N := by linarith
  have hb : ∀ t ∈ Icc 0 τ, 7 / 8 ≤ Real.cos ((τ - t) / 2) := fun t ht =>
    (improve_half_bounds (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])).2.2
  refine ⟨fun m t => (N ^ m)⁻¹ * Real.cos ((τ - t) / 2), ⟨fun m => ?_, fun m => ?_,
    fun m t ht => ?_, fun t ht => ?_, fun m hm => ?_, fun m hm t ht => ?_⟩⟩
  · exact ⟨_, _, hflat.const_mul (inv_pos.mpr (pow_pos hN0 m))⟩
  · fun_prop
  · rw [pow_succ', mul_inv, mul_assoc]
  · have h2 := hb t ht
    simp only [pow_zero, inv_one, one_mul]; linarith
  · have h2 : (N ^ m)⁻¹ * Real.cos ((τ - 0) / 2) ≤ (N ^ m)⁻¹ * 1 := by
      gcongr; exact Real.cos_le_one _
    have h3 : 0 ≤ (N ^ m)⁻¹ := by positivity
    linarith
  · have h1 : (N ^ m₀)⁻¹ ≤ (N ^ m)⁻¹ := by
      gcongr
    have h2 := hb t ht
    have h3 : 0 ≤ (N ^ m)⁻¹ := by positivity
    nlinarith

end TruthMines.BoussinesqPlaneBlowup
