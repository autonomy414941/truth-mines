import TruthMines.BoussinesqPlaneBlowup.RayExact

/-!
# The rotation of the next stage

At the time when the wave returns, the angular velocity `(H' H⁻¹) 1 0` of the exact flow lies between
`Ω / 4` and `Ω`.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- The rotation of a sheared path. No determinant is needed. -/
theorem rotation_sheared (δ c c' : ℝ) (E E' : Fin 2 → Fin 2 → ℝ) :
    sheared' δ c c' E E' 1 0 * sheared δ c E 1 1 - sheared' δ c c' E E' 1 1 * sheared δ c E 1 0 =
      (E' 1 0 * E 1 1 - E' 1 1 * E 1 0) + c' * cov₁ δ E ^ 2 := by
  simp only [sheared, sheared', perp, cov₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'') {κ : ℝ}
  (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100)) {c c' c'' : ℝ → ℝ}
  (hc : IsAmplitude δ (size δ Ω κ) σ₀ (κ * δ / Ω * (23 / 5)) E c c' c'')
include h

theorem small5 : Λ ^ 5 * δ ≤ 1 / 10 ^ 27 := by
  have h1 : (2 : ℝ) ^ 95 ≤ Λ ^ 95 := pow_le_pow_left₀ (by norm_num) h.hΛ 95
  have h2 : 0 ≤ Λ ^ 5 * δ := mul_nonneg (pow_nonneg h.Λ0.le 5) h.hδ.le
  have h3 : Λ ^ 95 * (Λ ^ 5 * δ) ≤ 1 := by
    have : Λ ^ 95 * (Λ ^ 5 * δ) = Λ ^ 100 * δ := by ring
    rw [this]; exact h.small
  have h4 := (mul_le_mul_of_nonneg_right h1 h2).trans h3
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ h4
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) h2

theorem one_le_mul : 1 ≤ Λ * Ω := by
  have := h.hΩ
  rwa [div_le_iff₀ h.Λ0, mul_comm] at this

theorem Ω_le : Ω ≤ Λ := by
  have hL : 0 ≤ L := le_trans (by have := h.hδ; have := h.Ω0; positivity) h.hL
  have := h.b1 0 ⟨le_rfl, hL⟩ 1 0
  rw [h.rot] at this
  exact (le_abs_self _).trans this

include hκ

/-- The rotation of the background barely changes during one stage. -/
theorem rotation_background {γ : ℝ} (hγ : γ ∈ J) :
    |E' (κ * δ / Ω * γ) 1 0 * E (κ * δ / Ω * γ) 1 1 - E' (κ * δ / Ω * γ) 1 1 *
      E (κ * δ / Ω * γ) 1 0 - Ω| ≤ Ω / 100 := by
  have hΛ := h.Λ0
  have hδ := h.hδ
  have ht := h.tick_pos hκ
  have ht1 := h.tick_le hκ
  have hd := h.small3
  have hd0 : 0 ≤ Λ ^ 3 * δ := mul_nonneg (pow_nonneg hΛ.le 3) hδ.le
  have hΩΛ := h.Ω_le
  have hτ : |κ * δ / Ω| ≤ 23 / 100 * (Λ * δ) := by rwa [abs_of_pos ht]
  have bγ : 23 / 100 * (Λ * δ) * Λ * γ ≤ Λ ^ 3 * δ := by
    have h1 := h.Λ2δ
    have h2 : 23 / 100 * (Λ * δ) * Λ * γ ≤ 23 / 100 * (Λ * δ) * Λ * (23 / 5) :=
      mul_le_mul_of_nonneg_left hγ.2 (by positivity)
    nlinarith
  have e11 : |E (κ * δ / Ω * γ) 1 1 - 1| ≤ 30 * (Λ ^ 3 * δ) := by
    have := (h.frame hκ).hA.b0 γ hγ
    rwa [zero_mul, add_zero] at this
  have e10 : |E (κ * δ / Ω * γ) 1 0| ≤ Λ ^ 3 * δ := by
    have h1 := abs_le_of_deriv (fun x hx => h.d1' hκ hx 1 0) hγ fun x hx =>
      abs_mul_le hτ (h.b1 _ (h.tick_mem hκ ⟨hx.1, hx.2.trans hγ.2⟩) 1 0)
    have h0 : E (κ * δ / Ω * 0) 1 0 = 0 := by simp [h.path.zero]
    rw [h0, sub_zero] at h1
    exact h1.trans bγ
  have d10 : |E' (κ * δ / Ω * γ) 1 0 - Ω| ≤ Λ ^ 3 * δ := by
    have h1 := abs_le_of_deriv (f := fun γ => E' (κ * δ / Ω * γ) 1 0) (fun x hx =>
      rescale ht.le (h.tick_end hκ) (h.path.d2 _ (h.tick_mem hκ hx) 1 0)) hγ fun x hx =>
        abs_mul_le hτ (h.b2 _ (h.tick_mem hκ ⟨hx.1, hx.2.trans hγ.2⟩) 1 0)
    have h0 : E' (κ * δ / Ω * 0) 1 0 = Ω := by rw [mul_zero, h.rot]
    rw [h0] at h1
    exact h1.trans bγ
  have d11 := h.b1 _ (h.tick_mem hκ hγ) 1 1
  have e11' : |E (κ * δ / Ω * γ) 1 1| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (E (κ * δ / Ω * γ) 1 1) 1
    rw [abs_one] at this
    norm_num at hd
    linarith
  have e : E' (κ * δ / Ω * γ) 1 0 * E (κ * δ / Ω * γ) 1 1 - E' (κ * δ / Ω * γ) 1 1 *
      E (κ * δ / Ω * γ) 1 0 - Ω = (E' (κ * δ / Ω * γ) 1 0 - Ω) * E (κ * δ / Ω * γ) 1 1 +
        Ω * (E (κ * δ / Ω * γ) 1 1 - 1) - E' (κ * δ / Ω * γ) 1 1 * E (κ * δ / Ω * γ) 1 0 := by ring
  rw [e]
  have hΩ' : |Ω| ≤ Λ := by rwa [abs_of_pos h.Ω0]
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_mul_le d10 e11')
    (abs_mul_le hΩ' e11))) (abs_mul_le d11 e10))).trans ?_
  have h5 := h.small5
  have h6 := h.one_le_mul
  have h7 : 32 * (Λ ^ 5 * δ) ≤ 1 / 100 := by norm_num at h5 ⊢; linarith
  refine le_of_mul_le_mul_left ?_ hΛ
  have h8 : Λ * (Λ ^ 3 * δ * 2 + Λ * (30 * (Λ ^ 3 * δ)) + Λ * (Λ ^ 3 * δ)) ≤
      32 * (Λ ^ 5 * δ) := by
    have h9 := mul_le_mul_of_nonneg_right h.hΛ (mul_nonneg hΛ.le hd0)
    linarith
  linarith

variable {H H' H'' : MatPath} {η : ℝ}
  (hH : IsNear δ η (κ * δ / Ω * (23 / 5)) E E' E'' c c' c'' H H' H'')
include hc hH

/-- The rotation of the exact flow is close to the rotation of the model. -/
theorem rotation_exact (hη : η ≤ δ ^ 7) {γ : ℝ} (hγ : γ ∈ J) :
    |(H' (κ * δ / Ω * γ) 1 0 * H (κ * δ / Ω * γ) 1 1 - H' (κ * δ / Ω * γ) 1 1 *
      H (κ * δ / Ω * γ) 1 0) - ((E' (κ * δ / Ω * γ) 1 0 * E (κ * δ / Ω * γ) 1 1 -
        E' (κ * δ / Ω * γ) 1 1 * E (κ * δ / Ω * γ) 1 0) +
          c' (κ * δ / Ω * γ) * cov₁ δ (E (κ * δ / Ω * γ)) ^ 2)| ≤ Ω / 100 := by
  have hΛ := h.Λ0
  have hδ := h.hδ
  have hδ1 := h.δ_small
  have hΩ := h.Ω0
  have ht := h.tick_pos hκ
  have hη0 := h.eta_nonneg hκ hH
  have hηδ : η ≤ δ := hη.trans (pow_le_of_le_one hδ.le (hδ1.trans (by norm_num)) (by norm_num))
  have hδ' : |δ| ≤ δ := (abs_of_pos hδ).le
  have hm := h.mem_end hγ hκ
  have hl := h.layer_of hκ hc
  have hF := h.frame hκ
  obtain ⟨s, hs⟩ : ∃ s, s = κ * δ / Ω * γ := ⟨_, rfl⟩
  have hcov := h.exact_cov hκ hc hH hηδ
  have hmod := h.model_cov hκ hc
  -- sizes of the amplitude
  have bc : |δ * c s| ≤ 100 := by
    have h1 := hl.abs_k_le γ hγ
    rw [kOf, ← hs, neg_mul, abs_neg] at h1; exact h1
  have bc' : |δ * (κ * δ / Ω) * c' s| ≤ 6 := by
    have h1 := hl.abs_k'_le hγ
    rw [h.flux_div hκ hγ, ← hs, neg_mul, abs_neg] at h1
    linarith [hγ.2]
  have bf : |(h.frame hκ).f γ| ≤ 2 := by
    have h1 := (h.frame hκ).abs_f hγ
    have h2 := (h.frame hκ).e1
    norm_num at h2
    linarith
  have hP : cov₁ δ (E s) = δ * (h.frame hκ).f γ := by rw [hs]; exact (h.frame_f hκ γ).symm
  have hperp : perp δ (E s) 1 = δ * (h.frame hκ).f γ := by rw [← hP]; simp only [perp, cov₁]; ring
  have hρ : |√(1 - δ ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg δ])
  have hsL : s ∈ Icc 0 L := by rw [hs]; exact h.tick_mem hκ hγ
  have bP' : |perp δ (E' s) 1| ≤ 2 * Λ := by
    simp only [perp]
    refine ((abs_sub _ _).trans (add_le_add (abs_mul_le (hδ'.trans (hδ1.trans
      (by norm_num : (1 : ℝ) / 10 ^ 20 ≤ 1))) (h.b1 s hsL 1 1))
      (abs_mul_le hρ (h.b1 s hsL 1 0)))).trans ?_
    linarith
  -- bounds for the entries, multiplied by `δ`
  have inv : δ / (κ * δ / Ω) ≤ 6 * Λ := by
    rw [div_le_iff₀ ht]
    have h1 := h.Ω_le
    have : 6 * Λ * (κ * δ / Ω) = δ * (6 * κ * (Λ / Ω)) := by field_simp
    rw [this]
    have h2 : 1 ≤ Λ / Ω := by rwa [one_le_div hΩ]
    have h3 : 1 ≤ 6 * κ * (Λ / Ω) := by
      calc (1 : ℝ) ≤ 6 * κ * 1 := by linarith [hκ.1]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith [hκ.1])
    nlinarith
  have eX : ∀ j, δ * sheared' δ (c s) (c' s) (E s) (E' s) 1 j = δ * E' s 1 j +
      ((δ * (κ * δ / Ω) * c' s) * ((δ / (κ * δ / Ω)) * (h.frame hκ).f γ) +
        (δ * c s) * perp δ (E' s) 1) * ![δ, √(1 - δ ^ 2)] j := fun j => by
    have h1 : δ / (κ * δ / Ω) * (κ * δ / Ω) = δ := div_mul_cancel₀ _ ht.ne'
    simp only [sheared', hperp]
    linear_combination -(δ * c' s * (h.frame hκ).f γ * ![δ, √(1 - δ ^ 2)] j) * h1
  have hj : ∀ j : Fin 2, |![δ, √(1 - δ ^ 2)] j| ≤ 1 := fun j => by
    fin_cases j
    · exact hδ'.trans (hδ1.trans (by norm_num))
    · exact hρ
  have bM' : ∀ j, |δ * sheared' δ (c s) (c' s) (E s) (E' s) 1 j| ≤ 300 * Λ := fun j => by
    rw [eX j]
    have i1 : |δ / (κ * δ / Ω)| ≤ 6 * Λ := by rwa [abs_of_pos (div_pos hδ ht)]
    refine ((abs_add_le _ _).trans (add_le_add (abs_mul_le (hδ'.trans (hδ1.trans
      (by norm_num : (1 : ℝ) / 10 ^ 20 ≤ 1))) (h.b1 s hsL 1 j)) (abs_mul_le ((abs_add_le _ _).trans
      (add_le_add (abs_mul_le bc' (abs_mul_le i1 bf)) (abs_mul_le bc bP'))) (hj j)))).trans ?_
    linarith
  have bH1 : |H s 1 1| ≤ 2 := by
    have := hcov.abs_a_le hγ
    simp only [aOf, k₁, ← hs] at this
    linarith
  have bH0 : |H s 1 0| ≤ 2 := by
    have h1 := hH.n0 s (by rw [hs]; exact hm) 1 0
    have h2 := abs_sub_abs_le_abs_sub (H s 1 0) (sheared δ (c s) (E s) 1 0)
    have h3 : sheared δ (c s) (E s) 1 0 = E s 1 0 + (δ * c s) * (δ * (h.frame hκ).f γ) := by
      simp only [sheared, hperp, Fin.isValue, Matrix.cons_val_zero]; ring
    have h4 : |E s 1 0| ≤ 1 / 2 := by
      have h5 := (h.frame hκ).f_near hγ
      have h6 := (h.frame hκ).e1
      have h7 := abs_le_of_deriv (fun x hx => h.d1' hκ hx 1 0) hγ fun x hx =>
        abs_mul_le (show |κ * δ / Ω| ≤ 23 / 100 * (Λ * δ) by
          rw [abs_of_pos ht]; exact h.tick_le hκ)
          (h.b1 _ (h.tick_mem hκ ⟨hx.1, hx.2.trans hγ.2⟩) 1 0)
      have h0 : E (κ * δ / Ω * 0) 1 0 = 0 := by simp [h.path.zero]
      rw [h0, sub_zero, ← hs] at h7
      refine h7.trans ?_
      have h8 := h.Λ2δ
      have h9 := h.small3
      have h10 : 23 / 100 * (Λ * δ) * Λ * γ ≤ 23 / 100 * (Λ * δ) * Λ * (23 / 5) :=
        mul_le_mul_of_nonneg_left hγ.2 (by positivity)
      norm_num at h9
      nlinarith
    have h5 := (abs_add_le (E s 1 0) ((δ * c s) * (δ * (h.frame hκ).f γ))).trans
      (add_le_add h4 (abs_mul_le bc (abs_mul_le hδ' bf)))
    rw [h3] at h1 h2
    norm_num at hδ1
    linarith
  -- the difference
  have n0 := hH.n0 s (by rw [hs]; exact hm)
  have n1 := hH.n1 s (by rw [hs]; exact hm)
  have key : |δ * ((H' s 1 0 * H s 1 1 - H' s 1 1 * H s 1 0) - ((E' s 1 0 * E s 1 1 -
      E' s 1 1 * E s 1 0) + c' s * cov₁ δ (E s) ^ 2))| ≤ 700 * Λ * η := by
    rw [← rotation_sheared]
    have e : δ * ((H' s 1 0 * H s 1 1 - H' s 1 1 * H s 1 0) -
        (sheared' δ (c s) (c' s) (E s) (E' s) 1 0 * sheared δ (c s) (E s) 1 1 -
          sheared' δ (c s) (c' s) (E s) (E' s) 1 1 * sheared δ (c s) (E s) 1 0)) =
        δ * ((H' s 1 0 - sheared' δ (c s) (c' s) (E s) (E' s) 1 0) * H s 1 1) +
        (δ * sheared' δ (c s) (c' s) (E s) (E' s) 1 0) * (H s 1 1 - sheared δ (c s) (E s) 1 1) -
        (δ * ((H' s 1 1 - sheared' δ (c s) (c' s) (E s) (E' s) 1 1) * H s 1 0) +
        (δ * sheared' δ (c s) (c' s) (E s) (E' s) 1 1) *
          (H s 1 0 - sheared δ (c s) (E s) 1 0)) := by ring
    rw [e]
    have hδ2 : |δ| ≤ 1 := hδ'.trans (hδ1.trans (by norm_num))
    refine ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_mul_le hδ2 (abs_mul_le (n1 1 0) bH1))
        (abs_mul_le (bM' 0) (n0 1 1))))
      ((abs_add_le _ _).trans (add_le_add (abs_mul_le hδ2 (abs_mul_le (n1 1 1) bH0))
        (abs_mul_le (bM' 1) (n0 1 0)))))).trans ?_
    have := mul_le_mul_of_nonneg_right h.hΛ hη0
    linarith
  rw [← hs]
  rw [abs_mul, abs_of_pos hδ] at key
  refine le_of_mul_le_mul_left (key.trans (le_of_mul_le_mul_left ?_ hΛ)) hδ
  have h1 := h.Λ2δ
  have h2 := h.small3
  have h3 : Λ ^ 2 * δ * δ ^ 5 ≤ 1 / 10 ^ 28 * 1 :=
    mul_le_mul (by norm_num at h2 ⊢; linarith) (pow_le_one₀ hδ.le (hδ1.trans (by norm_num)))
      (by positivity) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h3 hδ.le
  have h5 := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ 700 * Λ ^ 2)
  have h6 := mul_le_mul_of_nonneg_right h.one_le_mul hδ.le
  norm_num at h4
  linarith

end Stage

end TruthMines.BoussinesqPlaneBlowup.Ray
