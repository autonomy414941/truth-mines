import TruthMines.BoussinesqPlaneBlowup.RayStage

/-!
# The exact flow and its wave in rescaled time

The covector of the exact flow is close to its limit, the coefficients of the exact wave equation are
close to those of the model, and the wave satisfies the hypotheses of `wave_return`.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- The relative buoyancy divided by the squared length depends Lipschitz continuously on the data. -/
theorem Cov.coef_compare {κ δ : ℝ} {a a' l l' a₀ a₀' l₀ l₀' : ℝ → ℝ}
    (h : Cov κ δ (1 / 10 ^ 6) a a' l l') (h₀ : Cov κ δ (1 / 10 ^ 6) a₀ a₀' l₀ l₀') {β β₁ η γ : ℝ}
    (hβ : |β - β₁| ≤ η) (hβ₁ : |β₁ - 1| ≤ 1 / 10 ^ 6) (hγ : γ ∈ J) (ha : |a γ - a₀ γ| ≤ η)
    (hl : |l γ - l₀ γ| ≤ η * δ) :
    |β / sqn δ a l γ - β₁ / sqn δ a₀ l₀ γ| ≤ 30 * η / δ ^ 4 := by
  have hη : 0 ≤ η := (abs_nonneg _).trans ha
  have hδ := h.δ0
  have hδ1 := h.δ1
  have p := h.sqn_pos hγ
  have p₀ := h₀.sqn_pos hγ
  have q := h.le_sqn hγ
  have q₀ := h₀.le_sqn hγ
  have hδ' : |δ| ≤ δ := (abs_of_pos hδ).le
  -- difference of the squared lengths
  have d : |sqn δ a₀ l₀ γ - sqn δ a l γ| ≤ 1 * η := by
    have e : sqn δ a₀ l₀ γ - sqn δ a l γ =
        -(δ * (δ * ((a γ - a₀ γ) * (a γ + a₀ γ))) + (l γ - l₀ γ) * (l γ + l₀ γ)) := by
      simp only [sqn]; ring
    rw [e, abs_neg]
    have s1 := (abs_add_le _ _).trans (add_le_add (h.abs_a_le hγ) (h₀.abs_a_le hγ))
    have s2 := (abs_add_le _ _).trans (add_le_add (h.abs_l_le hγ) (h₀.abs_l_le hγ))
    have t1 := abs_mul_le hδ' (abs_mul_le hδ' (abs_mul_le ha s1))
    have t2 := abs_mul_le hl s2
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    have h1 : η * δ ≤ η * (1 / 10 ^ 20) := mul_le_mul_of_nonneg_left hδ1 hη
    have h2 : δ * (η * δ) ≤ 1 * (η * δ) :=
      mul_le_mul_of_nonneg_right (hδ1.trans (by norm_num)) (by positivity)
    norm_num at h1
    nlinarith
  have hβ₁' : |β₁| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub β₁ 1
    rw [abs_one] at this
    linarith
  have e : β / sqn δ a l γ - β₁ / sqn δ a₀ l₀ γ = (β - β₁) * (1 / sqn δ a l γ) +
      β₁ * ((sqn δ a₀ l₀ γ - sqn δ a l γ) * (1 / sqn δ a l γ * (1 / sqn δ a₀ l₀ γ))) := by
    field_simp; ring
  have i1 : |1 / sqn δ a l γ| ≤ 3 / δ ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ p (by positivity)]; linarith
  have i2 : |1 / sqn δ a₀ l₀ γ| ≤ 3 / δ ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ p₀ (by positivity)]; linarith
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_mul_le hβ i1)
    (abs_mul_le hβ₁' (abs_mul_le d (abs_mul_le i1 i2)))).trans ?_)
  have e2 : η * (3 / δ ^ 2) + 2 * (1 * η * (3 / δ ^ 2 * (3 / δ ^ 2))) =
      (3 * (η * δ ^ 2) + 18 * η) / δ ^ 4 := by field_simp; ring
  rw [e2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : η * δ ^ 2 ≤ η * 1 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hη
  linarith

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'') {κ : ℝ}
  (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100))
include h

theorem frame_f' (γ : ℝ) :
    δ * (h.frame hκ).f' γ = κ * δ / Ω * cov₁ δ (E' (κ * δ / Ω * γ)) := by
  have := h.hδ.ne'
  simp only [frame, cov₁]; field_simp

theorem frame_f'' (γ : ℝ) :
    δ * (h.frame hκ).f'' γ = κ * δ / Ω * (κ * δ / Ω * cov₁ δ (E'' (κ * δ / Ω * γ))) := by
  have := h.hδ.ne'
  simp only [frame, cov₁]; field_simp

theorem frame_q' (γ : ℝ) :
    (h.frame hκ).q' γ = κ * δ / Ω * cov₂ δ (E' (κ * δ / Ω * γ)) := by
  simp only [frame, cov₂]; ring

theorem frame_q'' (γ : ℝ) :
    (h.frame hκ).q'' γ = κ * δ / Ω * (κ * δ / Ω * cov₂ δ (E'' (κ * δ / Ω * γ))) := by
  simp only [frame, cov₂]; ring

variable {c c' c'' : ℝ → ℝ}
  (hc : IsAmplitude δ (size δ Ω κ) σ₀ (κ * δ / Ω * (23 / 5)) E c c' c'')

/-- The rescaled amplitude of the layer. -/
noncomputable def kOf (δ Ω κ : ℝ) (c : ℝ → ℝ) (γ : ℝ) : ℝ := -δ * c (κ * δ / Ω * γ)

/-- The rescaled flux of the layer. -/
noncomputable def yOf (δ Ω κ : ℝ) (E : MatPath) (c' : ℝ → ℝ) (γ : ℝ) : ℝ :=
  -(δ * (κ * δ / Ω)) * ((cov₁ δ (E (κ * δ / Ω * γ)) ^ 2 + cov₂ δ (E (κ * δ / Ω * γ)) ^ 2) *
    c' (κ * δ / Ω * γ))

theorem flux_div {γ : ℝ} (hγ : γ ∈ J) : yOf δ Ω κ E c' γ / (h.frame hκ).m γ =
    -(δ * (κ * δ / Ω)) * c' (κ * δ / Ω * γ) := by
  have hm := (h.frame hκ).m_pos hγ
  rw [h.frame_m hκ] at hm ⊢
  rw [yOf, div_eq_iff hm.ne']; ring

theorem mem_end {γ : ℝ} (hγ : γ ∈ J) (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100)) :
    κ * δ / Ω * γ ∈ Icc 0 (κ * δ / Ω * (23 / 5)) :=
  ⟨mul_nonneg (h.tick_pos hκ).le hγ.1, mul_le_mul_of_nonneg_left hγ.2 (h.tick_pos hκ).le⟩

theorem model_a (γ : ℝ) : (h.frame hκ).a (kOf δ Ω κ c) γ =
    sheared δ (c (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ)) 1 1 := by
  have e := h.frame_f hκ γ
  have e1 : (h.frame hκ).a (kOf δ Ω κ c) γ = E (κ * δ / Ω * γ) 1 1 -
      √(1 - δ ^ 2) * ((h.frame hκ).f γ * kOf δ Ω κ c γ) := rfl
  rw [e1]
  simp only [sheared, perp, kOf, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [cov₁] at e
  linear_combination √(1 - δ ^ 2) * c (κ * δ / Ω * γ) * e

theorem model_l (γ : ℝ) : (h.frame hκ).l (kOf δ Ω κ c) γ =
    -(δ * sheared δ (c (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ)) 0 1) := by
  have e := h.frame_q hκ γ
  have e1 : (h.frame hκ).l (kOf δ Ω κ c) γ = δ * -E (κ * δ / Ω * γ) 0 1 -
      √(1 - δ ^ 2) * ((h.frame hκ).q γ * kOf δ Ω κ c γ) := rfl
  rw [e1, e]
  simp only [sheared, perp, kOf, cov₂, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem model_a' {γ : ℝ} (hγ : γ ∈ J) :
    (h.frame hκ).a' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ = κ * δ / Ω *
      sheared' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ))
        (E' (κ * δ / Ω * γ)) 1 1 := by
  have e := h.frame_f hκ γ
  have e' := h.frame_f' hκ γ
  have e1 : (h.frame hκ).a' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ =
      κ * δ / Ω * E' (κ * δ / Ω * γ) 1 1 - √(1 - δ ^ 2) * ((h.frame hκ).f' γ * kOf δ Ω κ c γ +
        (h.frame hκ).f γ * (yOf δ Ω κ E c' γ / (h.frame hκ).m γ)) := rfl
  rw [e1, h.flux_div hκ hγ]
  simp only [sheared', perp, kOf, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [cov₁] at e e'
  linear_combination √(1 - δ ^ 2) * c (κ * δ / Ω * γ) * e' +
    √(1 - δ ^ 2) * (κ * δ / Ω) * c' (κ * δ / Ω * γ) * e

theorem model_l' {γ : ℝ} (hγ : γ ∈ J) :
    (h.frame hκ).l' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ = -(δ * (κ * δ / Ω *
      sheared' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ))
        (E' (κ * δ / Ω * γ)) 0 1)) := by
  have e := h.frame_q hκ γ
  have e' := h.frame_q' hκ γ
  have e1 : (h.frame hκ).l' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ =
      δ * -(κ * δ / Ω * E' (κ * δ / Ω * γ) 0 1) - √(1 - δ ^ 2) * ((h.frame hκ).q' γ *
        kOf δ Ω κ c γ + (h.frame hκ).q γ * (yOf δ Ω κ E c' γ / (h.frame hκ).m γ)) := rfl
  rw [e1, h.flux_div hκ hγ, e, e']
  simp only [sheared', perp, kOf, cov₂, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

include hc

theorem layer_of : (h.frame hκ).IsLayer (kOf δ Ω κ c) (yOf δ Ω κ E c') := h.isLayer hκ hc

theorem model_k'' {γ : ℝ} (hγ : γ ∈ J) :
    (h.frame hκ).k'' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ =
      -(δ * (κ * δ / Ω)) * (κ * δ / Ω * c'' (κ * δ / Ω * γ)) := by
  have h1 := (h.layer_of hκ hc).dk' hγ
  have h2 := (rescale (h.tick_pos hκ).le le_rfl (hc.d2 _ (h.mem_end hγ hκ))).const_mul
    (-(δ * (κ * δ / Ω)))
  have h3 := h2.congr (fun x hx => h.flux_div hκ (c' := c') hx) (h.flux_div hκ hγ)
  exact (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 23 / 5) γ hγ).eq_deriv _ h1 h3

theorem model_a'' {γ : ℝ} (hγ : γ ∈ J) :
    (h.frame hκ).a'' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ = κ * δ / Ω * (κ * δ / Ω *
      sheared'' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ)) (c'' (κ * δ / Ω * γ))
        (E (κ * δ / Ω * γ)) (E' (κ * δ / Ω * γ)) (E'' (κ * δ / Ω * γ)) 1 1) := by
  have e := h.frame_f hκ γ
  have e' := h.frame_f' hκ γ
  have e'' := h.frame_f'' hκ γ
  have e1 : (h.frame hκ).a'' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ =
      κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 1 1) - √(1 - δ ^ 2) *
        ((h.frame hκ).f'' γ * kOf δ Ω κ c γ + (h.frame hκ).f' γ *
          (yOf δ Ω κ E c' γ / (h.frame hκ).m γ) + ((h.frame hκ).f' γ *
            (yOf δ Ω κ E c' γ / (h.frame hκ).m γ) + (h.frame hκ).f γ *
              (h.frame hκ).k'' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ)) := rfl
  rw [e1, h.flux_div hκ hγ, h.model_k'' hκ hc hγ]
  simp only [sheared'', perp, kOf, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [cov₁] at e e' e''
  linear_combination √(1 - δ ^ 2) * c (κ * δ / Ω * γ) * e'' +
    2 * √(1 - δ ^ 2) * (κ * δ / Ω) * c' (κ * δ / Ω * γ) * e' +
    √(1 - δ ^ 2) * (κ * δ / Ω) ^ 2 * c'' (κ * δ / Ω * γ) * e

theorem model_l'' {γ : ℝ} (hγ : γ ∈ J) :
    (h.frame hκ).l'' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ = -(δ * (κ * δ / Ω * (κ * δ / Ω *
      sheared'' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ)) (c'' (κ * δ / Ω * γ))
        (E (κ * δ / Ω * γ)) (E' (κ * δ / Ω * γ)) (E'' (κ * δ / Ω * γ)) 0 1))) := by
  have e := h.frame_q hκ γ
  have e' := h.frame_q' hκ γ
  have e'' := h.frame_q'' hκ γ
  have e1 : (h.frame hκ).l'' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ =
      δ * -(κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 0 1)) - √(1 - δ ^ 2) *
        ((h.frame hκ).q'' γ * kOf δ Ω κ c γ + (h.frame hκ).q' γ *
          (yOf δ Ω κ E c' γ / (h.frame hκ).m γ) + ((h.frame hκ).q' γ *
            (yOf δ Ω κ E c' γ / (h.frame hκ).m γ) + (h.frame hκ).q γ *
              (h.frame hκ).k'' (kOf δ Ω κ c) (yOf δ Ω κ E c') γ)) := rfl
  rw [e1, h.flux_div hκ hγ, h.model_k'' hκ hc hγ, e, e', e'']
  simp only [sheared'', perp, kOf, cov₂, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

end Stage

end TruthMines.BoussinesqPlaneBlowup.Ray
