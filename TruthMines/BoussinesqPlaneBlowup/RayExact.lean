import TruthMines.BoussinesqPlaneBlowup.RayRescale

/-!
# The wave on the exact flow in rescaled time

The amplitude and the rescaled flux of the wave on the exact flow solve the system of `RayWave`, and
`|k| w` being nondecreasing gives the a priori bounds which `wave_return` needs.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

section Amp

variable {κ δ : ℝ} {a a' l l' u : ℝ → ℝ}

theorem Cov.sqrt_le (h : Cov κ δ (1 / 10 ^ 6) a a' l l') : √δ ≤ 1 / 10 ^ 10 := by
  rw [Real.sqrt_le_left (by norm_num)]
  exact h.δ1.trans_eq (by norm_num)

theorem Cov.amp_le (h : Cov κ δ (1 / 10 ^ 6) a a' l l') (hu : ∀ γ ∈ J, 0 ≤ u γ)
    (hm : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → sqn δ a l x * u x ^ 2 ≤ sqn δ a l y * u y ^ 2) :
    ∀ x ∈ J, ∀ y ∈ J, x ≤ y → u x ≤ 200 / δ * u y := by
  intro x hx y hy hxy
  have hδ := h.δ0
  have h1 := mul_le_mul_of_nonneg_right (h.le_sqn hx) (sq_nonneg (u x))
  have h2 := mul_le_mul_of_nonneg_right (h.sqn_le hy) (sq_nonneg (u y))
  have h3 := h1.trans ((hm x hx y hy hxy).trans h2)
  have h4 := hu y hy
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  refine (pow_le_pow_iff_left₀ (mul_nonneg (hu x hx) hδ.le) (by positivity) two_ne_zero).mp ?_
  nlinarith [sq_nonneg (u y)]

theorem Cov.amp_le_inner (h : Cov κ δ (1 / 10 ^ 6) a a' l l') (hu : ∀ γ ∈ J, 0 ≤ u γ)
    (hm : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → sqn δ a l x * u x ^ 2 ≤ sqn δ a l y * u y ^ 2) :
    ∀ x ∈ Icc 0 (√δ), ∀ y ∈ Icc 0 (√δ), x ≤ y → u x ≤ 6 / 5 * u y := by
  intro x hx y hy hxy
  have hδ := h.δ0
  have hs := h.sqrt_le
  have hsub : ∀ z ∈ Icc 0 (√δ), z ∈ J := fun z hz => ⟨hz.1, hz.2.trans (hs.trans (by norm_num))⟩
  have h1 := mul_le_mul_of_nonneg_right (h.sqn_inner hx).1 (sq_nonneg (u x))
  have h2 := mul_le_mul_of_nonneg_right (h.sqn_inner hy).2 (sq_nonneg (u y))
  have h3 := h1.trans ((hm x (hsub x hx) y (hsub y hy) hxy).trans h2)
  have h4 := hu y (hsub y hy)
  refine (pow_le_pow_iff_left₀ (hu x (hsub x hx)) (by positivity) two_ne_zero).mp ?_
  refine le_of_mul_le_mul_left ?_ (pow_pos hδ 2)
  nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (u y)), mul_nonneg (sq_nonneg δ) (sq_nonneg (u x))]

end Amp

/-- The rescaled flux of the wave. -/
noncomputable def vOf (δ Ω κ β : ℝ) (H : MatPath) (w' : ℝ → ℝ) (γ : ℝ) : ℝ :=
  size δ Ω κ / β * (δ ^ 2 * (κ * δ / Ω)) *
    ((k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2) * w' (κ * δ / Ω * γ))

/-- The first component of the covector in rescaled time. -/
noncomputable def aOf (δ Ω κ : ℝ) (H : MatPath) (γ : ℝ) : ℝ := k₁ H (κ * δ / Ω * γ)

/-- The rescaled second component of the covector in rescaled time. -/
noncomputable def lOf (δ Ω κ : ℝ) (H : MatPath) (γ : ℝ) : ℝ := δ * k₂ H (κ * δ / Ω * γ)

theorem sqn_of (δ Ω κ : ℝ) (H : MatPath) (γ : ℝ) : sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) γ =
    δ ^ 2 * (k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2) := by
  simp only [sqn, aOf, lOf]; ring

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'') {κ : ℝ}
  (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100)) {c c' c'' : ℝ → ℝ}
  (hc : IsAmplitude δ (size δ Ω κ) σ₀ (κ * δ / Ω * (23 / 5)) E c c' c'')
include h hκ

theorem size_pos : 0 < size δ Ω κ := by
  have h1 := h.hδ
  have h2 := h.Ω0
  have h3 : 0 < κ := by linarith [hκ.1]
  simp only [size]; positivity

theorem one_le_size : 1 ≤ size δ Ω κ := by
  have h1 := h.size_mul hκ
  have h2 := h.tick_le_one hκ
  have h3 := (h.tick_pos hκ).le
  have h4 : δ ^ 2 * (κ * δ / Ω) ^ 2 ≤ 1 * 1 :=
    mul_le_mul (pow_le_one₀ h.hδ.le (h.δ_small.trans (by norm_num))) (pow_le_one₀ h3 h2)
      (sq_nonneg _) zero_le_one
  have h5 := mul_le_mul_of_nonneg_left h4 (h.size_pos hκ).le
  linarith

/-- The relative buoyancy of the exact wave. -/
theorem beta_near {β η : ℝ} (hβ : |β - (√(1 - δ ^ 2) * size δ Ω κ + β₀)| ≤ η) :
    |β / size δ Ω κ - buoy δ Ω β₀ κ| ≤ η := by
  have hG := h.size_pos hκ
  have hG1 := h.one_le_size hκ
  have e1 : β / size δ Ω κ - buoy δ Ω β₀ κ =
      (β - (√(1 - δ ^ 2) * size δ Ω κ + β₀)) / size δ Ω κ := by
    have e2 : κ ^ 2 * δ ^ 4 / Ω ^ 2 = 1 / size δ Ω κ := by
      rw [eq_div_iff hG.ne', ← h.size_mul hκ]; ring
    rw [buoy, e2]; field_simp
  rw [e1, abs_div, abs_of_pos hG, div_le_iff₀ hG]
  have := (abs_nonneg _).trans hβ
  nlinarith

include hc

theorem model_cov : Cov κ δ (1 / 10 ^ 6) ((h.frame hκ).a (kOf δ Ω κ c))
    ((h.frame hκ).a' (kOf δ Ω κ c) (yOf δ Ω κ E c')) ((h.frame hκ).l (kOf δ Ω κ c))
    ((h.frame hκ).l' (kOf δ Ω κ c) (yOf δ Ω κ E c')) :=
  (h.layer_of hκ hc).cov.mono (by norm_num)

variable {H H' H'' : MatPath} {η : ℝ}
  (hH : IsNear δ η (κ * δ / Ω * (23 / 5)) E E' E'' c c' c'' H H' H'')
include hH

omit hc in
theorem eta_nonneg : 0 ≤ η :=
  (abs_nonneg _).trans (hH.n0 _ (h.mem_end (γ := 0) ⟨le_rfl, by norm_num⟩ hκ) 0 0)

omit hc in
theorem near_a {γ : ℝ} (hγ : γ ∈ J) :
    |aOf δ Ω κ H γ - (h.frame hκ).a (kOf δ Ω κ c) γ| ≤ η := by
  rw [h.model_a hκ]; exact hH.n0 _ (h.mem_end hγ hκ) 1 1

omit hc in
theorem near_l {γ : ℝ} (hγ : γ ∈ J) :
    |lOf δ Ω κ H γ - (h.frame hκ).l (kOf δ Ω κ c) γ| ≤ η * δ := by
  rw [h.model_l hκ]
  have e : lOf δ Ω κ H γ - -(δ * sheared δ (c (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ)) 0 1) =
      -((H (κ * δ / Ω * γ) 0 1 - sheared δ (c (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ)) 0 1) * δ) := by
    simp only [lOf, k₂]; ring
  rw [e, abs_neg]
  exact abs_mul_le (hH.n0 _ (h.mem_end hγ hκ) 0 1) (abs_of_pos h.hδ).le

/-- The covector of the exact flow is close to its limit. -/
theorem exact_cov (hη : η ≤ δ) : Cov κ δ (1 / 10 ^ 6) (aOf δ Ω κ H)
    (fun γ => κ * δ / Ω * k₁ H' (κ * δ / Ω * γ)) (lOf δ Ω κ H)
    (fun γ => δ * (κ * δ / Ω * k₂ H' (κ * δ / Ω * γ))) := by
  have ht := (h.tick_pos hκ).le
  have ht1 := h.tick_le_one hκ
  have hη0 := h.eta_nonneg hκ hH
  have hδ := h.hδ
  have ht' : |κ * δ / Ω| ≤ 1 := by rwa [abs_of_nonneg ht]
  have hδ' : |δ| ≤ δ := (abs_of_pos hδ).le
  refine ((h.layer_of hκ hc).cov.perturb (η := η) (fun γ hγ => ?_) (fun γ hγ => ?_)
    (fun γ hγ => h.near_a hκ hH hγ) (fun γ hγ => ?_) (fun γ hγ => h.near_l hκ hH hγ)
    fun γ hγ => ?_).mono ?_
  · exact rescale ht le_rfl (hH.path.d1 _ (h.mem_end hγ hκ) 1 1)
  · refine ((rescale ht le_rfl (hH.path.d1 _ (h.mem_end hγ hκ) 0 1)).neg.const_mul δ).congr_deriv ?_
    simp only [k₂]; ring
  · rw [h.model_a' hκ hγ, ← mul_sub]
    refine (abs_mul_le ht' (hH.n1 _ (h.mem_end hγ hκ) 1 1)).trans ?_
    rw [one_mul]
  · rw [h.model_l' hκ hγ]
    have e : δ * (κ * δ / Ω * k₂ H' (κ * δ / Ω * γ)) - -(δ * (κ * δ / Ω *
        sheared' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ))
          (E' (κ * δ / Ω * γ)) 0 1)) = -(δ * (κ * δ / Ω * (H' (κ * δ / Ω * γ) 0 1 -
        sheared' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ))
          (E' (κ * δ / Ω * γ)) 0 1))) := by
      simp only [k₂]; ring
    rw [e, abs_neg]
    refine (abs_mul_le hδ' (abs_mul_le ht' (hH.n1 _ (h.mem_end hγ hκ) 0 1))).trans ?_
    rw [one_mul, mul_comm]
  · have := h.δ_small
    norm_num at this ⊢
    linarith

/-- The coefficients of the exact wave equation are close to those of the model. -/
theorem coef_near {β ε : ℝ} (hβ : |β - (√(1 - δ ^ 2) * size δ Ω κ + β₀)| ≤ η)
    (hη : η ≤ δ ^ 7 * ε) (hε : ε ≤ 1) {γ : ℝ} (hγ : γ ∈ J) :
    |β / size δ Ω κ / sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) γ - buoy δ Ω β₀ κ /
      sqn δ ((h.frame hκ).a (kOf δ Ω κ c)) ((h.frame hκ).l (kOf δ Ω κ c)) γ| ≤ δ ^ 2 * ε := by
  have hδ := h.hδ
  have hδ1 := h.δ_small
  have hη0 := h.eta_nonneg hκ hH
  have hε0 : 0 ≤ ε := by
    by_contra! hneg
    have : δ ^ 7 * ε < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have hηδ : η ≤ δ := by
    refine hη.trans ?_
    calc δ ^ 7 * ε ≤ δ ^ 7 * 1 := mul_le_mul_of_nonneg_left hε (by positivity)
      _ = δ ^ 6 * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
          (pow_le_one₀ hδ.le (hδ1.trans (by norm_num))) hδ.le
      _ = δ := one_mul δ
  refine ((h.exact_cov hκ hc hH hηδ).coef_compare (h.model_cov hκ hc) (h.beta_near hκ hβ)
    ((h.buoy_near hκ).trans (by norm_num)) hγ (h.near_a hκ hH hγ)
    (h.near_l hκ hH hγ)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc 30 * η ≤ 30 * (δ ^ 7 * ε) := by linarith
    _ = 30 * δ * (δ ^ 6 * ε) := by ring
    _ ≤ 1 * (δ ^ 6 * ε) := mul_le_mul_of_nonneg_right (by norm_num at hδ1; linarith) (by positivity)
    _ = δ ^ 2 * ε * δ ^ 4 := by ring

omit hc hH in
/-- The wave in rescaled time. -/
theorem wave_sys {β : ℝ} {w w' : ℝ → ℝ} (hβ : 0 < β)
    (hp : ∀ γ ∈ J, 0 < sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) γ)
    (hw : IsWave β (κ * δ / Ω * (23 / 5)) H H' w w') :
    Sys (aOf δ Ω κ H) (fun γ => β / size δ Ω κ / sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) γ)
      (fun γ => w (κ * δ / Ω * γ)) (vOf δ Ω κ β H w') 0 (23 / 5) := by
  have ht := (h.tick_pos hκ).le
  have hG := h.size_pos hκ
  have hδ := h.hδ
  refine Sys.of_Icc (fun γ hγ => ?_) (fun γ hγ => ?_)
  · refine (rescale ht le_rfl (hw.d1 _ (h.mem_end hγ hκ))).congr_deriv ?_
    have h1 := hp γ hγ
    rw [sqn_of] at h1 ⊢
    have h2 : 0 < k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2 :=
      pos_of_mul_pos_right h1 (sq_nonneg δ)
    obtain ⟨S, hS⟩ : ∃ S, S = k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2 := ⟨_, rfl⟩
    obtain ⟨t, htd⟩ : ∃ t, t = κ * δ / Ω := ⟨_, rfl⟩
    rw [← hS] at h2
    simp only [vOf]
    rw [← hS, ← htd]
    field_simp
  · refine ((rescale ht le_rfl (hw.eq _ (h.mem_end hγ hκ))).const_mul
      (size δ Ω κ / β * (δ ^ 2 * (κ * δ / Ω)))).congr_deriv ?_
    have e := h.size_mul hκ
    have e1 : size δ Ω κ / β * (δ ^ 2 * (κ * δ / Ω)) * (κ * δ / Ω *
        (β * k₁ H (κ * δ / Ω * γ) * w (κ * δ / Ω * γ))) = size δ Ω κ * (δ ^ 2 * (κ * δ / Ω) ^ 2) *
          (k₁ H (κ * δ / Ω * γ) * w (κ * δ / Ω * γ)) := by
      have := hβ.ne'
      obtain ⟨t, htd⟩ : ∃ t, t = κ * δ / Ω := ⟨_, rfl⟩
      simp only [← htd]
      field_simp
    rw [e1, e, one_mul]; rfl

omit hc in
/-- `|k| w` is nondecreasing. -/
theorem wave_mono {β : ℝ} {w w' : ℝ → ℝ} (hw : IsWave β (κ * δ / Ω * (23 / 5)) H H' w w') :
    ∀ x ∈ J, ∀ y ∈ J, x ≤ y → sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) x * w (κ * δ / Ω * x) ^ 2 ≤
      sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) y * w (κ * δ / Ω * y) ^ 2 := by
  intro x hx y hy hxy
  have ht := (h.tick_pos hκ).le
  have hw0 : ∀ γ ∈ J, 0 ≤ w (κ * δ / Ω * γ) := fun γ hγ => by
    have hm := h.mem_end hγ hκ
    rcases eq_or_lt_of_le hm.1 with he | hl
    · rw [← he]; exact hw.zero
    · exact (hw.pos _ ⟨hl, hm.2⟩).le
  set S : ℝ → ℝ := fun γ => (k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2) *
    w (κ * δ / Ω * γ) ^ 2 with hS
  have hd : ∀ γ ∈ J, HasDerivWithinAt S (2 * (κ * δ / Ω) * w (κ * δ / Ω * γ) *
      ((k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2) * w' (κ * δ / Ω * γ) +
        (k₁ H (κ * δ / Ω * γ) * k₁ H' (κ * δ / Ω * γ) + k₂ H (κ * δ / Ω * γ) *
          k₂ H' (κ * δ / Ω * γ)) * w (κ * δ / Ω * γ))) J γ := fun γ hγ => by
    have hm := h.mem_end hγ hκ
    have d1 := rescale ht le_rfl (hH.path.d1 _ hm 1 1)
    have d2 := (rescale ht le_rfl (hH.path.d1 _ hm 0 1)).neg
    have d3 := rescale ht le_rfl (hw.d1 _ hm)
    refine (((d1.pow 2).add (d2.pow 2)).mul (d3.pow 2)).congr_deriv ?_
    simp only [k₁, k₂, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    ring
  have hsub : Icc x y ⊆ J := Icc_subset_Icc hx.1 hy.2
  have key := nonneg_of_deriv_ge (D := fun γ => S γ - S x) (C := 0) (x₀ := x) (x₁ := y)
    (fun γ hγ => ((hd γ (hsub hγ)).continuousWithinAt.mono hsub).sub continuousWithinAt_const)
    (fun γ hγ => ((hd γ (hsub (Ico_subset_Icc_self hγ))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hx.1.trans hγ.1, hγ.2.trans_le hy.2⟩)).sub_const _) (by simp)
    (fun γ hγ _ => ?_) y ⟨hxy, le_rfl⟩
  · rw [sqn_of, sqn_of, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp key) (sq_nonneg δ)
  · rw [zero_mul]
    have hγ' := hsub (Ico_subset_Icc_self hγ)
    exact mul_nonneg (mul_nonneg (by positivity) (hw0 γ hγ')) (hw.mono _ (h.mem_end hγ' hκ))

/-- The initial flux is at most slightly negative. -/
theorem wave_start {β : ℝ} {w w' : ℝ → ℝ} (hβ : |β / size δ Ω κ - 1| ≤ 1 / 10 ^ 6) (hη : η ≤ δ)
    (hw : IsWave β (κ * δ / Ω * (23 / 5)) H H' w w') :
    -δ ^ 2 * w (κ * δ / Ω * 0) ≤ vOf δ Ω κ β H w' 0 := by
  have hG := h.size_pos hκ
  have hδ := h.hδ
  have ht := h.tick_pos hκ
  have hm := h.mem_end (γ := 0) ⟨le_rfl, by norm_num⟩ hκ
  have hw0 := hw.zero
  rw [mul_zero] at hm ⊢
  have h1 := hw.mono 0 hm
  have k10 : k₁ H 0 = 1 := by simp [k₁, hH.path.zero]
  have k20 : k₂ H 0 = 0 := by simp [k₂, hH.path.zero]
  rw [k10, k20] at h1
  have h2 : |k₁ H' 0| ≤ Λ + 1 := by
    have h3 := hH.n1 0 hm 1 1
    simp only [sheared', hc.zero, hc.zero', zero_mul, add_zero] at h3
    have h4 := h.b1 0 ⟨le_rfl, hm.2.trans (h.tick_end hκ)⟩ 1 1
    have h5 := abs_sub_abs_le_abs_sub (H' 0 1 1) (E' 0 1 1)
    have h6 := h.δ_small
    norm_num at h6
    simp only [k₁]
    linarith
  have h3 : -(Λ + 1) * w 0 ≤ w' 0 := by
    have := mul_le_mul_of_nonneg_right (abs_le.mp h2).2 hw0
    linarith
  -- the size of the factor
  have hr : size δ Ω κ / β ≤ 2 := by
    have h4 := (abs_le.mp hβ).1
    have h5 : 1 / 2 ≤ β / size δ Ω κ := by linarith
    have h6 : 0 < β / size δ Ω κ := by linarith
    rw [← inv_div]
    exact (inv_le_comm₀ h6 (by norm_num)).mpr (by linarith)
  have hr0 : 0 ≤ size δ Ω κ / β := by
    have h4 := (abs_le.mp hβ).1
    have h6 : 0 < β / size δ Ω κ := by linarith
    rw [← inv_div]; exact (inv_pos.mpr h6).le
  have e : vOf δ Ω κ β H w' 0 = size δ Ω κ / β * (δ ^ 2 * (κ * δ / Ω)) * w' 0 := by
    simp only [vOf, mul_zero, k10, k20]; ring
  rw [e]
  have h7 : κ * δ / Ω * (Λ + 1) ≤ 1 / 2 := by
    have h8 := h.tick_le hκ
    have h9 := h.Λ2δ
    have h10 := h.small3
    have h11 := mul_le_mul_of_nonneg_right h8 (by linarith [h.Λ0] : 0 ≤ Λ + 1)
    have h12 := h.Λδ
    norm_num at h10
    nlinarith
  have hf : 0 ≤ size δ Ω κ / β * (δ ^ 2 * (κ * δ / Ω)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hf)
  have h8 : size δ Ω κ / β * (κ * δ / Ω * (Λ + 1)) ≤ 2 * (1 / 2) :=
    mul_le_mul hr h7 (mul_nonneg ht.le (by linarith [h.Λ0])) (by norm_num)
  have h9 := mul_le_mul_of_nonneg_right h8 (mul_nonneg (sq_nonneg δ) hw0)
  linarith

end Stage

end TruthMines.BoussinesqPlaneBlowup.Ray
