import TruthMines.BoussinesqPlaneBlowup.RayRotation

/-!
# Signs along the wave

Estimates in rescaled time for the change of the pressure Hessian made by the wave, for the convexity of
the length of its covector at early times, and for the times and the sizes of one stage.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

section Signs

variable {κ δ : ℝ} {a a' l l' : ℝ → ℝ} {γ : ℝ}

theorem Cov.l_le_late (h : Cov κ δ (1 / 10 ^ 6) a a' l l') (hγ : γ ∈ Icc (3 : ℝ) (23 / 5)) :
    l γ ≤ -3 := by
  have hJ : γ ∈ J := ⟨by linarith [hγ.1], hγ.2⟩
  have h1 := (abs_le.mp (h.l_near γ hJ)).2
  have h2 := (h.range hJ).le_accShear' hγ.1
  have h3 : γ ^ 2 ≤ (23 / 5) ^ 2 := pow_le_pow_left₀ hJ.1 hJ.2 2
  have h4 := h.δ1
  norm_num at h4 h1
  linarith

/-- The wave makes the pressure Hessian smaller from time `√δ / 10` on. -/
theorem Cov.pressure (h : Cov κ δ (1 / 10 ^ 6) a a' l l') {β u v : ℝ} (hβ : |β - 1| ≤ 1 / 100)
    (hγ : γ ∈ Icc (√δ / 10) (23 / 5)) (hu : 0 ≤ u) (hv₁ : γ ≤ 1 → 0 ≤ v)
    (hv₂ : 1 ≤ γ → |v| ≤ 9 * u) :
    β * u * l γ + 2 * δ ^ 2 * (β / sqn δ a l γ * v) * (a γ * l' γ - l γ * a' γ) ≤
      -(1 / 4) * (u * |l γ|) := by
  have hδ := h.δ0
  have hδ1 := h.δ1
  have hs : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hJ : γ ∈ J := ⟨by linarith [hγ.1], hγ.2⟩
  have hl := h.l_neg hγ
  have hβ1 := abs_le.mp hβ
  have hS := h.sqn_pos hJ
  have hul : 0 ≤ u * |l γ| := mul_nonneg hu (abs_nonneg _)
  have e : β * u * l γ = -β * (u * |l γ|) := by rw [abs_of_neg hl]; ring
  rw [e]
  rcases le_total γ 1 with h1 | h1
  · have hδγ : δ ≤ γ := by
      refine le_trans ?_ hγ.1
      have h2 := h.sqrt_le
      have h3 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
      nlinarith
    have h2 := h.angular_nonpos ⟨hδγ, h1⟩
    have h3 : 0 ≤ 2 * δ ^ 2 * (β / sqn δ a l γ * v) :=
      mul_nonneg (by positivity) (mul_nonneg (div_nonneg (by linarith) hS.le) (hv₁ h1))
    have h4 := mul_nonpos_of_nonneg_of_nonpos h3 h2
    nlinarith
  · have h2 := h.le_abs_l hJ h1
    have h3 : (9 / 100 : ℝ) ≤ sqn δ a l γ := by
      have h4 : (3 / 10 : ℝ) ^ 2 ≤ |l γ| ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      rw [sq_abs] at h4
      simp only [sqn]
      nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (a γ))]
    have h4 : |β / sqn δ a l γ| ≤ 12 := by
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS, abs_of_nonneg (by linarith : 0 ≤ β)]
      linarith
    have h5 := abs_mul_le (abs_mul_le (abs_mul_le (show |(2 : ℝ)| ≤ 2 by rw [abs_two])
      (show |δ ^ 2| ≤ δ ^ 2 from (abs_of_nonneg (sq_nonneg δ)).le))
      (abs_mul_le h4 (hv₂ h1))) (h.abs_angular_le hJ)
    have h6 : 2 * δ ^ 2 * (12 * (9 * u)) * 10 ≤ 1 / 10 * u := by
      have h7 : δ ^ 2 ≤ 1 / 10 ^ 20 := h.δ_sq.trans (by norm_num at hδ1 ⊢; linarith)
      have h8 := mul_le_mul_of_nonneg_right h7 hu
      norm_num at h8
      linarith
    have h7 := mul_le_mul_of_nonneg_left h2 hu
    have h8 := (le_abs_self _).trans (h5.trans h6)
    nlinarith

/-- The length of the covector is convex, with a rate, at early times. -/
theorem Cov.convex (h : Cov κ δ (1 / 10 ^ 6) a a' l l') {β p q : ℝ} (hβ : |β - 1| ≤ 1 / 100)
    (hγ : γ ∈ Icc 0 (√δ)) (hp : |p| ≤ 11) (hq : |q| ≤ 11) :
    1 / 3 * sqn δ a l γ ≤ δ ^ 2 * (δ ^ 2 * (a γ * p) + l γ * q + β * a γ) := by
  have hδ := h.δ0
  have hδ1 := h.δ1
  have hs := h.sqrt_le
  have hγ1 : γ ≤ 1 := hγ.2.trans (hs.trans (by norm_num))
  have hJ : γ ∈ J := ⟨hγ.1, by linarith⟩
  have hS := (h.sqn_inner hγ).2
  have hβ1 := abs_le.mp hβ
  have ha := h.le_a_one hJ hγ1
  have hl : |l γ| ≤ 6 / 5 * δ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : l γ ^ 2 ≤ sqn δ a l γ := by
      simp only [sqn]; linarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (a γ))]
    nlinarith [sq_nonneg δ]
  have t1 := abs_mul_le (show |δ ^ 2| ≤ δ ^ 2 from (abs_of_nonneg (sq_nonneg δ)).le)
    (abs_mul_le (h.abs_a_le hJ) hp)
  have t2 := abs_mul_le hl hq
  have h1 := h.δ_sq
  have h2 : 57 / 100 ≤ β * a γ := by nlinarith
  have h3 : 1 / 2 ≤ δ ^ 2 * (a γ * p) + l γ * q + β * a γ := by
    have h4 := (abs_le.mp t1).1
    have h5 := (abs_le.mp t2).1
    norm_num at hδ1
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)
  linarith [sq_nonneg δ]

end Signs

theorem growth_exp {δ : ℝ} (hδ0 : 0 < δ) (hδ : √δ ≤ 1 / 10 ^ 10) :
    6 / 5 ≤ Real.exp (-(1 / (5 * √δ))) * Real.exp (27 / (80 * √δ)) := by
  have hs0 : 0 < √δ := Real.sqrt_pos.mpr hδ0
  rw [← Real.exp_add]
  have e : -(1 / (5 * √δ)) + 27 / (80 * √δ) = 11 / 80 * (1 / √δ) := by field_simp; norm_num
  rw [e]
  have h1 : (10 : ℝ) ^ 10 ≤ 1 / √δ := by
    rw [le_div_iff₀ hs0]
    linarith [mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ 10 ^ 10)]
  have h2 := Real.add_one_le_exp (11 / 80 * (1 / √δ))
  have h3 : (2 : ℝ) ≤ 1 / √δ := le_trans (by norm_num) h1
  linarith

theorem Tuned.congr {ε : ℝ} {a b u v a₁ b₁ : ℝ → ℝ} (h : Tuned ε a b u v)
    (ha : ∀ γ ∈ J, a γ = a₁ γ) (hb : ∀ γ ∈ J, b γ = b₁ γ) : Tuned ε a₁ b₁ u v :=
  ⟨⟨h.sys.cu, h.sys.cv, fun x hx => (h.sys.du x hx).congr_deriv
    (by rw [hb x (Ico_subset_Icc_self hx)]), fun x hx => (h.sys.dv x hx).congr_deriv
    (by rw [ha x (Ico_subset_Icc_self hx)])⟩, h.u0, h.v0, h.lower, h.attained⟩

/-- The flux is bounded by the amplitude at the return time. -/
theorem flux_bound {κ δ : ℝ} {a a' b u v : ℝ → ℝ} (h : Coef κ δ a a' b)
    (hs : Sys a b u v 0 (23 / 5)) (hu : ∀ γ ∈ J, 0 ≤ u γ) {g : ℝ} (hg : g ∈ J) (hv : v g = 0)
    (hub : ∀ γ ∈ J, u γ ≤ 2 * u g) : ∀ γ ∈ J, |v γ| ≤ 15 * u g := by
  have hug := hu g hg
  have hd : ∀ x ∈ J, |a x * u x| ≤ 8 / 5 * (2 * u g) := fun x hx =>
    abs_mul_le (abs_le.mpr ⟨h.le_a hx, h.a_le hx⟩) (by rw [abs_of_nonneg (hu x hx)]; exact hub x hx)
  intro γ hγ
  rcases le_total γ g with hle | hle
  · have hsub : Icc γ g ⊆ J := Icc_subset_Icc hγ.1 hg.2
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := v)
      (f' := fun x => a x * u x) (C := 8 / 5 * (2 * u g)) (hs.cv.mono hsub)
      (fun y hy => hs.dv y ⟨hγ.1.trans hy.1, hy.2.trans_le hg.2⟩)
      (fun y hy => hd y (hsub (Ico_subset_Icc_self hy))) g ⟨hle, le_rfl⟩
    rw [hv, zero_sub, norm_neg, Real.norm_eq_abs] at key
    refine key.trans ?_
    have h1 : g - γ ≤ 23 / 5 := by linarith [hγ.1, hg.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / 5 * (2 * u g))
    linarith
  · have hsub : Icc g γ ⊆ J := Icc_subset_Icc hg.1 hγ.2
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := v)
      (f' := fun x => a x * u x) (C := 8 / 5 * (2 * u g)) (hs.cv.mono hsub)
      (fun y hy => hs.dv y ⟨hg.1.trans hy.1, hy.2.trans_le hγ.2⟩)
      (fun y hy => hd y (hsub (Ico_subset_Icc_self hy))) γ ⟨hle, le_rfl⟩
    rw [hv, sub_zero, Real.norm_eq_abs] at key
    refine key.trans ?_
    have h1 : γ - g ≤ 23 / 5 := by linarith [hg.1, hγ.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / 5 * (2 * u g))
    linarith

/-! ### Times and sizes -/

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'') {κ : ℝ}
  (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100))
include h hκ

theorem sqrt_size : √(size δ Ω κ) = Ω / (κ * δ ^ 2) := by
  have h1 := h.hδ
  have h2 := h.Ω0
  have h3 : 0 < κ := by linarith [hκ.1]
  rw [size, Real.sqrt_sq (by positivity)]

theorem kappa_eq : Ω / (δ ^ 2 * √(size δ Ω κ)) = κ := by
  have h1 := h.hδ.ne'
  have h2 := h.Ω0.ne'
  have h3 : κ ≠ 0 := by linarith [hκ.1]
  rw [h.sqrt_size hκ]; field_simp

theorem sqrt_size_mul : √(size δ Ω κ) * (δ * (κ * δ / Ω)) = 1 := by
  have h1 := h.hδ.ne'
  have h2 := h.Ω0.ne'
  have h3 : κ ≠ 0 := by linarith [hκ.1]
  rw [h.sqrt_size hκ]; field_simp

theorem time_eq (x : ℝ) : x / (δ * √(size δ Ω κ)) = κ * δ / Ω * x := by
  have h1 := h.hδ.ne'
  have h2 := h.Ω0.ne'
  have h3 : κ ≠ 0 := by linarith [hκ.1]
  rw [h.sqrt_size hκ]; field_simp

theorem time_growth : 1 / (10 * √δ * √(size δ Ω κ)) = κ * δ / Ω * (√δ / 10) := by
  have h1 := h.hδ.ne'
  have h2 := h.Ω0.ne'
  have h3 : κ ≠ 0 := by linarith [hκ.1]
  have hs : 0 < √δ := Real.sqrt_pos.mpr h.hδ
  have e : √δ ^ 2 = δ := Real.sq_sqrt h.hδ.le
  rw [h.sqrt_size hκ]; field_simp; rw [e]

theorem time_convex : 1 / (√δ * √(size δ Ω κ)) = κ * δ / Ω * √δ := by
  have h1 := h.hδ.ne'
  have h2 := h.Ω0.ne'
  have h3 : κ ≠ 0 := by linarith [hκ.1]
  have hs : 0 < √δ := Real.sqrt_pos.mpr h.hδ
  have e : √δ ^ 2 = δ := Real.sq_sqrt h.hδ.le
  rw [h.sqrt_size hκ]; field_simp; rw [e]

/-- Rescaled time of a moment of the stage. -/
theorem exists_time {x y t : ℝ} (ht : t ∈ Icc (κ * δ / Ω * x) (κ * δ / Ω * y)) :
    ∃ γ ∈ Icc x y, t = κ * δ / Ω * γ := by
  have h1 := h.tick_pos hκ
  have e : t = κ * δ / Ω * (t / (κ * δ / Ω)) := (mul_div_cancel₀ _ h1.ne').symm
  refine ⟨t / (κ * δ / Ω), ⟨?_, ?_⟩, e⟩
  · rw [le_div_iff₀ h1]; linarith [ht.1]
  · rw [div_le_iff₀ h1]; linarith [ht.2]

theorem exists_time₀ {y t : ℝ} (ht : t ∈ Icc 0 (κ * δ / Ω * y)) :
    ∃ γ ∈ Icc 0 y, t = κ * δ / Ω * γ :=
  h.exists_time hκ (by rwa [mul_zero])

end Stage

end TruthMines.BoussinesqPlaneBlowup.Ray
