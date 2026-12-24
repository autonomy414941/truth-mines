import TruthMines.BoussinesqPlaneBlowup.RayLayer

/-!
# The covector of the next wave

For a layer in rescaled time the covector of the next wave is `(a, l / δ)` with `a = A - ρ f k` and
`l = δ L - ρ q k`. It is close to its limit, and its second derivative is bounded.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

namespace Frame

variable {κ δ e : ℝ} (F : Frame κ δ e) (k y : ℝ → ℝ) {γ : ℝ}

/-- First component of the covector. -/
noncomputable def a (γ : ℝ) : ℝ := F.A γ - F.ρ * (F.f γ * k γ)

/-- Rescaled second component of the covector. -/
noncomputable def l (γ : ℝ) : ℝ := δ * F.L γ - F.ρ * (F.q γ * k γ)

/-- Derivative of `a`. -/
noncomputable def a' (γ : ℝ) : ℝ :=
  F.A' γ - F.ρ * (F.f' γ * k γ + F.f γ * (y γ / F.m γ))

/-- Derivative of `l`. -/
noncomputable def l' (γ : ℝ) : ℝ :=
  δ * F.L' γ - F.ρ * (F.q' γ * k γ + F.q γ * (y γ / F.m γ))

/-- Second derivative of the amplitude of the layer. -/
noncomputable def k'' (γ : ℝ) : ℝ :=
  (F.f γ * (1 - F.σ * k γ) * F.m γ - y γ * F.m' γ) / F.m γ ^ 2

/-- Second derivative of `a`. -/
noncomputable def a'' (γ : ℝ) : ℝ :=
  F.A'' γ - F.ρ * (F.f'' γ * k γ + F.f' γ * (y γ / F.m γ) +
    (F.f' γ * (y γ / F.m γ) + F.f γ * F.k'' k y γ))

/-- Second derivative of `l`. -/
noncomputable def l'' (γ : ℝ) : ℝ :=
  δ * F.L'' γ - F.ρ * (F.q'' γ * k γ + F.q' γ * (y γ / F.m γ) +
    (F.q' γ * (y γ / F.m γ) + F.q γ * F.k'' k y γ))

namespace IsLayer

variable {F} {k y : ℝ → ℝ} (h : F.IsLayer k y)
include h

theorem da (hγ : γ ∈ J) : HasDerivWithinAt (F.a k) (F.a' k y γ) J γ :=
  (F.hA.d1 γ hγ).sub (((F.hf.d1 γ hγ).mul (h.dk γ hγ)).const_mul F.ρ)

theorem dl (hγ : γ ∈ J) : HasDerivWithinAt (F.l k) (F.l' k y γ) J γ :=
  ((F.hL.d1 γ hγ).const_mul δ).sub (((F.hq.d1 γ hγ).mul (h.dk γ hγ)).const_mul F.ρ)

theorem dk' (hγ : γ ∈ J) : HasDerivWithinAt (fun γ => y γ / F.m γ) (F.k'' k y γ) J γ :=
  (h.dy γ hγ).div (F.dm hγ) (F.m_pos hγ).ne'

theorem da' (hγ : γ ∈ J) : HasDerivWithinAt (F.a' k y) (F.a'' k y γ) J γ :=
  (F.hA.d2 γ hγ).sub ((((F.hf.d2 γ hγ).mul (h.dk γ hγ)).add
    ((F.hf.d1 γ hγ).mul (h.dk' hγ))).const_mul F.ρ)

theorem dl' (hγ : γ ∈ J) : HasDerivWithinAt (F.l' k y) (F.l'' k y γ) J γ :=
  ((F.hL.d2 γ hγ).const_mul δ).sub ((((F.hq.d2 γ hγ).mul (h.dk γ hγ)).add
    ((F.hq.d1 γ hγ).mul (h.dk' hγ))).const_mul F.ρ)

theorem a_near (hγ : γ ∈ J) : |F.a k γ - horizontal κ γ| ≤ 1 / (2 * 10 ^ 6) := by
  have h3 := F.e0; have h4 := F.e1
  have hr := F.range hγ
  have e1 : F.a k γ - horizontal κ γ = (F.A γ - (1 + 0 * γ)) -
      F.ρ * (F.f γ * (k γ - accShear κ γ)) - (F.ρ * F.f γ - (1 - κ * γ)) * accShear κ γ := by
    simp only [a, horizontal]; ring
  have hsq : γ ^ 2 ≤ (23 / 5) ^ 2 := pow_le_pow_left₀ hγ.1 hγ.2 2
  have hk : |k γ - accShear κ γ| ≤ 300 * e * (23 / 5) ^ 2 :=
    (h.k_near hγ).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hK : |accShear κ γ| ≤ 15 / 2 := by
    rw [abs_of_nonneg hr.accShear_nonneg]; exact hr.accShear_le'
  have hρ : |F.ρ| ≤ 2 := F.abs_ρ.trans (by linarith)
  have hf : |F.f γ| ≤ 2 := (F.abs_f hγ).trans (by linarith)
  have t1 := F.hA.b0 γ hγ
  have t2 := abs_mul_le hρ (abs_mul_le hf hk)
  have t3 := abs_mul_le (F.ρf_near hγ) hK
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  norm_num at h4 ⊢
  linarith

theorem a'_near (hγ : γ ∈ J) : |F.a' k y γ - slope κ γ| ≤ 1 / (2 * 10 ^ 6) := by
  have h3 := F.e0; have h4 := F.e1
  have hr := F.range hγ
  have e1 : F.a' k y γ - slope κ γ = (F.A' γ - 0) -
      (F.ρ * (F.f' γ * (k γ - accShear κ γ)) + (F.ρ * (F.f' γ - -κ) - (F.ρ - 1) * κ) *
        accShear κ γ) - (F.ρ * (F.f γ * (y γ / F.m γ - shearRate κ γ)) +
        (F.ρ * F.f γ - (1 - κ * γ)) * shearRate κ γ) := by
    simp only [a', slope]; ring
  have hsq : γ ^ 2 ≤ (23 / 5) ^ 2 := pow_le_pow_left₀ hγ.1 hγ.2 2
  have hk : |k γ - accShear κ γ| ≤ 300 * e * (23 / 5) ^ 2 :=
    (h.k_near hγ).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hk' : |y γ / F.m γ - shearRate κ γ| ≤ 300 * e * (23 / 5) :=
    (h.k'_near hγ).trans (mul_le_mul_of_nonneg_left hγ.2 (by positivity))
  have hK : |accShear κ γ| ≤ 15 / 2 := by
    rw [abs_of_nonneg hr.accShear_nonneg]; exact hr.accShear_le'
  have hK' : |shearRate κ γ| ≤ 23 / 5 := by
    rw [abs_of_nonneg hr.shearRate_nonneg]; exact hr.shearRate_le.trans hγ.2
  have hρ : |F.ρ| ≤ 2 := F.abs_ρ.trans (by linarith)
  have hf : |F.f γ| ≤ 2 := (F.abs_f hγ).trans (by linarith)
  have hκ : |κ| ≤ 1 := by rw [abs_of_nonneg (by linarith [F.κl])]; linarith [F.κu]
  have t1 := F.hA.b1 γ hγ
  have t2 := abs_mul_le hρ (abs_mul_le (F.abs_f' hγ) hk)
  have t3 := abs_mul_le ((abs_sub _ _).trans (add_le_add (abs_mul_le hρ (F.hf.b1 γ hγ))
    (abs_mul_le F.hρ hκ))) hK
  have t4 := abs_mul_le hρ (abs_mul_le hf hk')
  have t5 := abs_mul_le (F.ρf_near hγ) hK'
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add t1
    ((abs_add_le _ _).trans (add_le_add t2 t3)))) ((abs_add_le _ _).trans
      (add_le_add t4 t5))).trans ?_)
  norm_num at h4 ⊢
  linarith

theorem l_near (hγ : γ ∈ J) :
    |F.l k γ + accShear κ γ| ≤ 1 / (2 * 10 ^ 6) * (γ ^ 2 + δ) := by
  have h3 := F.e0; have h4 := F.e1; have hδ := F.δ0
  have hr := F.range hγ
  have e1 : F.l k γ + accShear κ γ = δ * (F.L γ - (0 + 0 * γ)) -
      F.ρ * (F.q γ * (k γ - accShear κ γ)) - (F.ρ * F.q γ - 1) * accShear κ γ := by
    simp only [l]; ring
  have hK : |accShear κ γ| ≤ γ ^ 2 / 2 := by
    rw [abs_of_nonneg hr.accShear_nonneg]; exact hr.accShear_le
  have hρ : |F.ρ| ≤ 2 := F.abs_ρ.trans (by linarith)
  have hq : |F.q γ| ≤ 2 := (F.abs_q hγ).trans (by linarith)
  have hδ' : |δ| ≤ δ := (abs_of_pos hδ).le
  have t1 := abs_mul_le hδ' (F.hL.b0 γ hγ)
  have t2 := abs_mul_le hρ (abs_mul_le hq (h.k_near hγ))
  have t3 := abs_mul_le (F.ρq_near hγ) hK
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  have h5 : e * γ ^ 2 ≤ 1 / 10 ^ 12 * γ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg γ)
  have h6 : δ * e ≤ δ * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left h4 hδ.le
  have h7 := sq_nonneg γ
  norm_num at h5 h6 ⊢
  linarith

theorem l'_near (hγ : γ ∈ J) :
    |F.l' k y γ + shearRate κ γ| ≤ 1 / (2 * 10 ^ 6) * (γ + δ) := by
  have h3 := F.e0; have h4 := F.e1; have hδ := F.δ0
  have hr := F.range hγ
  have e1 : F.l' k y γ + shearRate κ γ = δ * (F.L' γ - 0) - F.ρ * (F.q' γ * k γ) -
      F.ρ * (F.q γ * (y γ / F.m γ - shearRate κ γ)) - (F.ρ * F.q γ - 1) * shearRate κ γ := by
    simp only [l']; ring
  have hK : |shearRate κ γ| ≤ γ := by
    rw [abs_of_nonneg hr.shearRate_nonneg]; exact hr.shearRate_le
  have hk : |k γ| ≤ 23 / 5 * γ := (h.abs_k_le' hγ).trans (by nlinarith [hγ.1, hγ.2])
  have hρ : |F.ρ| ≤ 2 := F.abs_ρ.trans (by linarith)
  have hq : |F.q γ| ≤ 2 := (F.abs_q hγ).trans (by linarith)
  have hδ' : |δ| ≤ δ := (abs_of_pos hδ).le
  have t1 := abs_mul_le hδ' (F.hL.b1 γ hγ)
  have t2 := abs_mul_le hρ (abs_mul_le (F.abs_q' hγ) hk)
  have t3 := abs_mul_le hρ (abs_mul_le hq (h.k'_near hγ))
  have t4 := abs_mul_le (F.ρq_near hγ) hK
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add t1 t2)) t3)) t4).trans ?_)
  have h5 : e * γ ≤ 1 / 10 ^ 12 * γ := mul_le_mul_of_nonneg_right h4 hγ.1
  have h6 : δ * e ≤ δ * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left h4 hδ.le
  have h7 := hγ.1
  norm_num at h5 h6 ⊢
  linarith

/-- The covector of the next wave is close to its limit. -/
theorem cov : Cov κ δ (1 / (2 * 10 ^ 6)) (F.a k) (F.a' k y) (F.l k) (F.l' k y) :=
  ⟨F.κl, F.κu, F.δ0, F.δ1, fun _ hγ => h.da hγ, fun _ hγ => h.dl hγ, fun _ hγ => h.a_near hγ,
    fun _ hγ => h.a'_near hγ, fun _ hγ => h.l_near hγ, fun _ hγ => h.l'_near hγ⟩

theorem abs_k''_le (hγ : γ ∈ J) : |F.k'' k y γ| ≤ 2 := by
  have h3 := F.e0; have h4 := F.e1
  have hm := F.m_bounds hγ
  have hm0 := F.m_pos hγ
  have t1 : |1 - F.σ * k γ| ≤ 1 + e * 100 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    exact add_le_add le_rfl (abs_mul_le F.hσ (h.abs_k_le γ hγ))
  have t2 : |F.m γ| ≤ 101 / 100 := by rw [abs_of_pos hm0]; exact hm.2
  have t3 := (abs_sub _ _).trans (add_le_add (abs_mul_le (abs_mul_le (F.abs_f hγ) t1) t2)
    (abs_mul_le (h.abs_y_le hγ) (F.abs_m' hγ)))
  simp only [k'']
  rw [abs_div, abs_of_pos (pow_pos hm0 2), div_le_iff₀ (pow_pos hm0 2)]
  refine t3.trans ?_
  have h5 : (99 / 100 : ℝ) ^ 2 ≤ F.m γ ^ 2 := pow_le_pow_left₀ (by norm_num) hm.1 2
  have h6 : e * e ≤ e := by nlinarith
  linarith

theorem abs_a''_le (hγ : γ ∈ J) : |F.a'' k y γ| ≤ 10 := by
  have h3 := F.e0; have h4 := F.e1
  have hρ : |F.ρ| ≤ 1 + e := F.abs_ρ
  have hk' : |y γ / F.m γ| ≤ 11 / 10 * (23 / 5) := (h.abs_k'_le hγ).trans (by linarith [hγ.2])
  have t1 := abs_mul_le (F.hf.b2 γ hγ) (h.abs_k_le γ hγ)
  have t2 := abs_mul_le (F.abs_f' hγ) hk'
  have t3 := abs_mul_le (F.abs_f hγ) (h.abs_k''_le hγ)
  have t4 := abs_mul_le hρ ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add t1 t2)) ((abs_add_le _ _).trans (add_le_add t2 t3))))
  simp only [a'']
  refine (abs_sub _ _).trans ((add_le_add (F.hA.b2 γ hγ) t4).trans ?_)
  have h6 : e * e ≤ e := by nlinarith
  linarith

theorem abs_l''_le (hγ : γ ∈ J) : |F.l'' k y γ| ≤ 10 := by
  have h3 := F.e0; have h4 := F.e1
  have hρ : |F.ρ| ≤ 1 + e := F.abs_ρ
  have hk' : |y γ / F.m γ| ≤ 11 / 10 * (23 / 5) := (h.abs_k'_le hγ).trans (by linarith [hγ.2])
  have hδ : |δ| ≤ 1 := by rw [abs_of_pos F.δ0]; exact F.δ1.trans (by norm_num)
  have hq' : |F.q' γ| ≤ 1 / 4 := (F.abs_q' hγ).trans (by linarith)
  have t0 := abs_mul_le hδ (F.hL.b2 γ hγ)
  have t1 := abs_mul_le (F.hq.b2 γ hγ) (h.abs_k_le γ hγ)
  have t2 := abs_mul_le hq' hk'
  have t3 := abs_mul_le (F.abs_q hγ) (h.abs_k''_le hγ)
  have t4 := abs_mul_le hρ ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add t1 t2)) ((abs_add_le _ _).trans (add_le_add t2 t3))))
  simp only [l'']
  refine (abs_sub _ _).trans ((add_le_add t0 t4).trans ?_)
  have h6 : e * e ≤ e := by nlinarith
  linarith

/-- The factor in the rotation of the next stage. -/
theorem rate_near (hγ : γ ∈ J) :
    |y γ / F.m γ * F.f γ ^ 2 - shearRate κ γ * (1 - κ * γ) ^ 2| ≤ 1 / 10 ^ 6 := by
  have h3 := F.e0; have h4 := F.e1
  have hr := F.range hγ
  have e1 : y γ / F.m γ * F.f γ ^ 2 - shearRate κ γ * (1 - κ * γ) ^ 2 =
      (y γ / F.m γ - shearRate κ γ) * (F.f γ * F.f γ) +
        shearRate κ γ * ((F.f γ - (1 - κ * γ)) * (F.f γ + (1 - κ * γ))) := by ring
  have hk' : |y γ / F.m γ - shearRate κ γ| ≤ 300 * e * (23 / 5) :=
    (h.k'_near hγ).trans (mul_le_mul_of_nonneg_left hγ.2 (by positivity))
  have hK' : |shearRate κ γ| ≤ 23 / 5 := by
    rw [abs_of_nonneg hr.shearRate_nonneg]; exact hr.shearRate_le.trans hγ.2
  have hf : |F.f γ| ≤ 2 := (F.abs_f hγ).trans (by linarith)
  have t1 := abs_mul_le hk' (abs_mul_le hf hf)
  have t2 := abs_mul_le hK' (abs_mul_le (F.f_near hγ)
    ((abs_add_le _ _).trans (add_le_add hf (F.abs_x hγ))))
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  norm_num at h4 ⊢
  linarith

end IsLayer

end Frame

end TruthMines.BoussinesqPlaneBlowup.Ray
