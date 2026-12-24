import TruthMines.BoussinesqPlaneBlowup.RayCov

/-!
# The layer of one stage in rescaled time

The amplitude `k` of the layer solves `k' = y / m`, `y' = f (1 - σ k)`, where `f`, `m` are close to
`1 - κγ` and to one and `σ` is small. Then `k` is close to `accShear κ`, and the covector of the next
wave, `(A - ρ f k, L - ρ q k / δ)`, is close to its limit.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

theorem abs_mul_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Growth from zero with a bounded derivative on `J`. -/
theorem abs_le_of_deriv {f f' : ℝ → ℝ} {C x : ℝ} (hf : ∀ γ ∈ J, HasDerivWithinAt f (f' γ) J γ)
    (hx : x ∈ J) (hC : ∀ γ ∈ Icc 0 x, |f' γ| ≤ C) : |f x - f 0| ≤ C * x := by
  have hsub : Icc 0 x ⊆ J := Icc_subset_Icc_right hx.2
  have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f) (f' := f') (C := C)
    (fun y hy => ((hf y (hsub hy)).continuousWithinAt).mono hsub)
    (fun y hy => (hf y (hsub (Ico_subset_Icc_self hy))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hy.1, hy.2.trans_le hx.2⟩))
    (fun y hy => hC y (Ico_subset_Icc_self hy)) x ⟨hx.1, le_rfl⟩
  simpa only [Real.norm_eq_abs, sub_zero] using this

/-- `f` is close to `x + y γ`, with two derivatives. -/
structure Near (x y e : ℝ) (f f' f'' : ℝ → ℝ) : Prop where
  d1 : ∀ γ ∈ J, HasDerivWithinAt f (f' γ) J γ
  d2 : ∀ γ ∈ J, HasDerivWithinAt f' (f'' γ) J γ
  b0 : ∀ γ ∈ J, |f γ - (x + y * γ)| ≤ e
  b1 : ∀ γ ∈ J, |f' γ - y| ≤ e
  b2 : ∀ γ ∈ J, |f'' γ| ≤ e

theorem near_of_bounds {x y e : ℝ} {f f' f'' : ℝ → ℝ}
    (d1 : ∀ γ ∈ J, HasDerivWithinAt f (f' γ) J γ) (d2 : ∀ γ ∈ J, HasDerivWithinAt f' (f'' γ) J γ)
    (h0 : |f 0 - x| ≤ e) (h1 : |f' 0 - y| ≤ e) (h2 : ∀ γ ∈ J, |f'' γ| ≤ e) :
    Near x y (30 * e) f f' f'' := by
  have he : 0 ≤ e := (abs_nonneg _).trans h0
  have b1 : ∀ γ ∈ J, |f' γ - y| ≤ 28 / 5 * e := fun γ hγ => by
    have h3 := abs_le_of_deriv d2 hγ fun z hz => h2 z ⟨hz.1, hz.2.trans hγ.2⟩
    have h4 := abs_sub_le (f' γ) (f' 0) y
    have h5 := mul_le_mul_of_nonneg_left hγ.2 he
    linarith
  refine ⟨d1, d2, fun γ hγ => ?_, fun γ hγ => (b1 γ hγ).trans (by linarith),
    fun γ hγ => (h2 γ hγ).trans (by linarith)⟩
  have h3 := abs_le_of_deriv (f := fun γ => f γ - (x + y * γ)) (f' := fun γ => f' γ - y)
    (fun z hz => ?_) hγ fun z hz => b1 z ⟨hz.1, hz.2.trans hγ.2⟩
  · have h4 := abs_sub_abs_le_abs_sub (f γ - (x + y * γ)) (f 0 - (x + y * 0))
    have h5 := mul_le_mul_of_nonneg_left hγ.2 (by linarith : 0 ≤ 28 / 5 * e)
    rw [mul_zero, add_zero] at h3 h4
    linarith
  · have := (((hasDerivAt_id z).const_mul y).const_add x).hasDerivWithinAt (s := J)
    exact ((d1 z hz).sub this).congr_deriv (by ring)

/-- The background of one stage in rescaled time. `A`, `L` are the components of the covector carried
by the background; `δ f` and `q` are the components of the covector of the layer. -/
structure Frame (κ δ e : ℝ) where
  /-- first component of the background covector -/
  A : ℝ → ℝ
  /-- its derivative -/
  A' : ℝ → ℝ
  /-- its second derivative -/
  A'' : ℝ → ℝ
  /-- second component of the background covector -/
  L : ℝ → ℝ
  /-- its derivative -/
  L' : ℝ → ℝ
  /-- its second derivative -/
  L'' : ℝ → ℝ
  /-- rescaled first component of the covector of the layer -/
  f : ℝ → ℝ
  /-- its derivative -/
  f' : ℝ → ℝ
  /-- its second derivative -/
  f'' : ℝ → ℝ
  /-- second component of the covector of the layer -/
  q : ℝ → ℝ
  /-- its derivative -/
  q' : ℝ → ℝ
  /-- its second derivative -/
  q'' : ℝ → ℝ
  /-- the cosine of the tilt -/
  ρ : ℝ
  /-- the rescaled feedback -/
  σ : ℝ
  κl : 19 / 100 ≤ κ
  κu : κ ≤ 23 / 100
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 10 ^ 20
  δe : δ ≤ e
  e1 : e ≤ 1 / 10 ^ 12
  hA : Near 1 0 e A A' A''
  hL : Near 0 0 e L L' L''
  hf : Near 1 (-κ) e f f' f''
  hq : Near 1 0 e q q' q''
  hρ : |ρ - 1| ≤ e
  hσ : |σ| ≤ e

theorem hasDerivAt_shearRate (κ γ : ℝ) : HasDerivAt (shearRate κ) (1 - κ * γ) γ := by
  have h := (hasDerivAt_id γ).sub ((((hasDerivAt_id γ).pow 2).const_mul κ).div_const 2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · simp only [id]; ring
  · simp [shearRate]

namespace Frame

variable {κ δ e : ℝ} (F : Frame κ δ e) {γ : ℝ}

/-- Squared length of the covector of the layer. -/
def m (γ : ℝ) : ℝ := δ ^ 2 * F.f γ ^ 2 + F.q γ ^ 2

/-- Derivative of `m`. -/
def m' (γ : ℝ) : ℝ := 2 * (δ ^ 2 * (F.f γ * F.f' γ) + F.q γ * F.q' γ)

include F in
theorem e0 : 0 < e := F.δ0.trans_le F.δe

include F in
theorem range (hγ : γ ∈ J) : InRange κ γ := ⟨F.κl, F.κu, hγ.1, hγ.2⟩

include F in
theorem abs_x (hγ : γ ∈ J) : |1 - κ * γ| ≤ 1 := by
  have h1 := (F.range hγ).x_nonneg
  have h2 := (F.range hγ).x_le
  rw [abs_le]; constructor <;> linarith

theorem f_near (hγ : γ ∈ J) : |F.f γ - (1 - κ * γ)| ≤ e := by
  have := F.hf.b0 γ hγ
  rwa [neg_mul, ← sub_eq_add_neg] at this

theorem abs_f (hγ : γ ∈ J) : |F.f γ| ≤ 1 + e := by
  have h1 := abs_sub_abs_le_abs_sub (F.f γ) (1 - κ * γ)
  linarith [F.f_near hγ, F.abs_x hγ]

theorem abs_f' (hγ : γ ∈ J) : |F.f' γ| ≤ 1 / 4 := by
  have h1 := abs_le.mp (F.hf.b1 γ hγ)
  have h2 := F.e1
  have := F.κl; have := F.κu
  rw [abs_le]; constructor <;> linarith

theorem q_near (hγ : γ ∈ J) : |F.q γ - 1| ≤ e := by
  have := F.hq.b0 γ hγ
  rwa [zero_mul, add_zero] at this

theorem abs_q (hγ : γ ∈ J) : |F.q γ| ≤ 1 + e := by
  have h1 := abs_sub_abs_le_abs_sub (F.q γ) 1
  rw [abs_one] at h1
  linarith [F.q_near hγ]

theorem abs_q' (hγ : γ ∈ J) : |F.q' γ| ≤ e := by
  have := F.hq.b1 γ hγ
  rwa [sub_zero] at this

theorem abs_ρ : |F.ρ| ≤ 1 + e := by
  have h1 := abs_sub_abs_le_abs_sub F.ρ 1
  rw [abs_one] at h1
  linarith [F.hρ]

theorem ρf_near (hγ : γ ∈ J) : |F.ρ * F.f γ - (1 - κ * γ)| ≤ 3 * e := by
  have e1 : F.ρ * F.f γ - (1 - κ * γ) =
      F.ρ * (F.f γ - (1 - κ * γ)) + (F.ρ - 1) * (1 - κ * γ) := by ring
  have h1 := abs_mul_le F.abs_ρ (F.f_near hγ)
  have h2 := abs_mul_le F.hρ (F.abs_x hγ)
  have h3 := F.e0; have h4 := F.e1
  have h5 : e * e ≤ e := by nlinarith
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem ρq_near (hγ : γ ∈ J) : |F.ρ * F.q γ - 1| ≤ 3 * e := by
  have e1 : F.ρ * F.q γ - 1 = F.ρ * (F.q γ - 1) + (F.ρ - 1) := by ring
  have h1 := abs_mul_le F.abs_ρ (F.q_near hγ)
  have h3 := F.e0; have h4 := F.e1
  have h5 : e * e ≤ e := by nlinarith
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  linarith [F.hρ]

theorem m_near (hγ : γ ∈ J) : |F.m γ - 1| ≤ 4 * e := by
  have e1 : F.m γ - 1 = δ * (δ * (F.f γ * F.f γ)) + (F.q γ - 1) * (F.q γ + 1) := by
    simp only [m]; ring
  have h3 := F.e0; have h4 := F.e1
  have hδ : |δ| ≤ e := by rw [abs_of_pos F.δ0]; exact F.δe
  have hδ' : |δ| ≤ 1 / 100 := hδ.trans (by norm_num at h4 ⊢; linarith)
  have h1 := abs_mul_le hδ (abs_mul_le hδ' (abs_mul_le (F.abs_f hγ) (F.abs_f hγ)))
  have h2 : |F.q γ + 1| ≤ 2 + e := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith [F.abs_q hγ]
  have h5 := abs_mul_le (F.q_near hγ) h2
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add h1 h5).trans ?_)
  nlinarith [mul_pos h3 h3]

theorem m_bounds (hγ : γ ∈ J) : 99 / 100 ≤ F.m γ ∧ F.m γ ≤ 101 / 100 := by
  have h1 := abs_le.mp (F.m_near hγ)
  have h4 := F.e1
  constructor <;> linarith

theorem m_pos (hγ : γ ∈ J) : 0 < F.m γ := by linarith [(F.m_bounds hγ).1]

theorem dm (hγ : γ ∈ J) : HasDerivWithinAt F.m (F.m' γ) J γ := by
  have h1 := (F.hf.d1 γ hγ).pow 2
  have h2 := (F.hq.d1 γ hγ).pow 2
  refine ((h1.const_mul (δ ^ 2)).add h2).congr_deriv ?_
  simp only [m', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

theorem abs_m' (hγ : γ ∈ J) : |F.m' γ| ≤ 4 * e := by
  have h3 := F.e0; have h4 := F.e1
  have hδ : |δ ^ 2| ≤ e := by
    rw [abs_of_nonneg (sq_nonneg δ)]
    nlinarith [F.δ0, F.δe]
  have h1 := abs_mul_le hδ (abs_mul_le (F.abs_f hγ) (F.abs_f' hγ))
  have h2 := abs_mul_le (F.abs_q hγ) (F.abs_q' hγ)
  have h5 := (abs_add_le _ _).trans (add_le_add h1 h2)
  simp only [m']
  rw [abs_mul, abs_two]
  have h6 : e * e ≤ e / 100 := by nlinarith
  linarith

theorem abs_div_m {z B : ℝ} (hγ : γ ∈ J) (hz : |z| ≤ B) : |z / F.m γ| ≤ 101 / 99 * B := by
  have h1 := F.m_bounds hγ
  have hB : 0 ≤ B := (abs_nonneg _).trans hz
  rw [abs_div, abs_of_pos (F.m_pos hγ), div_le_iff₀ (F.m_pos hγ)]
  nlinarith

/-- The layer in rescaled time. -/
structure IsLayer (k y : ℝ → ℝ) : Prop where
  k0 : k 0 = 0
  y0 : y 0 = 0
  dk : ∀ γ ∈ J, HasDerivWithinAt k (y γ / F.m γ) J γ
  dy : ∀ γ ∈ J, HasDerivWithinAt y (F.f γ * (1 - F.σ * k γ)) J γ

namespace IsLayer

variable {F} {k y : ℝ → ℝ} (h : F.IsLayer k y)
include h

theorem abs_k_le : ∀ γ ∈ J, |k γ| ≤ 100 := by
  have ck : ContinuousOn (fun γ => |k γ|) J :=
    (show ContinuousOn k J from fun γ hγ => (h.dk γ hγ).continuousWithinAt).abs
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) ck
  obtain ⟨N, hN⟩ : ∃ N, N = |k z| := ⟨_, rfl⟩
  have hk : ∀ γ ∈ J, |k γ| ≤ N := fun γ hγ => by rw [hN]; exact hmax hγ
  have hN0 : 0 ≤ N := by rw [hN]; exact abs_nonneg _
  have h3 := F.e0; have h4 := F.e1
  have hy : ∀ γ ∈ J, |y γ| ≤ 10 * (1 + e * N) := fun γ hγ => by
    have h1 := abs_le_of_deriv h.dy hγ (C := (1 + e) * (1 + e * N)) fun x hx => by
      have hx' : x ∈ J := ⟨hx.1, hx.2.trans hγ.2⟩
      refine abs_mul_le (F.abs_f hx') ((abs_sub _ _).trans ?_)
      rw [abs_one]
      exact add_le_add le_rfl (abs_mul_le F.hσ (hk x hx'))
    rw [h.y0, sub_zero] at h1
    refine h1.trans ?_
    have h5 : (1 + e) * γ ≤ 10 := by nlinarith [hγ.1, hγ.2]
    have h6 : 0 ≤ 1 + e * N := by positivity
    calc (1 + e) * (1 + e * N) * γ = (1 + e) * γ * (1 + e * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 h6
  have h1 := abs_le_of_deriv h.dk hz (C := 101 / 99 * (10 * (1 + e * N))) fun x hx =>
    F.abs_div_m ⟨hx.1, hx.2.trans hz.2⟩ (hy x ⟨hx.1, hx.2.trans hz.2⟩)
  rw [h.k0, sub_zero, ← hN] at h1
  have h5 : e * N ≤ N / 10 ^ 12 := by nlinarith
  have h6 : 101 / 99 * (10 * (1 + e * N)) * z ≤ 101 / 99 * (10 * (1 + e * N)) * (23 / 5) :=
    mul_le_mul_of_nonneg_left hz.2 (by positivity)
  have h7 : N ≤ 100 := by linarith
  exact fun γ hγ => (hk γ hγ).trans h7

theorem y_near (hγ : γ ∈ J) : |y γ - shearRate κ γ| ≤ 200 * e * γ := by
  have h3 := F.e0; have h4 := F.e1
  have h1 := abs_le_of_deriv (f := fun γ => y γ - shearRate κ γ)
    (fun x hx => (h.dy x hx).sub (hasDerivAt_shearRate κ x).hasDerivWithinAt) hγ
    (C := 200 * e) fun x hx => by
      have hx' : x ∈ J := ⟨hx.1, hx.2.trans hγ.2⟩
      have e1 : F.f x * (1 - F.σ * k x) - (1 - κ * x) =
          (F.f x - (1 - κ * x)) - F.f x * (F.σ * k x) := by ring
      rw [e1]
      have h5 := abs_mul_le (F.abs_f hx') (abs_mul_le F.hσ (h.abs_k_le x hx'))
      refine (abs_sub _ _).trans ((add_le_add (F.f_near hx') h5).trans ?_)
      nlinarith
  simpa [h.y0, shearRate] using h1

theorem abs_y_le (hγ : γ ∈ J) : |y γ| ≤ 5 := by
  have h1 := abs_sub_abs_le_abs_sub (y γ) (shearRate κ γ)
  have h2 := h.y_near hγ
  have h3 := F.e0; have h4 := F.e1
  have hr := F.range hγ
  rw [abs_of_nonneg hr.shearRate_nonneg] at h1
  have h5 : 200 * e * γ ≤ 200 * e * (23 / 5) := mul_le_mul_of_nonneg_left hγ.2 (by positivity)
  linarith [hr.shearRate_le, hγ.2]

theorem k'_near (hγ : γ ∈ J) : |y γ / F.m γ - shearRate κ γ| ≤ 300 * e * γ := by
  have h3 := F.e0; have h4 := F.e1
  have hm := F.m_pos hγ
  have hr := F.range hγ
  have e1 : y γ / F.m γ - shearRate κ γ =
      ((y γ - shearRate κ γ) - shearRate κ γ * (F.m γ - 1)) / F.m γ := by
    field_simp; ring
  rw [e1]
  have h5 : |shearRate κ γ| ≤ γ := by
    rw [abs_of_nonneg hr.shearRate_nonneg]; exact hr.shearRate_le
  have h6 := (abs_sub _ _).trans (add_le_add (h.y_near hγ) (abs_mul_le h5 (F.m_near hγ)))
  refine (F.abs_div_m hγ h6).trans ?_
  have := mul_nonneg h3.le hγ.1
  linarith

theorem k_near (hγ : γ ∈ J) : |k γ - accShear κ γ| ≤ 300 * e * γ ^ 2 := by
  have h3 := F.e0
  have h1 := abs_le_of_deriv (f := fun γ => k γ - accShear κ γ)
    (fun x hx => (h.dk x hx).sub (hasDerivAt_accShear κ x).hasDerivWithinAt) hγ
    (C := 300 * e * γ) fun x hx =>
      (h.k'_near ⟨hx.1, hx.2.trans hγ.2⟩).trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))
  simpa [h.k0, accShear, sq, mul_assoc] using h1

theorem abs_k_le' (hγ : γ ∈ J) : |k γ| ≤ γ ^ 2 := by
  have h1 := abs_sub_abs_le_abs_sub (k γ) (accShear κ γ)
  have h2 := h.k_near hγ
  have h3 := F.e0; have h4 := F.e1
  have hr := F.range hγ
  rw [abs_of_nonneg hr.accShear_nonneg] at h1
  have h5 : 300 * e * γ ^ 2 ≤ 1 / 2 * γ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg γ)
    linarith
  linarith [hr.accShear_le]

theorem abs_k'_le (hγ : γ ∈ J) : |y γ / F.m γ| ≤ 11 / 10 * γ := by
  have h1 := abs_sub_abs_le_abs_sub (y γ / F.m γ) (shearRate κ γ)
  have h2 := h.k'_near hγ
  have h3 := F.e0; have h4 := F.e1
  have hr := F.range hγ
  rw [abs_of_nonneg hr.shearRate_nonneg] at h1
  have h5 : 300 * e * γ ≤ 1 / 10 * γ := mul_le_mul_of_nonneg_right (by linarith) hγ.1
  linarith [hr.shearRate_le]

end IsLayer

end Frame

end TruthMines.BoussinesqPlaneBlowup.Ray
