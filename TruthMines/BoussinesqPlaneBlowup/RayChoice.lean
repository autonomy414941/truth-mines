import TruthMines.BoussinesqPlaneBlowup.RayPath

/-!
# The size of the layer

For given background, tilt and target `ε` we choose `κ ∈ [19/100, 23/100]`, that is, the size `G` of the
layer, such that the model wave with zero initial flux has minimal relative flux `-ε`.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

theorem Cov.mono {κ δ ι ι' : ℝ} {a a' l l' : ℝ → ℝ} (h : Cov κ δ ι a a' l l') (hι : ι ≤ ι') :
    Cov κ δ ι' a a' l l' := by
  have hδ := h.δ0
  exact ⟨h.κl, h.κu, h.δ0, h.δ1, h.da, h.dl, fun γ hγ => (h.a_near γ hγ).trans hι,
    fun γ hγ => (h.a'_near γ hγ).trans hι,
    fun γ hγ => (h.l_near γ hγ).trans (mul_le_mul_of_nonneg_right hι (by positivity)),
    fun γ hγ => (h.l'_near γ hγ).trans
      (mul_le_mul_of_nonneg_right hι (add_nonneg hγ.1 hδ.le))⟩

/-- The buoyancy of the model wave in units of `G`. -/
noncomputable def buoy (δ Ω β₀ κ : ℝ) : ℝ := √(1 - δ ^ 2) + β₀ * (κ ^ 2 * δ ^ 4 / Ω ^ 2)

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'')
include h

/-- In units of `G = (Ω / (κ δ²))²` the parameters of order one are tiny. -/
theorem unit_le {κ : ℝ} (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100)) :
    Λ * (κ ^ 2 * δ ^ 4 / Ω ^ 2) ≤ δ ^ 2 := by
  have ht := h.tick_pos hκ
  have ht1 := h.tick_le_one hκ
  have h1 := h.tick_le hκ
  have h2 := h.Λ2δ
  have h3 := h.small3
  have h4 := h.Λ0
  have h5 := h.hδ
  have e1 : Λ * (κ ^ 2 * δ ^ 4 / Ω ^ 2) = κ * δ / Ω * (Λ * (κ * δ / Ω)) * δ ^ 2 := by field_simp
  rw [e1]
  have h6 : Λ * (κ * δ / Ω) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 h4.le
    norm_num at h3
    nlinarith
  have h7 : κ * δ / Ω * (Λ * (κ * δ / Ω)) ≤ 1 * 1 :=
    mul_le_mul ht1 h6 (by positivity) zero_le_one
  have := mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)
  linarith

theorem buoy_near {κ : ℝ} (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100)) :
    |buoy δ Ω β₀ κ - 1| ≤ 1 / (2 * 10 ^ 6) := by
  have h1 := one_sub_sqrt h.hδ (h.δ_small.trans (by norm_num))
  have hu : 0 ≤ κ ^ 2 * δ ^ 4 / Ω ^ 2 := by positivity
  have h2 : |β₀ * (κ ^ 2 * δ ^ 4 / Ω ^ 2)| ≤ δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hu]
    exact (mul_le_mul_of_nonneg_right h.hβ hu).trans (h.unit_le hκ)
  have e1 : buoy δ Ω β₀ κ - 1 = (√(1 - δ ^ 2) - 1) + β₀ * (κ ^ 2 * δ ^ 4 / Ω ^ 2) := by
    simp only [buoy]; ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 := h.δ_small
  have h4 := h.hδ
  norm_num at h3 ⊢
  nlinarith

/-- The choice of `κ`. -/
theorem exists_model {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10 ^ 10) :
    ∃ (κ : ℝ) (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100)) (k y u v : ℝ → ℝ),
      (h.frame hκ).IsLayer k y ∧ Tuned ε ((h.frame hκ).a k)
        (fun γ => buoy δ Ω β₀ κ / sqn δ ((h.frame hκ).a k) ((h.frame hκ).l k) γ) u v := by
  set F : ∀ κ : Param, Frame κ δ (30 * (Λ ^ 3 * δ)) := fun κ => h.frame κ.2 with hF
  have cE : ∀ i j, ContinuousOn (fun p : Param × ℝ => E ((p.1 : ℝ) * δ / Ω * p.2) i j)
      (univ ×ˢ J) := fun i j => by
    have h1 : ContinuousOn (fun s => E s i j) (Icc 0 L) := fun s hs =>
      (h.path.d1 s hs i j).continuousWithinAt
    have h2 : Continuous (fun p : Param × ℝ => (p.1 : ℝ) * δ / Ω * p.2) := by fun_prop
    exact h1.comp h2.continuousOn fun p hp => h.tick_mem p.1.2 hp.2
  have cf : ContinuousOn (fun p : Param × ℝ => (F p.1).f p.2) (univ ×ˢ J) :=
    (cE 1 1).sub (continuousOn_const.mul (cE 1 0))
  have cq : ContinuousOn (fun p : Param × ℝ => (F p.1).q p.2) (univ ×ˢ J) :=
    (continuousOn_const.mul (cE 0 0)).sub (continuousOn_const.mul (cE 0 1))
  have cm : ContinuousOn (fun p : Param × ℝ => (F p.1).m p.2) (univ ×ˢ J) :=
    (continuousOn_const.mul (cf.pow 2)).add (cq.pow 2)
  have cσ : ContinuousOn (fun p : Param × ℝ => (F p.1).σ) (univ ×ˢ J) := by
    have : Continuous (fun p : Param × ℝ => σ₀ * (p.1 : ℝ) ^ 2 * δ ^ 3 / Ω ^ 2) := by fun_prop
    exact this.continuousOn
  obtain ⟨k, y, ck, -, hky⟩ := exists_param_system (I := Param) (L := 23 / 5) (by norm_num)
    (A := fun κ γ => -((F κ).f γ * (F κ).σ)) (B := fun κ γ => ((F κ).m γ)⁻¹)
    (F := fun κ γ => (F κ).f γ) (cf.mul cσ).neg
    (cm.inv₀ fun p hp => ((F p.1).m_pos hp.2).ne') cf 0 0
  have hl : ∀ κ : Param, (F κ).IsLayer (k κ) (y κ) := fun κ =>
    ⟨(hky κ).1, (hky κ).2.1,
      fun γ hγ => ((hky κ).2.2 γ hγ).1.congr_deriv (div_eq_inv_mul _ _).symm,
      fun γ hγ => ((hky κ).2.2 γ hγ).2.congr_deriv (by ring)⟩
  have ca : ContinuousOn (fun p : Param × ℝ => (F p.1).a (k p.1) p.2) (univ ×ˢ J) :=
    (cE 1 1).sub (continuousOn_const.mul (cf.mul ck))
  have cl : ContinuousOn (fun p : Param × ℝ => (F p.1).l (k p.1) p.2) (univ ×ˢ J) :=
    (continuousOn_const.mul (cE 0 1).neg).sub (continuousOn_const.mul (cq.mul ck))
  have hcov : ∀ κ : Param, Cov κ δ (1 / 10 ^ 6) ((F κ).a (k κ)) ((F κ).a' (k κ) (y κ))
      ((F κ).l (k κ)) ((F κ).l' (k κ) (y κ)) := fun κ => (hl κ).cov.mono (by norm_num)
  have hcoef := fun κ : Param => (hcov κ).toCoef ((h.buoy_near κ.2).trans (by norm_num))
  have cb : ContinuousOn (fun p : Param × ℝ => buoy δ Ω β₀ p.1 /
      sqn δ ((F p.1).a (k p.1)) ((F p.1).l (k p.1)) p.2) (univ ×ˢ J) := by
    have h1 : Continuous (fun p : Param × ℝ => buoy δ Ω β₀ p.1) := by
      simp only [buoy]; fun_prop
    exact h1.continuousOn.div ((continuousOn_const.mul (ca.pow 2)).add (cl.pow 2))
      fun p hp => ((hcov p.1).sqn_pos hp.2).ne'
  obtain ⟨κ, u, v, ht⟩ := exists_tuned hε0 hε hcoef ca cb
  exact ⟨κ, κ.2, k κ, y κ, u, v, hl κ, ht⟩

end Stage

/-- Two layers over the same background agree. -/
theorem Frame.IsLayer.unique {κ δ e : ℝ} {F : Frame κ δ e} {k y k₁ y₁ : ℝ → ℝ}
    (h : F.IsLayer k y) (h₁ : F.IsLayer k₁ y₁) : ∀ γ ∈ J, k γ = k₁ γ ∧ y γ = y₁ γ := by
  have cf : ContinuousOn F.f J := fun γ hγ => (F.hf.d1 γ hγ).continuousWithinAt
  have cm : ContinuousOn F.m J := fun γ hγ => (F.dm hγ).continuousWithinAt
  have key : ∀ {k y : ℝ → ℝ}, F.IsLayer k y → ∀ γ ∈ J, HasDerivWithinAt k (y γ / F.m γ) J γ ∧
      HasDerivWithinAt (fun s => F.m s * (y s / F.m s)) (-(F.f γ * F.σ) * k γ + F.f γ) J γ := by
    intro k y h γ hγ
    have e : ∀ s ∈ J, F.m s * (y s / F.m s) = y s := fun s hs => mul_div_cancel₀ _ (F.m_pos hs).ne'
    exact ⟨h.dk γ hγ, ((h.dy γ hγ).congr e (e γ hγ)).congr_deriv (by ring)⟩
  intro γ hγ
  obtain ⟨h1, h2⟩ := second_order_unique (L := 23 / 5) (q := fun γ => -(F.f γ * F.σ))
    (f := F.f) (u := k) (u' := fun γ => y γ / F.m γ) (w := k₁) (w' := fun γ => y₁ γ / F.m γ) cm
    (cf.mul continuousOn_const).neg (fun γ hγ => F.m_pos hγ) (by rw [h.k0, h₁.k0])
    (by simp only [h.y0, h₁.y0]) (key h) (key h₁) γ hγ
  exact ⟨h1, (div_left_inj' (F.m_pos hγ).ne').mp h2⟩

end TruthMines.BoussinesqPlaneBlowup.Ray
