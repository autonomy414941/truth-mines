import TruthMines.BoussinesqPlaneBlowup.RayLinear
import TruthMines.BoussinesqPlaneBlowup.RayLocal

/-!
# Choice of the rotation parameter

For a family of coefficients which depends continuously on `κ ∈ [19/100, 23/100]` there is a `κ` for
which the wave with zero initial flux has minimal relative flux exactly `-ε` on `[1, 23/5]`. Every wave
whose coefficients are close to those of this wave returns at a time when `a` has size `√ε`.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- The admissible values of the rotation parameter. -/
abbrev Param : Type := Icc (19 / 100 : ℝ) (23 / 100)

/-- The wave with zero initial flux whose relative flux has minimum `-ε` on `[1, 23/5]`. -/
structure Tuned (ε : ℝ) (a b u v : ℝ → ℝ) : Prop where
  sys : Sys a b u v 0 (23 / 5)
  u0 : u 0 = 1
  v0 : v 0 = 0
  lower : ∀ γ ∈ Icc (1 : ℝ) (23 / 5), -ε * u γ ≤ v γ
  attained : ∃ γ ∈ Icc (1 : ℝ) (23 / 5), v γ = -ε * u γ

theorem exists_tuned {δ ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10 ^ 10) {a a' b : Param → ℝ → ℝ}
    (h : ∀ κ : Param, Coef κ δ (a κ) (a' κ) (b κ))
    (hA : ContinuousOn (fun p : Param × ℝ => a p.1 p.2) (univ ×ˢ J))
    (hB : ContinuousOn (fun p : Param × ℝ => b p.1 p.2) (univ ×ˢ J)) :
    ∃ (κ : Param) (u v : ℝ → ℝ), Tuned ε (a κ) (b κ) u v := by
  obtain ⟨u, v, cu, cv, huv⟩ := exists_param_system (I := Param) (L := 23 / 5) (by norm_num) hA hB
    (F := fun _ _ => 0) continuousOn_const 1 0
  have hs : ∀ κ : Param, Sys (a κ) (b κ) (u κ) (v κ) 0 (23 / 5) := fun κ =>
    Sys.of_Icc (fun x hx => ((huv κ).2.2 x hx).1)
      (fun x hx => ((huv κ).2.2 x hx).2.congr_deriv (add_zero _))
  have hpos : ∀ κ : Param, ∀ γ ∈ J, 0 < u κ γ := fun κ =>
    (model_pos_lower (h κ) (hs κ) (huv κ).1 (huv κ).2.1).1
  have hsub : Icc (1 : ℝ) (23 / 5) ⊆ J := Icc_subset_Icc_left zero_le_one
  have cw : ContinuousOn (fun p : Param × ℝ => v p.1 p.2 + ε * u p.1 p.2)
      (univ ×ˢ Icc (1 : ℝ) (23 / 5)) :=
    (cv.add (continuousOn_const.mul cu)).mono (prod_mono_right hsub)
  set S₁ : Set Param := {κ | ∀ γ ∈ Icc (1 : ℝ) (23 / 5), 0 ≤ v κ γ + ε * u κ γ} with hS₁
  set S₂ : Set Param := {κ | ∃ γ ∈ Icc (1 : ℝ) (23 / 5), v κ γ + ε * u κ γ ≤ 0} with hS₂
  have c₁ : IsClosed S₁ := by
    have : S₁ = ⋂ γ ∈ Icc (1 : ℝ) (23 / 5), {κ | 0 ≤ v κ γ + ε * u κ γ} := by
      ext κ; simp [hS₁]
    rw [this]
    refine isClosed_biInter fun γ hγ => isClosed_le continuous_const ?_
    have h1 : ContinuousOn (fun κ : Param => ((κ, γ) : Param × ℝ)) univ := by fun_prop
    exact continuousOn_univ.mp (cw.comp h1 fun κ _ => ⟨mem_univ _, hγ⟩)
  have c₂ : IsClosed S₂ := by
    have hK : IsCompact ((univ : Set Param) ×ˢ Icc (1 : ℝ) (23 / 5)) := isCompact_univ.prod isCompact_Icc
    have h1 : IsCompact ((univ : Set Param) ×ˢ Icc (1 : ℝ) (23 / 5) ∩
        (fun p : Param × ℝ => v p.1 p.2 + ε * u p.1 p.2) ⁻¹' Iic 0) :=
      hK.of_isClosed_subset (cw.preimage_isClosed_of_isClosed
        (isClosed_univ.prod isClosed_Icc) isClosed_Iic) inter_subset_left
    have h2 : S₂ = Prod.fst '' ((univ : Set Param) ×ˢ Icc (1 : ℝ) (23 / 5) ∩
        (fun p : Param × ℝ => v p.1 p.2 + ε * u p.1 p.2) ⁻¹' Iic 0) := by
      ext κ
      constructor
      · rintro ⟨γ, hγ, hle⟩; exact ⟨(κ, γ), ⟨⟨mem_univ _, hγ⟩, hle⟩, rfl⟩
      · rintro ⟨⟨κ', γ⟩, ⟨⟨-, hγ⟩, hle⟩, rfl⟩; exact ⟨γ, hγ, hle⟩
    rw [h2]
    exact (h1.image continuous_fst).isClosed
  have hδ0 : 0 < δ := (h ⟨19 / 100, by norm_num, by norm_num⟩).δ0
  have hδ1 : δ ≤ 1 / 10 ^ 8 :=
    (h ⟨19 / 100, by norm_num, by norm_num⟩).δ1.trans (by norm_num)
  have n₁ : (univ ∩ S₁).Nonempty := by
    set κ : Param := ⟨23 / 100, by norm_num, by norm_num⟩ with hκ
    refine ⟨κ, mem_univ _, fun γ hγ => ?_⟩
    have hray := model_nearRay (h κ) (hs κ) (huv κ).1 (huv κ).2.1
    have h1 := IsNearRay.amplitude_pos hray γ hγ
    have h2 := hpos κ γ (hsub hγ)
    rw [le_div_iff₀ h2] at h1
    have h3 := mul_nonneg hε0.le h2.le
    linarith
  have n₂ : (univ ∩ S₂).Nonempty := by
    set κ : Param := ⟨19 / 100, by norm_num, by norm_num⟩ with hκ
    refine ⟨κ, mem_univ _, 91 / 20, by norm_num, ?_⟩
    have hray := model_nearRay (h κ) (hs κ) (huv κ).1 (huv κ).2.1
    have h1 := IsNearRay.amplitude_neg hray hδ0 hδ1
    have h2 := hpos κ (91 / 20) (by norm_num)
    rw [div_le_iff₀ h2] at h1
    have h3 := mul_le_mul_of_nonneg_right (hε.trans (by norm_num : (1 : ℝ) / 10 ^ 10 ≤ 1 / 4)) h2.le
    linarith
  have : PreconnectedSpace Param := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨κ, -, h1, γ, hγ, h2⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_univ (α := Param)) S₁ S₂ c₁ c₂ (fun κ _ => by
      by_cases hc : ∃ γ ∈ Icc (1 : ℝ) (23 / 5), v κ γ + ε * u κ γ ≤ 0
      · exact Or.inr hc
      · push Not at hc
        exact Or.inl fun γ hγ => (hc γ hγ).le) n₁ n₂
  refine ⟨κ, u κ, v κ, hs κ, (huv κ).1, (huv κ).2.1, fun γ hγ => ?_, γ, hγ, ?_⟩
  · linarith [h1 γ hγ]
  · linarith [h1 γ hγ]

section Compare

variable {κ δ ε ζ : ℝ} {a a' b u v a₀ a₀' b₀ u₀ v₀ : ℝ → ℝ}

theorem exp_beats {δ : ℝ} (hδ0 : 0 < δ) (hδ : √δ ≤ 1 / 10 ^ 10) :
    1600 / δ * Real.exp (-(27 / (80 * √δ))) ≤ Real.exp (-(1 / (10 * √δ))) := by
  have hs0 : 0 < √δ := Real.sqrt_pos.mpr hδ0
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / √δ := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : 10 ^ 10 ≤ y := by
    rw [hy, le_div_iff₀ hs0]
    linarith [mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ 10 ^ 10)]
  have e1 : 1600 / δ = 1600 * y ^ 2 := by
    rw [hy, div_pow, Real.sq_sqrt hδ0.le]; ring
  have e2 : 27 / (80 * √δ) = 1 / 10 * y + 19 / 80 * y := by rw [hy]; field_simp; norm_num
  have e3 : 1 / (10 * √δ) = 1 / 10 * y := by rw [hy]; field_simp
  rw [e1, e2, e3, neg_add, Real.exp_add]
  have h1 := Real.pow_div_factorial_le_exp (19 / 80 * y) (by positivity) 3
  have h2 : (1600 : ℝ) * y ^ 2 ≤ Real.exp (19 / 80 * y) := by
    refine le_trans ?_ h1
    have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3, le_div_iff₀ (by norm_num)]
    have h4 := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy1)
    nlinarith [sq_nonneg y]
  have h3 : 1600 * y ^ 2 * Real.exp (-(19 / 80 * y)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h2
  calc 1600 * y ^ 2 * (Real.exp (-(1 / 10 * y)) * Real.exp (-(19 / 80 * y))) =
        Real.exp (-(1 / 10 * y)) * (1600 * y ^ 2 * Real.exp (-(19 / 80 * y))) := by ring
    _ ≤ Real.exp (-(1 / 10 * y)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    _ = _ := mul_one _

/-- The initial flux is controlled by the amplitude at time `√δ`. -/
theorem flux_zero_le (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5)) (hu : ∀ γ ∈ J, 0 ≤ u γ) :
    v 0 ≤ u (√δ) := by
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  have hδ0 := h.δ0
  have hsub : Icc 0 (√δ) ⊆ J := Icc_subset_Icc_right (by linarith)
  rcases le_or_gt (v 0) 0 with hneg | hpos
  · exact hneg.trans (hu _ ⟨h2.le, by linarith⟩)
  have hv : ∀ x ∈ Icc 0 (√δ), 0 ≤ v x - v 0 :=
    nonneg_of_deriv_ge (D := fun x => v x - v 0) (D' := fun x => a x * u x) (C := 0)
      ((hs.cv.mono hsub).sub continuousOn_const)
      (fun x hx => (hs.dv x ⟨hx.1, by linarith [hx.2]⟩).sub_const _) (by simp) fun x hx _ => by
        rw [zero_mul]
        have := h.le_a_inner (Ico_subset_Icc_self hx)
        exact mul_nonneg (by linarith) (hu x (hsub (Ico_subset_Icc_self hx)))
  have key := nonneg_of_deriv_ge (D := fun x => u x - 3 / (4 * δ ^ 2) * v 0 * x)
      (D' := fun x => b x * v x - 3 / (4 * δ ^ 2) * v 0) (C := 0) (x₀ := 0) (x₁ := √δ)
      ((hs.cu.mono hsub).sub (by fun_prop)) (fun x hx => ?_)
      (by simpa using hu 0 ⟨le_rfl, by norm_num⟩) (fun x hx _ => ?_) (√δ) ⟨h2.le, le_rfl⟩
  · have h3 : 1 ≤ 3 / (4 * δ ^ 2) * √δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h4 := h.δ1
      have h5 := h.le_sqrt
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
    have h5 : 0 ≤ u (√δ) - 3 / (4 * δ ^ 2) * v 0 * √δ := key
    linarith
  · have := ((hasDerivAt_id x).const_mul (3 / (4 * δ ^ 2) * v 0)).hasDerivWithinAt (s := Ici x)
    exact ((hs.du x ⟨hx.1, by linarith [hx.2]⟩).sub this).congr_deriv (by ring)
  · rw [zero_mul, sub_nonneg]
    have hx' := Ico_subset_Icc_self hx
    have h3 := (h.b_in x hx').1
    have h4 : 3 / (4 * δ ^ 2) ≤ b x := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : v 0 ≤ v x := by linarith [hv x hx']
    exact mul_le_mul h4 h5 hpos.le (h.b_pos x (hsub hx')).le

/-- Two waves with nearby coefficients have nearby relative fluxes from time one on. -/
theorem flux_compare (h : Coef κ δ a a' b) (h₀ : Coef κ δ a₀ a₀' b₀) (hs : Sys a b u v 0 (23 / 5))
    (hT : Tuned ε a₀ b₀ u₀ v₀) (ha : ∀ x ∈ J, |a x - a₀ x| ≤ ζ) (hb : ∀ x ∈ J, |b x - b₀ x| ≤ ζ)
    (hu : ∀ γ ∈ J, 0 ≤ u γ) (h0 : -δ ^ 2 * u 0 ≤ v 0)
    (hM : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → u x ≤ 200 / δ * u y)
    (hε1 : Real.exp (-(1 / (10 * √δ))) ≤ ε) (hζ : ζ ≤ δ ^ 2 * ε) :
    ∀ γ ∈ Icc (1 : ℝ) (23 / 5), |v γ * u₀ γ - v₀ γ * u γ| ≤ ε / 2 * (u γ * u₀ γ) := by
  intro γ hγ
  have hδ0 := h.δ0
  have hδ1 := h.δ1
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  have hγJ : γ ∈ J := ⟨by linarith [hγ.1], hγ.2⟩
  have hsub : Icc 0 γ ⊆ J := Icc_subset_Icc_right hγ.2
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε1
  have hu₀ := (model_pos_lower h₀ hT.sys hT.u0 hT.v0).1
  obtain ⟨M, hMd⟩ : ∃ M, M = 200 / δ := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMd]; positivity
  have hMδ : M * δ = 200 := by rw [hMd]; field_simp
  rw [← hMd] at hM
  have hU : 0 ≤ u γ := hu γ hγJ
  have hU₀ : 0 < u₀ γ := hu₀ γ hγJ
  have bu : ∀ x ∈ Icc 0 γ, |u x| ≤ M * u γ := fun x hx => by
    rw [abs_of_nonneg (hu x (hsub hx))]; exact hM x (hsub hx) γ hγJ hx.2
  have bv0 : |v 0| ≤ M * u γ := by
    rw [abs_le]
    constructor
    · have h3 := hM 0 ⟨le_rfl, by norm_num⟩ γ hγJ hγJ.1
      have h4 : δ ^ 2 * u 0 ≤ 1 * u 0 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (hu 0 ⟨le_rfl, by norm_num⟩)
      linarith
    · exact (flux_zero_le h hs hu).trans (hM _ ⟨h2.le, by linarith⟩ γ hγJ (by linarith [hγ.1]))
  have bv : ∀ x ∈ Icc 0 γ, |v x| ≤ 9 * (M * u γ) := fun x hx => by
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := v)
      (f' := fun x => a x * u x) (C := 8 / 5 * (M * u γ)) (a := 0) (b := γ) (hs.cv.mono hsub)
      (fun y hy => hs.dv y ⟨hy.1, hy.2.trans_le hγ.2⟩) (fun y hy => ?_) x hx
    · rw [Real.norm_eq_abs, sub_zero] at key
      have h3 := abs_sub_abs_le_abs_sub (v x) (v 0)
      have h4 : 8 / 5 * (M * u γ) * x ≤ 8 / 5 * (M * u γ) * (23 / 5) :=
        mul_le_mul_of_nonneg_left (hx.2.trans hγ.2) (by positivity)
      have h5 := mul_nonneg hM0.le hU
      linarith
    · have hy' := Ico_subset_Icc_self hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨h.le_a (hsub hy'), h.a_le (hsub hy')⟩) (bu y hy')
        (abs_nonneg _) (by norm_num)
  have bu₀ : ∀ x ∈ Icc 0 γ, |u₀ x| ≤ 2 * u₀ γ := fun x hx => by
    rw [abs_of_nonneg (hu₀ x (hsub hx)).le]
    exact model_le_two_mul h₀ hT.sys hT.u0 hT.v0 x (hsub hx) γ hγJ hx.2
  have bv₀ : ∀ x ∈ Icc 0 γ, |v₀ x| ≤ 16 * u₀ γ := fun x hx => by
    have h3 := model_abs_le h₀ hT.sys hT.u0 hT.v0 x (hsub hx)
    have h4 := model_le_two_mul h₀ hT.sys hT.u0 hT.v0 x (hsub hx) γ hγJ hx.2
    linarith
  have key := wronskian_le hγJ.1 (hs.mono le_rfl hγ.2) (hT.sys.mono le_rfl hγ.2)
    (fun x hx => ha x (hsub hx)) (fun x hx => hb x (hsub hx)) bu bv bu₀ bv₀
  rw [hT.u0, hT.v0, mul_one, zero_mul, sub_zero] at key
  have h3 := abs_sub_abs_le_abs_sub (v γ * u₀ γ - v₀ γ * u γ) (v 0)
  -- the Wronskian from the initial value
  have h4 : |v 0| ≤ ε / 4 * (u γ * u₀ γ) := by
    have h5 := model_large h₀ hT.sys hT.u0 hT.v0 γ ⟨by linarith [hγ.1], hγ.2⟩
    have h6 := (exp_beats hδ0 h1).trans hε1
    have h7 : 1600 / δ = 8 * M := by rw [hMd]; ring
    rw [h7, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h6
    have h8 : M ≤ ε / 4 * u₀ γ := by nlinarith
    calc |v 0| ≤ M * u γ := bv0
      _ ≤ ε / 4 * u₀ γ * u γ := mul_le_mul_of_nonneg_right h8 hU
      _ = _ := by ring
  -- the Wronskian from the difference of the coefficients
  have h5 : ζ * (M * u γ * (2 * u₀ γ) + 9 * (M * u γ) * (16 * u₀ γ)) * γ ≤
      ε / 4 * (u γ * u₀ γ) := by
    have hζ0 : 0 ≤ ζ := (abs_nonneg _).trans (ha 0 ⟨le_rfl, by norm_num⟩)
    have h6 : ζ * M ≤ 200 * δ * ε := by
      calc ζ * M ≤ δ ^ 2 * ε * M := mul_le_mul_of_nonneg_right hζ hM0.le
        _ = M * δ * δ * ε := by ring
        _ = _ := by rw [hMδ]
    have h7 : ζ * M * (146 * γ) ≤ ε / 4 := by
      have h8 : ζ * M * (146 * γ) ≤ 200 * δ * ε * 700 :=
        mul_le_mul h6 (by linarith [hγ.2]) (by linarith [hγ.1]) (by positivity)
      have h9 : δ * ε ≤ 1 / 10 ^ 20 * ε := mul_le_mul_of_nonneg_right hδ1 hε0.le
      norm_num at h9
      linarith
    calc ζ * (M * u γ * (2 * u₀ γ) + 9 * (M * u γ) * (16 * u₀ γ)) * γ =
          ζ * M * (146 * γ) * (u γ * u₀ γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (mul_nonneg hU hU₀.le)
  linarith

/-- The return of a wave close to the tuned one. -/
theorem wave_return (h : Coef κ δ a a' b) (h₀ : Coef κ δ a₀ a₀' b₀) (hs : Sys a b u v 0 (23 / 5))
    (hT : Tuned ε a₀ b₀ u₀ v₀) (ha : ∀ x ∈ J, |a x - a₀ x| ≤ ζ) (hb : ∀ x ∈ J, |b x - b₀ x| ≤ ζ)
    (hu0 : 0 ≤ u 0) (hu : ∀ γ ∈ Ioc (0 : ℝ) (23 / 5), 0 < u γ) (h0 : -δ ^ 2 * u 0 ≤ v 0)
    (hM : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → u x ≤ 200 / δ * u y) (hε : ε ≤ 1 / 10 ^ 10)
    (hε1 : Real.exp (-(1 / (10 * √δ))) ≤ ε) (hζ : ζ ≤ δ ^ 2 * ε) :
    ∃ g ∈ Icc (3 : ℝ) (91 / 20), v g = 0 ∧ -(18 * √ε) ≤ a g ∧ a g ≤ -(√ε / 4) ∧
      (∀ x ∈ Icc (√δ / 10) g, 0 ≤ v x) ∧ (∀ x ∈ Icc g (23 / 5), u g / 2 ≤ u x ∧ u x ≤ 2 * u g) ∧
      (∀ x ∈ Icc (1 : ℝ) (23 / 5), |v x| ≤ 9 * u x) ∧
      u (√δ / 10) * Real.exp (27 / (80 * √δ)) ≤ u g := by
  have hδ0 := h.δ0
  have hδ1 := h.δ1
  have h1 := h.sqrt_le
  have h2 := h.sqrt_pos
  have h3 := h.le_sqrt
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε1
  have huJ : ∀ γ ∈ J, 0 ≤ u γ := fun γ hγ => by
    rcases eq_or_lt_of_le hγ.1 with he | hl
    · rw [← he]; exact hu0
    · exact (hu γ ⟨hl, hγ.2⟩).le
  have hsub : ∀ γ ∈ Icc (1 : ℝ) (23 / 5), γ ∈ J := fun γ hγ => ⟨by linarith [hγ.1], hγ.2⟩
  have hsub' : ∀ γ ∈ Icc (1 : ℝ) (23 / 5), 0 < u γ := fun γ hγ => hu γ ⟨by linarith [hγ.1], hγ.2⟩
  have hu₀ := (model_pos_lower h₀ hT.sys hT.u0 hT.v0).1
  have hcmp := flux_compare h h₀ hs hT ha hb huJ h0 hM hε1 hζ
  have h0' : -(δ / 10) * u 0 ≤ v 0 := by
    refine le_trans ?_ h0
    have h4 : δ ^ 2 * u 0 ≤ δ / 10 * u 0 := mul_le_mul_of_nonneg_right (by nlinarith) hu0
    linarith
  have hvlow : ∀ γ ∈ Icc (1 : ℝ) (23 / 5), -(3 / 2 * ε) * u γ ≤ v γ := fun γ hγ => by
    refine le_of_mul_le_mul_right ?_ (hu₀ γ (hsub γ hγ))
    have h4 := (abs_le.mp (hcmp γ hγ)).1
    have h5 := mul_le_mul_of_nonneg_right (hT.lower γ hγ) (hsub' γ hγ).le
    linarith
  have hvpos : ∀ γ ∈ Icc (1 : ℝ) (5 / 2), 0 < v γ := fun γ hγ => by
    have hγ' : γ ∈ Icc (1 : ℝ) (23 / 5) := ⟨hγ.1, by linarith [hγ.2]⟩
    have h4 := (abs_le.mp (hcmp γ hγ')).1
    have h5 := mul_le_mul_of_nonneg_right (model_flux_pos h₀ hT.sys hT.u0 hT.v0 γ hγ) (hsub' γ hγ').le
    have h6 := mul_pos (hsub' γ hγ') (hu₀ γ (hsub γ hγ'))
    have h7 : 0 < v γ * u₀ γ := by
      have h8 : ε / 2 * (u γ * u₀ γ) ≤ 1 / 400 * (u γ * u₀ γ) :=
        mul_le_mul_of_nonneg_right (by norm_num at hε; linarith) h6.le
      linarith
    exact pos_of_mul_pos_left h7 (hu₀ γ (hsub γ hγ')).le
  have hvex : ∃ γ ∈ Icc (1 : ℝ) (23 / 5), v γ ≤ -(ε / 2) * u γ := by
    obtain ⟨γ, hγ, he⟩ := hT.attained
    refine ⟨γ, hγ, le_of_mul_le_mul_right ?_ (hu₀ γ (hsub γ hγ))⟩
    have h4 := (abs_le.mp (hcmp γ hγ)).2
    rw [he] at h4
    linarith
  obtain ⟨g, hg, hvg, hag1, hag2, hvn, hug⟩ := exists_return h hs hu hε0 hε hvpos hvlow hvex
  have hg1 := hg.1
  have hg2 := hg.2
  have hvn' : ∀ x ∈ Icc (√δ / 10) g, 0 ≤ v x := fun x hx => by
    rcases le_total x 1 with hle | hge
    · exact flux_nonneg h hs huJ h0' x ⟨h3.trans hx.1, hle⟩
    · exact hvn x ⟨hge, hx.2⟩
  refine ⟨g, hg, hvg, hag1, hag2, hvn', hug, fun x hx => ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (hu₀ x (hsub x hx))
    have h4 := hcmp x hx
    have h5 := abs_sub_abs_le_abs_sub (v x * u₀ x) (v₀ x * u x)
    rw [abs_mul, abs_mul, abs_of_pos (hu₀ x (hsub x hx)), abs_of_pos (hsub' x hx)] at h5
    have h6 := mul_le_mul_of_nonneg_right (model_abs_le h₀ hT.sys hT.u0 hT.v0 x (hsub x hx))
      (hsub' x hx).le
    have h7 : ε / 2 * (u x * u₀ x) ≤ 1 * (u x * u₀ x) :=
      mul_le_mul_of_nonneg_right (by norm_num at hε; linarith)
        (mul_pos (hsub' x hx) (hu₀ x (hsub x hx))).le
    linarith
  · refine (amp_growth h hs huJ h0').trans ?_
    exact amp_mono h hs (by linarith : (0 : ℝ) ≤ √δ / 10) (by linarith) hvn' (√δ)
      ⟨by linarith, by linarith⟩ g ⟨by linarith, le_rfl⟩ (by linarith)

end Compare

end TruthMines.BoussinesqPlaneBlowup.Ray
