import TruthMines.BoussinesqPlaneBlowup.RayWave

/-!
# The return of a wave

If the flux of a wave stays above `-(3/2) ε u` and reaches `-(ε/2) u`, then it vanishes at a time at
which the coefficient `a` is negative and of size `√ε`.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup.Ray

variable {κ δ : ℝ} {a a' b u v : ℝ → ℝ}

theorem Coef.b_le_late (h : Coef κ δ a a' b) {γ : ℝ} (hγ : γ ∈ Icc (3 : ℝ) (23 / 5)) :
    b γ ≤ 1 / 10 := by
  have hJ : γ ∈ J := ⟨by linarith [hγ.1], hγ.2⟩
  have h1 := (h.range hJ).le_accShear' hγ.1
  have h2 := h.b_le γ hJ
  have h3 : (17 / 5 : ℝ) ^ 2 ≤ accShear κ γ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have h4 := mul_le_mul_of_nonneg_left h3 (h.b_pos γ hJ).le
  norm_num at h4
  linarith

theorem Coef.lipschitz (h : Coef κ δ a a' b) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    |a y - a x| ≤ 3 * |y - x| := by
  have := (convex_Icc (0 : ℝ) (23 / 5)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := a)
    (f' := a') (C := 3) h.da (fun z hz => ?_) hx hy
  · simpa only [Real.norm_eq_abs] using this
  · rw [Real.norm_eq_abs]
    have h1 := h.a'_near z hz
    have h2 := (h.range hz).abs_slope_le
    have h3 := abs_sub_abs_le_abs_sub (a' z) (slope κ z)
    linarith

/-- Near its second zero the coefficient `a` increases. -/
theorem Coef.rate_pos (h : Coef κ δ a a' b) {x : ℝ} (hx : x ∈ Icc (3 : ℝ) (23 / 5))
    (hax : |a x| ≤ 9 / 1000) : 1 / 4 < a' x := by
  have hJ : x ∈ J := ⟨by linarith [hx.1], hx.2⟩
  have h1 := h.a_near x hJ
  have h2 : |horizontal κ x| ≤ 1 / 100 := by
    have h3 := abs_sub_abs_le_abs_sub (horizontal κ x) (a x)
    rw [abs_sub_comm] at h3
    linarith
  have h3 := (h.range hJ).le_slope_of_near hx.1 h2
  have h4 := (abs_le.mp (h.a'_near x hJ)).1
  linarith

/-- First zero of the flux after time one. -/
theorem exists_first_zero (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5))
    (hu : ∀ γ ∈ Ioc (0 : ℝ) (23 / 5), 0 < u γ) (hv : ∀ γ ∈ Icc (1 : ℝ) (5 / 2), 0 < v γ)
    {y : ℝ} (hy : y ∈ Icc (1 : ℝ) (23 / 5)) (hvy : v y ≤ 0) :
    ∃ g ∈ Ioc (5 / 2 : ℝ) (23 / 5), g ≤ y ∧ v g = 0 ∧ a g ≤ 0 ∧ ∀ x ∈ Ico (1 : ℝ) g, 0 < v x := by
  have hsub : Icc (1 : ℝ) (23 / 5) ⊆ J := Icc_subset_Icc_left zero_le_one
  set Z := Icc (1 : ℝ) (23 / 5) ∩ v ⁻¹' Iic 0 with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    ((hs.cv.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨g, hgZ, hgmin⟩ := hZc.exists_isLeast ⟨y, hy, hvy⟩
  have hg := hgZ.1
  have hvg : v g ≤ 0 := hgZ.2
  have hpos : ∀ x ∈ Ico (1 : ℝ) g, 0 < v x := fun x hx => by
    by_contra! hle
    exact absurd (hgmin ⟨⟨hx.1, hx.2.le.trans hg.2⟩, hle⟩) (not_le.mpr hx.2)
  have hg2 : 5 / 2 < g := by
    by_contra! hle
    exact absurd (hv g ⟨hg.1, hle⟩) (not_lt.mpr hvg)
  have hg1 : 1 < g := by linarith
  have hcl : (𝓝[Ico (1 : ℝ) g] g).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hg1.ne]; exact ⟨hg1.le, le_rfl⟩
  have hvg0 : v g = 0 := le_antisymm hvg <| ge_of_tendsto
    (((hs.cv g (hsub hg)).mono fun x hx => hsub ⟨hx.1, hx.2.le.trans hg.2⟩).tendsto)
    (eventually_nhdsWithin_of_forall fun x hx => (hpos x hx).le)
  refine ⟨g, ⟨hg2, hg.2⟩, hgmin ⟨hy, hvy⟩, hvg0, ?_, hpos⟩
  by_contra! hag
  have hev : ∀ᶠ x in 𝓝[Ico (1 : ℝ) g] g, |a x - a g| < a g := by
    have h1 : Tendsto a (𝓝[Ico (1 : ℝ) g] g) (𝓝 (a g)) :=
      ((h.ca g (hsub hg)).mono fun x hx => hsub ⟨hx.1, hx.2.le.trans hg.2⟩).tendsto
    exact (Metric.tendsto_nhds.mp h1 (a g) hag).mono fun x hx => by rwa [Real.dist_eq] at hx
  -- `a` is positive on an interval which ends at `g`
  set y₀ := max 1 (g - a g / 6) with hy₀
  have hy1 : 1 ≤ y₀ := le_max_left _ _
  have hyg : y₀ < g := max_lt hg1 (by linarith)
  have hapos : ∀ x ∈ Icc y₀ g, 0 ≤ a x := fun x hx => by
    have h2 := (abs_le.mp (h.lipschitz (hsub hg) (hsub ⟨hy1.trans hx.1, hx.2.trans hg.2⟩))).1
    have h3 : g - a g / 6 ≤ x := (le_max_right _ _).trans hx.1
    rw [abs_of_nonpos (by linarith [hx.2])] at h2
    linarith
  have hsub2 : Icc y₀ g ⊆ J := Icc_subset_Icc (by linarith) hg.2
  have hy0J : y₀ ∈ Ico (1 : ℝ) g := ⟨hy1, hyg⟩
  have key := nonneg_of_deriv_ge (D := fun x => v x - v y₀) (D' := fun x => a x * u x) (C := 0)
    (x₀ := y₀) (x₁ := g) ((hs.cv.mono hsub2).sub continuousOn_const)
    (fun x hx => (hs.dv x ⟨by linarith [hx.1], hx.2.trans_le hg.2⟩).sub_const _) (by simp)
    (fun x hx _ => ?_) g ⟨hyg.le, le_rfl⟩
  · have h3 := hpos y₀ hy0J
    simp only [hvg0] at key
    linarith
  · rw [zero_mul]
    exact mul_nonneg (hapos x (Ico_subset_Icc_self hx))
      (hu x ⟨by linarith [hx.1], hx.2.le.trans hg.2⟩).le

/-- The coefficient `a` at the zero is at most of size `√ε`. -/
theorem return_upper (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5))
    (hu : ∀ γ ∈ Ioc (0 : ℝ) (23 / 5), 0 < u γ) {ε g : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10 ^ 10)
    (hlow : ∀ γ ∈ Icc (1 : ℝ) (23 / 5), -(3 / 2 * ε) * u γ ≤ v γ) (hg : g ∈ Ioc (5 / 2 : ℝ) (23 / 5))
    (hvg : v g = 0) (hag : a g ≤ 0) : g ∈ Icc (3 : ℝ) (91 / 20) ∧ (a g) ^ 2 ≤ 300 * ε := by
  have hgJ : g ∈ J := ⟨by linarith [hg.1], hg.2⟩
  have hg4 : g ≤ 91 / 20 := by
    by_contra! hlt
    have h1 := (h.range hgJ).horizontal_pos hlt.le
    have h2 := (abs_le.mp (h.a_near g hgJ)).1
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = -a g := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have ht2 : t ≤ 8 / 5 := by linarith [h.le_a hgJ]
  have hy : g + t / 100 ≤ 23 / 5 := by linarith
  have hsub : Icc g (g + t / 100) ⊆ J := Icc_subset_Icc hgJ.1 hy
  have key := (hs.mono hgJ.1 hy).upper (h.cb.mono hsub) (P := fun x => -(t / 2) * (x - g))
    (P' := fun _ => -(t / 2)) (by fun_prop) (fun x _ => ?_)
    (fun x hx => (hu x ⟨by linarith [hx.1, hg.1], hx.2.trans hy⟩).le) (fun x hx => ?_)
    (by simp [hvg]) (g + t / 100) ⟨by linarith, le_rfl⟩
  · have hu1 := hu (g + t / 100) ⟨by linarith [hg.1], hy⟩
    have h1 := hlow (g + t / 100) ⟨by linarith [hg.1], hy⟩
    have h2 : -(3 / 2 * ε) ≤ -(t / 2) * (g + t / 100 - g) :=
      le_of_mul_le_mul_right (h1.trans key) hu1
    have h3 : (a g) ^ 2 ≤ 300 * ε := by
      rw [show a g = -t by linarith]
      nlinarith
    refine ⟨⟨?_, hg4⟩, h3⟩
    by_contra! hlt
    have h4 := (h.range hgJ).horizontal_neg hg.1.le hlt.le
    have h5 := (abs_le.mp (h.a_near g hgJ)).2
    norm_num at hε
    nlinarith
  · have := ((hasDerivAt_id x).sub_const g).const_mul (-(t / 2))
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  · have hx' := hsub (Ico_subset_Icc_self hx)
    have h1 := (abs_le.mp (h.lipschitz hgJ hx')).2
    rw [abs_of_nonneg (by linarith [hx.1])] at h1
    have h2 := mul_nonneg (h.b_pos x hx').le (sq_nonneg (-(t / 2) * (x - g)))
    have h3 := hx.2
    linarith

/-- After the zero the coefficient `a` recovers with a definite slope. -/
theorem a_recovers (h : Coef κ δ a a' b) {g t : ℝ} (hg : g ∈ Icc (3 : ℝ) (91 / 20)) (ht : a g = -t)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) :
    (∀ x ∈ Icc g (g + 6 * t), -t + (x - g) / 5 ≤ a x) ∧ ∀ x ∈ Icc (g + 6 * t) (23 / 5), 0 ≤ a x := by
  have hg1 := hg.1
  have hg2 := hg.2
  have hd : ∀ x ∈ Ico (0 : ℝ) (23 / 5), HasDerivWithinAt a (a' x) (Ici x) x := fun x hx =>
    (h.da x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
  have hsub : Icc g (g + 6 * t) ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  have hsub2 : Icc (g + 6 * t) (23 / 5) ⊆ J := Icc_subset_Icc_left (by linarith)
  have first : ∀ x ∈ Icc g (g + 6 * t), -t + (x - g) / 5 ≤ a x := by
    intro x hx
    have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => -a y)
      (f' := fun y => -a' y) (a := g) (b := g + 6 * t) (h.ca.mono hsub).neg
      (fun y hy => (hd y ⟨by linarith [hy.1], by linarith [hy.2]⟩).neg)
      (B := fun y => t - (y - g) / 5) (B' := fun _ => -(1 / 5)) (by simp [ht]) (by fun_prop)
      (fun y _ => ?_) (fun y hy hy' => ?_) hx
    · change -a x ≤ t - (x - g) / 5 at key
      linarith
    · have := (((hasDerivAt_id y).sub_const g).div_const 5).const_sub t
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    · change -a y = t - (y - g) / 5 at hy'
      have h1 : |a y| ≤ 9 / 1000 := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      have h2 := h.rate_pos ⟨by linarith [hy.1], by linarith [hy.2]⟩ h1
      change -a' y < -(1 / 5)
      linarith
  refine ⟨first, fun x hx => ?_⟩
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => -a y)
    (f' := fun y => -a' y) (a := g + 6 * t) (b := 23 / 5) (h.ca.mono hsub2).neg
    (fun y hy => (hd y ⟨by linarith [hy.1], hy.2⟩).neg)
    (B := fun _ => 0) (B' := fun _ => 0) ?_ continuousOn_const
    (fun y _ => hasDerivWithinAt_const _ _ _) (fun y hy hy' => ?_) hx
  · change -a x ≤ 0 at key
    linarith
  · have h1 := first (g + 6 * t) ⟨by linarith, le_rfl⟩
    change -a (g + 6 * t) ≤ 0
    linarith
  · change -a y = 0 at hy'
    have h1 : |a y| ≤ 9 / 1000 := by
      rw [show a y = 0 by linarith, abs_zero]; norm_num
    have h2 := h.rate_pos ⟨by linarith [hy.1], hy.2.le⟩ h1
    change -a' y < 0
    linarith

/-- After the zero the flux stays above `-4 t² u`, with `t = -a`. -/
theorem flux_after (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5))
    (hu : ∀ γ ∈ Ioc (0 : ℝ) (23 / 5), 0 < u γ) {g t : ℝ} (hg : g ∈ Icc (3 : ℝ) (91 / 20))
    (hvg : v g = 0) (ht : a g = -t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) :
    ∀ x ∈ Icc g (23 / 5), -(4 * t ^ 2) * u x ≤ v x := by
  obtain ⟨a1, a2⟩ := a_recovers h hg ht ht0 ht1
  have hg1 := hg.1
  have hg2 := hg.2
  have hsub : Icc g (g + 6 * t) ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  have hsub2 : Icc (g + 6 * t) (23 / 5) ⊆ J := Icc_subset_Icc_left (by linarith)
  have first := (hs.mono (by linarith) (by linarith : g + 6 * t ≤ 23 / 5)).lower (h.cb.mono hsub)
    (P := fun x => -t * (x - g) + (x - g) ^ 2 / 12) (P' := fun x => -t + (x - g) / 6)
    (by fun_prop) (fun x _ => ?_) (fun x hx => (hu x ⟨by linarith [hx.1], by linarith [hx.2]⟩).le)
    (fun x hx => ?_) (by simp [hvg])
  · have second := (hs.mono (by linarith) (le_refl (23 / 5 : ℝ))).lower (h.cb.mono hsub2)
      (P := fun x => -(3 * t ^ 2) - t ^ 3 * (x - (g + 6 * t))) (P' := fun _ => -t ^ 3)
      (by fun_prop) (fun x _ => ?_) (fun x hx => (hu x ⟨by linarith [hx.1], hx.2⟩).le)
      (fun x hx => ?_) ?_
    · intro x hx
      have hux := (hu x ⟨by linarith [hx.1], hx.2⟩).le
      rcases le_total x (g + 6 * t) with hle | hge
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hux) (first x ⟨hx.1, hle⟩)
        nlinarith [sq_nonneg (x - g - 6 * t)]
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hux) (second x ⟨hge, hx.2⟩)
        have h1 : x - (g + 6 * t) ≤ 2 := by linarith [hx.2]
        have h2 : t ^ 3 * (x - (g + 6 * t)) ≤ t ^ 3 * 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
    · have := (((hasDerivAt_id x).sub_const (g + 6 * t)).const_mul (t ^ 3)).const_sub (-(3 * t ^ 2))
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    · have hx' := Ico_subset_Icc_self hx
      have h1 := a2 x hx'
      have hb := h.b_le_late (γ := x) ⟨by linarith [hx.1], hx.2.le⟩
      have hb0 := (h.b_pos x (hsub2 hx')).le
      have h2 : 0 ≤ t ^ 3 * (x - (g + 6 * t)) := mul_nonneg (by positivity) (by linarith [hx.1])
      have h3 : t ^ 3 * (x - (g + 6 * t)) ≤ t ^ 3 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
      have h3' : t ^ 3 * 2 ≤ t ^ 2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
      have h4 : (-(3 * t ^ 2) - t ^ 3 * (x - (g + 6 * t))) ^ 2 ≤ (4 * t ^ 2) ^ 2 :=
        sq_le_sq' (by linarith) (by nlinarith [sq_nonneg t])
      have h5 : b x * (-(3 * t ^ 2) - t ^ 3 * (x - (g + 6 * t))) ^ 2 ≤ 1 / 10 * (4 * t ^ 2) ^ 2 :=
        mul_le_mul hb h4 (sq_nonneg _) (by norm_num)
      have h6 : 1 / 10 * (4 * t ^ 2) ^ 2 ≤ t ^ 3 := by
        nlinarith [mul_nonneg (pow_nonneg ht0 3) (sub_nonneg.mpr ht1)]
      linarith
    · have h1 := first (g + 6 * t) ⟨by linarith, le_rfl⟩
      refine le_trans (le_of_eq ?_) h1
      ring
  · have h1 := (hasDerivAt_id x).sub_const g
    have := (h1.const_mul (-t)).add ((h1.pow 2).div_const 12)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [id]; ring
  · have hx' := Ico_subset_Icc_self hx
    have h1 := a1 x hx'
    have hb := h.b_le_late (γ := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb0 := (h.b_pos x (hsub hx')).le
    obtain ⟨y, hy⟩ : ∃ y, y = x - g := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by linarith [hx.1]
    have hy1 : y ≤ 6 * t := by linarith [hx.2]
    simp only [← hy] at h1 ⊢
    have h2 : (-t * y + y ^ 2 / 12) ^ 2 ≤ (t * y) ^ 2 :=
      sq_le_sq' (by nlinarith) (by nlinarith [mul_nonneg ht0 hy0])
    have h3 : b x * (-t * y + y ^ 2 / 12) ^ 2 ≤ 1 / 10 * (t * y) ^ 2 :=
      mul_le_mul hb h2 (sq_nonneg _) (by norm_num)
    have h4 : (t * y) ^ 2 ≤ y / 1000 := by
      have h5 : t ^ 2 * y ≤ 1 / 1000 := by nlinarith [sq_nonneg t]
      nlinarith [mul_nonneg hy0 (sub_nonneg.mpr h5)]
    linarith

/-- The return of a wave whose flux has a minimum of size `ε`. -/
theorem exists_return (h : Coef κ δ a a' b) (hs : Sys a b u v 0 (23 / 5))
    (hu : ∀ γ ∈ Ioc (0 : ℝ) (23 / 5), 0 < u γ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10 ^ 10)
    (hv : ∀ γ ∈ Icc (1 : ℝ) (5 / 2), 0 < v γ)
    (hlow : ∀ γ ∈ Icc (1 : ℝ) (23 / 5), -(3 / 2 * ε) * u γ ≤ v γ)
    (hex : ∃ γ ∈ Icc (1 : ℝ) (23 / 5), v γ ≤ -(ε / 2) * u γ) :
    ∃ g ∈ Icc (3 : ℝ) (91 / 20), v g = 0 ∧ -(18 * √ε) ≤ a g ∧ a g ≤ -(√ε / 4) ∧
      (∀ x ∈ Icc (1 : ℝ) g, 0 ≤ v x) ∧ ∀ x ∈ Icc g (23 / 5), u g / 2 ≤ u x ∧ u x ≤ 2 * u g := by
  obtain ⟨y, hy, hvy⟩ := hex
  have huy := hu y ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨g, hg, hgy, hvg, hag, hpos⟩ := exists_first_zero h hs hu hv hy
    (hvy.trans (by nlinarith))
  obtain ⟨hg', ht⟩ := return_upper h hs hu hε0 hε hlow hg hvg hag
  obtain ⟨t, htg⟩ : ∃ t, t = -a g := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have hag' : a g = -t := by linarith
  have ht2 : t ^ 2 ≤ 300 * ε := by rw [hag'] at ht; linarith
  have ht1 : t ≤ 1 / 1000 := by
    norm_num at hε
    nlinarith
  have haft := flux_after h hs hu hg' hvg hag' ht0 ht1
  have hsq : √ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have hs0 := Real.sqrt_nonneg ε
  refine ⟨g, hg', hvg, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : t ≤ 18 * √ε := by nlinarith
    linarith
  · have h1 : -(4 * t ^ 2) ≤ -(ε / 2) :=
      le_of_mul_le_mul_right ((haft y ⟨hgy, hy.2⟩).trans hvy) huy
    have h2 : √ε / 4 ≤ t := by nlinarith
    linarith
  · rcases eq_or_lt_of_le hx.2 with he | hl
    · rw [he, hvg]
    · exact (hpos x ⟨hx.1, hl⟩).le
  · have hg1 := hg'.1
    have hg2 := hg'.2
    have hgJ : g ∈ J := ⟨by linarith, by linarith⟩
    have hsub : ∀ z ∈ Icc g (23 / 5), z ∈ Ioc (0 : ℝ) (23 / 5) := fun z hz =>
      ⟨by linarith [hz.1], hz.2⟩
    have hug := hu g (hsub g ⟨le_rfl, by linarith⟩)
    have hupper : ∀ z ∈ Icc g (23 / 5), v z ≤ 8 / 5 * (z - g) * u z := by
      refine (hs.mono hgJ.1 le_rfl).upper (h.cb.mono (Icc_subset_Icc_left hgJ.1))
        (P' := fun _ => 8 / 5) (by fun_prop) (fun x _ => ?_) (fun x hx => (hu x (hsub x hx)).le)
        (fun x hx => ?_) (by simp [hvg])
      · have := ((hasDerivAt_id x).sub_const g).const_mul (8 / 5 : ℝ)
        exact (this.congr_deriv (by ring)).hasDerivWithinAt
      · have hx' : x ∈ J := ⟨hgJ.1.trans hx.1, hx.2.le⟩
        have h1 := h.a_le hx'
        have h2 := mul_nonneg (h.b_pos x hx').le (sq_nonneg (8 / 5 * (x - g)))
        linarith
    have hs' := hs.mono hgJ.1 (le_refl (23 / 5 : ℝ))
    have e1 := hs'.exp_le (m := -(1 / 10)) (fun z hz => ?_) x hx
    · have e2 := hs'.le_exp (m := 3 / 10) (fun z hz => ?_) x hx
      · have h1 := Real.add_one_le_exp (-(1 / 10) * (x - g))
        have h2 : Real.exp (3 / 10 * (x - g)) ≤ 2 := by
          have h3 : 3 / 10 * (x - g) ≤ 1 / 2 := by linarith [hx.2]
          have h4 := Real.exp_le_exp.mpr h3
          have h5 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h6 := Real.add_one_le_exp (-(1 / 2 : ℝ))
          have h7 := Real.exp_pos (1 / 2)
          nlinarith
        constructor
        · have h3 : 1 / 2 ≤ Real.exp (-(1 / 10) * (x - g)) := by linarith [hx.1, hx.2]
          nlinarith
        · nlinarith
      · have hz' := Ico_subset_Icc_self hz
        have h1 := hupper z hz'
        have huz := (hu z (hsub z hz')).le
        have hb := h.b_le_late (γ := z) ⟨by linarith [hz.1], hz.2.le⟩
        have hb0 := (h.b_pos z ⟨by linarith [hz.1], hz.2.le⟩).le
        have h2 : 8 / 5 * (z - g) * u z ≤ 3 * u z :=
          mul_le_mul_of_nonneg_right (by linarith [hz.2]) huz
        calc b z * v z ≤ b z * (3 * u z) := mul_le_mul_of_nonneg_left (h1.trans h2) hb0
          _ ≤ 1 / 10 * (3 * u z) := mul_le_mul_of_nonneg_right hb (by positivity)
          _ = 3 / 10 * u z := by ring
    · have hz' := Ico_subset_Icc_self hz
      have h1 := haft z hz'
      have huz := (hu z (hsub z hz')).le
      have hb := h.b_le_late (γ := z) ⟨by linarith [hz.1], hz.2.le⟩
      have hb0 := (h.b_pos z ⟨by linarith [hz.1], hz.2.le⟩).le
      have h2 : -1 * u z ≤ -(4 * t ^ 2) * u z :=
        mul_le_mul_of_nonneg_right (by nlinarith) huz
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hb0
      have h4 := mul_le_mul_of_nonneg_right hb huz
      linarith

end TruthMines.BoussinesqPlaneBlowup.Ray
