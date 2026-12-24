module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionBoundaryNonSupport4

/-!
# Smooth Timelike Photon-Surface Rigidity of `∂H ∩ {g(T, T) > 0}` (Radu Lemma 4.10 & Prop. 4.2)

Completes Section 4 of Radu (`arXiv:2609.23872v3`, pages 46–48) for any Zorn-maximal rotational
extension triple `(H, Z, Φ) ∈ ℱ` (`IsMaximalFamilyExt4 S P ε₀ H Z Φ`, `0 < ε₀`):

* **`2D` Optical Geodesic Chord Rigidity (`one_sided_graph_smooth_optical_geodesic4`, Lemma 4.10)**:
  Combines short `q_opt`-geodesic convexity of `{s ≥ v_S(y)}` (Lemma 4.6) with absence of smooth
  strictly `T`-null-convex supporting hypersurfaces (Proposition 4.9) via a direct quadratic
  geodesic-chord lower barrier `w(y) = g_chord(y) - λ (1 - y² / (2 δ²))` to prove that `v_S`
  coincides near `0` with a smooth `q_opt`-geodesic graph `g_chord`.
* **Line-Cone Slab Collapse & Local Smooth Photon-Surface Defining Function
  (`maximal_ext_local_smooth_photon_surface4`)**:
  Shows that in both the pointed-cone and `1D` line-cone cases of Lemma 4.5, `frontier H` near any
  `q₀ ∈ frontier H ∩ S.openErgoregion3` is cut out by a smooth nondegenerate defining function
  `{F = 0}` (`dF ≠ 0`) such that every tangent `4D` unit-Euclidean `T`-orthogonal null `(p, v₀)`
  over `{F = 0}` extends to a two-sided `T`-orthogonal null geodesic inside `π⁻¹(frontier H)` and
  `spacetimePoint4 0 q₀` initiates such a boundary null geodesic (giving the smooth photon-surface
  null-geodesic ruling of `Z`-invariant `frontier H`).
* **Boundary `T`-Orthogonal Null Geodesic Initiation and Continuation
  (`maximal_ext_boundary_null_geodesic_initiation_and_continuation4`, Proposition 4.2)**:
  Every Euclidean-arclength `T`-orthogonal null geodesic in `π⁻¹(frontier H)` approaching a point
  over `S.openErgoregion3` continues strictly past its endpoint inside `π⁻¹(frontier H)`, and
  every point of `frontier H ∩ S.openErgoregion3` initiates such a boundary null geodesic.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 1. `2D` optical geodesic chord graphs and Lipschitz control of `optGraphGeodRHS` -/

/-- Smoothness of `2D` Christoffel symbols on an open set where `q` is `C^∞` and nondegenerate. -/
private lemma contDiffOn_christoffel2
    {q : Sym2Field2} {U₂ : Set Vec2} (hU₂ : IsOpen U₂)
    (hq_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q p a b) U₂)
    (hq_det : ∀ p ∈ U₂, IsUnit (q p).det) (c a b : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => christoffel2 q p c a b) U₂ := by
  let U₃ : Set Vec3 := {z : Vec3 | projVec2 z ∈ U₂}
  have hU₃ : IsOpen U₃ := hU₂.preimage continuous_projVec2
  have hpr_cd : ContDiff ℝ (⊤ : ℕ∞) projVec2 := by
    have : projVec2 = ⇑(ContinuousLinearMap.pi fun d : Fin 2 => coordCLM3 d.castSucc) := by
      ext z d; fin_cases d <;> rfl
    rw [this]; exact (ContinuousLinearMap.pi fun d : Fin 2 => coordCLM3 d.castSucc).contDiff
  have hhB_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => blockMetric2To3 q z i j) U₃ := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [blockMetric2To3]
    · exact (hq_cd 0 0).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact (hq_cd 0 1).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact contDiffOn_const
    · exact (hq_cd 1 0).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact (hq_cd 1 1).comp hpr_cd.contDiffOn (fun _ hz => hz)
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hhB_det : ∀ z ∈ U₃, (blockMetric2To3 q z).det ≠ 0 := by
    intro z hz
    dsimp [blockMetric2To3]
    rw [(blockMetric2To3_det_and_inv (hq_det (projVec2 z) hz)).1]
    exact isUnit_iff_ne_zero.mp (hq_det (projVec2 z) hz)
  have hchr3 := contDiffOn_christoffel3 hU₃ hhB_cd hhB_det c.castSucc a.castSucc b.castSucc
  let lift0 : Vec2 → Vec3 := fun p => splitVec3 p 0
  have hlift0_cd : ContDiff ℝ (⊤ : ℕ∞) lift0 := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff
    · exact contDiff_const
  have hmaps : MapsTo lift0 U₂ U₃ := by
    intro p hp; show projVec2 (splitVec3 p 0) ∈ U₂; rwa [projVec2_splitVec3]
  refine (hchr3.comp hlift0_cd.contDiffOn hmaps).congr fun p hp => ?_
  have hEq := (christoffel3_blockMetric2To3 hU₂ hq_cd hq_det (z := lift0 p) (hmaps hp)).2 c a b
  dsimp [lift0] at hEq ⊢
  rw [projVec2_splitVec3] at hEq
  exact hEq.symm

/-- Uniform `(s, m)`-Lipschitz bound for `optGraphGeodRHS q_opt y s m` on a compact box
`[-r, r] × [-r, r] × [-M, M]` inside `U₂ × ℝ`. -/
private lemma optGraphGeodRHS_lip_sm_on_box
    {U₂ : Set Vec2} (hU₂ : IsOpen U₂)
    {q_opt : Sym2Field2}
    (hq_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂)
    (hq_det : ∀ p ∈ U₂, IsUnit (q_opt p).det)
    {r M : ℝ} (hr_pos : 0 < r) (hM_pos : 0 < M)
    (hbox_sub : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r) r, (![y, s] : Vec2) ∈ U₂) :
    ∃ L_RHS : ℝ, 1 ≤ L_RHS ∧
      ∀ y ∈ Icc (-r) r, ∀ s₁ ∈ Icc (-r) r, ∀ s₂ ∈ Icc (-r) r,
        ∀ m₁ ∈ Icc (-M) M, ∀ m₂ ∈ Icc (-M) M,
          |optGraphGeodRHS q_opt y s₂ m₂ - optGraphGeodRHS q_opt y s₁ m₁| ≤
            L_RHS * (|s₂ - s₁| + |m₂ - m₁|) := by
  let U₃ : Set Vec3 := {z : Vec3 | projVec2 z ∈ U₂}
  have hU₃ : IsOpen U₃ := hU₂.preimage continuous_projVec2
  have hpr_cd : ContDiff ℝ (⊤ : ℕ∞) projVec2 := by
    have : projVec2 = ⇑(ContinuousLinearMap.pi fun d : Fin 2 => coordCLM3 d.castSucc) := by
      ext z d; fin_cases d <;> rfl
    rw [this]; exact (ContinuousLinearMap.pi fun d : Fin 2 => coordCLM3 d.castSucc).contDiff
  let F_rhs : Vec3 → ℝ := fun z => optGraphGeodRHS q_opt (z 0) (z 1) (z 2)
  have hΓ_cd : ∀ c a b : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => christoffel2 q_opt (projVec2 z) c a b) U₃ :=
    fun c a b => (contDiffOn_christoffel2 hU₂ hq_cd hq_det c a b).comp
      hpr_cd.contDiffOn (fun _ hz => hz)
  have hm_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 2) U₃ := (coordCLM3 2).contDiff.contDiffOn
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_rhs U₃ := by
    have hfn : F_rhs = fun z : Vec3 =>
        (-christoffel2 q_opt (projVec2 z) 1 0 0) +
        (christoffel2 q_opt (projVec2 z) 0 0 0 - 2 * christoffel2 q_opt (projVec2 z) 1 0 1) * z 2 +
        (2 * christoffel2 q_opt (projVec2 z) 0 0 1 - christoffel2 q_opt (projVec2 z) 1 1 1) *
          (z 2) ^ 2 +
        christoffel2 q_opt (projVec2 z) 0 1 1 * (z 2) ^ 3 := by
      ext z
      have hp : (![z 0, z 1] : Vec2) = projVec2 z := by ext d; fin_cases d <;> rfl
      dsimp [F_rhs, optGraphGeodRHS]; rw [hp]
    rw [hfn]
    exact ((((hΓ_cd 1 0 0).neg).add
      (((hΓ_cd 0 0 0).sub (contDiffOn_const.mul (hΓ_cd 1 0 1))).mul hm_cd)).add
      ((((contDiffOn_const.mul (hΓ_cd 0 0 1)).sub (hΓ_cd 1 1 1))).mul (hm_cd.pow 2))).add
      ((hΓ_cd 0 1 1).mul (hm_cd.pow 3))
  let K₃ : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Icc (-r) r ∧ z 1 ∈ Icc (-r) r ∧ z 2 ∈ Icc (-M) M}
  have hK₃_sub_U₃ : K₃ ⊆ U₃ := by
    intro z hz
    show projVec2 z ∈ U₂
    have hp : projVec2 z = ![z 0, z 1] := by ext d; fin_cases d <;> rfl
    rw [hp]; exact hbox_sub (z 0) hz.1 (z 1) hz.2.1
  let R_box : ℝ := max r M
  have hR_pos : 0 < R_box := lt_max_of_lt_left hr_pos
  have hK₃_closed : IsClosed K₃ :=
    (isClosed_Icc.preimage (continuous_apply 0)).inter
      ((isClosed_Icc.preimage (continuous_apply 1)).inter
        (isClosed_Icc.preimage (continuous_apply 2)))
  have hK₃_cpt : IsCompact K₃ := by
    refine (isCompact_closedBall (0 : Vec3) R_box).of_isClosed_subset hK₃_closed ?_
    intro z hz
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
    intro i; fin_cases i
    · rw [Real.norm_eq_abs]; exact (abs_le.mpr hz.1).trans (le_max_left r M)
    · rw [Real.norm_eq_abs]; exact (abs_le.mpr hz.2.1).trans (le_max_left r M)
    · rw [Real.norm_eq_abs]; exact (abs_le.mpr hz.2.2).trans (le_max_right r M)
  have h0_K₃ : (0 : Vec3) ∈ K₃ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.zero_apply]
    · exact ⟨by linarith only [hr_pos], hr_pos.le⟩
    · exact ⟨by linarith only [hr_pos], hr_pos.le⟩
    · exact ⟨by linarith only [hM_pos], hM_pos.le⟩
  have hp1_cont : ContinuousOn (fun z => |pderiv3 1 F_rhs z|) K₃ :=
    continuous_abs.comp_continuousOn
      ((contDiffOn_pderiv3_top 1 hU₃ hF_cd).continuousOn.mono hK₃_sub_U₃)
  have hp2_cont : ContinuousOn (fun z => |pderiv3 2 F_rhs z|) K₃ :=
    continuous_abs.comp_continuousOn
      ((contDiffOn_pderiv3_top 2 hU₃ hF_cd).continuousOn.mono hK₃_sub_U₃)
  obtain ⟨z₁, _, hz₁_max⟩ := hK₃_cpt.exists_isMaxOn ⟨0, h0_K₃⟩ hp1_cont
  obtain ⟨z₂, _, hz₂_max⟩ := hK₃_cpt.exists_isMaxOn ⟨0, h0_K₃⟩ hp2_cont
  let L_RHS : ℝ := max 1 (max |pderiv3 1 F_rhs z₁| |pderiv3 2 F_rhs z₂|)
  refine ⟨L_RHS, le_max_left _ _, ?_⟩
  intro y hy s₁ hs₁ s₂ hs₂ m₁ hm₁ m₂ hm₂
  let γ : ℝ → Vec3 := fun t => ![y, s₁ + t * (s₂ - s₁), m₁ + t * (m₂ - m₁)]
  let v : Vec3 := ![0, s₂ - s₁, m₂ - m₁]
  have hγ_K₃ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K₃ := by
    intro t ht
    refine ⟨hy, ?_, ?_⟩
    · dsimp [γ]
      have h1 : s₁ + t * (s₂ - s₁) = (1 - t) * s₁ + t * s₂ := by ring
      rw [h1]
      exact (convex_Icc (-r) r) hs₁ hs₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    · dsimp [γ]
      have h1 : m₁ + t * (m₂ - m₁) = (1 - t) * m₁ + t * m₂ := by ring
      rw [h1]
      exact (convex_Icc (-M) M) hm₁ hm₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => F_rhs (γ τ)) (dirDeriv3 F_rhs (γ t) v) t := by
    intro t ht
    have hF_d : DifferentiableAt ℝ F_rhs (γ t) :=
      ((hF_cd.contDiffAt (hU₃.mem_nhds (hK₃_sub_U₃ (hγ_K₃ t ht)))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc : ∀ i : Fin 3, HasDerivAt (fun τ => γ τ i) (v i) t := by
      intro i; fin_cases i
      · exact hasDerivAt_const t y
      · dsimp [γ, v]
        exact (((hasDerivAt_id t).mul_const (s₂ - s₁)).const_add s₁).congr_deriv (by ring)
      · dsimp [γ, v]
        exact (((hasDerivAt_id t).mul_const (m₂ - m₁)).const_add m₁).congr_deriv (by ring)
    exact hasDerivAt_comp_vec3 hF_d hc
  have hdd_le : ∀ t ∈ Icc (0 : ℝ) 1,
      |dirDeriv3 F_rhs (γ t) v| ≤ L_RHS * (|s₂ - s₁| + |m₂ - m₁|) := by
    intro t ht
    have h1 : |pderiv3 1 F_rhs (γ t)| ≤ L_RHS :=
      (hz₁_max (hγ_K₃ t ht)).trans ((le_max_left _ _).trans (le_max_right 1 _))
    have h2 : |pderiv3 2 F_rhs (γ t)| ≤ L_RHS :=
      (hz₂_max (hγ_K₃ t ht)).trans ((le_max_right _ _).trans (le_max_right 1 _))
    have hexp : dirDeriv3 F_rhs (γ t) v =
        (s₂ - s₁) * pderiv3 1 F_rhs (γ t) + (m₂ - m₁) * pderiv3 2 F_rhs (γ t) := by
      unfold dirDeriv3; simp [v, Fin.sum_univ_three]
    rw [hexp]
    calc
      |(s₂ - s₁) * pderiv3 1 F_rhs (γ t) + (m₂ - m₁) * pderiv3 2 F_rhs (γ t)|
          ≤ |(s₂ - s₁) * pderiv3 1 F_rhs (γ t)| + |(m₂ - m₁) * pderiv3 2 F_rhs (γ t)| :=
            abs_add_le _ _
      _ = |s₂ - s₁| * |pderiv3 1 F_rhs (γ t)| + |m₂ - m₁| * |pderiv3 2 F_rhs (γ t)| := by
            rw [abs_mul, abs_mul]
      _ ≤ |s₂ - s₁| * L_RHS + |m₂ - m₁| * L_RHS :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = L_RHS * (|s₂ - s₁| + |m₂ - m₁|) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => F_rhs (γ τ)) (f' := fun τ => dirDeriv3 F_rhs (γ τ) v)
    (C := L_RHS * (|s₂ - s₁| + |m₂ - m₁|))
    (fun t ht => (hγ_hd t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hdd_le t ht)
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : F_rhs (γ 0) = optGraphGeodRHS q_opt y s₁ m₁ := by
    dsimp [F_rhs, γ]; simp
  have hγ1 : F_rhs (γ 1) = optGraphGeodRHS q_opt y s₂ m₂ := by
    dsimp [F_rhs, γ]; simp
  rw [hγ0, hγ1] at hmvt
  simpa [Real.norm_eq_abs] using hmvt

/-- Smooth 1D inverse function theorem on an open interval `Ioo a b` where `f' > 0`. -/
private lemma exists_smooth_1d_inverse_on_Ioo
    {a b : ℝ} (ha0 : a < 0) (h1b : 1 < b)
    {f df : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b))
    (hf_hd : ∀ u ∈ Ioo a b, HasDerivAt f (df u) u)
    (hdf_pos : ∀ u ∈ Ioo a b, 0 < df u) :
    let I_y : Set ℝ := f '' Ioo a b
    let u_inv : ℝ → ℝ := Function.invFunOn f (Ioo a b)
    IsOpen I_y ∧
    Icc (f 0) (f 1) ⊆ I_y ∧
    MapsTo u_inv I_y (Ioo a b) ∧
    (∀ u ∈ Ioo a b, u_inv (f u) = u) ∧
    (∀ y ∈ I_y, f (u_inv y) = y) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) u_inv I_y ∧
    (∀ y ∈ I_y, HasDerivAt u_inv ((df (u_inv y))⁻¹) y) := by
  intro I_y u_inv
  have hf_mono : StrictMonoOn f (Ioo a b) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hsub : Icc u₁ u₂ ⊆ Ioo a b := fun u hu =>
      ⟨lt_of_lt_of_le hu₁.1 hu.1, lt_of_le_of_lt hu.2 hu₂.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df hlt
      (hf_cd.continuousOn.mono hsub)
      (fun u hu => hf_hd u (hsub ⟨le_of_lt hu.1, le_of_lt hu.2⟩))
    have hξ_pos : 0 < df ξ := hdf_pos ξ (hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩)
    have hpos_diff : 0 < u₂ - u₁ := sub_pos.mpr hlt
    have hdiv := (lt_div_iff₀ hpos_diff).mp (by rwa [← hslope])
    linarith only [hdiv]
  have hinj : InjOn f (Ioo a b) := hf_mono.injOn
  have hmaps_inv : MapsTo u_inv I_y (Ioo a b) := fun _ hy => Function.invFunOn_mem hy
  have hleft : ∀ u ∈ Ioo a b, u_inv (f u) = u := fun u hu => hinj.leftInvOn_invFunOn hu
  have hright : ∀ y ∈ I_y, f (u_inv y) = y := fun _ hy => Function.invFunOn_eq hy
  -- Local `OpenPartialHomeomorph` around every `u ∈ Ioo a b`
  have hloc : ∀ u ∈ Ioo a b,
      ∃ V_y : Set ℝ, IsOpen V_y ∧ f u ∈ V_y ∧ V_y ⊆ I_y ∧
        ContDiffAt ℝ (⊤ : ℕ∞) u_inv (f u) := by
    intro u hu
    let f'_eq : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (df u) (ne_of_gt (hdf_pos u hu)))
    have hf' : HasFDerivAt f (f'_eq : ℝ →L[ℝ] ℝ) u := by
      refine (hf_hd u hu).hasFDerivAt.congr_fderiv ?_
      ext1; simp [f'_eq, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) f u := hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hu)
    let e := hcd_at.toOpenPartialHomeomorph f hf' (by simp)
    have he_coe : (e : ℝ → ℝ) = f := hcd_at.toOpenPartialHomeomorph_coe hf' (by simp)
    have hu_src : u ∈ e.source := hcd_at.mem_toOpenPartialHomeomorph_source hf' (by simp)
    have hfu_tgt : f u ∈ e.target := hcd_at.image_mem_toOpenPartialHomeomorph_target hf' (by simp)
    let V_y : Set ℝ := e.target ∩ e.symm ⁻¹' (e.source ∩ Ioo a b)
    have hVy_open : IsOpen V_y :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter isOpen_Ioo)
    have hfu_Vy : f u ∈ V_y := by
      refine ⟨hfu_tgt, ?_⟩
      change e.symm (f u) ∈ e.source ∩ Ioo a b
      have hsym : e.symm (f u) = u := by rw [← he_coe]; exact e.left_inv hu_src
      rw [hsym]; exact ⟨hu_src, hu⟩
    have hVy_sub : V_y ⊆ I_y := by
      intro y hy
      refine ⟨e.symm y, hy.2.2, ?_⟩
      rw [← he_coe]; exact e.right_inv hy.1
    have hev : u_inv =ᶠ[𝓝 (f u)] e.symm := by
      filter_upwards [hVy_open.mem_nhds hfu_Vy] with y hy
      have hy_Iy : y ∈ I_y := hVy_sub hy
      have h1 : f (u_inv y) = y := hright y hy_Iy
      have h2 : f (e.symm y) = y := by rw [← he_coe]; exact e.right_inv hy.1
      exact hinj (hmaps_inv hy_Iy) hy.2.2 (h1.trans h2.symm)
    have hloc_cd : ContDiffAt ℝ (⊤ : ℕ∞) e.symm (f u) :=
      hcd_at.to_localInverse hf' (by simp)
    exact ⟨V_y, hVy_open, hfu_Vy, hVy_sub, hloc_cd.congr_of_eventuallyEq hev⟩
  have hIy_open : IsOpen I_y := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨V_y, hVy_open, hfu_Vy, hVy_sub, _⟩ := hloc u hu
    exact ⟨V_y, hVy_sub, hVy_open, hfu_Vy⟩
  have hIcc_sub : Icc (f 0) (f 1) ⊆ I_y := by
    have h0_mem : (0 : ℝ) ∈ Ioo a b := ⟨ha0, lt_trans zero_lt_one h1b⟩
    have h1_mem : (1 : ℝ) ∈ Ioo a b := ⟨lt_trans ha0 zero_lt_one, h1b⟩
    have hsub01 : Icc (0 : ℝ) 1 ⊆ Ioo a b := fun u hu =>
      ⟨lt_of_lt_of_le ha0 hu.1, lt_of_le_of_lt hu.2 h1b⟩
    intro y hy
    obtain ⟨u, hu01, rfl⟩ :=
      intermediate_value_Icc zero_le_one (hf_cd.continuousOn.mono hsub01) hy
    exact ⟨u, hsub01 hu01, rfl⟩
  have hu_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) u_inv I_y := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨_, _, _, _, hcd⟩ := hloc u hu
    exact hcd.contDiffWithinAt
  have hu_inv_hd : ∀ y ∈ I_y, HasDerivAt u_inv ((df (u_inv y))⁻¹) y := by
    intro y hy
    have hu : u_inv y ∈ Ioo a b := hmaps_inv hy
    have hcont : ContinuousAt u_inv y :=
      (hu_inv_cd.contDiffAt (hIy_open.mem_nhds hy)).continuousAt
    have hev_r : (fun w => f (u_inv w)) =ᶠ[𝓝 y] id := by
      filter_upwards [hIy_open.mem_nhds hy] with w hw
      exact hright w hw
    exact HasDerivAt.of_local_left_inverse hcont (hf_hd (u_inv y) hu)
      (ne_of_gt (hdf_pos (u_inv y) hu)) hev_r
  exact ⟨hIy_open, hIcc_sub, hmaps_inv, hleft, hright, hu_inv_cd, hu_inv_hd⟩

/-- Second-derivative ODE identity `g_chord''(y) = optGraphGeodRHS q_opt y (g_chord y) (g_chord' y)`
for any `q_opt`-geodesic `c` reparameterized as a graph `s = g_chord(y)` via `c(u_inv(y)) 0 = y`. -/
private lemma opt_geod_graph_second_deriv_eq
    {U₂ : Set Vec2} (hU₂ : IsOpen U₂)
    {q_opt : Sym2Field2}
    (hq_symm : ∀ p ∈ U₂, (q_opt p).IsSymm)
    {a b : ℝ} {c vc ac : ℝ → Vec2}
    (hc_cd : ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo a b))
    (hc_U₂ : ∀ u ∈ Ioo a b, c u ∈ U₂)
    (hc_hd : ∀ u ∈ Ioo a b, ∀ d : Fin 2, HasDerivAt (fun r => c r d) (vc u d) u)
    (hvc_hd : ∀ u ∈ Ioo a b, ∀ d : Fin 2, HasDerivAt (fun r => vc r d) (ac u d) u)
    (hc_geod : ∀ u ∈ Ioo a b, ∀ d : Fin 2,
      ac u d + ∑ e : Fin 2, ∑ f : Fin 2,
        christoffel2 q_opt (c u) d e f * vc u e * vc u f = 0)
    (hvc0_pos : ∀ u ∈ Ioo a b, 0 < vc u 0)
    {I_y : Set ℝ} (hIy_open : IsOpen I_y)
    {u_inv : ℝ → ℝ}
    (hmaps_inv : MapsTo u_inv I_y (Ioo a b))
    (hright : ∀ y ∈ I_y, c (u_inv y) 0 = y)
    (hu_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) u_inv I_y)
    (hu_inv_hd : ∀ y ∈ I_y, HasDerivAt u_inv ((vc (u_inv y) 0)⁻¹) y) :
    let g_chord : ℝ → ℝ := fun y => c (u_inv y) 1
    ContDiffOn ℝ (⊤ : ℕ∞) g_chord I_y ∧
    (∀ y ∈ I_y, HasDerivAt g_chord (vc (u_inv y) 1 / vc (u_inv y) 0) y) ∧
    (∀ y ∈ I_y, deriv g_chord y = vc (u_inv y) 1 / vc (u_inv y) 0) ∧
    (∀ y ∈ I_y,
      deriv (deriv g_chord) y =
        optGraphGeodRHS q_opt y (g_chord y) (deriv g_chord y)) := by
  intro g_chord
  have hc1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => c u 1) (Ioo a b) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).comp_contDiffOn hc_cd
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_chord I_y := hc1_cd.comp hu_inv_cd hmaps_inv
  have hg_hd : ∀ y ∈ I_y, HasDerivAt g_chord (vc (u_inv y) 1 / vc (u_inv y) 0) y := by
    intro y hy
    have hu : u_inv y ∈ Ioo a b := hmaps_inv hy
    refine ((hc_hd (u_inv y) hu 1).comp y (hu_inv_hd y hy)).congr_deriv ?_
    ring
  have hdg : ∀ y ∈ I_y, deriv g_chord y = vc (u_inv y) 1 / vc (u_inv y) 0 :=
    fun y hy => (hg_hd y hy).deriv
  refine ⟨hg_cd, hg_hd, hdg, ?_⟩
  intro y hy
  let u := u_inv y
  have hu : u ∈ Ioo a b := hmaps_inv hy
  have hv0_ne : vc u 0 ≠ 0 := ne_of_gt (hvc0_pos u hu)
  have hev_dg : deriv g_chord =ᶠ[𝓝 y] fun w => vc (u_inv w) 1 / vc (u_inv w) 0 := by
    filter_upwards [hIy_open.mem_nhds hy] with w hw
    exact hdg w hw
  have hd_num : HasDerivAt (fun w => vc (u_inv w) 1) (ac u 1 * (vc u 0)⁻¹) y :=
    (hvc_hd u hu 1).comp y (hu_inv_hd y hy)
  have hd_den : HasDerivAt (fun w => vc (u_inv w) 0) (ac u 0 * (vc u 0)⁻¹) y :=
    (hvc_hd u hu 0).comp y (hu_inv_hd y hy)
  have hd_quot : HasDerivAt (fun w => vc (u_inv w) 1 / vc (u_inv w) 0)
      ((ac u 1 * (vc u 0)⁻¹ * vc u 0 - vc u 1 * (ac u 0 * (vc u 0)⁻¹)) / (vc u 0) ^ 2) y :=
    hd_num.div hd_den hv0_ne
  rw [(hd_quot.congr_of_eventuallyEq hev_dg).deriv]
  have hc_pt : c u = ![y, g_chord y] := by
    ext d; fin_cases d
    · exact hright y hy
    · rfl
  have hΓ_sym : ∀ d : Fin 2,
      christoffel2 q_opt (c u) d 1 0 = christoffel2 q_opt (c u) d 0 1 := by
    intro d
    have hp2_qsym : ∀ e : Fin 2,
        pderiv2 e (fun p => q_opt p 1 0) (c u) = pderiv2 e (fun p => q_opt p 0 1) (c u) := by
      intro e
      have hev : (fun p => q_opt p 1 0) =ᶠ[𝓝 (c u)] fun p => q_opt p 0 1 := by
        filter_upwards [hU₂.mem_nhds (hc_U₂ u hu)] with p hp
        have := congr_fun (congr_fun (hq_symm p hp) 0) 1
        simpa [Matrix.transpose_apply] using this
      unfold pderiv2; rw [hev.fderiv_eq]
    unfold christoffel2; simp only [hp2_qsym, Fin.sum_univ_two]; ring
  have hg0 := hc_geod u hu 0
  have hg1 := hc_geod u hu 1
  simp only [Fin.sum_univ_two, hΓ_sym 0, hΓ_sym 1] at hg0 hg1
  have hac0 : ac u 0 =
      -(christoffel2 q_opt (c u) 0 0 0 * vc u 0 * vc u 0 +
        2 * christoffel2 q_opt (c u) 0 0 1 * vc u 0 * vc u 1 +
        christoffel2 q_opt (c u) 0 1 1 * vc u 1 * vc u 1) := by linarith only [hg0]
  have hac1 : ac u 1 =
      -(christoffel2 q_opt (c u) 1 0 0 * vc u 0 * vc u 0 +
        2 * christoffel2 q_opt (c u) 1 0 1 * vc u 0 * vc u 1 +
        christoffel2 q_opt (c u) 1 1 1 * vc u 1 * vc u 1) := by linarith only [hg1]
  rw [hdg y hy]
  change ((ac u 1 * (vc u 0)⁻¹ * vc u 0 - vc u 1 * (ac u 0 * (vc u 0)⁻¹)) / (vc u 0) ^ 2) =
    optGraphGeodRHS q_opt y (g_chord y) (vc u 1 / vc u 0)
  unfold optGraphGeodRHS
  rw [← hc_pt, hac0, hac1]
  field_simp [hv0_ne]
  ring

/-- **Short `q_opt`-Geodesic Chord Graph Construction**:
around `0 ∈ U₂`, for any Lipschitz function `v_S` (`v_S 0 = 0`) whose epigraph `{s ≥ v_S(y)}` is
short `q_opt`-geodesically convex (`hconv_geod`) and any prescribed upper bound `0 < δ_max`, there
exists `δ ∈ (0, min δ_max r_y)` such that the short `q_opt`-geodesic chord `c` joining
`![-δ, v_S (-δ)]` to `![δ, v_S δ]` reparameterizes via `u_inv : I_y → (-1/4, 5/4)` as a `C^∞`
graph `g_chord : I_y → ℝ` (`[-δ, δ] ⊆ I_y`) satisfying `g_chord (±δ) = v_S (±δ)`,
`v_S ≤ g_chord` on `[-δ, δ]`, `|g_chord'| ≤ 2 K_lip + 1`, and
`g_chord''(y) = optGraphGeodRHS q_opt y (g_chord y) (g_chord' y)`. -/
private lemma exists_q_opt_geodesic_chord_graph
    {U₂ : Set Vec2} (hU₂ : IsOpen U₂) (h0_U₂ : (0 : Vec2) ∈ U₂)
    {q_opt : Sym2Field2}
    (hq_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂)
    (hq_symm : ∀ p ∈ U₂, (q_opt p).IsSymm)
    (hq_det : ∀ p ∈ U₂, IsUnit (q_opt p).det)
    (hq_posDef : ∀ p ∈ U₂, ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u)
    {r_y r_conv K_lip : ℝ}
    (hr_y_pos : 0 < r_y) (hr_conv_pos : 0 < r_conv)
    (hK_pos : 0 < K_lip)
    {v_S : ℝ → ℝ} (hv_S_0 : v_S 0 = 0)
    (hv_S_lip : ∀ y₁ ∈ Ioo (-r_y) r_y, ∀ y₂ ∈ Ioo (-r_y) r_y,
      |v_S y₂ - v_S y₁| ≤ K_lip * |y₂ - y₁|)
    (hconv_geod : ∀ (c vc ac : ℝ → Vec2),
      ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ euclidBall2 0 r_conv) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => c r a) (vc u a) u) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => vc r a) (ac u a) u) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
        ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
          christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), euclidNorm2 (vc u) ≤ 4 * r_conv) →
      v_S (c 0 0) ≤ c 0 1 →
      v_S (c 1 0) ≤ c 1 1 →
      ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1)
    {δ_max : ℝ} (hδ_max_pos : 0 < δ_max) :
    ∃ (δ : ℝ) (c vc ac : ℝ → Vec2) (I_y : Set ℝ) (u_inv g_chord : ℝ → ℝ),
      0 < δ ∧ δ < δ_max ∧ δ < r_y ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ euclidBall2 0 r_conv) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => c r a) (vc u a) u) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => vc r a) (ac u a) u) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
        ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
          christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
        quadForm2 (q_opt (c u)) (vc u) = quadForm2 (q_opt (c 0)) (vc 0)) ∧
      0 < quadForm2 (q_opt (c 0)) (vc 0) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), δ ≤ vc u 0) ∧
      IsOpen I_y ∧ Icc (-δ) δ ⊆ I_y ∧
      MapsTo u_inv I_y (Ioo (-1 / 4 : ℝ) (5 / 4)) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), u_inv (c u 0) = u) ∧
      (∀ y ∈ I_y, c (u_inv y) = ![y, g_chord y]) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) u_inv I_y ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g_chord I_y ∧
      g_chord (-δ) = v_S (-δ) ∧ g_chord δ = v_S δ ∧
      (∀ y ∈ Icc (-δ) δ, v_S y ≤ g_chord y) ∧
      (∀ y ∈ I_y, |deriv g_chord y| ≤ 2 * K_lip + 1) ∧
      (∀ y ∈ I_y,
        deriv (deriv g_chord) y =
          optGraphGeodRHS q_opt y (g_chord y) (deriv g_chord y)) := by
  obtain ⟨r_bvp, C_bvp, c_bvp, vc_bvp, ac_bvp, hr_bvp_pos, hC_bvp_ge1, hcl2_sub, _, hBVP⟩ :=
    exists_short_metric2_geodesic_bvp hU₂ h0_U₂ hq_cd hq_symm hq_det
  let K₁ : ℝ := 1 + K_lip
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; linarith only [hK_pos]
  let δ : ℝ :=
    (1 / 2 : ℝ) *
      min (min δ_max r_y)
        (min (r_bvp / K₁) (min (r_conv / (8 * K₁)) (1 / (4 * C_bvp * K₁ ^ 2))))
  have hmin_pos :
      0 < min (min δ_max r_y)
        (min (r_bvp / K₁) (min (r_conv / (8 * K₁)) (1 / (4 * C_bvp * K₁ ^ 2)))) :=
    lt_min (lt_min hδ_max_pos hr_y_pos)
      (lt_min (div_pos hr_bvp_pos hK₁_pos)
        (lt_min (div_pos hr_conv_pos (by positivity))
          (div_pos zero_lt_one (by positivity))))
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hmin_pos]
  have hδ_lt_min :
      δ < min (min δ_max r_y)
        (min (r_bvp / K₁) (min (r_conv / (8 * K₁)) (1 / (4 * C_bvp * K₁ ^ 2)))) := by
    dsimp [δ]; linarith only [hmin_pos]
  have hδ_lt_max : δ < δ_max :=
    lt_of_lt_of_le hδ_lt_min ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt_ry : δ < r_y :=
    lt_of_lt_of_le hδ_lt_min ((min_le_left _ _).trans (min_le_right _ _))
  have hK₁δ_lt_rbvp : K₁ * δ < r_bvp := by
    have h1 : δ < r_bvp / K₁ :=
      lt_of_lt_of_le hδ_lt_min ((min_le_right _ _).trans (min_le_left _ _))
    have := (lt_div_iff₀ hK₁_pos).mp h1
    linarith only [this]
  have h8K₁δ_lt_rconv : 8 * K₁ * δ < r_conv := by
    have h1 : δ < r_conv / (8 * K₁) :=
      lt_of_lt_of_le hδ_lt_min
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h8_pos : 0 < 8 * K₁ := by positivity
    have := (lt_div_iff₀ h8_pos).mp h1
    linarith only [this]
  have h4C_δ_le1 : 4 * C_bvp * K₁ ^ 2 * δ ≤ 1 := by
    have h1 : δ < 1 / (4 * C_bvp * K₁ ^ 2) :=
      lt_of_lt_of_le hδ_lt_min
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hden_pos : 0 < 4 * C_bvp * K₁ ^ 2 := by positivity
    exact le_of_lt (by simpa [mul_comm] using (lt_div_iff₀ hden_pos).mp h1)
  have h0_ry : (0 : ℝ) ∈ Ioo (-r_y) r_y := ⟨by linarith only [hr_y_pos], hr_y_pos⟩
  have hmδ_ry : -δ ∈ Ioo (-r_y) r_y :=
    ⟨by linarith only [hδ_lt_ry], by linarith only [hδ_pos, hr_y_pos]⟩
  have hpδ_ry : δ ∈ Ioo (-r_y) r_y :=
    ⟨by linarith only [hδ_pos, hr_y_pos], hδ_lt_ry⟩
  have hv_mδ : |v_S (-δ)| ≤ K_lip * δ := by
    have h := hv_S_lip 0 h0_ry (-δ) hmδ_ry
    rw [hv_S_0, sub_zero, sub_zero, abs_neg, abs_of_pos hδ_pos] at h
    exact h
  have hv_pδ : |v_S δ| ≤ K_lip * δ := by
    have h := hv_S_lip 0 h0_ry δ hpδ_ry
    rw [hv_S_0, sub_zero, sub_zero, abs_of_pos hδ_pos] at h
    exact h
  have hv_diff : |v_S δ - v_S (-δ)| ≤ 2 * K_lip * δ := by
    have h := hv_S_lip (-δ) hmδ_ry δ hpδ_ry
    have h2 : |δ - -δ| = 2 * δ := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith only [hδ_pos])]
    rw [h2] at h; linarith only [h]
  let p_m : Vec2 := ![-δ, v_S (-δ)]
  let p_p : Vec2 := ![δ, v_S δ]
  have hp_m_ball : p_m ∈ euclidBall2 0 r_bvp := by
    refine ⟨hr_bvp_pos, ?_⟩
    change euclidSqFin 2 (p_m - 0) < r_bvp ^ 2
    rw [sub_zero]
    have hsq : (v_S (-δ)) ^ 2 ≤ (K_lip * δ) ^ 2 := by
      rw [← sq_abs (v_S (-δ))]
      exact sq_le_sq' (by linarith only [abs_nonneg (v_S (-δ)), mul_pos hK_pos hδ_pos]) hv_mδ
    have hexp : euclidSqFin 2 p_m = δ ^ 2 + (v_S (-δ)) ^ 2 := by
      unfold euclidSqFin; simp [p_m, Fin.sum_univ_two]
    have hle : δ ^ 2 + (K_lip * δ) ^ 2 ≤ (K₁ * δ) ^ 2 := by
      dsimp [K₁]
      have hnn : 0 ≤ 2 * K_lip * δ ^ 2 := by positivity
      linarith only [hnn]
    have hlt_sq : (K₁ * δ) ^ 2 < r_bvp ^ 2 :=
      sq_lt_sq' (by linarith only [mul_pos hK₁_pos hδ_pos, hr_bvp_pos]) hK₁δ_lt_rbvp
    linarith only [hexp, hsq, hle, hlt_sq]
  have hp_p_ball : p_p ∈ euclidBall2 0 r_bvp := by
    refine ⟨hr_bvp_pos, ?_⟩
    change euclidSqFin 2 (p_p - 0) < r_bvp ^ 2
    rw [sub_zero]
    have hsq : (v_S δ) ^ 2 ≤ (K_lip * δ) ^ 2 := by
      rw [← sq_abs (v_S δ)]
      exact sq_le_sq' (by linarith only [abs_nonneg (v_S δ), mul_pos hK_pos hδ_pos]) hv_pδ
    have hexp : euclidSqFin 2 p_p = δ ^ 2 + (v_S δ) ^ 2 := by
      unfold euclidSqFin; simp [p_p, Fin.sum_univ_two]
    have hle : δ ^ 2 + (K_lip * δ) ^ 2 ≤ (K₁ * δ) ^ 2 := by
      dsimp [K₁]
      have hnn : 0 ≤ 2 * K_lip * δ ^ 2 := by positivity
      linarith only [hnn]
    have hlt_sq : (K₁ * δ) ^ 2 < r_bvp ^ 2 :=
      sq_lt_sq' (by linarith only [mul_pos hK₁_pos hδ_pos, hr_bvp_pos]) hK₁δ_lt_rbvp
    linarith only [hexp, hsq, hle, hlt_sq]
  obtain ⟨hc_cd, hc_in9, hc0, hc1, hc_hd, hvc_hd, hc_geod, hquad_eq, hvc_err, _, _⟩ :=
    hBVP p_m hp_m_ball p_p hp_p_ball
  let c : ℝ → Vec2 := c_bvp p_m p_p
  let vc : ℝ → Vec2 := vc_bvp p_m p_p
  let ac : ℝ → Vec2 := ac_bvp p_m p_p
  change c 0 = p_m at hc0
  change c 1 = p_p at hc1
  have hdiff_sq : euclidSqFin 2 (p_p - p_m) ≤ 4 * K₁ ^ 2 * δ ^ 2 := by
    have hsq : (v_S δ - v_S (-δ)) ^ 2 ≤ (2 * K_lip * δ) ^ 2 := by
      rw [← sq_abs (v_S δ - v_S (-δ))]
      exact sq_le_sq'
        (by linarith only [abs_nonneg (v_S δ - v_S (-δ)), mul_pos hK_pos hδ_pos]) hv_diff
    have hexp : euclidSqFin 2 (p_p - p_m) = (2 * δ) ^ 2 + (v_S δ - v_S (-δ)) ^ 2 := by
      unfold euclidSqFin; simp [p_p, p_m, Fin.sum_univ_two]; ring
    have hle : (2 * δ) ^ 2 + (2 * K_lip * δ) ^ 2 ≤ 4 * K₁ ^ 2 * δ ^ 2 := by
      dsimp [K₁]
      have hnn : 0 ≤ 8 * K_lip * δ ^ 2 := by positivity
      linarith only [hnn]
    linarith only [hexp, hsq, hle]
  have herr_le_δ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      euclidNorm2 (vc u - (p_p - p_m)) ≤ δ := by
    intro u hu
    have h1 := hvc_err u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have h2 : C_bvp * euclidSqFin 2 (p_p - p_m) ≤ C_bvp * (4 * K₁ ^ 2 * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff_sq (by linarith only [hC_bvp_ge1])
    have h3 : C_bvp * (4 * K₁ ^ 2 * δ ^ 2) = (4 * C_bvp * K₁ ^ 2 * δ) * δ := by ring
    have h4 : (4 * C_bvp * K₁ ^ 2 * δ) * δ ≤ 1 * δ :=
      mul_le_mul_of_nonneg_right h4C_δ_le1 hδ_pos.le
    linarith only [h1, h2, h3, h4]
  have hcoord_le_norm2 : ∀ (w : Vec2) (a : Fin 2), |w a| ≤ euclidNorm2 w := by
    intro w a
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun b : Fin 2 => (w b) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hvc0_bounds : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), δ ≤ vc u 0 ∧ vc u 0 ≤ 3 * δ := by
    intro u hu
    have h1 := (hcoord_le_norm2 (vc u - (p_p - p_m)) 0).trans (herr_le_δ u hu)
    have hsub : (vc u - (p_p - p_m)) 0 = vc u 0 - 2 * δ := by
      dsimp [p_p, p_m]; ring
    rw [hsub, abs_le] at h1
    exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
  have hvc1_abs : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), |vc u 1| ≤ (2 * K_lip + 1) * δ := by
    intro u hu
    have h1 := (hcoord_le_norm2 (vc u - (p_p - p_m)) 1).trans (herr_le_δ u hu)
    have hsub : vc u 1 = (vc u - (p_p - p_m)) 1 + (v_S δ - v_S (-δ)) := by
      dsimp [p_p, p_m]; ring
    rw [hsub]
    calc
      |(vc u - (p_p - p_m)) 1 + (v_S δ - v_S (-δ))|
          ≤ |(vc u - (p_p - p_m)) 1| + |v_S δ - v_S (-δ)| := abs_add_le _ _
      _ ≤ δ + 2 * K_lip * δ := add_le_add h1 hv_diff
      _ = (2 * K_lip + 1) * δ := by ring
  have hvc_norm_le : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), euclidNorm2 (vc u) ≤ 4 * r_conv := by
    intro u hu
    have h0 := hvc0_bounds u hu
    have h1 := hvc1_abs u hu
    have hsq0 : (vc u 0) ^ 2 ≤ (3 * δ) ^ 2 :=
      sq_le_sq' (by linarith only [h0.1, hδ_pos]) h0.2
    have hsq1 : (vc u 1) ^ 2 ≤ (3 * K₁ * δ) ^ 2 := by
      rw [← sq_abs (vc u 1)]
      have hle : (2 * K_lip + 1) * δ ≤ 3 * K₁ * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
        dsimp [K₁]; linarith only [hK_pos]
      exact sq_le_sq'
        (by linarith only [abs_nonneg (vc u 1), mul_pos hK₁_pos hδ_pos]) (h1.trans hle)
    have hsum : euclidSqFin 2 (vc u) ≤ (4 * r_conv) ^ 2 := by
      have hexp : euclidSqFin 2 (vc u) = (vc u 0) ^ 2 + (vc u 1) ^ 2 := by
        unfold euclidSqFin; simp [Fin.sum_univ_two]
      have h3K₁ : 3 * K₁ * δ < r_conv := by linarith only [h8K₁δ_lt_rconv, mul_pos hK₁_pos hδ_pos]
      have h3δ : 3 * δ < r_conv := by
        have : 3 * δ ≤ 3 * K₁ * δ := by
          have : (3 : ℝ) ≤ 3 * K₁ := by dsimp [K₁]; linarith only [hK_pos]
          have hm := mul_le_mul_of_nonneg_right this hδ_pos.le
          linarith only [hm]
        linarith only [this, h3K₁]
      have hs0 : (3 * δ) ^ 2 ≤ r_conv ^ 2 :=
        sq_le_sq' (by linarith only [hδ_pos, hr_conv_pos]) h3δ.le
      have hs1 : (3 * K₁ * δ) ^ 2 ≤ r_conv ^ 2 :=
        sq_le_sq' (by linarith only [mul_pos hK₁_pos hδ_pos, hr_conv_pos]) h3K₁.le
      have hr16 : 2 * r_conv ^ 2 ≤ (4 * r_conv) ^ 2 := by
        have hnn : 0 ≤ r_conv ^ 2 := sq_nonneg r_conv
        have hrew : (4 * r_conv) ^ 2 = 16 * r_conv ^ 2 := by ring
        linarith only [hnn, hrew]
      linarith only [hexp, hsq0, hsq1, hs0, hs1, hr16]
    rw [← Real.sqrt_sq (by linarith only [hr_conv_pos] : 0 ≤ 4 * r_conv)]
    exact Real.sqrt_le_sqrt hsum
  have hc_in_conv : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ euclidBall2 0 r_conv := by
    intro u hu
    refine ⟨hr_conv_pos, ?_⟩
    change euclidSqFin 2 (c u - 0) < r_conv ^ 2
    rw [sub_zero]
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := by norm_num
    have hsub_seg : uIcc 0 u ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) := fun r hr =>
      ⟨lt_of_lt_of_le (lt_min h0_mem.1 hu.1) hr.1,
       lt_of_le_of_lt hr.2 (max_lt h0_mem.2 hu.2)⟩
    have hu_abs : |u| ≤ 5 / 4 := abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have hmvt0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => c r 0) (f' := fun r => vc r 0) (C := 3 * δ)
      (fun r hr => (hc_hd r (hsub_seg hr) 0).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hδ_pos (hvc0_bounds r (hsub_seg hr)).1)]
        exact (hvc0_bounds r (hsub_seg hr)).2)
      (convex_uIcc 0 u) left_mem_uIcc right_mem_uIcc
    have hmvt1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => c r 1) (f' := fun r => vc r 1) (C := (2 * K_lip + 1) * δ)
      (fun r hr => (hc_hd r (hsub_seg hr) 1).hasDerivWithinAt)
      (fun r hr => by rw [Real.norm_eq_abs]; exact hvc1_abs r (hsub_seg hr))
      (convex_uIcc 0 u) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs, sub_zero] at hmvt0 hmvt1
    have hc0_abs : |c u 0| ≤ 5 * δ := by
      have h1 : |c u 0| ≤ |c 0 0| + |c u 0 - c 0 0| := by
        simpa using abs_add_le (c 0 0) (c u 0 - c 0 0)
      have h2 : |c 0 0| = δ := by rw [hc0]; dsimp [p_m]; rw [abs_neg, abs_of_pos hδ_pos]
      have h3 : 3 * δ * |u| ≤ 4 * δ := by
        have hm := mul_le_mul_of_nonneg_left hu_abs (show 0 ≤ 3 * δ by linarith only [hδ_pos])
        linarith only [hm, hδ_pos]
      linarith only [h1, h2, hmvt0, h3]
    have hc1_abs : |c u 1| ≤ 4 * K₁ * δ := by
      have h1 : |c u 1| ≤ |c 0 1| + |c u 1 - c 0 1| := by
        simpa using abs_add_le (c 0 1) (c u 1 - c 0 1)
      have h2 : |c 0 1| ≤ K_lip * δ := by rw [hc0]; exact hv_mδ
      have h3 : (2 * K_lip + 1) * δ * |u| ≤ 3 * K₁ * δ := by
        have hm1 := mul_le_mul_of_nonneg_left hu_abs
          (show 0 ≤ (2 * K_lip + 1) * δ from mul_nonneg (by linarith only [hK_pos]) hδ_pos.le)
        have hm2 : (2 * K_lip + 1) * δ * (5 / 4) ≤ 3 * K₁ * δ := by
          have : (2 * K_lip + 1) * (5 / 4) ≤ 3 * K₁ := by dsimp [K₁]; linarith only [hK_pos]
          have hm := mul_le_mul_of_nonneg_right this hδ_pos.le
          linarith only [hm]
        exact hm1.trans hm2
      have h4 : K_lip * δ + 3 * K₁ * δ ≤ 4 * K₁ * δ := by
        have : K_lip + 3 * K₁ ≤ 4 * K₁ := by dsimp [K₁]; linarith only [hK_pos]
        have hm := mul_le_mul_of_nonneg_right this hδ_pos.le
        linarith only [hm]
      linarith only [h1, h2, hmvt1, h3, h4]
    have hsq0 : (c u 0) ^ 2 ≤ (5 * K₁ * δ) ^ 2 := by
      rw [← sq_abs (c u 0)]
      have hle : 5 * δ ≤ 5 * K₁ * δ := by
        have : (5 : ℝ) ≤ 5 * K₁ := by dsimp [K₁]; linarith only [hK_pos]
        have hm := mul_le_mul_of_nonneg_right this hδ_pos.le
        linarith only [hm]
      exact sq_le_sq'
        (by linarith only [abs_nonneg (c u 0), mul_pos hK₁_pos hδ_pos]) (hc0_abs.trans hle)
    have hsq1 : (c u 1) ^ 2 ≤ (4 * K₁ * δ) ^ 2 := by
      rw [← sq_abs (c u 1)]
      exact sq_le_sq'
        (by linarith only [abs_nonneg (c u 1), mul_pos hK₁_pos hδ_pos]) hc1_abs
    have hexp : euclidSqFin 2 (c u) = (c u 0) ^ 2 + (c u 1) ^ 2 := by
      unfold euclidSqFin; simp [Fin.sum_univ_two]
    have h41 : (5 * K₁ * δ) ^ 2 + (4 * K₁ * δ) ^ 2 ≤ (8 * K₁ * δ) ^ 2 := by
      have hnn : 0 ≤ (K₁ * δ) ^ 2 := sq_nonneg (K₁ * δ)
      have hrw1 : (5 * K₁ * δ) ^ 2 + (4 * K₁ * δ) ^ 2 = 41 * (K₁ * δ) ^ 2 := by ring
      have hrw2 : (8 * K₁ * δ) ^ 2 = 64 * (K₁ * δ) ^ 2 := by ring
      linarith only [hnn, hrw1, hrw2]
    have hlt_sq : (8 * K₁ * δ) ^ 2 < r_conv ^ 2 :=
      sq_lt_sq' (by linarith only [mul_pos hK₁_pos hδ_pos, hr_conv_pos]) h8K₁δ_lt_rconv
    linarith only [hexp, hsq0, hsq1, h41, hlt_sq]
  have hc_U₂ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ U₂ := fun u hu =>
    hcl2_sub (show euclidSqFin 2 (c u - 0) ≤ (9 * r_bvp) ^ 2 from le_of_lt (hc_in9 u hu).2)
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := by norm_num
  have hvc0_ne0 : vc 0 ≠ 0 := by
    intro h0
    have hge := (hvc0_bounds 0 h0_Ioo).1
    have hzero : vc 0 0 = 0 := congr_fun h0 0
    linarith only [hge, hzero, hδ_pos]
  have hquad0_pos : 0 < quadForm2 (q_opt (c 0)) (vc 0) :=
    hq_posDef (c 0) (hc_U₂ 0 h0_Ioo) (vc 0) hvc0_ne0
  have hc0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => c u 0) (Ioo (-1 / 4 : ℝ) (5 / 4)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).comp_contDiffOn hc_cd
  have hvc0_pos : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), 0 < vc u 0 :=
    fun u hu => lt_of_lt_of_le hδ_pos (hvc0_bounds u hu).1
  obtain ⟨hIy_open, hIcc_Iy_raw, hmaps_inv, hleft_inv, hright_inv, hu_inv_cd, hu_inv_hd⟩ :=
    exists_smooth_1d_inverse_on_Ioo (by norm_num : (-1 / 4 : ℝ) < 0)
      (by norm_num : (1 : ℝ) < 5 / 4) hc0_cd (fun u hu => hc_hd u hu 0) hvc0_pos
  let I_y : Set ℝ := (fun u => c u 0) '' Ioo (-1 / 4 : ℝ) (5 / 4)
  let u_inv : ℝ → ℝ := Function.invFunOn (fun u => c u 0) (Ioo (-1 / 4 : ℝ) (5 / 4))
  let g_chord : ℝ → ℝ := fun y => c (u_inv y) 1
  have hc0_0 : c 0 0 = -δ := by rw [hc0]; rfl
  have hc1_0 : c 1 0 = δ := by rw [hc1]; rfl
  have hIcc_Iy : Icc (-δ) δ ⊆ I_y := by
    rwa [hc0_0, hc1_0] at hIcc_Iy_raw
  obtain ⟨hg_cd, _, hdg_eq, hddg_eq⟩ :=
    opt_geod_graph_second_deriv_eq hU₂ hq_symm hc_cd hc_U₂ hc_hd hvc_hd hc_geod hvc0_pos
      hIy_open hmaps_inv hright_inv hu_inv_cd hu_inv_hd
  have h1_Ioo : (1 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := by norm_num
  have hg_mδ : g_chord (-δ) = v_S (-δ) := by
    dsimp [g_chord]
    have hu0 : u_inv (-δ) = 0 := by rw [← hc0_0]; exact hleft_inv 0 h0_Ioo
    rw [hu0, hc0]; rfl
  have hg_pδ : g_chord δ = v_S δ := by
    dsimp [g_chord]
    have hu1 : u_inv δ = 1 := by rw [← hc1_0]; exact hleft_inv 1 h1_Ioo
    rw [hu1, hc1]; rfl
  have hv_le_c : ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1 :=
    hconv_geod c vc ac hc_cd hc_in_conv hc_hd hvc_hd hc_geod hvc_norm_le
      (by rw [hc0]; exact le_rfl) (by rw [hc1]; exact le_rfl)
  have hv_le_g : ∀ y ∈ Icc (-δ) δ, v_S y ≤ g_chord y := by
    intro y hy
    have hy_Iy : y ∈ I_y := hIcc_Iy hy
    have hu_mem : u_inv y ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := hmaps_inv hy_Iy
    have hu_01 : u_inv y ∈ Icc (0 : ℝ) 1 := by
      have hm : StrictMonoOn (fun u => c u 0) (Ioo (-1 / 4 : ℝ) (5 / 4)) := by
        intro u₁ hu₁ u₂ hu₂ hlt
        have hsub : Icc u₁ u₂ ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) := fun u hu =>
          ⟨lt_of_lt_of_le hu₁.1 hu.1, lt_of_le_of_lt hu.2 hu₂.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => c u 0) (fun u => vc u 0)
          hlt (hc0_cd.continuousOn.mono hsub)
          (fun u hu => hc_hd u (hsub ⟨le_of_lt hu.1, le_of_lt hu.2⟩) 0)
        have hξ_pos := hvc0_pos ξ (hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩)
        have hdiv := (lt_div_iff₀ (sub_pos.mpr hlt)).mp (by rwa [← hslope])
        linarith only [hdiv]
      constructor
      · by_contra hlt
        push Not at hlt
        have hlt_c : c (u_inv y) 0 < c 0 0 := hm hu_mem h0_Ioo hlt
        dsimp only [u_inv] at hlt_c
        rw [hright_inv y hy_Iy, hc0_0] at hlt_c
        linarith only [hy.1, hlt_c]
      · by_contra hgt
        push Not at hgt
        have hgt_c : c 1 0 < c (u_inv y) 0 := hm h1_Ioo hu_mem hgt
        dsimp only [u_inv] at hgt_c
        rw [hright_inv y hy_Iy, hc1_0] at hgt_c
        linarith only [hy.2, hgt_c]
    have hle := hv_le_c (u_inv y) hu_01
    rwa [hright_inv y hy_Iy] at hle
  have hdg_abs : ∀ y ∈ I_y, |deriv g_chord y| ≤ 2 * K_lip + 1 := by
    intro y hy
    have hu : u_inv y ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := hmaps_inv hy
    rw [hdg_eq y hy, abs_div, abs_of_pos (hvc0_pos (u_inv y) hu)]
    rw [div_le_iff₀ (hvc0_pos (u_inv y) hu)]
    exact (hvc1_abs (u_inv y) hu).trans
      (mul_le_mul_of_nonneg_left (hvc0_bounds (u_inv y) hu).1 (by positivity))
  refine ⟨δ, c, vc, ac, I_y, u_inv, g_chord,
    hδ_pos, hδ_lt_max, hδ_lt_ry, hc_cd, hc_in_conv, hc_hd, hvc_hd, hc_geod,
    fun u hu => by rw [hquad_eq u hu, hc0], hquad0_pos, fun u hu => (hvc0_bounds u hu).1,
    hIy_open, hIcc_Iy, hmaps_inv, hleft_inv,
    fun y hy => by ext a; fin_cases a; exact hright_inv y hy; rfl,
    hu_inv_cd, hg_cd, hg_mδ, hg_pδ, hv_le_g, hdg_abs, hddg_eq⟩


/-! ### 2. Direct chord-barrier rigidity `v_S = g_chord` (Radu Lemma 4.10) -/

/-- Pullback of a strict `2D` optical graph subsolution `w ≤ v_S` touching `v_S` at `y₀ ∈ (-δ, δ)`
with `w''(y₀) > optGraphGeodRHS q_opt y₀ (w y₀) (w' y₀)` to a smooth strictly `T`-null-convex
supporting hypersurface `HasStrictTNullConvexSupportAt4 S H (Ψ_flow ![0, y₀, v_S y₀])`. -/
private lemma strict_support_of_strict_subsolution_in_flow_chart4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {H : Set Vec3} (hH_sub_H0 : H ⊆ collarH0 S P)
    {U_fl : Set Vec3} (hU_fl_open : IsOpen U_fl) (hU_fl_erg : U_fl ⊆ S.openErgoregion3)
    {δ_ϕ r_y r_s : ℝ} (hδ_ϕ_pos : 0 < δ_ϕ) (_hr_y_pos : 0 < r_y) (hr_s_pos : 0 < r_s)
    {Ψ_flow Ψ_flow_inv : Vec3 → Vec3} {v_S : ℝ → ℝ}
    {ρ_sq : Vec2 → ℝ} {β_fl : Fin 2 → Vec2 → ℝ} {q_opt : Sym2Field2}
    (hv_S_abs : ∀ y ∈ Ioo (-r_y) r_y, |v_S y| ≤ r_s / 2)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i)
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (hΨ_inv_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_flow_inv q i) U_fl)
    (hmaps_Bz_Ufl : MapsTo Ψ_flow
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s} U_fl)
    (hmaps_Ufl_Bz : MapsTo Ψ_flow_inv U_fl
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (hleft_fl : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      Ψ_flow_inv (Ψ_flow z) = z)
    (hright_fl : ∀ q ∈ U_fl, Ψ_flow (Ψ_flow_inv q) = q)
    (hdet_Bz : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      IsUnit (jacMatrix3 Ψ_flow z).det)
    (hBz_under : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      z 2 < v_S (z 1) → Ψ_flow z ∈ extDomain3 S P H)
    (hBz_graph : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H)
    (hρ_sq_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hρ_sq_pos : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}, 0 < ρ_sq p)
    (hβ_fl_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_symm : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s},
      (q_opt p).IsSymm)
    (hq_opt_det : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s},
      IsUnit (q_opt p).det)
    (hmetric_chr_beta_on_le : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      z 2 ≤ v_S (z 1) →
        pullbackMetric3 (quotientMetric3 S) Ψ_flow z =
          opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
        (∀ k a b : Fin 3,
          christoffel3 (pullbackMetric3 (quotientMetric3 S) Ψ_flow) z k a b =
            christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
        pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z))
    {δ y₀ : ℝ} (_hδ_pos : 0 < δ) (hδ_lt_ry : δ < r_y) (hy₀ : y₀ ∈ Ioo (-δ) δ)
    {w : ℝ → ℝ} (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioo (-δ) δ))
    (hw_le : ∀ y ∈ Ioo (-δ) δ, w y ≤ v_S y)
    (hw_y₀ : w y₀ = v_S y₀)
    (hw_sub : optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀) < deriv (deriv w) y₀) :
    let z₀ : Vec3 := ![0, y₀, v_S y₀]
    Ψ_flow z₀ ∈ frontier H ∩ S.openErgoregion3 ∧
    HasStrictTNullConvexSupportAt4 S H (Ψ_flow z₀) := by
  intro z₀
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have hy₀_ry : y₀ ∈ Ioo (-r_y) r_y :=
    ⟨by linarith only [hy₀.1, hδ_lt_ry], by linarith only [hy₀.2, hδ_lt_ry]⟩
  have hv_y₀_rs : v_S y₀ ∈ Ioo (-r_s) r_s := by
    have h1 := abs_le.mp (hv_S_abs y₀ hy₀_ry)
    exact ⟨by linarith only [h1.1, hr_s_pos], by linarith only [h1.2, hr_s_pos]⟩
  have hz₀_Bz : z₀ ∈ B_z :=
    ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩, hy₀_ry, hv_y₀_rs⟩
  let p : Vec3 := Ψ_flow z₀
  have hp_Ufl : p ∈ U_fl := hmaps_Bz_Ufl hz₀_Bz
  have hp_erg : p ∈ S.openErgoregion3 := hU_fl_erg hp_Ufl
  have hp_fr : p ∈ frontier H := hBz_graph z₀ hz₀_Bz rfl
  refine ⟨⟨hp_fr, hp_erg⟩, ?_⟩
  let V_f : Set Vec3 := {q ∈ U_fl | (Ψ_flow_inv q) 1 ∈ Ioo (-δ) δ}
  have hVf_open : IsOpen V_f :=
    (hΨ_inv_cd 1).continuousOn.isOpen_inter_preimage hU_fl_open isOpen_Ioo
  have hp_Vf : p ∈ V_f := ⟨hp_Ufl, by rw [hleft_fl z₀ hz₀_Bz]; exact hy₀⟩
  have hVf_erg : V_f ⊆ S.openErgoregion3 := fun q hq => hU_fl_erg hq.1
  let f₃ : Vec3 → ℝ := fun q => (Ψ_flow_inv q) 2 - w ((Ψ_flow_inv q) 1)
  have hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f :=
    ((hΨ_inv_cd 2).mono inter_subset_left).sub
      (hw_cd.comp ((hΨ_inv_cd 1).mono inter_subset_left) fun q hq => hq.2)
  have hf₃_p : f₃ p = 0 := by
    dsimp [f₃, p]; rw [hleft_fl z₀ hz₀_Bz]; dsimp [z₀]; linarith only [hw_y₀]
  have hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q := by
    rintro q ⟨⟨hq_Ufl, hq_δ⟩, hq_H⟩
    let z := Ψ_flow_inv q
    have hz_Bz : z ∈ B_z := hmaps_Ufl_Bz hq_Ufl
    have hΨz : Ψ_flow z = q := hright_fl q hq_Ufl
    have hv_le_z2 : v_S (z 1) ≤ z 2 := by
      by_contra hlt
      push Not at hlt
      have hW := hBz_under z hz_Bz hlt
      rw [hΨz] at hW
      exact disjoint_extDomain3_of_subset_collarH0 hH_sub_H0 q hq_H hW
    have hw_le_v : w (z 1) ≤ v_S (z 1) := hw_le (z 1) hq_δ
    dsimp [f₃]
    change 0 ≤ z 2 - w (z 1)
    linarith only [hv_le_z2, hw_le_v]
  -- Pullback `F_z(z) = z 2 - w (z 1)` on `V_z = {z ∈ B_z | z 1 ∈ Ioo (-δ) δ}`
  let V_z : Set Vec3 := {z ∈ B_z | z 1 ∈ Ioo (-δ) δ}
  have hVz_open : IsOpen V_z :=
    hBz_open.inter (isOpen_Ioo.preimage (continuous_apply 1))
  have hz₀_Vz : z₀ ∈ V_z := ⟨hz₀_Bz, hy₀⟩
  let F_z : Vec3 → ℝ := fun z => z 2 - w (z 1)
  have hev_pull : (fun z => f₃ (Ψ_flow z)) =ᶠ[𝓝 z₀] F_z := by
    filter_upwards [hVz_open.mem_nhds hz₀_Vz] with z hz
    dsimp [f₃, F_z]; rw [hleft_fl z hz.1]
  have hw_at : ContDiffAt ℝ (⊤ : ℕ∞) w y₀ := hw_cd.contDiffAt (isOpen_Ioo.mem_nhds hy₀)
  have hw_d : DifferentiableAt ℝ w y₀ :=
    (hw_at.of_le (by simp)).differentiableAt one_ne_zero
  have hFz_fderiv : HasFDerivAt F_z (coordCLM3 2 - (deriv w y₀) • coordCLM3 1) z₀ := by
    have hwc : HasFDerivAt (w ∘ coordCLM3 1) ((deriv w y₀) • coordCLM3 1) z₀ :=
      hw_d.hasDerivAt.comp_hasFDerivAt z₀ (coordCLM3 1).hasFDerivAt
    exact (coordCLM3 2).hasFDerivAt.sub hwc
  have hpFz :
      pderiv3 0 F_z z₀ = 0 ∧ pderiv3 1 F_z z₀ = -deriv w y₀ ∧ pderiv3 2 F_z z₀ = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · unfold pderiv3; rw [hFz_fderiv.fderiv]; simp [coordCLM3, basisVec3]
  have hf₃_d : DifferentiableAt ℝ f₃ p :=
    ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hp_Vf)).of_le (by simp)).differentiableAt one_ne_zero
  have hΨ_d0 : ∀ i : Fin 3, DifferentiableAt ℝ (fun z => Ψ_flow z i) z₀ := fun i =>
    (((hΨ_cd i).contDiffAt (hBz_open.mem_nhds hz₀_Bz)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hp_pull : ∀ a : Fin 3,
      pderiv3 a F_z z₀ = ∑ i : Fin 3, jacMatrix3 Ψ_flow z₀ i a * pderiv3 i f₃ p := by
    intro a
    rw [← pderiv3_eq_of_eventuallyEq hev_pull a]
    exact pderiv3_comp_vec3 hf₃_d hΨ_d0 a
  have hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h2 := hp_pull 2
    rw [hpFz.2.2] at h2
    simp only [hnot, mul_zero, Finset.sum_const_zero] at h2
    norm_num at h2
  -- Strict negativity of `covHessian3 (quotientMetric3 S) f₃ p u u` on nonzero tangent null `u`
  let h : Sym2Field3 := quotientMetric3 S
  have hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_fl :=
    fun i j => (contDiffOn_quotientMetric3 S i j).mono fun q hq =>
      S.Q_sub_Ω₃ (hU_fl_erg hq).1
  have hh_symm : ∀ q ∈ U_fl, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S (hU_fl_erg hq)).symm
  have hh_det : ∀ q ∈ U_fl, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr
      (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S (hU_fl_erg hq)).det_neg)
  refine ⟨V_f, f₃, hVf_open, hp_Vf, hVf_erg, hf₃_cd, hf₃_p, hf₃_H, hgrad_ne, ?_⟩
  intro u hu_ne hdir_u hnull_u
  let J₀ := jacMatrix3 Ψ_flow z₀
  have hJ₀ : IsUnit J₀.det := hdet_Bz z₀ hz₀_Bz
  let u_z : Vec3 := J₀⁻¹.mulVec u
  have hJu_z : J₀.mulVec u_z = u := by
    dsimp [u_z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J₀ hJ₀, Matrix.one_mulVec]
  have huz_ne : u_z ≠ 0 := by
    intro h0; apply hu_ne
    rw [← hJu_z, h0, Matrix.mulVec_zero]
  have htan_z : u_z 2 = deriv w y₀ * u_z 1 := by
    have hsum : ∑ a : Fin 3, u_z a * pderiv3 a F_z z₀ = dirDeriv3 f₃ p u := by
      simp_rw [hp_pull]
      rw [← hJu_z]
      unfold dirDeriv3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hdir_u] at hsum
    simp only [Fin.sum_univ_three, hpFz.1, hpFz.2.1, hpFz.2.2] at hsum
    linarith only [hsum]
  obtain ⟨hmet_eq, hchr_eq, hdβ_eq⟩ := hmetric_chr_beta_on_le z₀ hz₀_Bz le_rfl
  have hnull_opt : quadForm3 (opticalWarpedMetric3 ρ_sq β_fl q_opt z₀) u_z = 0 := by
    rw [← hmet_eq]
    have hpull_q : quadForm3 (pullbackMetric3 h Ψ_flow z₀) u_z = quadForm3 (h p) (J₀.mulVec u_z) := by
      unfold pullbackMetric3 quadForm3 bilinForm3
      dsimp [J₀, p]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; ring
    rw [hpull_q, hJu_z, hnull_u]
  have hp₀_U₂ : (![y₀, w y₀] : Vec2) ∈ U₂ := by
    rw [hw_y₀]; exact ⟨hy₀_ry, hv_y₀_rs⟩
  have hproj_z₀ : projYS3 z₀ = ![y₀, w y₀] := by
    ext a; fin_cases a
    · rfl
    · dsimp [projYS3, z₀]; exact hw_y₀.symm
  have huz1_ne : u_z 1 ≠ 0 := by
    intro h1_0
    have h2_0 : u_z 2 = 0 := by rw [htan_z, h1_0, mul_zero]
    have hq := hnull_opt
    rw [opticalWarpedMetric3_quadForm, hproj_z₀, h1_0, h2_0] at hq
    have h0_v2 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
    have hqf0 : quadForm2 (q_opt ![y₀, w y₀]) 0 = 0 := by
      unfold quadForm2 bilinForm2; simp
    rw [h0_v2, hqf0] at hq
    simp only [mul_zero, add_zero] at hq
    have hρ_ne : ρ_sq ![y₀, w y₀] ≠ 0 := ne_of_gt (hρ_sq_pos _ hp₀_U₂)
    have hsq0 : -((u_z 0) ^ 2) = 0 := (mul_eq_zero.mp hq).resolve_left hρ_ne
    have h0_0 : u_z 0 = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp hsq0)
    apply huz_ne
    ext i; fin_cases i
    · exact h0_0
    · exact h1_0
    · exact h2_0
  have hf₃_cd2 : ContDiffAt ℝ 2 f₃ p :=
    (hf₃_cd.contDiffAt (hVf_open.mem_nhds hp_Vf)).of_le (by simp)
  have hhess_pull :
      covHessian3 h f₃ p u u =
        covHessian3 (pullbackMetric3 h Ψ_flow) (fun z => f₃ (Ψ_flow z)) z₀ u_z u_z := by
    conv_lhs => rw [← hJu_z]
    exact (covHessian3_pullbackMetric3_eq hBz_open hU_fl_open hmaps_Bz_Ufl
      hh_cd hh_symm hh_det hΨ_cd hz₀_Bz hJ₀ hf₃_cd2 u_z u_z).symm
  have hhess_eq_opt :
      covHessian3 (pullbackMetric3 h Ψ_flow) (fun z => f₃ (Ψ_flow z)) z₀ u_z u_z =
        covHessian3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) F_z z₀ u_z u_z := by
    have hp1 : ∀ k : Fin 3, pderiv3 k (fun z => f₃ (Ψ_flow z)) z₀ = pderiv3 k F_z z₀ :=
      fun k => pderiv3_eq_of_eventuallyEq hev_pull k
    have hp2 : ∀ i j : Fin 3,
        pderiv3 i (pderiv3 j (fun z => f₃ (Ψ_flow z))) z₀ = pderiv3 i (pderiv3 j F_z) z₀ := by
      intro i j
      have hev_j : pderiv3 j (fun z => f₃ (Ψ_flow z)) =ᶠ[𝓝 z₀] pderiv3 j F_z := by
        obtain ⟨W, hW_sub, hW_open, hz₀_W⟩ := _root_.eventually_nhds_iff.mp hev_pull
        filter_upwards [hW_open.mem_nhds hz₀_W] with z hz
        refine pderiv3_eq_of_eventuallyEq ?_ j
        exact _root_.eventually_nhds_iff.mpr ⟨W, hW_sub, hW_open, hz⟩
      exact pderiv3_eq_of_eventuallyEq hev_j i
    unfold covHessian3
    dsimp only [h]
    simp_rw [hp1, hp2, hchr_eq]
  have hz₀_w : z₀ = ![0, y₀, w y₀] := by
    ext i; fin_cases i
    · rfl
    · rfl
    · exact hw_y₀.symm
  rw [hhess_pull, hhess_eq_opt, hz₀_w]
  rw [covHessian3_opticalWarpedMetric3_graph_eq
    (hw_at.of_le (by simp))
    (hρ_sq_pos _ hp₀_U₂)
    (((hρ_sq_cd.contDiffAt (hU₂_open.mem_nhds hp₀_U₂)).of_le (by simp)).differentiableAt one_ne_zero)
    (fun a => (((hβ_fl_cd a).contDiffAt (hU₂_open.mem_nhds hp₀_U₂)).of_le
      (by simp)).differentiableAt one_ne_zero)
    (fun a b => (((hq_opt_cd a b).contDiffAt (hU₂_open.mem_nhds hp₀_U₂)).of_le
      (by simp)).differentiableAt one_ne_zero)
    (by filter_upwards [hU₂_open.mem_nhds hp₀_U₂] with q hq; exact hq_opt_symm q hq)
    (hq_opt_det _ hp₀_U₂)
    (by rwa [← hproj_z₀])
    htan_z
    (by rwa [← hz₀_w])]
  have hneg_sq : -((u_z 1) ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_ne_zero huz1_ne)
  have hdiff_pos : 0 < deriv (deriv w) y₀ - optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀) :=
    sub_pos.mpr hw_sub
  exact mul_neg_of_neg_of_pos hneg_sq hdiff_pos

/-- **Radu Lemma 4.10** (`arXiv:2609.23872v3`, pages 46–47):
for any Zorn-maximal extension `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`), any boundary point
`q₀ ∈ frontier H ∩ S.openErgoregion3`, and any one-sided semiconvex boundary graph box
`hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v`, in the optical flow chart of
Lemma 4.6 (`one_sided_graph_optical_flow_chart_and_convexity4`) there exists `δ ∈ (0, r_y)` such
that `v_S` coincides on `[-δ, δ]` with a smooth `q_opt`-geodesic chord graph `g_chord` (and hence
`v_S` is `C^∞` on `(-δ, δ)` and `(y, v_S y)` traces an affine `q_opt`-geodesic `c`). -/
theorem one_sided_graph_smooth_optical_geodesic4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    {L : Matrix (Fin 3) (Fin 3) ℝ} {ρ_x δ_s C' K_lip : ℝ} {v : Vec2 → ℝ}
    (hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v) :
    ∃ (U_fl : Set Vec3) (Z₃_tilde : VecField3) (ρ_tilde : Vec3 → ℝ)
      (α_s δ_ϕ r_y r_s r_conv δ : ℝ)
      (Ψ_flow Ψ_flow_inv : Vec3 → Vec3) (v_S : ℝ → ℝ)
      (ρ_sq : Vec2 → ℝ) (β_fl : Fin 2 → Vec2 → ℝ) (q_opt : Sym2Field2)
      (c vc ac : ℝ → Vec2) (I_y : Set ℝ) (u_inv g_chord : ℝ → ℝ),
      let B_z : Set Vec3 :=
        {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
      let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
      IsOpen U_fl ∧ q₀ ∈ U_fl ∧ U_fl ⊆ S.openErgoregion3 \ closure P.C_minus ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_tilde q i) U_fl) ∧
      (∀ q ∈ U_fl, 0 < ρ_tilde q ∧
        quadForm3 (quotientMetric3 S q) (Z₃_tilde q) = -(ρ_tilde q) ^ 2) ∧
      0 < δ_ϕ ∧ 0 < r_y ∧ 0 < r_s ∧ 0 < r_conv ∧ 0 < δ ∧ δ < r_y ∧
      v_S 0 = 0 ∧
      (∀ y ∈ Ioo (-r_y) r_y, |v_S y| ≤ r_s / 2) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) B_z) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_flow_inv q i) U_fl) ∧
      MapsTo Ψ_flow B_z U_fl ∧ MapsTo Ψ_flow_inv U_fl B_z ∧
      (∀ z ∈ B_z, Ψ_flow_inv (Ψ_flow z) = z) ∧
      (∀ q ∈ U_fl, Ψ_flow (Ψ_flow_inv q) = q) ∧
      (∀ z ∈ B_z, IsUnit (jacMatrix3 Ψ_flow z).det) ∧
      Ψ_flow 0 = q₀ ∧ Ψ_flow_inv q₀ = 0 ∧
      (∀ z ∈ B_z, ∀ i : Fin 3, pderiv3 0 (fun w => Ψ_flow w i) z = Z₃_tilde (Ψ_flow z) i) ∧
      (jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1] =
        L.mulVec ![0, 0, 1] + α_s • Z₃_tilde q₀ ∧
      (∀ z ∈ B_z, z 2 < v_S (z 1) → Ψ_flow z ∈ extDomain3 S P H) ∧
      (∀ z ∈ B_z, z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H) ∧
      ((∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
          (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ v x ≤ s)) →
        (∀ z ∈ B_z, (Ψ_flow z ∈ H ↔ v_S (z 1) ≤ z 2)) ∧
        (∀ z ∈ B_z, (Ψ_flow z ∈ frontier H ↔ z 2 = v_S (z 1)))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq U₂ ∧
      (∀ p ∈ U₂, 0 < ρ_sq p) ∧
      (∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a) U₂) ∧
      (∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂) ∧
      (∀ p ∈ U₂, (q_opt p).IsSymm) ∧
      (∀ p ∈ U₂, IsUnit (q_opt p).det) ∧
      (∀ p ∈ U₂, ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u) ∧
      (∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
        pullbackMetric3 (quotientMetric3 S) Ψ_flow z =
          opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
        (∀ k a b : Fin 3,
          christoffel3 (pullbackMetric3 (quotientMetric3 S) Ψ_flow) z k a b =
            christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
        pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ U₂) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => c r a) (vc u a) u) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => vc r a) (ac u a) u) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
        ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
          christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
        quadForm2 (q_opt (c u)) (vc u) = quadForm2 (q_opt (c 0)) (vc 0)) ∧
      0 < quadForm2 (q_opt (c 0)) (vc 0) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), δ ≤ vc u 0) ∧
      IsOpen I_y ∧ Icc (-δ) δ ⊆ I_y ∧
      MapsTo u_inv I_y (Ioo (-1 / 4 : ℝ) (5 / 4)) ∧
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), u_inv (c u 0) = u) ∧
      (∀ y ∈ I_y, c (u_inv y) = ![y, g_chord y]) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) u_inv I_y ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g_chord I_y ∧
      (∀ y ∈ Icc (-δ) δ, v_S y = g_chord y) := by
  obtain ⟨U_fl, Z₃_tilde, ρ_tilde, _, _, α_s, δ_ϕ, r_y, r_s, r_conv,
    Ψ_flow, Ψ_flow_inv, v_S, ρ_sq, β_fl, q_opt,
    hU_fl_open, hq0_Ufl, hU_fl_erg, hZ₃_cd, _, hρ_tilde_props,
    _, hδ_ϕ_pos, hr_y_pos, hr_s_pos, hr_conv_pos, hr_conv_lt_ry, hr_conv_lt_rs, hr_conv_sub_U₂,
    _, hv_S_0, hv_S_abs_raw, hv_S_lip, _,
    hΨ_cd, hΨ_inv_cd, hmaps_Bz_Ufl, hmaps_Ufl_Bz, hleft_fl, hright_fl, hdet_Bz,
    hΨ_flow_0, hΨ_inv_q0, hΨ_flow_p0,
    _, hjac_0_col2, _, _,
    hBz_under_raw, hBz_graph, hBz_pointed, _,
    hρ_sq_cd, hρ_sq_pos, hβ_fl_cd, _, _,
    hq_opt_cd, hq_opt_symm, hq_opt_det, hq_opt_posDef,
    hmetric_chr_beta_on_le, hconv_geod⟩ :=
    one_sided_graph_optical_flow_chart_and_convexity4 hε₀ hfam hq₀ hbox
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have h0_U₂ : (0 : Vec2) ∈ U₂ :=
    ⟨⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩, ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩⟩
  -- Compact box `[-r_box, r_box]² × [-M_slope, M_slope]` for `optGraphGeodRHS` Lipschitz bound
  let r_box : ℝ := r_conv / 2
  have hr_box_pos : 0 < r_box := half_pos hr_conv_pos
  have hbox_U₂ : ∀ y ∈ Icc (-r_box) r_box, ∀ s ∈ Icc (-r_box) r_box, (![y, s] : Vec2) ∈ U₂ := by
    intro y hy s hs
    dsimp [U₂, r_box] at hy hs ⊢
    exact ⟨⟨by linarith only [hy.1, hr_conv_lt_ry, hr_conv_pos],
            by linarith only [hy.2, hr_conv_lt_ry, hr_conv_pos]⟩,
           ⟨by linarith only [hs.1, hr_conv_lt_rs, hr_conv_pos],
            by linarith only [hs.2, hr_conv_lt_rs, hr_conv_pos]⟩⟩
  let M_slope : ℝ := 14 * K_lip + 5
  have hM_slope_pos : 0 < M_slope := by dsimp [M_slope]; linarith only [hbox.K_pos]
  obtain ⟨L_RHS, hL_RHS_ge1, hRHS_lip⟩ :=
    optGraphGeodRHS_lip_sm_on_box hU₂_open hq_opt_cd hq_opt_det hr_box_pos hM_slope_pos hbox_U₂
  -- Choose `δ_max > 0` so both `g_chord` and any touching barrier `w` stay inside `[-r_box, r_box]`
  -- and `L_RHS * (δ^2 + δ) < 1`
  let δ_max : ℝ :=
    min 1 (min (r_box / (14 * K_lip + 5)) (1 / (3 * L_RHS)))
  have hδ_max_pos : 0 < δ_max :=
    lt_min zero_lt_one
      (lt_min (div_pos hr_box_pos hM_slope_pos)
        (div_pos zero_lt_one (by linarith only [hL_RHS_ge1])))
  obtain ⟨δ, c, vc, ac, I_y, u_inv, g_chord,
    hδ_pos, hδ_lt_max, hδ_lt_ry, hc_cd, hc_in_conv, hc_hd, hvc_hd, hc_geod,
    hquad_eq, hquad0_pos, hvc0_ge_δ,
    hIy_open, hIcc_Iy, hmaps_inv, hleft_inv, hc_uinv,
    hu_inv_cd, hg_cd, hg_mδ, hg_pδ, hv_le_g, hdg_abs, hddg_eq⟩ :=
    exists_q_opt_geodesic_chord_graph hU₂_open h0_U₂ hq_opt_cd hq_opt_symm hq_opt_det
      hq_opt_posDef hr_y_pos hr_conv_pos hbox.K_pos hv_S_0 hv_S_lip hconv_geod hδ_max_pos
  have hc_U₂ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ U₂ :=
    fun u hu => hr_conv_sub_U₂ (le_of_lt (hc_in_conv u hu).2)
  -- Prove `v_S = g_chord` on `[-δ, δ]` via the direct quadratic chord barrier `w = g_chord - λ η`
  have hv_eq_g : ∀ y ∈ Icc (-δ) δ, v_S y = g_chord y := by
    intro y_star hy_star
    apply le_antisymm (hv_le_g y_star hy_star)
    by_contra hlt_star
    push Not at hlt_star
    let η_fn : ℝ → ℝ := fun y => 1 - y ^ 2 / (2 * δ ^ 2)
    have hη_bounds : ∀ y ∈ Icc (-δ) δ, (1 / 2 : ℝ) ≤ η_fn y ∧ η_fn y ≤ 1 := by
      intro y hy
      have hy2 : y ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs y]
        exact sq_le_sq' (by linarith only [abs_nonneg y, hδ_pos]) (abs_le.mpr hy)
      have hdiv_le : y ^ 2 / (2 * δ ^ 2) ≤ 1 / 2 := by
        have hden : 0 < 2 * δ ^ 2 := by positivity
        rw [div_le_div_iff₀ hden two_pos]
        linarith only [hy2]
      have hdiv_nn : 0 ≤ y ^ 2 / (2 * δ ^ 2) := div_nonneg (sq_nonneg y) (by positivity)
      exact ⟨by dsimp [η_fn]; linarith only [hdiv_le], by dsimp [η_fn]; linarith only [hdiv_nn]⟩
    have hv_cont_Icc : ContinuousOn v_S (Icc (-δ) δ) := by
      rw [Metric.continuousOn_iff]
      intro y₁ hy₁ ε hε
      refine ⟨ε / K_lip, div_pos hε hbox.K_pos, fun y₂ hy₂ hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hy₁_ry : y₁ ∈ Ioo (-r_y) r_y :=
        ⟨by linarith only [hy₁.1, hδ_lt_ry], by linarith only [hy₁.2, hδ_lt_ry]⟩
      have hy₂_ry : y₂ ∈ Ioo (-r_y) r_y :=
        ⟨by linarith only [hy₂.1, hδ_lt_ry], by linarith only [hy₂.2, hδ_lt_ry]⟩
      have hlip := hv_S_lip y₁ hy₁_ry y₂ hy₂_ry
      have hmul : K_lip * |y₂ - y₁| < K_lip * (ε / K_lip) :=
        mul_lt_mul_of_pos_left hdist hbox.K_pos
      rw [mul_div_cancel₀ ε (ne_of_gt hbox.K_pos)] at hmul
      exact lt_of_le_of_lt hlip hmul
    let Q_fn : ℝ → ℝ := fun y => (g_chord y - v_S y) / η_fn y
    have hη_cont : ContinuousOn η_fn (Icc (-δ) δ) :=
      (continuous_const.sub ((continuous_pow 2).div_const (2 * δ ^ 2))).continuousOn
    have hQ_cont : ContinuousOn Q_fn (Icc (-δ) δ) :=
      ((hg_cd.continuousOn.mono hIcc_Iy).sub hv_cont_Icc).div hη_cont
        fun y hy => ne_of_gt (lt_of_lt_of_le (by norm_num) (hη_bounds y hy).1)
    obtain ⟨y₀, hy₀_Icc, hy₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨y_star, hy_star⟩ hQ_cont
    let lam : ℝ := Q_fn y₀
    have hQ_star_pos : 0 < Q_fn y_star :=
      div_pos (sub_pos.mpr hlt_star) (lt_of_lt_of_le (by norm_num) (hη_bounds y_star hy_star).1)
    have hlam_pos : 0 < lam := lt_of_lt_of_le hQ_star_pos (hy₀_max hy_star)
    have hQ_mδ : Q_fn (-δ) = 0 := by dsimp [Q_fn]; rw [hg_mδ, sub_self, zero_div]
    have hQ_pδ : Q_fn δ = 0 := by dsimp [Q_fn]; rw [hg_pδ, sub_self, zero_div]
    have hy₀_ne_m : y₀ ≠ -δ := fun h => by
      have : lam = 0 := by dsimp [lam]; rw [h, hQ_mδ]
      linarith only [hlam_pos, this]
    have hy₀_ne_p : y₀ ≠ δ := fun h => by
      have : lam = 0 := by dsimp [lam]; rw [h, hQ_pδ]
      linarith only [hlam_pos, this]
    have hy₀_Ioo : y₀ ∈ Ioo (-δ) δ :=
      ⟨lt_of_le_of_ne hy₀_Icc.1 hy₀_ne_m.symm, lt_of_le_of_ne hy₀_Icc.2 hy₀_ne_p⟩
    let w : ℝ → ℝ := fun y => g_chord y - lam * η_fn y
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioo (-δ) δ) :=
      (hg_cd.mono (Ioo_subset_Icc_self.trans hIcc_Iy)).sub
        (contDiffOn_const.mul
          ((contDiff_const (𝕜 := ℝ)).sub
            (((contDiff_id (𝕜 := ℝ)).pow 2).div_const (2 * δ ^ 2))).contDiffOn)
    have hw_le_v : ∀ y ∈ Ioo (-δ) δ, w y ≤ v_S y := by
      intro y hy
      have hy_cc : y ∈ Icc (-δ) δ := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hη_pos : 0 < η_fn y := lt_of_lt_of_le (by norm_num) (hη_bounds y hy_cc).1
      have hle : Q_fn y ≤ lam := hy₀_max hy_cc
      have hmul := (div_le_iff₀ hη_pos).mp hle
      dsimp [w]; linarith only [hmul]
    have hw_y₀ : w y₀ = v_S y₀ := by
      have hη_pos : 0 < η_fn y₀ := lt_of_lt_of_le (by norm_num) (hη_bounds y₀ hy₀_Icc).1
      dsimp [w, lam, Q_fn]
      have hmul : (g_chord y₀ - v_S y₀) / η_fn y₀ * η_fn y₀ = g_chord y₀ - v_S y₀ :=
        div_mul_cancel₀ _ (ne_of_gt hη_pos)
      linarith only [hmul]
    -- Upper bound `lam ≤ (12 * K_lip + 4) * δ` from Lipschitz control on `[-δ, y₀]`
    have hlam_le : lam ≤ (12 * K_lip + 4) * δ := by
      have hsub_seg : Icc (-δ) y₀ ⊆ I_y :=
        fun y hy => hIcc_Iy ⟨hy.1, hy.2.trans hy₀_Icc.2⟩
      have hg_diff : |g_chord y₀ - g_chord (-δ)| ≤ (2 * K_lip + 1) * (2 * δ) := by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := g_chord) (f' := deriv g_chord) (C := 2 * K_lip + 1)
          (fun y hy => ((hg_cd.contDiffAt (hIy_open.mem_nhds (hsub_seg hy))).of_le
            (by simp)).differentiableAt one_ne_zero |>.hasDerivAt.hasDerivWithinAt)
          (fun y hy => by rw [Real.norm_eq_abs]; exact hdg_abs y (hsub_seg hy))
          (convex_Icc (-δ) y₀) (left_mem_Icc.mpr hy₀_Icc.1) (right_mem_Icc.mpr hy₀_Icc.1)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy₀_Icc.1)] at hmvt
        have hlen : y₀ - -δ ≤ 2 * δ := by linarith only [hy₀_Icc.2]
        exact hmvt.trans (mul_le_mul_of_nonneg_left hlen (by linarith only [hbox.K_pos]))
      have hv_diff0 : |v_S y₀ - v_S (-δ)| ≤ K_lip * (2 * δ) := by
        have hy₀_ry : y₀ ∈ Ioo (-r_y) r_y :=
          ⟨by linarith only [hy₀_Ioo.1, hδ_lt_ry], by linarith only [hy₀_Ioo.2, hδ_lt_ry]⟩
        have hmδ_ry : -δ ∈ Ioo (-r_y) r_y :=
          ⟨by linarith only [hδ_lt_ry, hδ_pos], by linarith only [hδ_lt_ry, hδ_pos]⟩
        have h := hv_S_lip (-δ) hmδ_ry y₀ hy₀_ry
        rw [abs_of_nonneg (sub_nonneg.mpr hy₀_Icc.1)] at h
        have hlen : y₀ - -δ ≤ 2 * δ := by linarith only [hy₀_Icc.2]
        exact h.trans (mul_le_mul_of_nonneg_left hlen hbox.K_pos.le)
      have hgv_le : g_chord y₀ - v_S y₀ ≤ (6 * K_lip + 2) * δ := by
        have h1 : g_chord y₀ - v_S y₀ =
            (g_chord y₀ - g_chord (-δ)) - (v_S y₀ - v_S (-δ)) := by
          rw [hg_mδ]; ring
        have h2 := (le_abs_self (g_chord y₀ - g_chord (-δ))).trans hg_diff
        have h3 := (neg_le_abs (v_S y₀ - v_S (-δ))).trans hv_diff0
        linarith only [h1, h2, h3]
      have hη_ge : (1 / 2 : ℝ) ≤ η_fn y₀ := (hη_bounds y₀ hy₀_Icc).1
      have hη_pos : 0 < η_fn y₀ := lt_of_lt_of_le (by norm_num) hη_ge
      have hmul : lam * (1 / 2) ≤ lam * η_fn y₀ :=
        mul_le_mul_of_nonneg_left hη_ge hlam_pos.le
      have heq : lam * η_fn y₀ = g_chord y₀ - v_S y₀ :=
        div_mul_cancel₀ _ (ne_of_gt hη_pos)
      linarith only [hmul, heq, hgv_le]
    -- Derivatives of `w` on `Ioo (-δ) δ`
    have hη_hd : ∀ y : ℝ, HasDerivAt η_fn (-(y / δ ^ 2)) y := by
      intro y
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / (2 * δ ^ 2)) (2 * y / (2 * δ ^ 2)) y := by
        simpa using ((hasDerivAt_pow 2 y).div_const (2 * δ ^ 2))
      refine ((hasDerivAt_const y (1 : ℝ)).sub h1).congr_deriv ?_
      have hδ2_ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hδ_pos)
      field_simp [hδ2_ne]; ring
    have hdw_eq : ∀ y ∈ Ioo (-δ) δ,
        deriv w y = deriv g_chord y + lam * y / δ ^ 2 := by
      intro y hy
      have hy_Iy : y ∈ I_y := hIcc_Iy ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hg_d : HasDerivAt g_chord (deriv g_chord y) y :=
        (((hg_cd.contDiffAt (hIy_open.mem_nhds hy_Iy)).of_le
          (by simp)).differentiableAt one_ne_zero).hasDerivAt
      have hw_hd : HasDerivAt w (deriv g_chord y - lam * (-(y / δ ^ 2))) y :=
        hg_d.sub ((hη_hd y).const_mul lam)
      rw [hw_hd.deriv]; ring
    have hddw_y₀ : deriv (deriv w) y₀ = deriv (deriv g_chord) y₀ + lam / δ ^ 2 := by
      have hev_dw : deriv w =ᶠ[𝓝 y₀] fun y => deriv g_chord y + lam * y / δ ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hy₀_Ioo] with y hy
        exact hdw_eq y hy
      have hy₀_Iy : y₀ ∈ I_y := hIcc_Iy hy₀_Icc
      have hdg_cd : ContDiffAt ℝ (⊤ : ℕ∞) (deriv g_chord) y₀ :=
        (hg_cd.deriv_of_isOpen hIy_open (by simp)).contDiffAt (hIy_open.mem_nhds hy₀_Iy)
      have hdg_hd : HasDerivAt (deriv g_chord) (deriv (deriv g_chord) y₀) y₀ :=
        ((hdg_cd.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
      have hlin_hd : HasDerivAt (fun y : ℝ => lam * y / δ ^ 2) (lam / δ ^ 2) y₀ := by
        simpa [mul_one] using ((hasDerivAt_id y₀).const_mul lam).div_const (δ ^ 2)
      rw [((hdg_hd.add hlin_hd).congr_of_eventuallyEq hev_dw).deriv]
    -- Box membership for `(y₀, g_chord y₀, deriv g_chord y₀)` and `(y₀, w y₀, deriv w y₀)`
    have hδ_lt_1 : δ < 1 := lt_of_lt_of_le hδ_lt_max (min_le_left _ _)
    have hMδ_lt_rbox : M_slope * δ < r_box := by
      have h1 : δ < r_box / M_slope :=
        lt_of_lt_of_le hδ_lt_max ((min_le_right _ _).trans (min_le_left _ _))
      have := (lt_div_iff₀ hM_slope_pos).mp h1
      linarith only [this]
    have h3L_δ_lt_1 : 3 * L_RHS * δ < 1 := by
      have h1 : δ < 1 / (3 * L_RHS) :=
        lt_of_lt_of_le hδ_lt_max ((min_le_right _ _).trans (min_le_right _ _))
      have hden : 0 < 3 * L_RHS := by linarith only [hL_RHS_ge1]
      have := (lt_div_iff₀ hden).mp h1
      linarith only [this]
    have hy₀_box : y₀ ∈ Icc (-r_box) r_box := by
      have h1 : δ ≤ M_slope * δ := by
        have : (1 : ℝ) ≤ M_slope := by dsimp [M_slope]; linarith only [hbox.K_pos]
        simpa using mul_le_mul_of_nonneg_right this hδ_pos.le
      exact ⟨by linarith only [hy₀_Icc.1, h1, hMδ_lt_rbox],
             by linarith only [hy₀_Icc.2, h1, hMδ_lt_rbox]⟩
    have hwy₀_box : w y₀ ∈ Icc (-r_box) r_box := by
      rw [hw_y₀]
      have h0_ry : (0 : ℝ) ∈ Ioo (-r_y) r_y := ⟨by linarith only [hr_y_pos], hr_y_pos⟩
      have hy₀_ry : y₀ ∈ Ioo (-r_y) r_y :=
        ⟨by linarith only [hy₀_Ioo.1, hδ_lt_ry], by linarith only [hy₀_Ioo.2, hδ_lt_ry]⟩
      have hv_abs : |v_S y₀| ≤ K_lip * δ := by
        have h := hv_S_lip 0 h0_ry y₀ hy₀_ry
        rw [hv_S_0, sub_zero, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hy₀_Icc) hbox.K_pos.le)
      have hle : K_lip * δ ≤ r_box := by
        have : K_lip * δ ≤ M_slope * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
          dsimp [M_slope]; linarith only [hbox.K_pos]
        linarith only [this, hMδ_lt_rbox]
      exact abs_le.mp (hv_abs.trans hle)
    have hgy₀_box : g_chord y₀ ∈ Icc (-r_box) r_box := by
      have hwy_abs : |w y₀| ≤ K_lip * δ := by
        rw [hw_y₀]
        have h0_ry : (0 : ℝ) ∈ Ioo (-r_y) r_y := ⟨by linarith only [hr_y_pos], hr_y_pos⟩
        have hy₀_ry : y₀ ∈ Ioo (-r_y) r_y :=
          ⟨by linarith only [hy₀_Ioo.1, hδ_lt_ry], by linarith only [hy₀_Ioo.2, hδ_lt_ry]⟩
        have h := hv_S_lip 0 h0_ry y₀ hy₀_ry
        rw [hv_S_0, sub_zero, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hy₀_Icc) hbox.K_pos.le)
      have hg_eq : g_chord y₀ = w y₀ + lam * η_fn y₀ := by dsimp [w]; ring
      have hlam_η : |lam * η_fn y₀| ≤ (12 * K_lip + 4) * δ := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le
          (le_trans (by norm_num) (hη_bounds y₀ hy₀_Icc).1))]
        calc
          lam * η_fn y₀ ≤ lam * 1 :=
            mul_le_mul_of_nonneg_left (hη_bounds y₀ hy₀_Icc).2 hlam_pos.le
          _ ≤ (12 * K_lip + 4) * δ := by rw [mul_one]; exact hlam_le
      have habs : |g_chord y₀| ≤ r_box := by
        rw [hg_eq]
        have h1 := abs_add_le (w y₀) (lam * η_fn y₀)
        have h2 : K_lip * δ + (12 * K_lip + 4) * δ ≤ M_slope * δ := by
          have : K_lip + (12 * K_lip + 4) ≤ M_slope := by dsimp [M_slope]; linarith only [hbox.K_pos]
          have hm := mul_le_mul_of_nonneg_right this hδ_pos.le
          linarith only [hm]
        linarith only [h1, hwy_abs, hlam_η, h2, hMδ_lt_rbox]
      exact abs_le.mp habs
    have hdg_y₀_box : deriv g_chord y₀ ∈ Icc (-M_slope) M_slope := by
      have h := hdg_abs y₀ (hIcc_Iy hy₀_Icc)
      have hle : 2 * K_lip + 1 ≤ M_slope := by dsimp [M_slope]; linarith only [hbox.K_pos]
      exact abs_le.mp (h.trans hle)
    have hdw_diff_le : |deriv w y₀ - deriv g_chord y₀| ≤ lam / δ := by
      rw [hdw_eq y₀ hy₀_Ioo, add_sub_cancel_left]
      have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      rw [abs_div, abs_mul, abs_of_pos hlam_pos, abs_of_pos hδ2_pos]
      have hy_le : |y₀| ≤ δ := abs_le.mpr hy₀_Icc
      calc
        lam * |y₀| / δ ^ 2 ≤ lam * δ / δ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le hlam_pos.le) hδ2_pos.le
        _ = lam / δ := by
          have hne : δ ≠ 0 := ne_of_gt hδ_pos
          field_simp [hne]
    have hdw_y₀_box : deriv w y₀ ∈ Icc (-M_slope) M_slope := by
      have hlam_div : lam / δ ≤ 12 * K_lip + 4 := (div_le_iff₀ hδ_pos).mpr hlam_le
      have h1 : |deriv w y₀| ≤ |deriv g_chord y₀| + |deriv w y₀ - deriv g_chord y₀| := by
        simpa using abs_add_le (deriv g_chord y₀) (deriv w y₀ - deriv g_chord y₀)
      have h2 := hdg_abs y₀ (hIcc_Iy hy₀_Icc)
      have h3 : (2 * K_lip + 1) + (12 * K_lip + 4) = M_slope := by dsimp [M_slope]; ring
      exact abs_le.mp (by linarith only [h1, h2, hdw_diff_le, hlam_div, h3])
    -- Strict differential inequality `deriv (deriv w) y₀ > optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀)`
    have hwg_diff_le : |w y₀ - g_chord y₀| ≤ lam := by
      have hsub : w y₀ - g_chord y₀ = -(lam * η_fn y₀) := by dsimp [w]; ring
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hlam_pos.le
        (le_trans (by norm_num) (hη_bounds y₀ hy₀_Icc).1))]
      simpa using mul_le_mul_of_nonneg_left (hη_bounds y₀ hy₀_Icc).2 hlam_pos.le
    have hrhs_diff :=
      hRHS_lip y₀ hy₀_box (g_chord y₀) hgy₀_box (w y₀) hwy₀_box
        (deriv g_chord y₀) hdg_y₀_box (deriv w y₀) hdw_y₀_box
    have hrhs_lt :
        |optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀) -
          optGraphGeodRHS q_opt y₀ (g_chord y₀) (deriv g_chord y₀)| < lam / δ ^ 2 := by
      have hsum_le : |w y₀ - g_chord y₀| + |deriv w y₀ - deriv g_chord y₀| ≤
          (lam / δ ^ 2) * (δ ^ 2 + δ) := by
        have hrew : (lam / δ ^ 2) * (δ ^ 2 + δ) = lam + lam / δ := by
          have hne : δ ≠ 0 := ne_of_gt hδ_pos
          field_simp [hne]
        rw [hrew]
        exact add_le_add hwg_diff_le hdw_diff_le
      have hmul_le :
          L_RHS * (|w y₀ - g_chord y₀| + |deriv w y₀ - deriv g_chord y₀|) ≤
            (lam / δ ^ 2) * (L_RHS * (δ ^ 2 + δ)) := by
        have := mul_le_mul_of_nonneg_left hsum_le (by linarith only [hL_RHS_ge1])
        linarith only [this]
      have hL_lt_1 : L_RHS * (δ ^ 2 + δ) < 1 := by
        have hδ2 : δ ^ 2 ≤ δ := by
          have hm := mul_le_mul_of_nonneg_left hδ_lt_1.le hδ_pos.le
          simpa [sq] using hm
        have h2 : L_RHS * (δ ^ 2 + δ) ≤ 2 * L_RHS * δ := by
          have hm := mul_le_mul_of_nonneg_left (add_le_add_right hδ2 δ) (by linarith only [hL_RHS_ge1])
          linarith only [hm]
        have h3 : 2 * L_RHS * δ < 3 * L_RHS * δ := by
          have hm := mul_lt_mul_of_pos_right (show 2 * L_RHS < 3 * L_RHS by linarith only [hL_RHS_ge1]) hδ_pos
          linarith only [hm]
        linarith only [h2, h3, h3L_δ_lt_1]
      have hlam_δ2_pos : 0 < lam / δ ^ 2 := div_pos hlam_pos (sq_pos_of_pos hδ_pos)
      have hstrict : (lam / δ ^ 2) * (L_RHS * (δ ^ 2 + δ)) < (lam / δ ^ 2) * 1 :=
        mul_lt_mul_of_pos_left hL_lt_1 hlam_δ2_pos
      rw [mul_one] at hstrict
      exact lt_of_le_of_lt (hrhs_diff.trans hmul_le) hstrict
    have hw_sub : optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀) < deriv (deriv w) y₀ := by
      have hg_ode := hddg_eq y₀ (hIcc_Iy hy₀_Icc)
      have habs_le := le_abs_self
        (optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀) -
          optGraphGeodRHS q_opt y₀ (g_chord y₀) (deriv g_chord y₀))
      linarith only [hddw_y₀, hg_ode, habs_le, hrhs_lt]
    obtain ⟨hp_mem, hsupp⟩ :=
      strict_support_of_strict_subsolution_in_flow_chart4 hfam.H_sub_H0 hU_fl_open
        (fun q hq => (hU_fl_erg hq).1) hδ_ϕ_pos hr_y_pos hr_s_pos
        (fun y hy => (hv_S_abs_raw y hy).1)
        hΨ_cd hΨ_inv_cd hmaps_Bz_Ufl hmaps_Ufl_Bz hleft_fl hright_fl hdet_Bz
        (fun z hz hlt => (hBz_under_raw z hz hlt).1) hBz_graph
        hρ_sq_cd hρ_sq_pos hβ_fl_cd hq_opt_cd hq_opt_symm hq_opt_det
        hmetric_chr_beta_on_le hδ_pos hδ_lt_ry hy₀_Ioo hw_cd hw_le_v hw_y₀ hw_sub
    exact maximal_ext_no_strict_T_null_convex_support4 hε₀ hfam hmax hp_mem hsupp
  exact ⟨U_fl, Z₃_tilde, ρ_tilde, α_s, δ_ϕ, r_y, r_s, r_conv, δ,
    Ψ_flow, Ψ_flow_inv, v_S, ρ_sq, β_fl, q_opt, c, vc, ac, I_y, u_inv, g_chord,
    hU_fl_open, hq0_Ufl, hU_fl_erg, hZ₃_cd, hρ_tilde_props,
    hδ_ϕ_pos, hr_y_pos, hr_s_pos, hr_conv_pos, hδ_pos, hδ_lt_ry,
    hv_S_0, fun y hy => (hv_S_abs_raw y hy).1,
    hΨ_cd, hΨ_inv_cd, hmaps_Bz_Ufl, hmaps_Ufl_Bz, hleft_fl, hright_fl, hdet_Bz,
    hΨ_flow_0, hΨ_inv_q0, hΨ_flow_p0, hjac_0_col2,
    fun z hz hlt => (hBz_under_raw z hz hlt).1, hBz_graph, hBz_pointed,
    hρ_sq_cd, hρ_sq_pos, hβ_fl_cd, hq_opt_cd, hq_opt_symm, hq_opt_det, hq_opt_posDef,
    hmetric_chr_beta_on_le, hc_cd, hc_U₂, hc_hd, hvc_hd, hc_geod,
    hquad_eq, hquad0_pos, hvc0_ge_δ,
    hIy_open, hIcc_Iy, hmaps_inv, hleft_inv, hc_uinv,
    hu_inv_cd, hg_cd, hv_eq_g⟩


/-! ### 3. Two-sided `4D` null geodesic realization on `{F = 0}` and line-cone slab collapse -/

/-- Unique `4D` stationary-horizontal reconstruction of a unit-Euclidean `T`-orthogonal vector over
`q ∈ S.openErgoregion3`: any `v₀ : Vec4` with `euclidSq4 v₀ = 1` and `g_p(T, v₀) = 0`
(`spatialProj4 p = q`) satisfies `v₀ = horLift4 S q (spatialProj4 v₀)` and `spatialProj4 v₀ ≠ 0`;
moreover, any positive proportionality of spatial projections forces equality in `ℝ⁴`. -/
private lemma horLift4_eq_of_unit_T_orth4
    (S : RotatingDegenerateVacuumExterior4)
    {p : Vec4} (hq : spatialProj4 p ∈ S.openErgoregion3)
    {v₀ : Vec4} (hunit : euclidSq4 v₀ = 1)
    (horth : bilinForm4 (S.g p) (stationaryVec4 p) v₀ = 0) :
    v₀ = horLift4 S (spatialProj4 p) (spatialProj4 v₀) ∧
    spatialProj4 v₀ ≠ 0 := by
  let q := spatialProj4 p
  have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.1
  have hp_eta : p = spacetimePoint4 (p 0) q := (spacetimePoint4_eta p).symm
  have hgm : S.g p = S.g (spacetimePoint4 0 q) := by
    conv_lhs => rw [hp_eta]
    exact S.metric_spacetimePoint4_eq hqΩ (p 0)
  have hg00_pos : 0 < S.g (spacetimePoint4 0 q) 0 0 := by
    have h := hq.2
    rwa [S.killingNorm_stationary_eq_g00] at h
  have horth0 : S.g (spacetimePoint4 0 q) 0 0 * v₀ 0 +
      ∑ i : Fin 3, S.g (spacetimePoint4 0 q) 0 i.succ * v₀ i.succ = 0 := by
    have h0 := horth
    rw [hgm] at h0
    unfold bilinForm4 stationaryVec4 at h0
    simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at h0
    norm_num at h0
    simp only [Fin.sum_univ_three, Fin.isValue]
    have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    rw [h1, h2, h3]
    linarith only [h0]
  have hv_eq : v₀ = horLift4 S q (spatialProj4 v₀) := by
    ext μ
    refine Fin.cases ?_ ?_ μ
    · unfold horLift4
      have hc0 : ∀ (t : ℝ) (u : Vec3), spacetimePoint4 t u 0 = t := fun _ _ => rfl
      rw [hc0]
      have hne : S.g (spacetimePoint4 0 q) 0 0 ≠ 0 := ne_of_gt hg00_pos
      have hsp : ∀ i : Fin 3, (spatialProj4 v₀) i = v₀ i.succ := fun _ => rfl
      simp_rw [hsp]
      rw [eq_div_iff hne]
      linarith only [horth0]
    · intro i
      rfl
  refine ⟨hv_eq, ?_⟩
  intro hsp0
  have hv0 : v₀ = 0 := by
    rw [hv_eq, hsp0]
    ext μ
    refine Fin.cases ?_ ?_ μ
    · unfold horLift4
      have hc0 : ∀ (t : ℝ) (u : Vec3), spacetimePoint4 t u 0 = t := fun _ _ => rfl
      rw [hc0]
      simp
    · intro i; rfl
  rw [hv0] at hunit
  unfold euclidSq4 euclidSqFin at hunit
  simp at hunit

/-- Uniqueness of Euclidean-arclength `T`-orthogonal null geodesics on `[a, b]` from matching
initial position and velocity at `s₀ ∈ [a, b]`. -/
private lemma euclidUnitTOrthNullGeod_unique_on_Icc4
    (S : RotatingDegenerateVacuumExterior4)
    {a b s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b)
    {γ₁ v₁ γ₂ v₂ : ℝ → Vec4}
    (hgeo₁ : IsEuclidUnitTOrthNullGeodOn4 S a b γ₁ v₁)
    (hgeo₂ : IsEuclidUnitTOrthNullGeodOn4 S a b γ₂ v₂)
    (hγ0 : γ₁ s₀ = γ₂ s₀) (hv0 : v₁ s₀ = v₂ s₀) :
    ∀ s ∈ Icc a b, γ₁ s = γ₂ s ∧ v₁ s = v₂ s := by
  let U8 : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Ω₃}
  have hU8_open : IsOpen U8 :=
    (isOpen_stationaryCylinder4 S.isOpen_Ω₃).preimage contDiff_unpackX44.continuous
  have hF8_cd1 : ContDiffOn ℝ 1 (euclidGeodVec8 S.g) U8 :=
    (contDiffOn_euclidGeodVec8 S).of_le (by simp)
  let z₁ : ℝ → (Fin 8 → ℝ) := fun s => pack44 (γ₁ s) (v₁ s)
  let z₂ : ℝ → (Fin 8 → ℝ) := fun s => pack44 (γ₂ s) (v₂ s)
  have hz_eq := ode_unique_on_Icc hU8_open hF8_cd1 hs₀
    (fun s hs => by
      show unpackX44 (pack44 (γ₁ s) (v₁ s)) ∈ stationaryCylinder4 S.Ω₃
      rw [unpackX44_pack44]; exact S.Q_sub_Ω₃ (hgeo₁.in_exterior s hs))
    (fun s hs => by
      show unpackX44 (pack44 (γ₂ s) (v₂ s)) ∈ stationaryCylinder4 S.Ω₃
      rw [unpackX44_pack44]; exact S.Q_sub_Ω₃ (hgeo₂.in_exterior s hs))
    (fun s hs k => by
      have hk := (hasDerivAt_pack44_iff (γ := γ₁) (v := v₁)
        (dγ := v₁ s) (dv := euclidGeodAccelVec4 S.g (γ₁ s) (v₁ s)) (s := s)).mpr
        ⟨hgeo₁.deriv_pos s hs, hgeo₁.deriv_vel s hs⟩ k
      simpa [z₁, euclidGeodVec8] using hk)
    (fun s hs k => by
      have hk := (hasDerivAt_pack44_iff (γ := γ₂) (v := v₂)
        (dγ := v₂ s) (dv := euclidGeodAccelVec4 S.g (γ₂ s) (v₂ s)) (s := s)).mpr
        ⟨hgeo₂.deriv_pos s hs, hgeo₂.deriv_vel s hs⟩ k
      simpa [z₂, euclidGeodVec8] using hk)
    (by show pack44 (γ₁ s₀) (v₁ s₀) = pack44 (γ₂ s₀) (v₂ s₀); rw [hγ0, hv0])
  intro s hs
  have hzs := hz_eq s hs
  refine ⟨?_, ?_⟩
  · have h := congr_arg unpackX44 hzs
    simpa [z₁, z₂] using h
  · have h := congr_arg unpackV44 hzs
    simpa [z₁, z₂] using h

/-- Two-sided `4D` Euclidean-arclength `T`-orthogonal null geodesic lift centered at an interior
point `u₀` of a `3D` `quotientMetric3 S`-null pregeodesic `γ₃ : (u₀ - 2η, u₀ + 2η) → S.openErgoregion3`
admitting a smooth left-inverse coordinate `G_u` (`G_u (γ₃ t) = t` on `[u₀ - η, u₀ + η]`). -/
private lemma lift_3d_null_pregeod_at_point_to_twoSided_euclidGeod4
    (S : RotatingDegenerateVacuumExterior4)
    {u₀ η : ℝ} (hη_pos : 0 < η)
    {γ₃ V₃ A₃ : ℝ → Vec3}
    (hγ₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ₃ (Ioo (u₀ - 2 * η) (u₀ + 2 * η)))
    (hγ₃_erg : ∀ t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η), γ₃ t ∈ S.openErgoregion3)
    (hγ₃_hd : ∀ t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η), ∀ i : Fin 3,
      HasDerivAt (fun r => γ₃ r i) (V₃ t i) t)
    (hV₃_hd : ∀ t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η), ∀ i : Fin 3,
      HasDerivAt (fun r => V₃ r i) (A₃ t i) t)
    (hV₃_ne : ∀ t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η), V₃ t ≠ 0)
    (hV₃_null : ∀ t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η),
      quadForm3 (quotientMetric3 S (γ₃ t)) (V₃ t) = 0)
    (hV₃_pre : ∀ t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η), ∃ κ : ℝ, ∀ k : Fin 3,
      A₃ t k + ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 (quotientMetric3 S) (γ₃ t) k i j * V₃ t i * V₃ t j =
        κ * V₃ t k)
    {V_chart : Set Vec3} (hVc_open : IsOpen V_chart)
    {G_u : Vec3 → ℝ} (hGu_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_u V_chart)
    (hGu_left : ∀ t ∈ Icc (u₀ - η) (u₀ + η), γ₃ t ∈ V_chart ∧ G_u (γ₃ t) = t)
    {p v₀ : Vec4} {c_pos : ℝ} (hc_pos : 0 < c_pos)
    (hp_sp : spatialProj4 p = γ₃ u₀)
    (hv₀_unit : euclidSq4 v₀ = 1)
    (hv₀_orth : bilinForm4 (S.g p) (stationaryVec4 p) v₀ = 0)
    (hV₃_u₀ : V₃ u₀ = c_pos • spatialProj4 v₀) :
    ∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
      0 < η₄ ∧
      IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
      γ_surf 0 = p ∧
      v_surf 0 = v₀ ∧
      (∀ τ ∈ Icc (-η₄) η₄, spatialProj4 (γ_surf τ) ∈ γ₃ '' Icc (u₀ - η) (u₀ + η)) ∧
      (∀ η' ∈ Ioc 0 η₄, ∃ ε_u > 0,
        Ioo (u₀ - ε_u) (u₀ + ε_u) ⊆ Icc (u₀ - η) (u₀ + η) ∧
        ∀ u ∈ Ioo (u₀ - ε_u) (u₀ + ε_u),
          ∃ τ ∈ Icc (-η') η', spatialProj4 (γ_surf τ) = γ₃ u) := by
  have ha' : u₀ - 2 * η < u₀ - η := by linarith only [hη_pos]
  have hab : u₀ - η ≤ u₀ + η := by linarith only [hη_pos]
  have hb' : u₀ + η < u₀ + 2 * η := by linarith only [hη_pos]
  obtain ⟨hS_nn, _, γ_euc, v_euc, hsp0, hspL, hsp_in, hsurj_t, hγ_hd, hv_hd, hconstr⟩ :=
    lift_quotientNullPregeodesic3_to_euclidUnitTOrthNullGeod4 S ha' hab hb'
      hγ₃_cd hγ₃_erg hγ₃_hd hV₃_hd hV₃_ne hV₃_null hV₃_pre
  let S_len : ℝ := ∫ t in (u₀ - η)..(u₀ + η), Real.sqrt (euclidSq4 (horLift4 S (γ₃ t) (V₃ t)))
  let τ_s : ℝ → ℝ := fun s => G_u (spatialProj4 (γ_euc s))
  let dτ_s : ℝ → ℝ := fun s => dirDeriv3 G_u (spatialProj4 (γ_euc s)) (spatialProj4 (v_euc s))
  have hτ_prop : ∀ s ∈ Icc 0 S_len,
      τ_s s ∈ Icc (u₀ - η) (u₀ + η) ∧
      spatialProj4 (γ_euc s) ∈ V_chart ∧
      spatialProj4 (γ_euc s) = γ₃ (τ_s s) := by
    intro s hs
    obtain ⟨t, ht, hsp⟩ := hsp_in s hs
    have hτ_eq : τ_s s = t := by dsimp [τ_s]; rw [hsp, (hGu_left t ht).2]
    refine ⟨by rwa [hτ_eq], ?_, by rw [hsp, hτ_eq]⟩
    rw [hsp]; exact (hGu_left t ht).1
  have hτ_0 : τ_s 0 = u₀ - η := by
    dsimp [τ_s]; rw [hsp0, (hGu_left (u₀ - η) ⟨le_rfl, hab⟩).2]
  have hτ_L : τ_s S_len = u₀ + η := by
    dsimp [τ_s]; rw [hspL, (hGu_left (u₀ + η) ⟨hab, le_rfl⟩).2]
  have hS_pos : 0 < S_len := by
    refine lt_of_le_of_ne hS_nn fun h0 => ?_
    have h1 := hτ_0
    rw [h0] at h1
    linarith only [h1, hτ_L, hη_pos]
  have hτ_hd : ∀ s ∈ Icc 0 S_len, HasDerivAt τ_s (dτ_s s) s := by
    intro s hs
    have hGu_d : DifferentiableAt ℝ G_u (spatialProj4 (γ_euc s)) :=
      ((hGu_cd.contDiffAt (hVc_open.mem_nhds (hτ_prop s hs).2.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec3 hGu_d fun i => hγ_hd s hs i.succ
  have hdτ_cont : ContinuousOn dτ_s (Icc 0 S_len) := by
    have hsp_γ_cont : ContinuousOn (fun s => spatialProj4 (γ_euc s)) (Icc 0 S_len) :=
      continuousOn_pi.mpr fun i s hs => (hγ_hd s hs i.succ).continuousAt.continuousWithinAt
    have hsp_v_cont : ∀ i : Fin 3, ContinuousOn (fun s => v_euc s i.succ) (Icc 0 S_len) :=
      fun i s hs => (hv_hd s hs i.succ).continuousAt.continuousWithinAt
    unfold dτ_s dirDeriv3
    refine continuousOn_finsetSum univ fun i _ => (hsp_v_cont i).mul ?_
    exact ((contDiffOn_pderiv3_top i hVc_open hGu_cd).continuousOn).comp
      hsp_γ_cont (fun s hs => (hτ_prop s hs).2.1)
  have hsp_vel : ∀ s ∈ Ioo 0 S_len, spatialProj4 (v_euc s) = (dτ_s s) • V₃ (τ_s s) := by
    intro s hs
    have hs_cc : s ∈ Icc 0 S_len := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hτ_Ioo : τ_s s ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η) := by
      have hcc := (hτ_prop s hs_cc).1
      exact ⟨lt_of_lt_of_le ha' hcc.1, lt_of_le_of_lt hcc.2 hb'⟩
    ext i
    have hev : (fun r => γ₃ (τ_s r) i) =ᶠ[𝓝 s] (fun r => spatialProj4 (γ_euc r) i) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact ((hτ_prop r ⟨le_of_lt hr.1, le_of_lt hr.2⟩).2.2 ▸ rfl)
    have hd1 : HasDerivAt (fun r => γ₃ (τ_s r) i) (V₃ (τ_s s) i * dτ_s s) s :=
      (hγ₃_hd (τ_s s) hτ_Ioo i).comp s (hτ_hd s hs_cc)
    have hd2 : HasDerivAt (fun r => spatialProj4 (γ_euc r) i) (v_euc s i.succ) s :=
      hγ_hd s hs_cc i.succ
    have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    simp only [spatialProj4, Pi.smul_apply, smul_eq_mul]
    linarith only [heq]
  have hdτ_ne : ∀ s ∈ Ioo 0 S_len, dτ_s s ≠ 0 := by
    intro s hs h0
    have hs_cc : s ∈ Icc 0 S_len := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hτ_Ioo : τ_s s ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η) := by
      have hcc := (hτ_prop s hs_cc).1
      exact ⟨lt_of_lt_of_le ha' hcc.1, lt_of_le_of_lt hcc.2 hb'⟩
    have hq_erg : spatialProj4 (γ_euc s) ∈ S.openErgoregion3 := by
      rw [(hτ_prop s hs_cc).2.2]; exact hγ₃_erg (τ_s s) hτ_Ioo
    have hsp_ne := (horLift4_eq_of_unit_T_orth4 S hq_erg (hconstr s hs_cc).1 (hconstr s hs_cc).2.2).2
    apply hsp_ne
    rw [hsp_vel s hs, h0, zero_smul]
  have hdτ_pos : ∀ s ∈ Ioo 0 S_len, 0 < dτ_s s := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope τ_s dτ_s hS_pos
      (fun r hr => (hτ_hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => hτ_hd r ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
    have hξ_pos : 0 < dτ_s ξ := by
      rw [hslope, hτ_L, hτ_0, sub_zero]
      have hnum : (u₀ + η) - (u₀ - η) = 2 * η := by ring
      rw [hnum]
      exact div_pos (by linarith only [hη_pos]) hS_pos
    intro s hs
    by_contra hle
    push Not at hle
    have hs_neg : dτ_s s < 0 := lt_of_le_of_ne hle (hdτ_ne s hs)
    have h0_mem : (0 : ℝ) ∈ dτ_s '' Ioo 0 S_len :=
      isPreconnected_Ioo.intermediate_value hs hξ (hdτ_cont.mono Ioo_subset_Icc_self)
        ⟨le_of_lt hs_neg, le_of_lt hξ_pos⟩
    rcases h0_mem with ⟨r, hr, hr0⟩
    exact hdτ_ne r hr hr0
  have hτ_mono : StrictMonoOn τ_s (Icc 0 S_len) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 S_len)
      (fun r hr => (hτ_hd r hr).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hτ_hd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
    exact hdτ_pos s hs
  obtain ⟨s_star, hs_star_cc, hsp_star⟩ :=
    hsurj_t u₀ ⟨by linarith only [hη_pos], by linarith only [hη_pos]⟩
  have hτ_star : τ_s s_star = u₀ := by
    dsimp [τ_s]; rw [hsp_star, (hGu_left u₀ ⟨by linarith only [hη_pos], by linarith only [hη_pos]⟩).2]
  have hs_star_ne0 : s_star ≠ 0 := fun h0 => by
    rw [h0, hτ_0] at hτ_star; linarith only [hτ_star, hη_pos]
  have hs_star_neL : s_star ≠ S_len := fun hL => by
    rw [hL, hτ_L] at hτ_star; linarith only [hτ_star, hη_pos]
  have hs_star_Ioo : s_star ∈ Ioo 0 S_len :=
    ⟨lt_of_le_of_ne hs_star_cc.1 hs_star_ne0.symm,
     lt_of_le_of_ne hs_star_cc.2 hs_star_neL⟩
  -- Verify `v_euc s_star = v₀`
  have hu₀_Ioo : u₀ ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η) :=
    ⟨by linarith only [hη_pos], by linarith only [hη_pos]⟩
  have hq_u₀_erg : γ₃ u₀ ∈ S.openErgoregion3 := hγ₃_erg u₀ hu₀_Ioo
  have hv₀_lift : v₀ = horLift4 S (γ₃ u₀) (spatialProj4 v₀) := by
    have h := (horLift4_eq_of_unit_T_orth4 S (by rwa [hp_sp]) hv₀_unit hv₀_orth).1
    rwa [hp_sp] at h
  have hveuc_lift : v_euc s_star = horLift4 S (γ₃ u₀) (spatialProj4 (v_euc s_star)) := by
    have h := (horLift4_eq_of_unit_T_orth4 S (by rwa [hsp_star])
      (hconstr s_star hs_star_cc).1 (hconstr s_star hs_star_cc).2.2).1
    rwa [hsp_star] at h
  let α_pos : ℝ := dτ_s s_star * c_pos
  have hα_pos : 0 < α_pos := mul_pos (hdτ_pos s_star hs_star_Ioo) hc_pos
  have hsp_prop : spatialProj4 (v_euc s_star) = α_pos • spatialProj4 v₀ := by
    rw [hsp_vel s_star hs_star_Ioo, hτ_star, hV₃_u₀, smul_smul]
  have hhor_smul : horLift4 S (γ₃ u₀) (α_pos • spatialProj4 v₀) =
      α_pos • horLift4 S (γ₃ u₀) (spatialProj4 v₀) := by
    have hc0 : ∀ (t : ℝ) (u : Vec3), spacetimePoint4 t u 0 = t := fun _ _ => rfl
    ext μ
    refine Fin.cases ?_ ?_ μ
    · change (horLift4 S (γ₃ u₀) (α_pos • spatialProj4 v₀)) 0 =
        α_pos * (horLift4 S (γ₃ u₀) (spatialProj4 v₀)) 0
      unfold horLift4
      rw [hc0, hc0]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    · intro i; rfl
  have hveuc_smul : v_euc s_star = α_pos • v₀ := by
    rw [hveuc_lift, hsp_prop, hhor_smul, ← hv₀_lift]
  have hα_eq1 : α_pos = 1 := by
    have h1 : euclidSq4 (v_euc s_star) = 1 := (hconstr s_star hs_star_cc).1
    have hsc : euclidSq4 (α_pos • v₀) = α_pos ^ 2 * euclidSq4 v₀ := by
      unfold euclidSq4 euclidSqFin
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [hveuc_smul, hsc, hv₀_unit, mul_one] at h1
    nlinarith [h1, hα_pos]
  have hveuc_eq : v_euc s_star = v₀ := by rw [hveuc_smul, hα_eq1, one_smul]
  -- Center and time-shift `(γ_euc, v_euc)` around `s_star` on `[-η₄, η₄]`
  let η₄ : ℝ := min s_star (S_len - s_star)
  have hη₄_pos : 0 < η₄ := lt_min hs_star_Ioo.1 (sub_pos.mpr hs_star_Ioo.2)
  let τ₀ : ℝ := p 0 - γ_euc s_star 0
  let γ_surf : ℝ → Vec4 := fun τ => stationaryFlow4 τ₀ (γ_euc (s_star + τ))
  let v_surf : ℝ → Vec4 := fun τ => v_euc (s_star + τ)
  have hshift_in : ∀ τ ∈ Icc (-η₄) η₄, s_star + τ ∈ Icc 0 S_len := by
    intro τ hτ
    have h1 : η₄ ≤ s_star := min_le_left _ _
    have h2 : η₄ ≤ S_len - s_star := min_le_right _ _
    exact ⟨by linarith only [hτ.1, h1], by linarith only [hτ.2, h2]⟩
  have hsp_flow : ∀ x : Vec4, spatialProj4 (stationaryFlow4 τ₀ x) = spatialProj4 x := by
    intro x; ext i; rfl
  have hγ_erg_s : ∀ s ∈ Icc 0 S_len, spatialProj4 (γ_euc s) ∈ S.openErgoregion3 := by
    intro s hs
    rw [(hτ_prop s hs).2.2]
    have hcc := (hτ_prop s hs).1
    exact hγ₃_erg (τ_s s) ⟨lt_of_lt_of_le ha' hcc.1, lt_of_le_of_lt hcc.2 hb'⟩
  have hgeo_surf : IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf :=
    { le_endpoints := by linarith only [hη₄_pos]
      in_exterior := fun τ hτ => by
        show spatialProj4 (γ_surf τ) ∈ S.Q
        dsimp [γ_surf]; rw [hsp_flow]
        exact (hγ_erg_s _ (hshift_in τ hτ)).1
      deriv_pos := fun τ hτ μ => by
        have hsh : HasDerivAt (fun r : ℝ => s_star + r) 1 τ := by
          simpa using (hasDerivAt_id τ).const_add s_star
        refine Fin.cases ?_ ?_ μ
        · have hc0 : (fun r => γ_surf r 0) = fun r => γ_euc (s_star + r) 0 + τ₀ := by
            ext r; rfl
          rw [hc0]
          exact (((hγ_hd (s_star + τ) (hshift_in τ hτ) 0).comp τ hsh).add_const τ₀).congr_deriv
            (mul_one _)
        · intro i
          have hci : (fun r => γ_surf r i.succ) = fun r => γ_euc (s_star + r) i.succ := by
            ext r; rfl
          rw [hci]
          exact ((hγ_hd (s_star + τ) (hshift_in τ hτ) i.succ).comp τ hsh).congr_deriv (mul_one _)
      deriv_vel := fun τ hτ μ => by
        have hsh : HasDerivAt (fun r : ℝ => s_star + r) 1 τ := by
          simpa using (hasDerivAt_id τ).const_add s_star
        have hxΩ : γ_euc (s_star + τ) ∈ stationaryCylinder4 S.Ω₃ :=
          S.Q_sub_Ω₃ (hγ_erg_s _ (hshift_in τ hτ)).1
        have hd := (hv_hd (s_star + τ) (hshift_in τ hτ) μ).comp τ hsh
        rw [mul_one, ← euclidGeodAccelVec4_stationaryFlow4 S τ₀ hxΩ (v_euc (s_star + τ))] at hd
        exact hd
      unit_speed := fun τ hτ => (hconstr (s_star + τ) (hshift_in τ hτ)).1
      null_vel := fun τ hτ => by
        have hqΩ : spatialProj4 (γ_euc (s_star + τ)) ∈ S.Ω₃ :=
          S.Q_sub_Ω₃ (hγ_erg_s _ (hshift_in τ hτ)).1
        have hgm : S.g (γ_surf τ) = S.g (γ_euc (s_star + τ)) := by
          dsimp [γ_surf, stationaryFlow4]
          rw [S.metric_spacetimePoint4_eq hqΩ]
          conv_rhs => rw [← spacetimePoint4_eta (γ_euc (s_star + τ))]
          exact (S.metric_spacetimePoint4_eq hqΩ _).symm
        rw [hgm]
        exact (hconstr (s_star + τ) (hshift_in τ hτ)).2.1
      orth_T := fun τ hτ => by
        have hqΩ : spatialProj4 (γ_euc (s_star + τ)) ∈ S.Ω₃ :=
          S.Q_sub_Ω₃ (hγ_erg_s _ (hshift_in τ hτ)).1
        have hgm : S.g (γ_surf τ) = S.g (γ_euc (s_star + τ)) := by
          dsimp [γ_surf, stationaryFlow4]
          rw [S.metric_spacetimePoint4_eq hqΩ]
          conv_rhs => rw [← spacetimePoint4_eta (γ_euc (s_star + τ))]
          exact (S.metric_spacetimePoint4_eq hqΩ _).symm
        have hT : stationaryVec4 (γ_surf τ) = stationaryVec4 (γ_euc (s_star + τ)) := rfl
        rw [hgm, hT]
        exact (hconstr (s_star + τ) (hshift_in τ hτ)).2.2 }
  refine ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo_surf, ?_, ?_, ?_, ?_⟩
  · dsimp [γ_surf, stationaryFlow4, τ₀]
    rw [add_zero, add_sub_cancel, hsp_star, ← hp_sp, spacetimePoint4_eta]
  · dsimp [v_surf]; rw [add_zero, hveuc_eq]
  · intro τ hτ
    dsimp [γ_surf]; rw [hsp_flow]
    exact ⟨τ_s (s_star + τ), (hτ_prop _ (hshift_in τ hτ)).1, (hτ_prop _ (hshift_in τ hτ)).2.2.symm⟩
  · intro η' hη'
    have hsm : s_star - η' ∈ Icc 0 S_len := by
      have := hshift_in (-η') ⟨neg_le_neg hη'.2, by linarith only [hη'.1, hη₄_pos]⟩
      simpa [sub_eq_add_neg] using this
    have hsp : s_star + η' ∈ Icc 0 S_len :=
      hshift_in η' ⟨by linarith only [hη'.1, hη₄_pos], hη'.2⟩
    have hlt_m : τ_s (s_star - η') < u₀ := by
      rw [← hτ_star]; exact hτ_mono hsm hs_star_cc (by linarith only [hη'.1])
    have hlt_p : u₀ < τ_s (s_star + η') := by
      rw [← hτ_star]; exact hτ_mono hs_star_cc hsp (by linarith only [hη'.1])
    let ε_u : ℝ := min (u₀ - τ_s (s_star - η')) (τ_s (s_star + η') - u₀)
    have hε_u_pos : 0 < ε_u := lt_min (sub_pos.mpr hlt_m) (sub_pos.mpr hlt_p)
    have hsub_τ : Ioo (u₀ - ε_u) (u₀ + ε_u) ⊆ Icc (τ_s (s_star - η')) (τ_s (s_star + η')) := by
      intro u hu
      have h1 : ε_u ≤ u₀ - τ_s (s_star - η') := min_le_left _ _
      have h2 : ε_u ≤ τ_s (s_star + η') - u₀ := min_le_right _ _
      exact ⟨by linarith only [hu.1, h1], by linarith only [hu.2, h2]⟩
    refine ⟨ε_u, hε_u_pos, ?_, ?_⟩
    · intro u hu
      have hu' := hsub_τ hu
      exact ⟨(hτ_prop _ hsm).1.1.trans hu'.1, hu'.2.trans (hτ_prop _ hsp).1.2⟩
    · intro u hu
      have hsub_s : Icc (s_star - η') (s_star + η') ⊆ Icc 0 S_len :=
        fun s hs => ⟨hsm.1.trans hs.1, hs.2.trans hsp.2⟩
      obtain ⟨s, hs, hτs⟩ := intermediate_value_Icc
        (by linarith only [hη'.1] : s_star - η' ≤ s_star + η')
        (fun r hr => (hτ_hd r (hsub_s hr)).continuousAt.continuousWithinAt)
        (hsub_τ hu)
      refine ⟨s - s_star, ⟨by linarith only [hs.1], by linarith only [hs.2]⟩, ?_⟩
      dsimp [γ_surf]; rw [hsp_flow, add_sub_cancel]
      rw [(hτ_prop s (hsub_s hs)).2.2, hτs]


/-- Time-reversal symmetry of `IsEuclidUnitTOrthNullGeodOn4`: if `(γ, v)` solves the Euclidean
unit-speed `T`-orthogonal null geodesic system on `[-η, η]`, then `(τ ↦ γ (-τ), τ ↦ -v (-τ))`
solves the same system on `[-η, η]`. -/
private lemma isEuclidUnitTOrthNullGeodOn4_time_reverse
    (S : RotatingDegenerateVacuumExterior4)
    {η : ℝ} {γ v : ℝ → Vec4}
    (hgeo : IsEuclidUnitTOrthNullGeodOn4 S (-η) η γ v) :
    IsEuclidUnitTOrthNullGeodOn4 S (-η) η (fun τ => γ (-τ)) (fun τ => -v (-τ)) := by
  have hneg_mem : ∀ τ ∈ Icc (-η) η, -τ ∈ Icc (-η) η :=
    fun τ hτ => ⟨by linarith only [hτ.2], by linarith only [hτ.1]⟩
  have hacc_even : ∀ (x w : Vec4) (μ : Fin 4),
      euclidGeodAccelVec4 S.g x (-w) μ = euclidGeodAccelVec4 S.g x w μ := by
    intro x w μ
    unfold euclidGeodAccelVec4 euclidGeodScale4
    simp only [Pi.neg_apply, Fin.sum_univ_four]
    ring
  exact
    { le_endpoints := hgeo.le_endpoints
      in_exterior := fun τ hτ => hgeo.in_exterior (-τ) (hneg_mem τ hτ)
      deriv_pos := fun τ hτ μ => by
        have hd := (hgeo.deriv_pos (-τ) (hneg_mem τ hτ) μ).comp τ (hasDerivAt_id τ).neg
        exact hd.congr_deriv (by simp [Pi.neg_apply])
      deriv_vel := fun τ hτ μ => by
        have hd := ((hgeo.deriv_vel (-τ) (hneg_mem τ hτ) μ).comp τ (hasDerivAt_id τ).neg).neg
        refine hd.congr_deriv ?_
        rw [hacc_even]
        ring
      unit_speed := fun τ hτ => by
        have h1 := hgeo.unit_speed (-τ) (hneg_mem τ hτ)
        unfold euclidSq4 euclidSqFin at h1 ⊢
        simpa [Pi.neg_apply] using h1
      null_vel := fun τ hτ => by
        have h1 := hgeo.null_vel (-τ) (hneg_mem τ hτ)
        unfold quadForm4 bilinForm4 at h1 ⊢
        simpa [Pi.neg_apply] using h1
      orth_T := fun τ hτ => by
        have h1 := hgeo.orth_T (-τ) (hneg_mem τ hτ)
        have hsc : bilinForm4 (S.g (γ (-τ))) (stationaryVec4 (γ (-τ))) (-v (-τ)) =
            -bilinForm4 (S.g (γ (-τ))) (stationaryVec4 (γ (-τ))) (v (-τ)) := by
          unfold bilinForm4; simp only [Pi.neg_apply, Fin.sum_univ_four]; ring
        change bilinForm4 (S.g (γ (-τ))) (stationaryVec4 (γ (-τ))) (-v (-τ)) = 0
        rw [hsc, h1, neg_zero] }

/-- Global `C^∞` optical phase primitive `Φ_int k : ℝ → ℝ` (`Φ_int k 0 = 0`) satisfying
`(Φ_int k)'(u) = k - (β_0(c u) vc_0(u) + β_1(c u) vc_1(u))` on an open neighborhood
`W_u ⊆ (-1/4, 5/4)` of any compact subset `K_u ⊆ (-1/4, 5/4)`. -/
private lemma exists_optical_phi_primitive
    {U₂ : Set Vec2} {β_fl : Fin 2 → Vec2 → ℝ}
    (hβ_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a) U₂)
    {c vc : ℝ → Vec2}
    (hc_cd : ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)))
    (hc_U₂ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ U₂)
    (hc_hd : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
      HasDerivAt (fun r => c r a) (vc u a) u)
    {K_u : Set ℝ} (hKu_cpt : IsCompact K_u)
    (hKu_sub : K_u ⊆ Ioo (-1 / 4 : ℝ) (5 / 4)) :
    ∃ (W_u : Set ℝ) (Φ_int : ℝ → ℝ → ℝ),
      IsOpen W_u ∧ K_u ⊆ W_u ∧ W_u ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) ∧
      (∀ k : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Φ_int k)) ∧
      (∀ k u : ℝ, Φ_int k u - Φ_int (-k) u = 2 * k * u) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Φ_int p.1 p.2) ∧
      (∀ k : ℝ, ∀ u ∈ W_u,
        HasDerivAt (Φ_int k) (k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1)) u) := by
  have hvc_cd : ContDiffOn ℝ (⊤ : ℕ∞) vc (Ioo (-1 / 4 : ℝ) (5 / 4)) := by
    rw [contDiffOn_pi]
    intro a u hu
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => c r a) u :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) a).contDiff.comp_contDiffOn
        hc_cd).contDiffAt (isOpen_Ioo.mem_nhds hu))
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => fderiv ℝ (fun t => c t a) r 1) u :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp u
        (hca.fderiv_right (by simp))
    have hev : (fun r => vc r a) =ᶠ[𝓝 u] fun r => fderiv ℝ (fun t => c t a) r 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with r hr
      rw [(hc_hd r hr a).hasFDerivAt.fderiv]; simp
    exact (hfd.congr_of_eventuallyEq hev).contDiffWithinAt
  let b_raw : ℝ → ℝ := fun r => β_fl 0 (c r) * vc r 0 + β_fl 1 (c r) * vc r 1
  have hb_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) b_raw (Ioo (-1 / 4 : ℝ) (5 / 4)) := by
    have h0 := ((hβ_cd 0).comp hc_cd hc_U₂).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).comp_contDiffOn hvc_cd)
    have h1 := ((hβ_cd 1).comp hc_cd hc_U₂).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).comp_contDiffOn hvc_cd)
    exact h0.add h1
  let U1 : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (-1 / 4 : ℝ) (5 / 4)}
  let K1 : Set (Fin 1 → ℝ) := (fun r : ℝ => (fun _ : Fin 1 => r)) '' K_u
  have hU1_open : IsOpen U1 := isOpen_Ioo.preimage (continuous_apply 0)
  have hK1_cpt : IsCompact K1 := hKu_cpt.image (continuous_pi fun _ => continuous_id)
  have hK1_U1 : K1 ⊆ U1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact hKu_sub hr
  obtain ⟨W1_fin, K_supp_fin, χ_fin, hW1_open, hKsupp_cpt, hK1_W1, hW1_Ksupp, hKsupp_U1,
    hχ_fin_cd, hχ_fin_one, hχ_fin_zero⟩ :=
    exists_smooth_compact_cutoff_fin hU1_open hK1_cpt hK1_U1
  let emb1 : ℝ → (Fin 1 → ℝ) := fun r _ => r
  have hemb1_cd : ContDiff ℝ (⊤ : ℕ∞) emb1 := contDiff_pi.mpr fun _ => contDiff_id
  let W_u : Set ℝ := emb1 ⁻¹' W1_fin
  let K_supp : Set ℝ := emb1 ⁻¹' K_supp_fin
  let χ₁ : ℝ → ℝ := fun r => χ_fin (emb1 r)
  have hWu_open : IsOpen W_u := hW1_open.preimage hemb1_cd.continuous
  have hKu_Wu : K_u ⊆ W_u := fun r hr => hK1_W1 ⟨r, hr, rfl⟩
  have hWu_Ioo : W_u ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) := fun r hr => hKsupp_U1 (hW1_Ksupp hr)
  have hKsupp_closed : IsClosed K_supp := hKsupp_cpt.isClosed.preimage hemb1_cd.continuous
  have hKsupp_Ioo : K_supp ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) := fun r hr => hKsupp_U1 hr
  have hχ₁_cd : ContDiff ℝ (⊤ : ℕ∞) χ₁ := hχ_fin_cd.comp hemb1_cd
  let b_glob : ℝ → ℝ := fun r => χ₁ r * b_raw r
  have hb_glob_cd : ContDiff ℝ (⊤ : ℕ∞) b_glob := by
    rw [contDiff_iff_contDiffAt]
    intro r₀
    by_cases hr₀ : r₀ ∈ Ioo (-1 / 4 : ℝ) (5 / 4)
    · exact hχ₁_cd.contDiffAt.mul (hb_raw_cd.contDiffAt (isOpen_Ioo.mem_nhds hr₀))
    · have hr₀_not : r₀ ∈ K_suppᶜ := fun h => hr₀ (hKsupp_Ioo h)
      have hev : b_glob =ᶠ[𝓝 r₀] fun _ => 0 := by
        filter_upwards [hKsupp_closed.isOpen_compl.mem_nhds hr₀_not] with r hr
        dsimp [b_glob, χ₁]; rw [hχ_fin_zero (emb1 r) hr, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let B_prim : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, b_glob r
  have hB_hd : ∀ u : ℝ, HasDerivAt B_prim (b_glob u) u :=
    fun u => (hb_glob_cd.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) B_prim := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun u => (hB_hd u).differentiableAt, ?_⟩
    have hder : deriv B_prim = b_glob := funext fun u => (hB_hd u).deriv
    rwa [hder]
  let Φ_int : ℝ → ℝ → ℝ := fun k u => k * u - B_prim u
  refine ⟨W_u, Φ_int, hWu_open, hKu_Wu, hWu_Ioo, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (contDiff_const.mul (contDiff_id (𝕜 := ℝ))).sub hB_cd
  · intro k u
    dsimp [Φ_int]; ring
  · exact (contDiff_fst.mul contDiff_snd).sub (hB_cd.comp contDiff_snd)
  · intro k u hu
    have hb_eq : b_glob u = b_raw u := by
      dsimp [b_glob, χ₁]; rw [hχ_fin_one (emb1 u) hu, one_mul]
    have hd : HasDerivAt (Φ_int k) (k * 1 - b_glob u) u :=
      ((hasDerivAt_id u).const_mul k).sub (hB_hd u)
    rw [mul_one, hb_eq] at hd
    exact hd

/-- Pushforward of an optical characteristic curve `u ↦ ![ϕ_base + (Φ_int k u - Φ_int k u_base), c u 0, c u 1]`
(`k² = quadForm2 (q_opt (c 0)) (vc 0) > 0`) on any open subinterval `J ⊆ (-1/8, 9/8)` staying in
`(-δ_ϕ, δ_ϕ) × (-δ, δ)` to a smooth `3D` `quotientMetric3 S`-null pregeodesic inside `U_fl ∩ frontier H`. -/
private lemma optical_surface_3d_null_pregeodesic
    {S : RotatingDegenerateVacuumExterior4} {H : Set Vec3}
    {U_fl : Set Vec3} (hU_fl_open : IsOpen U_fl) (hU_fl_erg : U_fl ⊆ S.openErgoregion3)
    {δ_ϕ r_y r_s δ : ℝ} (hr_s_pos : 0 < r_s) (hδ_lt_ry : δ < r_y)
    {Ψ_flow Ψ_flow_inv : Vec3 → Vec3} {v_S : ℝ → ℝ}
    {ρ_sq : Vec2 → ℝ} {β_fl : Fin 2 → Vec2 → ℝ} {q_opt : Sym2Field2}
    (hv_S_abs : ∀ y ∈ Ioo (-r_y) r_y, |v_S y| ≤ r_s / 2)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i)
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (hmaps_Bz_Ufl : MapsTo Ψ_flow
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s} U_fl)
    (hleft_fl : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      Ψ_flow_inv (Ψ_flow z) = z)
    (hdet_Bz : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      IsUnit (jacMatrix3 Ψ_flow z).det)
    (hBz_graph : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H)
    (hρ_sq_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hρ_sq_pos : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}, 0 < ρ_sq p)
    (hβ_fl_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_symm : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s},
      (q_opt p).IsSymm)
    (hq_opt_det : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s},
      IsUnit (q_opt p).det)
    (hmetric_chr_beta_on_le : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      z 2 ≤ v_S (z 1) →
        pullbackMetric3 (quotientMetric3 S) Ψ_flow z =
          opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
        (∀ k a b : Fin 3,
          christoffel3 (pullbackMetric3 (quotientMetric3 S) Ψ_flow) z k a b =
            christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
        pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z))
    {c vc ac : ℝ → Vec2} {I_y : Set ℝ} {u_inv g_chord : ℝ → ℝ}
    (hc_cd : ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)))
    (hc_U₂ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      c u ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hc_hd : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
      HasDerivAt (fun r => c r a) (vc u a) u)
    (hvc_hd : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
      HasDerivAt (fun r => vc r a) (ac u a) u)
    (hc_geod : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
      ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
        christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0)
    (hquad_eq : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      quadForm2 (q_opt (c u)) (vc u) = quadForm2 (q_opt (c 0)) (vc 0))
    (hvc0_ge_δ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), δ ≤ vc u 0)
    (hδ_pos : 0 < δ)
    (hIcc_Iy : Icc (-δ) δ ⊆ I_y)
    (hleft_inv : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), u_inv (c u 0) = u)
    (hc_uinv : ∀ y ∈ I_y, c (u_inv y) = ![y, g_chord y])
    (hv_eq_g : ∀ y ∈ Icc (-δ) δ, v_S y = g_chord y)
    {W_u : Set ℝ} (hWu_sub : W_u ⊆ Ioo (-1 / 4 : ℝ) (5 / 4))
    {Φ_int : ℝ → ℝ → ℝ}
    (hΦ_cd : ∀ k : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Φ_int k))
    (hΦ_hd : ∀ k : ℝ, ∀ u ∈ W_u,
      HasDerivAt (Φ_int k) (k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1)) u)
    {ϕ_base u_base k : ℝ}
    (hk_sq : k ^ 2 = quadForm2 (q_opt (c 0)) (vc 0))
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_sub : J ⊆ W_u)
    (hJ_box : ∀ u ∈ J,
      ϕ_base + (Φ_int k u - Φ_int k u_base) ∈ Ioo (-δ_ϕ) δ_ϕ ∧
      c u 0 ∈ Ioo (-δ) δ) :
    let z_curve : ℝ → Vec3 :=
      fun u => ![ϕ_base + (Φ_int k u - Φ_int k u_base), c u 0, c u 1]
    let vz : ℝ → Vec3 :=
      fun u => ![k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1), vc u 0, vc u 1]
    let γ₃ : ℝ → Vec3 := fun u => Ψ_flow (z_curve u)
    let V₃ : ℝ → Vec3 := fun u => (jacMatrix3 Ψ_flow (z_curve u)).mulVec (vz u)
    ContDiffOn ℝ (⊤ : ℕ∞) γ₃ J ∧
    (∀ u ∈ J, z_curve u ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s} ∧
      z_curve u 2 = v_S (z_curve u 1) ∧
      γ₃ u ∈ U_fl ∩ frontier H ∧
      Ψ_flow_inv (γ₃ u) = z_curve u) ∧
    (∀ u ∈ J, ∀ i : Fin 3, HasDerivAt (fun r => γ₃ r i) (V₃ u i) u) ∧
    (∀ u ∈ J, V₃ u ≠ 0) ∧
    (∀ u ∈ J, quadForm3 (quotientMetric3 S (γ₃ u)) (V₃ u) = 0) ∧
    ∃ A₃ : ℝ → Vec3,
      (∀ u ∈ J, ∀ i : Fin 3, HasDerivAt (fun r => V₃ r i) (A₃ u i) u) ∧
      (∀ u ∈ J, ∃ κ : ℝ, ∀ m : Fin 3,
        A₃ u m + ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 (quotientMetric3 S) (γ₃ u) m i j * V₃ u i * V₃ u j =
          κ * V₃ u m) := by
  intro z_curve vz γ₃ V₃
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have hJ_Ioo : J ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) := hJ_sub.trans hWu_sub
  have hz_mem : ∀ u ∈ J, z_curve u ∈ B_z ∧ z_curve u 2 = v_S (z_curve u 1) := by
    intro u hu
    obtain ⟨hϕ_u, hy_u⟩ := hJ_box u hu
    have hy_cc : c u 0 ∈ Icc (-δ) δ := ⟨le_of_lt hy_u.1, le_of_lt hy_u.2⟩
    have hy_ry : c u 0 ∈ Ioo (-r_y) r_y :=
      ⟨by linarith only [hy_u.1, hδ_lt_ry], by linarith only [hy_u.2, hδ_lt_ry]⟩
    have hc1_eq : c u 1 = v_S (c u 0) := by
      have hu_eq : u_inv (c u 0) = u := hleft_inv u (hJ_Ioo hu)
      have hcu := congr_fun (hc_uinv (c u 0) (hIcc_Iy hy_cc)) 1
      rw [hu_eq] at hcu
      dsimp at hcu
      rw [hcu, hv_eq_g (c u 0) hy_cc]
    have hc1_rs : c u 1 ∈ Ioo (-r_s) r_s := by
      rw [hc1_eq]
      have habs := abs_le.mp (hv_S_abs (c u 0) hy_ry)
      exact ⟨by linarith only [habs.1, hr_s_pos], by linarith only [habs.2, hr_s_pos]⟩
    exact ⟨⟨hϕ_u, hy_ry, hc1_rs⟩, hc1_eq⟩
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_curve J := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiffOn_const.add (((hΦ_cd k).contDiffOn).sub contDiffOn_const))
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).comp_contDiffOn
        (hc_cd.mono hJ_Ioo))
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).comp_contDiffOn
        (hc_cd.mono hJ_Ioo))
  have hγ₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ₃ J :=
    contDiffOn_pi.mpr fun i => (hΨ_cd i).comp hz_cd (fun u hu => (hz_mem u hu).1)
  -- Pregeodesic lift in `opticalWarpedMetric3` and pushforward via `Ψ_flow`
  let h : Sym2Field3 := quotientMetric3 S
  have hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_fl :=
    fun i j => (contDiffOn_quotientMetric3 S i j).mono fun q hq =>
      S.Q_sub_Ω₃ (hU_fl_erg hq).1
  have hh_symm : ∀ q ∈ U_fl, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S (hU_fl_erg hq)).symm
  have hh_det : ∀ q ∈ U_fl, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr
      (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S (hU_fl_erg hq)).det_neg)
  let aϕ : ℝ → ℝ := fun u =>
    -((∑ a : Fin 2, ∑ b : Fin 2, pderiv2 a (β_fl b) (c u) * vc u a * vc u b) +
      (β_fl 0 (c u) * ac u 0 + β_fl 1 (c u) * ac u 1))
  let az : ℝ → Vec3 := fun u => ![aϕ u, ac u 0, ac u 1]
  let A₃ : ℝ → Vec3 := fun u m =>
    (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_curve u) m d * az u d) +
    (∑ a : Fin 3, ∑ b : Fin 3,
      pderiv3 a (pderiv3 b (fun w => Ψ_flow w m)) (z_curve u) * vz u a * vz u b)
  have hpoint : ∀ u ∈ J,
      (∀ i : Fin 3, HasDerivAt (fun r => γ₃ r i) (V₃ u i) u) ∧
      (∀ i : Fin 3, HasDerivAt (fun r => V₃ r i) (A₃ u i) u) ∧
      V₃ u ≠ 0 ∧
      quadForm3 (h (γ₃ u)) (V₃ u) = 0 ∧
      ∃ κ : ℝ, ∀ m : Fin 3,
        A₃ u m + ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 h (γ₃ u) m i j * V₃ u i * V₃ u j =
          κ * V₃ u m := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := hJ_Ioo hu
    have hcu_U₂ : c u ∈ U₂ := hc_U₂ u hu_Ioo
    have hz_Bz : z_curve u ∈ B_z := (hz_mem u hu).1
    have hz_eq_v : z_curve u 2 = v_S (z_curve u 1) := (hz_mem u hu).2
    obtain ⟨hmet_eq, hchr_eq, hdβ_eq⟩ := hmetric_chr_beta_on_le (z_curve u) hz_Bz hz_eq_v.le
    have hproj_cu : projYS3 (z_curve u) = c u := by ext a; fin_cases a <;> rfl
    have hϕ_hd_all : ∀ r ∈ W_u,
        HasDerivAt (fun t => ϕ_base + (Φ_int k t - Φ_int k u_base))
          (k - (β_fl 0 (c r) * vc r 0 + β_fl 1 (c r) * vc r 1)) r := by
      intro r hr
      simpa using ((hΦ_hd k r hr).sub_const (Φ_int k u_base)).const_add ϕ_base
    obtain ⟨hz_hd0, haϕ_hd, hnull_W, ⟨κ, hpre_W⟩⟩ :=
      opticalWarpedMetric3_null_pregeodesic
        (c := c) (vc := vc) (ac := ac u)
        (ϕ := fun t => ϕ_base + (Φ_int k t - Φ_int k u_base)) (k := k) (t₀ := u)
        (hρ_sq_pos (c u) hcu_U₂)
        (((hρ_sq_cd.contDiffAt (hU₂_open.mem_nhds hcu_U₂)).of_le (by simp)).differentiableAt one_ne_zero)
        (fun a => (((hβ_fl_cd a).contDiffAt (hU₂_open.mem_nhds hcu_U₂)).of_le
          (by simp)).differentiableAt one_ne_zero)
        (fun a b => (((hq_opt_cd a b).contDiffAt (hU₂_open.mem_nhds hcu_U₂)).of_le
          (by simp)).differentiableAt one_ne_zero)
        (by filter_upwards [hU₂_open.mem_nhds hcu_U₂] with p hp; exact hq_opt_symm p hp)
        (hq_opt_det (c u) hcu_U₂)
        (by rwa [← hproj_cu])
        (by filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with r hr a; exact hc_hd r hr a)
        (fun a => hvc_hd u hu_Ioo a)
        (fun d => hc_geod u hu_Ioo d)
        (hk_sq.trans (hquad_eq u hu_Ioo).symm)
        (hϕ_hd_all u (hJ_sub hu))
    have hz_hd_ev : ∀ᶠ r in 𝓝 u, ∀ a : Fin 3, HasDerivAt (fun t => z_curve t a) (vz r a) r := by
      filter_upwards [hJ_open.mem_nhds hu] with r hr a
      fin_cases a
      · exact hϕ_hd_all r (hJ_sub hr)
      · exact hc_hd r (hJ_Ioo hr) 0
      · exact hc_hd r (hJ_Ioo hr) 1
    have hvz_hd_u : ∀ a : Fin 3, HasDerivAt (fun r => vz r a) (az u a) u := by
      intro a; fin_cases a
      · exact haϕ_hd
      · exact hvc_hd u hu_Ioo 0
      · exact hvc_hd u hu_Ioo 1
    obtain ⟨hγ_hd_u, hV_hd_u, hpush_acc⟩ :=
      geodAccel3_pushforward_pullbackMetric3 hBz_open hU_fl_open hmaps_Bz_Ufl
        hh_cd hh_symm hh_det hΨ_cd hz_Bz (hdet_Bz (z_curve u) hz_Bz) hz_hd_ev hvz_hd_u
    have hV_ne : V₃ u ≠ 0 := by
      intro h0
      have hvz_ne : vz u ≠ 0 := by
        intro hv0
        have := congr_fun hv0 1
        dsimp [vz] at this
        have hge := hvc0_ge_δ u hu_Ioo
        linarith only [this, hge, hδ_pos]
      apply hvz_ne
      have := congr_arg (jacMatrix3 Ψ_flow (z_curve u))⁻¹.mulVec h0
      dsimp [V₃] at this
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (hdet_Bz (z_curve u) hz_Bz), Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    have hV_null : quadForm3 (h (γ₃ u)) (V₃ u) = 0 := by
      have hpull : quadForm3 (h (γ₃ u)) (V₃ u) =
          quadForm3 (pullbackMetric3 h Ψ_flow (z_curve u)) (vz u) := by
        dsimp [γ₃, V₃]; unfold pullbackMetric3 quadForm3 bilinForm3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; ring
      rw [hpull, hmet_eq]
      exact hnull_W
    refine ⟨hγ_hd_u, hV_hd_u, hV_ne, hV_null, ⟨κ, fun m => ?_⟩⟩
    rw [hpush_acc m]
    calc
      (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_curve u) m d *
          (az u d + ∑ a : Fin 3, ∑ b : Fin 3,
            christoffel3 (pullbackMetric3 h Ψ_flow) (z_curve u) d a b * vz u a * vz u b))
          = ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_curve u) m d * (κ * vz u d) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              dsimp only [h] at hchr_eq ⊢
              simp_rw [hchr_eq]
              rw [hpre_W d]
      _ = κ * V₃ u m := by
              change _ = κ * ((jacMatrix3 Ψ_flow (z_curve u)).mulVec (vz u) m)
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
              ring
  refine ⟨hγ₃_cd, fun u hu => ?_, fun u hu => (hpoint u hu).1,
    fun u hu => (hpoint u hu).2.2.1, fun u hu => (hpoint u hu).2.2.2.1,
    ⟨A₃, fun u hu => (hpoint u hu).2.1, fun u hu => (hpoint u hu).2.2.2.2⟩⟩
  obtain ⟨hzB, hzv⟩ := hz_mem u hu
  exact ⟨hzB, hzv, ⟨hmaps_Bz_Ufl hzB, hBz_graph (z_curve u) hzB hzv⟩, hleft_fl (z_curve u) hzB⟩


/-- **Sub-Box Smooth Timelike Photon-Surface Package**:
for any sub-box `B_z' = (-δ_ϕ', δ_ϕ') × (-δ', δ') × (-r_s', r_s') ⊆ B_z` (`0 < δ_ϕ' ≤ δ_ϕ`,
`0 < δ' ≤ δ`, `0 < r_s' ≤ r_s`) around `0 = Ψ_flow_inv q₀`, the open set
`V_loc = {q ∈ U_fl | Ψ_flow_inv q ∈ B_z'}` and smooth level function
`F q = (Ψ_flow_inv q) 2 - g_chord ((Ψ_flow_inv q) 1)` satisfy:
1. `q₀ ∈ V_loc ⊆ S.openErgoregion3`, `F q₀ = 0`, `dF ≠ 0` on `V_loc`, and `{F = 0} ⊆ frontier H`;
2. Every `4D` unit-Euclidean `T`-orthogonal null `(p, v₀)` over `q ∈ V_loc` with `F q = 0` and
   `dirDeriv3 F q (spatialProj4 v₀) = 0` extends to a two-sided `IsEuclidUnitTOrthNullGeodOn4`
   inside `π⁻¹({q' ∈ V_loc | F q' = 0})`;
3. `spacetimePoint4 0 q₀` initiates a two-sided `IsEuclidUnitTOrthNullGeodOn4` inside
   `π⁻¹({q' ∈ V_loc | F q' = 0})`. -/
private lemma optical_subbox_4d_lift_and_initiation
    {S : RotatingDegenerateVacuumExterior4} {H : Set Vec3} {q₀ : Vec3}
    {U_fl : Set Vec3} (hU_fl_open : IsOpen U_fl) (hq₀_Ufl : q₀ ∈ U_fl)
    (hU_fl_erg : U_fl ⊆ S.openErgoregion3)
    {δ_ϕ r_y r_s δ : ℝ}
    (hr_s_pos : 0 < r_s) (hδ_pos : 0 < δ) (hδ_lt_ry : δ < r_y)
    {Ψ_flow Ψ_flow_inv : Vec3 → Vec3} {v_S : ℝ → ℝ}
    {ρ_sq : Vec2 → ℝ} {β_fl : Fin 2 → Vec2 → ℝ} {q_opt : Sym2Field2}
    (hv_S_0 : v_S 0 = 0)
    (hv_S_abs : ∀ y ∈ Ioo (-r_y) r_y, |v_S y| ≤ r_s / 2)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i)
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (hΨ_inv_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_flow_inv q i) U_fl)
    (hmaps_Bz_Ufl : MapsTo Ψ_flow
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s} U_fl)
    (hleft_fl : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      Ψ_flow_inv (Ψ_flow z) = z)
    (hright_fl : ∀ q ∈ U_fl, Ψ_flow (Ψ_flow_inv q) = q)
    (hdet_Bz : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      IsUnit (jacMatrix3 Ψ_flow z).det)
    (hΨ_inv_q0 : Ψ_flow_inv q₀ = 0)
    (hBz_graph : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H)
    (hρ_sq_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hρ_sq_pos : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}, 0 < ρ_sq p)
    (hβ_fl_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_symm : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s},
      (q_opt p).IsSymm)
    (hq_opt_det : ∀ p ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s},
      IsUnit (q_opt p).det)
    (hmetric_chr_beta_on_le : ∀ z ∈
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s},
      z 2 ≤ v_S (z 1) →
        pullbackMetric3 (quotientMetric3 S) Ψ_flow z =
          opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
        (∀ k a b : Fin 3,
          christoffel3 (pullbackMetric3 (quotientMetric3 S) Ψ_flow) z k a b =
            christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
        pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z))
    {c vc ac : ℝ → Vec2} {I_y : Set ℝ} {u_inv g_chord : ℝ → ℝ}
    (hc_cd : ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)))
    (hc_U₂ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      c u ∈ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hc_hd : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
      HasDerivAt (fun r => c r a) (vc u a) u)
    (hvc_hd : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
      HasDerivAt (fun r => vc r a) (ac u a) u)
    (hc_geod : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
      ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
        christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0)
    (hquad_eq : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      quadForm2 (q_opt (c u)) (vc u) = quadForm2 (q_opt (c 0)) (vc 0))
    (hquad0_pos : 0 < quadForm2 (q_opt (c 0)) (vc 0))
    (hvc0_ge_δ : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), δ ≤ vc u 0)
    (hIy_open : IsOpen I_y) (hIcc_Iy : Icc (-δ) δ ⊆ I_y)
    (hmaps_inv : MapsTo u_inv I_y (Ioo (-1 / 4 : ℝ) (5 / 4)))
    (hleft_inv : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), u_inv (c u 0) = u)
    (hc_uinv : ∀ y ∈ I_y, c (u_inv y) = ![y, g_chord y])
    (hu_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) u_inv I_y)
    (hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_chord I_y)
    (hv_eq_g : ∀ y ∈ Icc (-δ) δ, v_S y = g_chord y)
    {δ_ϕ' δ' r_s' : ℝ}
    (hδ_ϕ'_pos : 0 < δ_ϕ') (hδ_ϕ'_le : δ_ϕ' ≤ δ_ϕ)
    (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ δ)
    (hr_s'_pos : 0 < r_s') (hr_s'_le : r_s' ≤ r_s) :
    let B_z' : Set Vec3 :=
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ') δ_ϕ' ∧ z 1 ∈ Ioo (-δ') δ' ∧ z 2 ∈ Ioo (-r_s') r_s'}
    let V_loc : Set Vec3 := {q ∈ U_fl | Ψ_flow_inv q ∈ B_z'}
    let F : Vec3 → ℝ := fun q => (Ψ_flow_inv q) 2 - g_chord ((Ψ_flow_inv q) 1)
    IsOpen V_loc ∧ q₀ ∈ V_loc ∧ V_loc ⊆ S.openErgoregion3 ∧
    ContDiffOn ℝ (⊤ : ℕ∞) F V_loc ∧ F q₀ = 0 ∧
    (∀ q ∈ V_loc, F q = 0 → q ∈ frontier H) ∧
    (∀ q ∈ V_loc, ∃ i : Fin 3, pderiv3 i F q ≠ 0) ∧
    (∀ (p v₀ : Vec4),
      spatialProj4 p ∈ V_loc →
      F (spatialProj4 p) = 0 →
      euclidSq4 v₀ = 1 →
      quadForm4 (S.g p) v₀ = 0 →
      bilinForm4 (S.g p) (stationaryVec4 p) v₀ = 0 →
      dirDeriv3 F (spatialProj4 p) (spatialProj4 v₀) = 0 →
      ∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
        0 < η₄ ∧
        IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
        γ_surf 0 = p ∧
        v_surf 0 = v₀ ∧
        (∀ τ ∈ Icc (-η₄) η₄,
          spatialProj4 (γ_surf τ) ∈ V_loc ∧ F (spatialProj4 (γ_surf τ)) = 0)) ∧
    (∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
      0 < η₄ ∧
      IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
      γ_surf 0 = spacetimePoint4 0 q₀ ∧
      (∀ τ ∈ Icc (-η₄) η₄,
        spatialProj4 (γ_surf τ) ∈ V_loc ∧ F (spatialProj4 (γ_surf τ)) = 0)) := by
  intro B_z' V_loc F
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have hBz'_open : IsOpen B_z' :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have hBz'_sub_Bz : B_z' ⊆ B_z := fun z hz =>
    ⟨⟨by linarith only [hz.1.1, hδ_ϕ'_le], by linarith only [hz.1.2, hδ_ϕ'_le]⟩,
     ⟨by linarith only [hz.2.1.1, hδ'_le, hδ_lt_ry],
      by linarith only [hz.2.1.2, hδ'_le, hδ_lt_ry]⟩,
     ⟨by linarith only [hz.2.2.1, hr_s'_le], by linarith only [hz.2.2.2, hr_s'_le]⟩⟩
  have hΨ_inv_cont : ContinuousOn Ψ_flow_inv U_fl :=
    continuousOn_pi.mpr fun i => (hΨ_inv_cd i).continuousOn
  have hVloc_open : IsOpen V_loc := hΨ_inv_cont.isOpen_inter_preimage hU_fl_open hBz'_open
  have h0_Bz' : (0 : Vec3) ∈ B_z' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.zero_apply]
    · exact ⟨neg_lt_zero.mpr hδ_ϕ'_pos, hδ_ϕ'_pos⟩
    · exact ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩
    · exact ⟨neg_lt_zero.mpr hr_s'_pos, hr_s'_pos⟩
  have hq₀_Vloc : q₀ ∈ V_loc := ⟨hq₀_Ufl, by rwa [hΨ_inv_q0]⟩
  have hVloc_erg : V_loc ⊆ S.openErgoregion3 := fun q hq => hU_fl_erg hq.1
  have hVloc_Iy : ∀ q ∈ V_loc, (Ψ_flow_inv q) 1 ∈ I_y := fun q hq =>
    hIcc_Iy ⟨by linarith only [hq.2.2.1.1, hδ'_le], by linarith only [hq.2.2.1.2, hδ'_le]⟩
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F V_loc :=
    ((hΨ_inv_cd 2).mono inter_subset_left).sub
      (hg_cd.comp ((hΨ_inv_cd 1).mono inter_subset_left) hVloc_Iy)
  have hg0 : g_chord 0 = 0 := by
    have h0_cc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith only [hδ_pos], hδ_pos.le⟩
    rw [← hv_eq_g 0 h0_cc, hv_S_0]
  have hF_q₀ : F q₀ = 0 := by
    dsimp [F]; rw [hΨ_inv_q0]; simp [hg0]
  have hF_zero_fr : ∀ q ∈ V_loc, F q = 0 → q ∈ frontier H := by
    intro q hq hF0
    let z := Ψ_flow_inv q
    have hz_Bz : z ∈ B_z := hBz'_sub_Bz hq.2
    have hz1_cc : z 1 ∈ Icc (-δ) δ :=
      ⟨by linarith only [hq.2.2.1.1, hδ'_le], by linarith only [hq.2.2.1.2, hδ'_le]⟩
    have hz2 : z 2 = v_S (z 1) := by
      dsimp [F] at hF0
      change z 2 - g_chord (z 1) = 0 at hF0
      rw [hv_eq_g (z 1) hz1_cc]
      linarith only [hF0]
    rw [← hright_fl q hq.1]
    exact hBz_graph z hz_Bz hz2
  -- Pullback `F_z z = z 2 - g_chord (z 1)` on `B_z'` and nonvanishing `dF`
  let F_z : Vec3 → ℝ := fun z => z 2 - g_chord (z 1)
  have hp_F_pull : ∀ z ∈ B_z',
      pderiv3 0 F_z z = 0 ∧ pderiv3 1 F_z z = -deriv g_chord (z 1) ∧ pderiv3 2 F_z z = 1 ∧
      ∀ a : Fin 3, pderiv3 a F_z z =
        ∑ i : Fin 3, jacMatrix3 Ψ_flow z i a * pderiv3 i F (Ψ_flow z) := by
    intro z hz
    have hz_Bz : z ∈ B_z := hBz'_sub_Bz hz
    have hz1_Iy : z 1 ∈ I_y :=
      hIcc_Iy ⟨by linarith only [hz.2.1.1, hδ'_le], by linarith only [hz.2.1.2, hδ'_le]⟩
    have hg_d : DifferentiableAt ℝ g_chord (z 1) :=
      ((hg_cd.contDiffAt (hIy_open.mem_nhds hz1_Iy)).of_le (by simp)).differentiableAt one_ne_zero
    have hFz_fd : HasFDerivAt F_z (coordCLM3 2 - (deriv g_chord (z 1)) • coordCLM3 1) z :=
      (coordCLM3 2).hasFDerivAt.sub
        (hg_d.hasDerivAt.comp_hasFDerivAt z (coordCLM3 1).hasFDerivAt)
    have hp0 : pderiv3 0 F_z z = 0 := by unfold pderiv3; rw [hFz_fd.fderiv]; simp [coordCLM3, basisVec3]
    have hp1 : pderiv3 1 F_z z = -deriv g_chord (z 1) := by
      unfold pderiv3; rw [hFz_fd.fderiv]; simp [coordCLM3, basisVec3]
    have hp2 : pderiv3 2 F_z z = 1 := by unfold pderiv3; rw [hFz_fd.fderiv]; simp [coordCLM3, basisVec3]
    have hev : (fun w => F (Ψ_flow w)) =ᶠ[𝓝 z] F_z := by
      filter_upwards [hBz'_open.mem_nhds hz] with w hw
      dsimp [F, F_z]; rw [hleft_fl w (hBz'_sub_Bz hw)]
    have hq_Vloc : Ψ_flow z ∈ V_loc := ⟨hmaps_Bz_Ufl hz_Bz, by rwa [hleft_fl z hz_Bz]⟩
    have hF_d : DifferentiableAt ℝ F (Ψ_flow z) :=
      ((hF_cd.contDiffAt (hVloc_open.mem_nhds hq_Vloc)).of_le (by simp)).differentiableAt one_ne_zero
    have hΨ_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ_flow w i) z := fun i =>
      (((hΨ_cd i).contDiffAt (hBz_open.mem_nhds hz_Bz)).of_le (by simp)).differentiableAt one_ne_zero
    refine ⟨hp0, hp1, hp2, fun a => ?_⟩
    rw [← pderiv3_eq_of_eventuallyEq hev a]
    exact pderiv3_comp_vec3 hF_d hΨ_d a
  have hgrad_ne : ∀ q ∈ V_loc, ∃ i : Fin 3, pderiv3 i F q ≠ 0 := by
    intro q hq
    by_contra hnot
    push Not at hnot
    have hpull2 := (hp_F_pull (Ψ_flow_inv q) hq.2).2.2.2 2
    rw [(hp_F_pull (Ψ_flow_inv q) hq.2).2.2.1, hright_fl q hq.1] at hpull2
    simp only [hnot, mul_zero, Finset.sum_const_zero] at hpull2
    norm_num at hpull2
  -- Phase primitive `Φ_int` over the compact image `K_u = u_inv '' Icc (-δ) δ`
  let K_u : Set ℝ := u_inv '' Icc (-δ) δ
  have hKu_cpt : IsCompact K_u :=
    isCompact_Icc.image_of_continuousOn (hu_inv_cd.continuousOn.mono hIcc_Iy)
  have hKu_sub : K_u ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmaps_inv (hIcc_Iy hy)
  obtain ⟨W_u, Φ_int, hWu_open, hKu_Wu, hWu_sub, hΦ_cd, _, _, hΦ_hd⟩ :=
    exists_optical_phi_primitive hβ_fl_cd hc_cd hc_U₂ hc_hd hKu_cpt hKu_sub
  let k₀ : ℝ := Real.sqrt (quadForm2 (q_opt (c 0)) (vc 0))
  have hk₀_pos : 0 < k₀ := Real.sqrt_pos.mpr hquad0_pos
  have hk₀_sq : k₀ ^ 2 = quadForm2 (q_opt (c 0)) (vc 0) := Real.sq_sqrt hquad0_pos.le
  -- Local `3D` pregeodesic builder at any `z₀ ∈ B_z'` with `z₀ 2 = g_chord (z₀ 1)` and `k² = k₀²`
  let V_chart : Set Vec3 := {q ∈ U_fl | (Ψ_flow_inv q) 1 ∈ I_y}
  have hVc_open : IsOpen V_chart :=
    (hΨ_inv_cd 1).continuousOn.isOpen_inter_preimage hU_fl_open hIy_open
  let G_u : Vec3 → ℝ := fun q => u_inv ((Ψ_flow_inv q) 1)
  have hGu_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_u V_chart :=
    hu_inv_cd.comp ((hΨ_inv_cd 1).mono inter_subset_left) (fun _ hq => hq.2)
  have hexists_local_3d : ∀ z₀ ∈ B_z', z₀ 2 = g_chord (z₀ 1) →
      ∀ k : ℝ, k ^ 2 = quadForm2 (q_opt (c 0)) (vc 0) →
      let u₁ : ℝ := u_inv (z₀ 1)
      let vz₁ : Vec3 := ![k - (β_fl 0 (c u₁) * vc u₁ 0 + β_fl 1 (c u₁) * vc u₁ 1), vc u₁ 0, vc u₁ 1]
      ∃ (η : ℝ) (γ₃ V₃ A₃ : ℝ → Vec3),
        0 < η ∧
        ContDiffOn ℝ (⊤ : ℕ∞) γ₃ (Ioo (u₁ - 2 * η) (u₁ + 2 * η)) ∧
        (∀ t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η),
          γ₃ t ∈ V_loc ∧ F (γ₃ t) = 0 ∧ γ₃ t ∈ V_chart ∧ G_u (γ₃ t) = t) ∧
        γ₃ u₁ = Ψ_flow z₀ ∧
        V₃ u₁ = (jacMatrix3 Ψ_flow z₀).mulVec vz₁ ∧
        (∀ t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η), ∀ i : Fin 3,
          HasDerivAt (fun r => γ₃ r i) (V₃ t i) t) ∧
        (∀ t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η), ∀ i : Fin 3,
          HasDerivAt (fun r => V₃ r i) (A₃ t i) t) ∧
        (∀ t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η), V₃ t ≠ 0) ∧
        (∀ t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η),
          quadForm3 (quotientMetric3 S (γ₃ t)) (V₃ t) = 0) ∧
        (∀ t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η), ∃ κ : ℝ, ∀ m : Fin 3,
          A₃ t m + ∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 (quotientMetric3 S) (γ₃ t) m i j * V₃ t i * V₃ t j =
            κ * V₃ t m) := by
    intro z₀ hz₀ hz₀_2 k hk_sq u₁ vz₁
    have hz1_cc : z₀ 1 ∈ Icc (-δ) δ :=
      ⟨by linarith only [hz₀.2.1.1, hδ'_le], by linarith only [hz₀.2.1.2, hδ'_le]⟩
    have hu₁_Wu : u₁ ∈ W_u := hKu_Wu ⟨z₀ 1, hz1_cc, rfl⟩
    have hu₁_Ioo : u₁ ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := hWu_sub hu₁_Wu
    have hc_u₁ : c u₁ = ![z₀ 1, z₀ 2] := by
      rw [hz₀_2]; exact hc_uinv (z₀ 1) (hIcc_Iy hz1_cc)
    let ϕ_fn : ℝ → ℝ := fun u => z₀ 0 + (Φ_int k u - Φ_int k u₁)
    have hϕ_u₁ : ϕ_fn u₁ = z₀ 0 := by dsimp [ϕ_fn]; ring
    have hϕ_cont : ContinuousAt ϕ_fn u₁ :=
      (continuous_const.add (((hΦ_cd k).continuous).sub continuous_const)).continuousAt
    have hc_cont : ContinuousAt c u₁ :=
      hc_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu₁_Ioo)
    have hc0_cont : ContinuousAt (fun u => c u 0) u₁ := (continuous_apply 0).continuousAt.comp hc_cont
    have hc1_cont : ContinuousAt (fun u => c u 1) u₁ := (continuous_apply 1).continuousAt.comp hc_cont
    have hc0_u₁ : c u₁ 0 ∈ Ioo (-δ') δ' := by rw [hc_u₁]; exact hz₀.2.1
    have hc1_u₁ : c u₁ 1 ∈ Ioo (-r_s') r_s' := by rw [hc_u₁]; exact hz₀.2.2
    have hev_box : ∀ᶠ u in 𝓝 u₁,
        u ∈ W_u ∧ ϕ_fn u ∈ Ioo (-δ_ϕ') δ_ϕ' ∧
        c u 0 ∈ Ioo (-δ') δ' ∧ c u 1 ∈ Ioo (-r_s') r_s' := by
      refine Filter.inter_mem (hWu_open.mem_nhds hu₁_Wu)
        (Filter.inter_mem
          (hϕ_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hϕ_u₁]; exact hz₀.1)))
          (Filter.inter_mem
            (hc0_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc0_u₁))
            (hc1_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc1_u₁))))
    obtain ⟨r_nb, hr_nb_pos, hball_box⟩ := Metric.eventually_nhds_iff.mp hev_box
    let η : ℝ := r_nb / 4
    have hη_pos : 0 < η := by dsimp [η]; linarith only [hr_nb_pos]
    let J : Set ℝ := Ioo (u₁ - 2 * η) (u₁ + 2 * η)
    have hJ_ball : ∀ u ∈ J, dist u u₁ < r_nb := by
      intro u hu
      rw [Real.dist_eq, abs_lt]
      have hu1 : u₁ - 2 * (r_nb / 4) < u := hu.1
      have hu2 : u < u₁ + 2 * (r_nb / 4) := hu.2
      exact ⟨by linarith only [hu1, hr_nb_pos], by linarith only [hu2, hr_nb_pos]⟩
    obtain ⟨hγ₃_cd, hγ₃_mem, hγ₃_hd, hV₃_ne, hV₃_null, ⟨A₃, hV₃_hd, hV₃_pre⟩⟩ :=
      optical_surface_3d_null_pregeodesic hU_fl_open hU_fl_erg hr_s_pos hδ_lt_ry hv_S_abs
        hΨ_cd hmaps_Bz_Ufl hleft_fl hdet_Bz hBz_graph hρ_sq_cd hρ_sq_pos hβ_fl_cd
        hq_opt_cd hq_opt_symm hq_opt_det hmetric_chr_beta_on_le
        hc_cd hc_U₂ hc_hd hvc_hd hc_geod hquad_eq hvc0_ge_δ hδ_pos hIcc_Iy hleft_inv hc_uinv hv_eq_g
        (W_u := W_u) hWu_sub hΦ_cd hΦ_hd (ϕ_base := z₀ 0) (u_base := u₁) hk_sq
        isOpen_Ioo
        (fun u hu => (hball_box (hJ_ball u hu)).1)
        (fun u hu => by
          obtain ⟨_, hϕ_m, hy_m, _⟩ := hball_box (hJ_ball u hu)
          exact ⟨⟨by linarith only [hϕ_m.1, hδ_ϕ'_le], by linarith only [hϕ_m.2, hδ_ϕ'_le]⟩,
                 ⟨by linarith only [hy_m.1, hδ'_le], by linarith only [hy_m.2, hδ'_le]⟩⟩)
    let z_curve : ℝ → Vec3 := fun u => ![ϕ_fn u, c u 0, c u 1]
    have hz_u₁ : z_curve u₁ = z₀ := by
      ext i; fin_cases i
      · exact hϕ_u₁
      · change c u₁ 0 = z₀ 1; rw [hc_u₁]; rfl
      · change c u₁ 1 = z₀ 2; rw [hc_u₁]; rfl
    refine ⟨η, fun u => Ψ_flow (z_curve u),
      fun u => (jacMatrix3 Ψ_flow (z_curve u)).mulVec
        ![k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1), vc u 0, vc u 1],
      A₃, hη_pos, hγ₃_cd, ?_, by dsimp; rw [hz_u₁], by dsimp; rw [hz_u₁],
      hγ₃_hd, hV₃_hd, hV₃_ne, hV₃_null, hV₃_pre⟩
    intro t ht
    obtain ⟨_, hϕ_t, hy_t, hs_t⟩ := hball_box (hJ_ball t ht)
    obtain ⟨_, hzv_t, ⟨hUfl_t, _⟩, hinv_t⟩ := hγ₃_mem t ht
    have hz_Bz'_t : z_curve t ∈ B_z' := ⟨hϕ_t, hy_t, hs_t⟩
    have hVloc_t : Ψ_flow (z_curve t) ∈ V_loc := ⟨hUfl_t, by rwa [hinv_t]⟩
    have hy_cc_t : c t 0 ∈ Icc (-δ) δ :=
      ⟨by linarith only [hy_t.1, hδ'_le], by linarith only [hy_t.2, hδ'_le]⟩
    have hF_t : F (Ψ_flow (z_curve t)) = 0 := by
      dsimp [F]; rw [hinv_t]
      change c t 1 - g_chord (c t 0) = 0
      have h1 : c t 1 = v_S (c t 0) := hzv_t
      rw [h1, hv_eq_g (c t 0) hy_cc_t, sub_self]
    have hVc_t : Ψ_flow (z_curve t) ∈ V_chart := ⟨hUfl_t, by rw [hinv_t]; exact hIcc_Iy hy_cc_t⟩
    have hGu_t : G_u (Ψ_flow (z_curve t)) = t := by
      dsimp [G_u]; rw [hinv_t]
      exact hleft_inv t (hWu_sub (hball_box (hJ_ball t ht)).1)
    exact ⟨hVloc_t, hF_t, hVc_t, hGu_t⟩
  refine ⟨hVloc_open, hq₀_Vloc, hVloc_erg, hF_cd, hF_q₀, hF_zero_fr, hgrad_ne, ?_, ?_⟩
  -- 1. Realize every tangent `4D` unit `T`-orthogonal null `(p, v₀)` over `{q ∈ V_loc | F q = 0}`
  · intro p v₀ hp_Vloc hF_p hv₀_unit hv₀_null hv₀_orth hdir_F
    let q := spatialProj4 p
    have hq_erg : q ∈ S.openErgoregion3 := hVloc_erg hp_Vloc
    let z₀ := Ψ_flow_inv q
    have hz₀_Bz' : z₀ ∈ B_z' := hp_Vloc.2
    have hz₀_Bz : z₀ ∈ B_z := hBz'_sub_Bz hz₀_Bz'
    have hΨ_z₀ : Ψ_flow z₀ = q := hright_fl q hp_Vloc.1
    have hz₀_2 : z₀ 2 = g_chord (z₀ 1) := by
      dsimp [F] at hF_p
      change z₀ 2 - g_chord (z₀ 1) = 0 at hF_p
      linarith only [hF_p]
    have hz1_cc : z₀ 1 ∈ Icc (-δ) δ :=
      ⟨by linarith only [hz₀_Bz'.2.1.1, hδ'_le], by linarith only [hz₀_Bz'.2.1.2, hδ'_le]⟩
    have hz₀_2_v : z₀ 2 = v_S (z₀ 1) := by rw [hz₀_2, hv_eq_g (z₀ 1) hz1_cc]
    let u₁ : ℝ := u_inv (z₀ 1)
    have hu₁_Ioo : u₁ ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := hmaps_inv (hIcc_Iy hz1_cc)
    have hc_u₁ : c u₁ = ![z₀ 1, z₀ 2] := by rw [hz₀_2]; exact hc_uinv (z₀ 1) (hIcc_Iy hz1_cc)
    have hproj_z₀ : projYS3 z₀ = c u₁ := by
      rw [hc_u₁]; ext a; fin_cases a <;> rfl
    -- Slope identity `vc u₁ 1 = deriv g_chord (z₀ 1) * vc u₁ 0`
    have hvc1_slope : vc u₁ 1 = deriv g_chord (z₀ 1) * vc u₁ 0 := by
      have hg_d : HasDerivAt g_chord (deriv g_chord (z₀ 1)) (c u₁ 0) := by
        have hc0 : c u₁ 0 = z₀ 1 := by rw [hc_u₁]; rfl
        rw [hc0]
        exact (((hg_cd.contDiffAt (hIy_open.mem_nhds (hIcc_Iy hz1_cc))).of_le
          (by simp)).differentiableAt one_ne_zero).hasDerivAt
      have hcomp : HasDerivAt (fun r => g_chord (c r 0)) (deriv g_chord (z₀ 1) * vc u₁ 0) u₁ :=
        hg_d.comp u₁ (hc_hd u₁ hu₁_Ioo 0)
      have hc0_cont : ContinuousAt (fun r => c r 0) u₁ :=
        (hc_hd u₁ hu₁_Ioo 0).continuousAt
      have hev_Iy : ∀ᶠ r in 𝓝 u₁, r ∈ Ioo (-1 / 4 : ℝ) (5 / 4) ∧ c r 0 ∈ I_y :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds hu₁_Ioo)
          (hc0_cont.preimage_mem_nhds (hIy_open.mem_nhds (by rw [hc_u₁]; exact hIcc_Iy hz1_cc)))
      have hev_c1 : (fun r => c r 1) =ᶠ[𝓝 u₁] (fun r => g_chord (c r 0)) := by
        filter_upwards [hev_Iy] with r ⟨hr_u, hr_y⟩
        have hcr := congr_fun (hc_uinv (c r 0) hr_y) 1
        rw [hleft_inv r hr_u] at hcr
        exact hcr
      exact (hc_hd u₁ hu₁_Ioo 1).unique (hcomp.congr_of_eventuallyEq hev_c1)
    -- Classify `w_z = (jacMatrix3 Ψ_flow z₀)⁻¹ *ᵥ spatialProj4 v₀`
    obtain ⟨hv₀_hor, hw₃_ne⟩ := horLift4_eq_of_unit_T_orth4 S hq_erg hv₀_unit hv₀_orth
    let w₃ : Vec3 := spatialProj4 v₀
    let J₀ := jacMatrix3 Ψ_flow z₀
    have hJ₀ : IsUnit J₀.det := hdet_Bz z₀ hz₀_Bz
    let w_z : Vec3 := J₀⁻¹.mulVec w₃
    have hJw_z : J₀.mulVec w_z = w₃ := by
      dsimp [w_z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J₀ hJ₀, Matrix.one_mulVec]
    have hwz_ne : w_z ≠ 0 := fun h0 => hw₃_ne (by change w₃ = 0; rw [← hJw_z, h0, Matrix.mulVec_zero])
    have htan_z : w_z 2 = deriv g_chord (z₀ 1) * w_z 1 := by
      obtain ⟨hp0, hp1, hp2, hpull⟩ := hp_F_pull z₀ hz₀_Bz'
      have hsum : ∑ a : Fin 3, w_z a * pderiv3 a F_z z₀ = dirDeriv3 F q w₃ := by
        simp_rw [hpull, hΨ_z₀]
        rw [← hJw_z]; unfold dirDeriv3
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hdir_F] at hsum
      simp only [Fin.sum_univ_three, hp0, hp1, hp2] at hsum
      linarith only [hsum]
    have hw₃_null : quadForm3 (quotientMetric3 S q) w₃ = 0 := by
      unfold quadForm3
      rw [bilinForm3_quotientMetric3_horLift4 S hq_erg w₃ w₃]
      have hq4 :
          bilinForm4 (S.g (spacetimePoint4 0 q)) (horLift4 S q w₃) (horLift4 S q w₃) = 0 := by
        change quadForm4 (S.g (spacetimePoint4 0 (spatialProj4 p)))
          (horLift4 S (spatialProj4 p) (spatialProj4 v₀)) = 0
        rw [← hv₀_hor]
        have hgm : S.g (spacetimePoint4 0 (spatialProj4 p)) = S.g p := by
          conv_rhs => rw [← spacetimePoint4_eta p]
          exact (S.metric_spacetimePoint4_eq (S.Q_sub_Ω₃ hq_erg.1) (p 0)).symm
        rw [hgm]; exact hv₀_null
      rw [hq4, mul_zero]
    obtain ⟨hmet_eq, _, _⟩ := hmetric_chr_beta_on_le z₀ hz₀_Bz hz₀_2_v.le
    have hwz_null_opt : quadForm3 (opticalWarpedMetric3 ρ_sq β_fl q_opt z₀) w_z = 0 := by
      rw [← hmet_eq]
      have hpull : quadForm3 (pullbackMetric3 (quotientMetric3 S) Ψ_flow z₀) w_z =
          quadForm3 (quotientMetric3 S q) (J₀.mulVec w_z) := by
        unfold pullbackMetric3 quadForm3 bilinForm3
        dsimp [J₀]; rw [hΨ_z₀]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; ring
      rw [hpull, hJw_z, hw₃_null]
    have hvc0_pos_u₁ : 0 < vc u₁ 0 := lt_of_lt_of_le hδ_pos (hvc0_ge_δ u₁ hu₁_Ioo)
    let lam : ℝ := w_z 1 / vc u₁ 0
    have hwz1_eq : w_z 1 = lam * vc u₁ 0 := by
      dsimp [lam]; exact (div_mul_cancel₀ _ (ne_of_gt hvc0_pos_u₁)).symm
    have hwz2_eq : w_z 2 = lam * vc u₁ 1 := by
      rw [htan_z, hwz1_eq, hvc1_slope]; ring
    have hcu₁_U₂ : c u₁ ∈ {p' : Vec2 | p' 0 ∈ Ioo (-r_y) r_y ∧ p' 1 ∈ Ioo (-r_s) r_s} :=
      hc_U₂ u₁ hu₁_Ioo
    have hρ_ne : ρ_sq (c u₁) ≠ 0 := ne_of_gt (hρ_sq_pos (c u₁) hcu₁_U₂)
    have hσ_sq :
        (w_z 0 + β_fl 0 (c u₁) * w_z 1 + β_fl 1 (c u₁) * w_z 2) ^ 2 = (lam * k₀) ^ 2 := by
      have hq := hwz_null_opt
      rw [opticalWarpedMetric3_quadForm, hproj_z₀] at hq
      have h0 := (mul_eq_zero.mp hq).resolve_left hρ_ne
      have hv2 : (![w_z 1, w_z 2] : Vec2) = lam • vc u₁ := by
        ext a; fin_cases a
        · exact hwz1_eq
        · exact hwz2_eq
      have hqf_sc : quadForm2 (q_opt (c u₁)) (lam • vc u₁) =
          lam ^ 2 * quadForm2 (q_opt (c u₁)) (vc u₁) := by
        unfold quadForm2 bilinForm2
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
      rw [hv2, hqf_sc, hquad_eq u₁ hu₁_Ioo, ← hk₀_sq] at h0
      linarith only [h0]
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have h1 : w_z 1 = 0 := by rw [hwz1_eq, h0, zero_mul]
      have h2 : w_z 2 = 0 := by rw [hwz2_eq, h0, zero_mul]
      have hs := hσ_sq
      rw [h0, zero_mul, zero_pow two_ne_zero, h1, h2, mul_zero, mul_zero, add_zero, add_zero] at hs
      have h0_0 : w_z 0 = 0 := sq_eq_zero_iff.mp hs
      apply hwz_ne
      ext i; fin_cases i
      · exact h0_0
      · exact h1
      · exact h2
    have hex_k : ∃ k : ℝ, k ^ 2 = quadForm2 (q_opt (c 0)) (vc 0) ∧
        w_z = lam • ![k - (β_fl 0 (c u₁) * vc u₁ 0 + β_fl 1 (c u₁) * vc u₁ 1),
          vc u₁ 0, vc u₁ 1] := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσ_sq with hpos_k | hneg_k
      · refine ⟨k₀, hk₀_sq, ?_⟩
        ext i; fin_cases i
        · change w_z 0 = lam * (k₀ - (β_fl 0 (c u₁) * vc u₁ 0 + β_fl 1 (c u₁) * vc u₁ 1))
          rw [hwz1_eq, hwz2_eq] at hpos_k
          linarith only [hpos_k]
        · exact hwz1_eq
        · exact hwz2_eq
      · refine ⟨-k₀, by rw [neg_sq]; exact hk₀_sq, ?_⟩
        ext i; fin_cases i
        · change w_z 0 = lam * (-k₀ - (β_fl 0 (c u₁) * vc u₁ 0 + β_fl 1 (c u₁) * vc u₁ 1))
          rw [hwz1_eq, hwz2_eq] at hneg_k
          linarith only [hneg_k]
        · exact hwz1_eq
        · exact hwz2_eq
    obtain ⟨k, hk_sq, hwz_k⟩ := hex_k
    obtain ⟨η, γ₃, V₃, A₃, hη_pos, hγ₃_cd, hγ₃_props, hγ₃_u₁, hV₃_u₁,
      hγ₃_hd, hV₃_hd, hV₃_ne, hV₃_null, hV₃_pre⟩ :=
      hexists_local_3d z₀ hz₀_Bz' hz₀_2 k hk_sq
    have hγ₃_u₁_q : γ₃ u₁ = q := hγ₃_u₁.trans hΨ_z₀
    have hw₃_lam : w₃ = lam • V₃ u₁ := by
      rw [← hJw_z, hwz_k, Matrix.mulVec_smul, ← hV₃_u₁]
    rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
    · -- `lam < 0`: lift `-v₀` and time-reverse in `ℝ⁴`
      let c_pos : ℝ := (-lam)⁻¹
      have hc_pos : 0 < c_pos := inv_pos.mpr (neg_pos.mpr hlam_neg)
      have hV₃_neg : V₃ u₁ = c_pos • spatialProj4 (-v₀) := by
        have hsp_neg : spatialProj4 (-v₀) = -w₃ := by ext i; rfl
        rw [hsp_neg, hw₃_lam, smul_neg, smul_smul]
        dsimp [c_pos]
        have hne : -lam ≠ 0 := ne_of_gt (neg_pos.mpr hlam_neg)
        have hmul : (-lam)⁻¹ * lam = -1 := by field_simp [hne]
        rw [hmul, neg_one_smul, neg_neg]
      have hunit_neg : euclidSq4 (-v₀) = 1 := by
        unfold euclidSq4 euclidSqFin at hv₀_unit ⊢
        simpa [Pi.neg_apply] using hv₀_unit
      have horth_neg : bilinForm4 (S.g p) (stationaryVec4 p) (-v₀) = 0 := by
        have hsc : bilinForm4 (S.g p) (stationaryVec4 p) (-v₀) =
            -bilinForm4 (S.g p) (stationaryVec4 p) v₀ := by
          unfold bilinForm4; simp only [Pi.neg_apply, Fin.sum_univ_four]; ring
        rw [hsc, hv₀_orth, neg_zero]
      obtain ⟨η₄, γ_rev, v_rev, hη₄_pos, hgeo_rev, hγ0_rev, hv0_rev, hsp_rev, _⟩ :=
        lift_3d_null_pregeod_at_point_to_twoSided_euclidGeod4 S hη_pos hγ₃_cd
          (fun t ht => hVloc_erg (hγ₃_props t ht).1)
          hγ₃_hd hV₃_hd hV₃_ne hV₃_null hV₃_pre hVc_open hGu_cd
          (fun t ht =>
            have ht' : t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η) :=
              ⟨by linarith only [ht.1, hη_pos], by linarith only [ht.2, hη_pos]⟩
            ⟨(hγ₃_props t ht').2.2.1, (hγ₃_props t ht').2.2.2⟩)
          hc_pos hγ₃_u₁_q.symm hunit_neg horth_neg hV₃_neg
      refine ⟨η₄, fun τ => γ_rev (-τ), fun τ => -v_rev (-τ), hη₄_pos,
        isEuclidUnitTOrthNullGeodOn4_time_reverse S hgeo_rev,
        by simp [hγ0_rev], by simp [hv0_rev], ?_⟩
      intro τ hτ
      have hnτ : -τ ∈ Icc (-η₄) η₄ := ⟨by linarith only [hτ.2], by linarith only [hτ.1]⟩
      obtain ⟨t, ht, hsp_t⟩ := hsp_rev (-τ) hnτ
      have ht' : t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η) :=
        ⟨by linarith only [ht.1, hη_pos], by linarith only [ht.2, hη_pos]⟩
      dsimp only
      rw [← hsp_t]
      exact ⟨(hγ₃_props t ht').1, (hγ₃_props t ht').2.1⟩
    · -- `0 < lam`: lift `v₀` directly
      let c_pos : ℝ := lam⁻¹
      have hc_pos : 0 < c_pos := inv_pos.mpr hlam_pos
      have hV₃_pos : V₃ u₁ = c_pos • spatialProj4 v₀ := by
        change V₃ u₁ = lam⁻¹ • w₃
        rw [hw₃_lam, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam_pos), one_smul]
      obtain ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo_surf, hγ0, hv0, hsp_surf, _⟩ :=
        lift_3d_null_pregeod_at_point_to_twoSided_euclidGeod4 S hη_pos hγ₃_cd
          (fun t ht => hVloc_erg (hγ₃_props t ht).1)
          hγ₃_hd hV₃_hd hV₃_ne hV₃_null hV₃_pre hVc_open hGu_cd
          (fun t ht =>
            have ht' : t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η) :=
              ⟨by linarith only [ht.1, hη_pos], by linarith only [ht.2, hη_pos]⟩
            ⟨(hγ₃_props t ht').2.2.1, (hγ₃_props t ht').2.2.2⟩)
          hc_pos hγ₃_u₁_q.symm hv₀_unit hv₀_orth hV₃_pos
      refine ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo_surf, hγ0, hv0, ?_⟩
      intro τ hτ
      obtain ⟨t, ht, hsp_t⟩ := hsp_surf τ hτ
      have ht' : t ∈ Ioo (u₁ - 2 * η) (u₁ + 2 * η) :=
        ⟨by linarith only [ht.1, hη_pos], by linarith only [ht.2, hη_pos]⟩
      rw [← hsp_t]
      exact ⟨(hγ₃_props t ht').1, (hγ₃_props t ht').2.1⟩
  -- 2. Initiation of a two-sided `IsEuclidUnitTOrthNullGeodOn4` at `spacetimePoint4 0 q₀`
  · have h0_2 : (0 : Vec3) 2 = g_chord ((0 : Vec3) 1) := by simp [hg0]
    obtain ⟨η, γ₃, V₃, A₃, hη_pos, hγ₃_cd, hγ₃_props, hγ₃_u₀, _,
      hγ₃_hd, hV₃_hd, hV₃_ne, hV₃_null, hV₃_pre⟩ :=
      hexists_local_3d 0 h0_Bz' h0_2 k₀ hk₀_sq
    let u₀ : ℝ := u_inv ((0 : Vec3) 1)
    have hu₀_Ioo : u₀ ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η) :=
      ⟨by linarith only [hη_pos], by linarith only [hη_pos]⟩
    have hq₀_eq : γ₃ u₀ = q₀ := by
      have hΨ0 : Ψ_flow 0 = q₀ := by rw [← hΨ_inv_q0, hright_fl q₀ hq₀_Ufl]
      exact hγ₃_u₀.trans hΨ0
    have hq₀_erg : q₀ ∈ S.openErgoregion3 := hVloc_erg hq₀_Vloc
    let X₀ : Vec4 := horLift4 S q₀ (V₃ u₀)
    have hsp_X₀ : spatialProj4 X₀ = V₃ u₀ := spatialProj4_horLift4 S q₀ (V₃ u₀)
    have hV₃_ne0 : V₃ u₀ ≠ 0 := hV₃_ne u₀ hu₀_Ioo
    have hX₀_sq_pos : 0 < euclidSq4 X₀ := by
      by_contra hle
      push Not at hle
      have h0 : euclidSq4 X₀ = 0 := le_antisymm hle (euclidSqFin_nonneg 4 X₀)
      apply hV₃_ne0
      rw [← hsp_X₀]
      ext i
      have hi : (X₀ i.succ) ^ 2 ≤ 0 := by
        rw [← h0]
        exact Finset.single_le_sum (f := fun μ : Fin 4 => (X₀ μ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i.succ)
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    let n₀ : ℝ := Real.sqrt (euclidSq4 X₀)
    have hn₀_pos : 0 < n₀ := Real.sqrt_pos.mpr hX₀_sq_pos
    let v₀ : Vec4 := n₀⁻¹ • X₀
    have hv₀_unit : euclidSq4 v₀ = 1 := by
      have hsc : euclidSq4 v₀ = (n₀⁻¹) ^ 2 * euclidSq4 X₀ := by
        dsimp [v₀]; unfold euclidSq4 euclidSqFin
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      have hnsq : n₀ ^ 2 = euclidSq4 X₀ := Real.sq_sqrt hX₀_sq_pos.le
      rw [hsc, ← hnsq]
      field_simp [ne_of_gt hn₀_pos]
    have hv₀_orth : bilinForm4 (S.g (spacetimePoint4 0 q₀))
        (stationaryVec4 (spacetimePoint4 0 q₀)) v₀ = 0 := by
      dsimp [v₀]
      rw [bilinForm4_smul_right, bilinForm4_stationary_horLift4 S hq₀_erg (V₃ u₀), mul_zero]
    have hV₃_init : V₃ u₀ = n₀ • spatialProj4 v₀ := by
      have hsp_v₀ : spatialProj4 v₀ = n₀⁻¹ • V₃ u₀ := by
        rw [← hsp_X₀]; ext i; rfl
      rw [hsp_v₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hn₀_pos), one_smul]
    have hp_sp0 : spatialProj4 (spacetimePoint4 0 q₀) = γ₃ u₀ := by
      rw [hq₀_eq]; ext i; simp [spacetimePoint4, spatialProj4]
    obtain ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo_surf, hγ0, _, hsp_surf, _⟩ :=
      lift_3d_null_pregeod_at_point_to_twoSided_euclidGeod4 S hη_pos hγ₃_cd
        (fun t ht => hVloc_erg (hγ₃_props t ht).1)
        hγ₃_hd hV₃_hd hV₃_ne hV₃_null hV₃_pre hVc_open hGu_cd
        (fun t ht =>
          have ht' : t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η) :=
            ⟨by linarith only [ht.1, hη_pos], by linarith only [ht.2, hη_pos]⟩
          ⟨(hγ₃_props t ht').2.2.1, (hγ₃_props t ht').2.2.2⟩)
        hn₀_pos hp_sp0 hv₀_unit hv₀_orth hV₃_init
    refine ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo_surf, hγ0, ?_⟩
    intro τ hτ
    obtain ⟨t, ht, hsp_t⟩ := hsp_surf τ hτ
    have ht' : t ∈ Ioo (u₀ - 2 * η) (u₀ + 2 * η) :=
      ⟨by linarith only [ht.1, hη_pos], by linarith only [ht.2, hη_pos]⟩
    rw [← hsp_t]
    exact ⟨(hγ₃_props t ht').1, (hγ₃_props t ht').2.1⟩

set_option maxHeartbeats 800000 in
/-- **Line-Cone Slab Collapse & Smooth Local Timelike Photon Surface**:
if `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`) is Zorn-maximal and `q₀ ∈ frontier H ∩ S.openErgoregion3` has a `1D`
line exterior normal cone (`IsLineCone3 (extNormalCone3 H q₀)`), then the lower and upper optical
surfaces `{s = a(x)}` and `{s = b(x)}` of Lemma 4.5(ii) coincide near `q₀` along the two-parameter
characteristic sheet generated by `{F_a = 0}`, collapsing the slab `{a(x) ≤ s ≤ b(x)}` so that
`frontier H` coincides on an open neighborhood `V_loc` of `q₀` with the smooth timelike photon
surface `{F_a = 0}`. -/
private lemma line_cone_local_photon_surface4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    (hline : IsLineCone3 (extNormalCone3 H q₀)) :
    ∃ (V_loc : Set Vec3) (F : Vec3 → ℝ),
      IsOpen V_loc ∧ q₀ ∈ V_loc ∧ V_loc ⊆ S.openErgoregion3 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F V_loc ∧ F q₀ = 0 ∧
      (∀ q ∈ V_loc, (q ∈ frontier H ↔ F q = 0)) ∧
      (∀ q ∈ V_loc, ∃ i : Fin 3, pderiv3 i F q ≠ 0) ∧
      (∀ (p v₀ : Vec4),
        spatialProj4 p ∈ V_loc →
        F (spatialProj4 p) = 0 →
        euclidSq4 v₀ = 1 →
        quadForm4 (S.g p) v₀ = 0 →
        bilinForm4 (S.g p) (stationaryVec4 p) v₀ = 0 →
        dirDeriv3 F (spatialProj4 p) (spatialProj4 v₀) = 0 →
        ∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
          0 < η₄ ∧
          IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
          γ_surf 0 = p ∧
          v_surf 0 = v₀ ∧
          (∀ τ ∈ Icc (-η₄) η₄,
            spatialProj4 (γ_surf τ) ∈ V_loc ∧ F (spatialProj4 (γ_surf τ)) = 0)) ∧
      (∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
        0 < η₄ ∧
        IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
        γ_surf 0 = spacetimePoint4 0 q₀ ∧
        (∀ τ ∈ Icc (-η₄) η₄,
          spatialProj4 (γ_surf τ) ∈ V_loc ∧ F (spatialProj4 (γ_surf τ)) = 0)) := by
  obtain ⟨L, ρ_x, δ_s, C', a, b, hL, hρ_x_pos, hδ_s_pos, hC'_nn,
    hbox_erg, hbox_ext, ha0, hb0, _, _, hab_half, _, hab_lip, ha_conv, hmb_conv,
    hab_H, hab_fr⟩ :=
    maximal_ext_local_semiconvex_graph_line hε₀ hfam hq₀ hline
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  have hfr_sub_H : frontier H ⊆ H := frontier_subset_iff_isClosed.mpr hH_closed
  -- Build one-sided graph boxes for `{s = a(x)}` and `{s = b(x)}` (via vertical reflection `D_flip`)
  have hbox_a : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' 4 a :=
    { det_unit := hL
      ρ_pos := hρ_x_pos
      δ_pos := hδ_s_pos
      C'_nonneg := hC'_nn
      K_pos := by norm_num
      box_in_erg := hbox_erg
      v_zero := ha0
      v_abs_le := fun x hx =>
        abs_le.mpr ⟨by linarith only [(hab_half x hx).1],
          (hab_half x hx).2.1.trans (hab_half x hx).2.2⟩
      v_lip := fun x hx y hy => (hab_lip x hx y hy).1
      v_semiconvex := ha_conv
      under_in_ext := fun x hx s hs hlt =>
        (hbox_ext x hx s hs).mp fun hH =>
          not_le_of_gt hlt ((hab_H x hx s hs).mp hH).1
      graph_in_frontier := fun x hx => (hab_fr x hx).1 }
  let D_flip : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  have hD_det : IsUnit D_flip.det := by
    refine isUnit_iff_ne_zero.mpr ?_
    dsimp [D_flip]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hD_split : ∀ (x : Vec2) (s : ℝ), D_flip.mulVec (splitVec3 x s) = splitVec3 x (-s) := by
    intro x s; ext i
    fin_cases i <;>
      simp [D_flip, splitVec3, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  have hD_e2 : D_flip.mulVec ![0, 0, 1] = -![0, 0, 1] := by
    ext i
    fin_cases i <;>
      simp [D_flip, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  let L_flip : Matrix (Fin 3) (Fin 3) ℝ := L * D_flip
  have hbox_b : IsOneSidedSemiconvexGraphBox4 S P H q₀ L_flip ρ_x δ_s C' 4 (fun x => -b x) :=
    { det_unit := by dsimp [L_flip]; rw [Matrix.det_mul]; exact hL.mul hD_det
      ρ_pos := hρ_x_pos
      δ_pos := hδ_s_pos
      C'_nonneg := hC'_nn
      K_pos := by norm_num
      box_in_erg := fun x hx s hs => by
        dsimp [L_flip]; rw [← Matrix.mulVec_mulVec, hD_split]
        exact hbox_erg x hx (-s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
      v_zero := by simp [hb0]
      v_abs_le := fun x hx => by
        rw [abs_neg]
        exact abs_le.mpr
          ⟨by linarith only [(hab_half x hx).1, (hab_half x hx).2.1], (hab_half x hx).2.2⟩
      v_lip := fun x hx y hy => by
        have h : |-b y - -b x| = |b y - b x| := by
          rw [show -b y - -b x = -(b y - b x) by ring, abs_neg]
        rw [h]; exact (hab_lip x hx y hy).2
      v_semiconvex := hmb_conv
      under_in_ext := fun x hx s hs hlt => by
        dsimp [L_flip]; rw [← Matrix.mulVec_mulVec, hD_split]
        have hns : -s ∈ Ioo (-δ_s) δ_s := ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
        exact (hbox_ext x hx (-s) hns).mp fun hH =>
          not_le_of_gt (show b x < -s by linarith only [hlt]) ((hab_H x hx (-s) hns).mp hH).2
      graph_in_frontier := fun x hx => by
        dsimp [L_flip]; rw [← Matrix.mulVec_mulVec, hD_split, neg_neg]
        exact (hab_fr x hx).2 }
  -- Apply Lemma 4.10 to both `hbox_a` and `hbox_b`
  obtain ⟨U_fl_a, Z₃_a, _, α_sa, δ_ϕa, r_ya, r_sa, _, δ_a,
    Ψ_a, Ψ_inv_a, v_Sa, ρ_sq_a, β_a, q_opt_a,
    c_a, vc_a, ac_a, I_ya, u_inv_a, g_a,
    hUa_open, hq₀_Ua, hUa_erg, _, _,
    hδ_ϕa_pos, _, hr_sa_pos, _, hδ_a_pos, hδ_a_lt_ry,
    hv_Sa_0, hv_Sa_abs, hΨa_cd, hΨa_inv_cd,
    hmaps_Bza_Ua, _, hleft_a, hright_a, hdet_Bza,
    hΨa_0, hΨa_inv_q0, hΨa_p0, hjac_a_col2,
    hBza_under, hBza_graph, _,
    hρa_cd, hρa_pos, hβa_cd, hqa_cd, hqa_symm, hqa_det, _,
    hmet_a_le, hca_cd, hca_U₂, hca_hd, hvca_hd, hca_geod,
    hquada_eq, hquada0_pos, hvca0_ge,
    hIya_open, hIcca_Iy, hmapsa_inv, hlefta_inv, hca_uinv,
    hu_inva_cd, hga_cd, hva_eq_g⟩ :=
    one_sided_graph_smooth_optical_geodesic4 hε₀ hfam hmax hq₀ hbox_a
  obtain ⟨U_fl_b, Z₃_b, _, α_sb, δ_ϕb, r_yb, r_sb, _, δ_b,
    Ψ_b, Ψ_inv_b, v_Sb, ρ_sq_b, β_b, q_opt_b,
    c_b, vc_b, ac_b, I_yb, u_inv_b, g_b,
    hUb_open, hq₀_Ub, hUb_erg, _, _,
    hδ_ϕb_pos, _, hr_sb_pos, _, hδ_b_pos, hδ_b_lt_ry,
    hv_Sb_0, hv_Sb_abs, hΨb_cd, hΨb_inv_cd,
    hmaps_Bzb_Ub, _, hleft_b, hright_b, hdet_Bzb,
    hΨb_0, hΨb_inv_q0, hΨb_p0, hjac_b_col2,
    hBzb_under, hBzb_graph, _,
    hρb_cd, hρb_pos, hβb_cd, hqb_cd, hqb_symm, hqb_det, _,
    hmet_b_le, hcb_cd, hcb_U₂, hcb_hd, hvcb_hd, hcb_geod,
    hquadb_eq, hquadb0_pos, hvcb0_ge,
    hIyb_open, hIccb_Iy, hmapsb_inv, hleftb_inv, hcb_uinv,
    hu_invb_cd, hgb_cd, hvb_eq_g⟩ :=
    one_sided_graph_smooth_optical_geodesic4 hε₀ hfam hmax hq₀ hbox_b
  let B_za : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕa) δ_ϕa ∧ z 1 ∈ Ioo (-r_ya) r_ya ∧ z 2 ∈ Ioo (-r_sa) r_sa}
  let B_zb : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕb) δ_ϕb ∧ z 1 ∈ Ioo (-r_yb) r_yb ∧ z 2 ∈ Ioo (-r_sb) r_sb}
  have hBza_open : IsOpen B_za :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have hBzb_open : IsOpen B_zb :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  -- Smooth level function `F_b` and `4D` tangent-lift package for `{s = b(x)}`
  let B_zb' : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕb) δ_ϕb ∧ z 1 ∈ Ioo (-δ_b) δ_b ∧ z 2 ∈ Ioo (-r_sb) r_sb}
  let V_loc_b : Set Vec3 := {q ∈ U_fl_b | Ψ_inv_b q ∈ B_zb'}
  let F_b : Vec3 → ℝ := fun q => (Ψ_inv_b q) 2 - g_b ((Ψ_inv_b q) 1)
  obtain ⟨hVb_open, hq₀_Vb, hVb_erg, hFb_cd, hFb_q₀, _, _, hFb_lift, _⟩ :=
    optical_subbox_4d_lift_and_initiation hUb_open hq₀_Ub (fun _ hq => (hUb_erg hq).1)
      hr_sb_pos hδ_b_pos hδ_b_lt_ry hv_Sb_0 hv_Sb_abs hΨb_cd hΨb_inv_cd
      hmaps_Bzb_Ub hleft_b hright_b hdet_Bzb hΨb_inv_q0 hBzb_graph
      hρb_cd hρb_pos hβb_cd hqb_cd hqb_symm hqb_det hmet_b_le
      hcb_cd hcb_U₂ hcb_hd hvcb_hd hcb_geod hquadb_eq hquadb0_pos hvcb0_ge
      hIyb_open hIccb_Iy hmapsb_inv hleftb_inv hcb_uinv hu_invb_cd hgb_cd hvb_eq_g
      hδ_ϕb_pos le_rfl hδ_b_pos le_rfl hr_sb_pos le_rfl
  -- One-sided exterior exclusion for `F_b < 0` and for `z 2 < g_a (z 1)`
  have hFb_neg_notH : ∀ q ∈ V_loc_b, F_b q < 0 → q ∉ H := by
    intro q hq hlt hqH
    let z := Ψ_inv_b q
    have hz_Bzb : z ∈ B_zb :=
      ⟨hq.2.1, ⟨by linarith only [hq.2.2.1.1, hδ_b_lt_ry],
        by linarith only [hq.2.2.1.2, hδ_b_lt_ry]⟩, hq.2.2.2⟩
    have hz1_cc : z 1 ∈ Icc (-δ_b) δ_b := ⟨le_of_lt hq.2.2.1.1, le_of_lt hq.2.2.1.2⟩
    have hz2_lt : z 2 < v_Sb (z 1) := by
      rw [hvb_eq_g (z 1) hz1_cc]
      dsimp [F_b] at hlt
      change z 2 - g_b (z 1) < 0 at hlt
      linarith only [hlt]
    have hq_ext : q ∈ extDomain3 S P H := by
      rw [← hright_b q hq.1]; exact hBzb_under z hz_Bzb hz2_lt
    exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 q hqH hq_ext
  have hFa_neg_notH : ∀ z ∈ B_za, z 1 ∈ Icc (-δ_a) δ_a → z 2 < g_a (z 1) → Ψ_a z ∉ H := by
    intro z hz hz1 hlt hH
    have hz2_lt : z 2 < v_Sa (z 1) := by rw [hva_eq_g (z 1) hz1]; exact hlt
    exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 (Ψ_a z) hH
      (hBza_under z hz hz2_lt)
  -- Phase primitive `Φ_int_a` for `{s = a(x)}`
  let K_ua : Set ℝ := u_inv_a '' Icc (-δ_a) δ_a
  have hKua_cpt : IsCompact K_ua :=
    isCompact_Icc.image_of_continuousOn (hu_inva_cd.continuousOn.mono hIcca_Iy)
  have hKua_sub : K_ua ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) := by
    rintro _ ⟨y, hy, rfl⟩; exact hmapsa_inv (hIcca_Iy hy)
  obtain ⟨W_ua, Φ_int_a, hWua_open, hKua_Wua, hWua_sub, hΦa_cd, hΦa_diff, _, hΦa_hd⟩ :=
    exists_optical_phi_primitive hβa_cd hca_cd hca_U₂ hca_hd hKua_cpt hKua_sub
  let k₀a : ℝ := Real.sqrt (quadForm2 (q_opt_a (c_a 0)) (vc_a 0))
  have hk₀a_pos : 0 < k₀a := Real.sqrt_pos.mpr hquada0_pos
  have hk₀a_sq : k₀a ^ 2 = quadForm2 (q_opt_a (c_a 0)) (vc_a 0) := Real.sq_sqrt hquada0_pos.le
  let V_chart_a : Set Vec3 := {q ∈ U_fl_a | (Ψ_inv_a q) 1 ∈ I_ya}
  have hVca_open : IsOpen V_chart_a :=
    (hΨa_inv_cd 1).continuousOn.isOpen_inter_preimage hUa_open hIya_open
  let G_ua : Vec3 → ℝ := fun q => u_inv_a ((Ψ_inv_a q) 1)
  have hGua_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_ua V_chart_a :=
    hu_inva_cd.comp ((hΨa_inv_cd 1).mono inter_subset_left) (fun _ hq => hq.2)
  -- Clopen propagation of `F_b = 0` along any `3D` optical characteristic curve of `a`
  have h_clopen_a : ∀ {a_j b_j : ℝ} {ϕ_base u_base k : ℝ},
      k ^ 2 = quadForm2 (q_opt_a (c_a 0)) (vc_a 0) →
      Ioo a_j b_j ⊆ W_ua →
      (∀ u ∈ Ioo a_j b_j,
        ϕ_base + (Φ_int_a k u - Φ_int_a k u_base) ∈ Ioo (-δ_ϕa) δ_ϕa ∧
        c_a u 0 ∈ Ioo (-δ_a) δ_a ∧
        Ψ_a ![ϕ_base + (Φ_int_a k u - Φ_int_a k u_base), c_a u 0, c_a u 1] ∈ V_loc_b) →
      ∀ u_init ∈ Ioo a_j b_j,
        F_b (Ψ_a ![ϕ_base + (Φ_int_a k u_init - Φ_int_a k u_base), c_a u_init 0, c_a u_init 1]) = 0 →
        ∀ u ∈ Ioo a_j b_j,
          F_b (Ψ_a ![ϕ_base + (Φ_int_a k u - Φ_int_a k u_base), c_a u 0, c_a u 1]) = 0 := by
    intro a_j b_j ϕ_base u_base k hk_sq hJ_Wu hJ_in u_init hu_init hFb_init
    let J : Set ℝ := Ioo a_j b_j
    let z_c : ℝ → Vec3 := fun u => ![ϕ_base + (Φ_int_a k u - Φ_int_a k u_base), c_a u 0, c_a u 1]
    let γ₃ : ℝ → Vec3 := fun u => Ψ_a (z_c u)
    let V₃ : ℝ → Vec3 := fun u =>
      (jacMatrix3 Ψ_a (z_c u)).mulVec
        ![k - (β_a 0 (c_a u) * vc_a u 0 + β_a 1 (c_a u) * vc_a u 1), vc_a u 0, vc_a u 1]
    obtain ⟨hγ₃_cd, hγ₃_mem, hγ₃_hd, hV₃_ne, hV₃_null, ⟨A₃, hV₃_hd, hV₃_pre⟩⟩ :=
      optical_surface_3d_null_pregeodesic hUa_open (fun _ hq => (hUa_erg hq).1)
        hr_sa_pos hδ_a_lt_ry hv_Sa_abs hΨa_cd hmaps_Bza_Ua hleft_a hdet_Bza hBza_graph
        hρa_cd hρa_pos hβa_cd hqa_cd hqa_symm hqa_det hmet_a_le
        hca_cd hca_U₂ hca_hd hvca_hd hca_geod hquada_eq hvca0_ge hδ_a_pos hIcca_Iy
        hlefta_inv hca_uinv hva_eq_g hWua_sub hΦa_cd hΦa_hd hk_sq isOpen_Ioo hJ_Wu
        (fun u hu => ⟨(hJ_in u hu).1, (hJ_in u hu).2.1⟩)
    have hFb_nn : ∀ u ∈ J, 0 ≤ F_b (γ₃ u) := fun u hu =>
      not_lt.mp fun hlt =>
        hFb_neg_notH (γ₃ u) (hJ_in u hu).2.2 hlt (hfr_sub_H (hγ₃_mem u hu).2.2.1.2)
    let A_set : Set ℝ := {u ∈ J | F_b (γ₃ u) = 0}
    let B_set : Set ℝ := {u ∈ J | F_b (γ₃ u) ≠ 0}
    have hB_open : IsOpen B_set := by
      have hcomp_cont : ContinuousOn (fun u => F_b (γ₃ u)) J :=
        hFb_cd.continuousOn.comp hγ₃_cd.continuousOn (fun u hu => (hJ_in u hu).2.2)
      exact hcomp_cont.isOpen_inter_preimage isOpen_Ioo (isOpen_ne (x := (0 : ℝ)))
    have hA_open : IsOpen A_set := by
      rw [isOpen_iff_mem_nhds]
      rintro u_star ⟨hu_star, hFb_star⟩
      let η : ℝ := min (u_star - a_j) (b_j - u_star) / 4
      have hη_pos : 0 < η := by
        dsimp [η]
        have hmin : 0 < min (u_star - a_j) (b_j - u_star) :=
          lt_min (sub_pos.mpr hu_star.1) (sub_pos.mpr hu_star.2)
        linarith only [hmin]
      have hsub_2η : Ioo (u_star - 2 * η) (u_star + 2 * η) ⊆ J := by
        intro t ht
        have h1 : 4 * η ≤ u_star - a_j := by
          have := min_le_left (u_star - a_j) (b_j - u_star); dsimp [η]; linarith only [this]
        have h2 : 4 * η ≤ b_j - u_star := by
          have := min_le_right (u_star - a_j) (b_j - u_star); dsimp [η]; linarith only [this]
        exact ⟨by linarith only [ht.1, h1, hη_pos], by linarith only [ht.2, h2, hη_pos]⟩
      -- First variation at local minimum `u_star`: `dirDeriv3 F_b (γ₃ u_star) (V₃ u_star) = 0`
      have hFb_d_star : DifferentiableAt ℝ F_b (γ₃ u_star) :=
        ((hFb_cd.contDiffAt (hVb_open.mem_nhds (hJ_in u_star hu_star).2.2)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcomp_hd_star :
          HasDerivAt (fun u => F_b (γ₃ u)) (dirDeriv3 F_b (γ₃ u_star) (V₃ u_star)) u_star :=
        hasDerivAt_comp_vec3 hFb_d_star (hγ₃_hd u_star hu_star)
      have hloc_min : IsLocalMin (fun u => F_b (γ₃ u)) u_star := by
        filter_upwards [isOpen_Ioo.mem_nhds hu_star] with u hu
        change F_b (γ₃ u_star) ≤ F_b (γ₃ u)
        rw [hFb_star]; exact hFb_nn u hu
      have hdir_star : dirDeriv3 F_b (γ₃ u_star) (V₃ u_star) = 0 :=
        hloc_min.hasDerivAt_eq_zero hcomp_hd_star
      -- Horizontal unit `T`-orthogonal null vector `v_star` at `p_star = spacetimePoint4 0 (γ₃ u_star)`
      let q_star : Vec3 := γ₃ u_star
      have hq_star_erg : q_star ∈ S.openErgoregion3 := (hUa_erg (hγ₃_mem u_star hu_star).2.2.1.1).1
      let p_star : Vec4 := spacetimePoint4 0 q_star
      have hp_sp_star : spatialProj4 p_star = q_star := by
        ext i; simp [p_star, spatialProj4]
      let X_star : Vec4 := horLift4 S q_star (V₃ u_star)
      have hsp_X : spatialProj4 X_star = V₃ u_star := spatialProj4_horLift4 S q_star (V₃ u_star)
      have hX_pos : 0 < euclidSq4 X_star := by
        by_contra hle
        push Not at hle
        have h0 : euclidSq4 X_star = 0 := le_antisymm hle (euclidSqFin_nonneg 4 X_star)
        apply hV₃_ne u_star hu_star
        change V₃ u_star = 0
        rw [← hsp_X]; ext i
        have hi : (X_star i.succ) ^ 2 ≤ 0 := by
          rw [← h0]
          exact Finset.single_le_sum (f := fun μ : Fin 4 => (X_star μ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i.succ)
        exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
      let n_star : ℝ := Real.sqrt (euclidSq4 X_star)
      have hn_pos : 0 < n_star := Real.sqrt_pos.mpr hX_pos
      let v_star : Vec4 := n_star⁻¹ • X_star
      have hv_unit : euclidSq4 v_star = 1 := by
        have hsc : euclidSq4 v_star = (n_star⁻¹) ^ 2 * euclidSq4 X_star := by
          dsimp [v_star]; unfold euclidSq4 euclidSqFin
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
        have hnsq : n_star ^ 2 = euclidSq4 X_star := Real.sq_sqrt hX_pos.le
        rw [hsc, ← hnsq]; field_simp [ne_of_gt hn_pos]
      have hv_orth : bilinForm4 (S.g p_star) (stationaryVec4 p_star) v_star = 0 := by
        dsimp [v_star, p_star]
        rw [bilinForm4_smul_right, bilinForm4_stationary_horLift4 S hq_star_erg (V₃ u_star), mul_zero]
      have hv_null : quadForm4 (S.g p_star) v_star = 0 := by
        have h3 := hV₃_null u_star hu_star
        unfold quadForm3 at h3
        change bilinForm3 (quotientMetric3 S q_star) (V₃ u_star) (V₃ u_star) = 0 at h3
        rw [bilinForm3_quotientMetric3_horLift4 S hq_star_erg (V₃ u_star) (V₃ u_star)] at h3
        have hX_null : bilinForm4 (S.g p_star) X_star X_star = 0 :=
          (mul_eq_zero.mp h3).resolve_left (ne_of_gt hq_star_erg.2)
        have hsc : quadForm4 (S.g p_star) v_star =
            (n_star⁻¹) ^ 2 * bilinForm4 (S.g p_star) X_star X_star := by
          dsimp [v_star]; unfold quadForm4 bilinForm4
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
        rw [hsc, hX_null, mul_zero]
      have hV₃_init : V₃ u_star = n_star • spatialProj4 v_star := by
        have hsp_v : spatialProj4 v_star = n_star⁻¹ • V₃ u_star := by
          rw [← hsp_X]; ext i; rfl
        rw [hsp_v, smul_smul, mul_inv_cancel₀ (ne_of_gt hn_pos), one_smul]
      have hdir_v : dirDeriv3 F_b (spatialProj4 p_star) (spatialProj4 v_star) = 0 := by
        rw [hp_sp_star]
        have hsp_v : spatialProj4 v_star = n_star⁻¹ • V₃ u_star := by
          rw [← hsp_X]; ext i; rfl
        rw [hsp_v]
        have hsc : dirDeriv3 F_b q_star (n_star⁻¹ • V₃ u_star) =
            n_star⁻¹ * dirDeriv3 F_b q_star (V₃ u_star) := by
          unfold dirDeriv3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hsc, hdir_star, mul_zero]
      -- Lift `(γ₃, V₃)` in `{F_a = 0}` and match with `hFb_lift` in `{F_b = 0}` by `4D` ODE uniqueness
      obtain ⟨η₄a, γ₄a, v₄a, hη₄a_pos, hgeo_a, hγ0_a, hv0_a, _, hsurj_a⟩ :=
        lift_3d_null_pregeod_at_point_to_twoSided_euclidGeod4 S hη_pos
          (hγ₃_cd.mono hsub_2η)
          (fun t ht => (hUa_erg (hγ₃_mem t (hsub_2η ht)).2.2.1.1).1)
          (fun t ht => hγ₃_hd t (hsub_2η ht))
          (fun t ht => hV₃_hd t (hsub_2η ht))
          (fun t ht => hV₃_ne t (hsub_2η ht))
          (fun t ht => hV₃_null t (hsub_2η ht))
          (fun t ht => hV₃_pre t (hsub_2η ht))
          hVca_open hGua_cd
          (fun t ht => by
            have ht_J : t ∈ J :=
              hsub_2η ⟨by linarith only [ht.1, hη_pos], by linarith only [ht.2, hη_pos]⟩
            obtain ⟨_, _, ⟨hU_t, _⟩, hinv_t⟩ := hγ₃_mem t ht_J
            have hy_cc : c_a t 0 ∈ Icc (-δ_a) δ_a :=
              ⟨le_of_lt (hJ_in t ht_J).2.1.1, le_of_lt (hJ_in t ht_J).2.1.2⟩
            refine ⟨⟨hU_t, ?_⟩, ?_⟩
            · rw [hinv_t]; exact hIcca_Iy hy_cc
            · dsimp [G_ua]; rw [hinv_t]; exact hlefta_inv t ((hWua_sub (hJ_Wu ht_J))) )
          hn_pos hp_sp_star hv_unit hv_orth hV₃_init
      obtain ⟨η₄b, γ₄b, v₄b, hη₄b_pos, hgeo_b, hγ0_b, hv0_b, hFb_zero_b⟩ :=
        hFb_lift p_star v_star
          (by rw [hp_sp_star]; exact (hJ_in u_star hu_star).2.2)
          (by rw [hp_sp_star]; exact hFb_star)
          hv_unit hv_null hv_orth hdir_v
      let η' : ℝ := min η₄a η₄b
      have hη'_pos : 0 < η' := lt_min hη₄a_pos hη₄b_pos
      have hη'_le_a : η' ≤ η₄a := min_le_left _ _
      have hη'_le_b : η' ≤ η₄b := min_le_right _ _
      have h0_cc' : (0 : ℝ) ∈ Icc (-η') η' := ⟨by linarith only [hη'_pos], hη'_pos.le⟩
      have huniq := euclidUnitTOrthNullGeod_unique_on_Icc4 S h0_cc'
        (hgeo_a.mono (neg_le_neg hη'_le_a) (by linarith only [hη'_pos]) hη'_le_a)
        (hgeo_b.mono (neg_le_neg hη'_le_b) (by linarith only [hη'_pos]) hη'_le_b)
        (hγ0_a.trans hγ0_b.symm) (hv0_a.trans hv0_b.symm)
      obtain ⟨ε_u, hε_u_pos, hsub_ε, hcov_ε⟩ := hsurj_a η' ⟨hη'_pos, hη'_le_a⟩
      filter_upwards [Ioo_mem_nhds (by linarith only [hε_u_pos] : u_star - ε_u < u_star)
        (by linarith only [hε_u_pos] : u_star < u_star + ε_u)] with u hu
      have hu_cc : u ∈ Icc (u_star - η) (u_star + η) := hsub_ε hu
      have hu_J : u ∈ J :=
        hsub_2η ⟨by linarith only [hu_cc.1, hη_pos], by linarith only [hu_cc.2, hη_pos]⟩
      obtain ⟨τ, hτ, hsp_τ⟩ := hcov_ε u hu
      have hγ_eq := (huniq τ hτ).1
      have hτ_b : τ ∈ Icc (-η₄b) η₄b :=
        ⟨(neg_le_neg hη'_le_b).trans hτ.1, hτ.2.trans hη'_le_b⟩
      refine ⟨hu_J, ?_⟩
      have hsp_eq : γ₃ u = spatialProj4 (γ₄b τ) := by
        rw [← hγ_eq]; exact hsp_τ.symm
      rw [hsp_eq]
      exact (hFb_zero_b τ hτ_b).2
    have hJ_cov : J ⊆ A_set ∪ B_set := fun u hu =>
      (em (F_b (γ₃ u) = 0)).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩)
    have hJ_disj : J ∩ (A_set ∩ B_set) = ∅ := by
      ext u; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨_, h0⟩, ⟨_, hne⟩⟩; exact hne h0
    rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Ioo
      A_set B_set hA_open hB_open hJ_cov hJ_disj with hJA | hJB
    · exact fun u hu => (hJA hu).2
    · exfalso; exact (hJB hu_init).2 hFb_init
  -- Apply clopenness across the `2`-parameter characteristic sheet around `(u₀, u₀)`
  have hga_0 : g_a 0 = 0 := by
    rw [← hva_eq_g 0 ⟨by linarith only [hδ_a_pos], hδ_a_pos.le⟩, hv_Sa_0]
  let u₀ : ℝ := u_inv_a 0
  have h0_cc_a : (0 : ℝ) ∈ Icc (-δ_a) δ_a := ⟨by linarith only [hδ_a_pos], hδ_a_pos.le⟩
  have hu₀_Wua : u₀ ∈ W_ua := hKua_Wua ⟨0, h0_cc_a, rfl⟩
  have hu₀_Ioo : u₀ ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := hWua_sub hu₀_Wua
  have hca_u₀ : c_a u₀ = ![0, 0] := by
    have h := hca_uinv 0 (hIcca_Iy h0_cc_a)
    rwa [hga_0] at h
  let ϕ₂ : ℝ → ℝ → ℝ := fun u₁ u₂ =>
    (Φ_int_a k₀a u₁ - Φ_int_a k₀a u₀) + (Φ_int_a (-k₀a) u₂ - Φ_int_a (-k₀a) u₁)
  have hϕ₂_u₀ : ϕ₂ u₀ u₀ = 0 := by dsimp [ϕ₂]; ring
  let z_sheet : ℝ × ℝ → Vec3 := fun p => ![ϕ₂ p.1 p.2, c_a p.2 0, c_a p.2 1]
  have hz_sheet_0 : z_sheet (u₀, u₀) = 0 := by
    ext i; fin_cases i
    · exact hϕ₂_u₀
    · change c_a u₀ 0 = 0; rw [hca_u₀]; rfl
    · change c_a u₀ 1 = 0; rw [hca_u₀]; rfl
  have hϕ₂_cont : ContinuousAt (fun p : ℝ × ℝ => ϕ₂ p.1 p.2) (u₀, u₀) := by
    have hc1 : Continuous (fun p : ℝ × ℝ => Φ_int_a k₀a p.1 - Φ_int_a k₀a u₀) :=
      ((hΦa_cd k₀a).continuous.comp continuous_fst).sub continuous_const
    have hc2 : Continuous (fun p : ℝ × ℝ => Φ_int_a (-k₀a) p.2 - Φ_int_a (-k₀a) p.1) :=
      ((hΦa_cd (-k₀a)).continuous.comp continuous_snd).sub
        ((hΦa_cd (-k₀a)).continuous.comp continuous_fst)
    exact (hc1.add hc2).continuousAt
  have hca_snd_cont : ContinuousAt (fun p : ℝ × ℝ => c_a p.2) (u₀, u₀) :=
    ContinuousAt.comp (g := c_a) (f := Prod.snd) (x := (u₀, u₀))
      (hca_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu₀_Ioo))
      continuous_snd.continuousAt
  have hz_sheet_cont : ContinuousAt z_sheet (u₀, u₀) := by
    rw [continuousAt_pi]
    intro i; fin_cases i
    · exact hϕ₂_cont
    · exact ((continuous_apply 0).continuousAt.comp hca_snd_cont)
    · exact ((continuous_apply 1).continuousAt.comp hca_snd_cont)
  have h0_Bza : (0 : Vec3) ∈ B_za := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.zero_apply]
    · exact ⟨neg_lt_zero.mpr hδ_ϕa_pos, hδ_ϕa_pos⟩
    · exact ⟨by linarith only [hδ_a_pos, hδ_a_lt_ry], by linarith only [hδ_a_pos, hδ_a_lt_ry]⟩
    · exact ⟨neg_lt_zero.mpr hr_sa_pos, hr_sa_pos⟩
  have hΨa_cont0 : ContinuousAt Ψ_a 0 :=
    (continuousOn_pi.mpr fun i => (hΨa_cd i).continuousOn).continuousAt
      (hBza_open.mem_nhds h0_Bza)
  have hΨ_sheet_cont : ContinuousAt (fun p : ℝ × ℝ => Ψ_a (z_sheet p)) (u₀, u₀) := by
    have hcomp : ContinuousAt (Ψ_a ∘ z_sheet) (u₀, u₀) :=
      ContinuousAt.comp (by rw [hz_sheet_0]; exact hΨa_cont0) hz_sheet_cont
    exact hcomp
  have hev_sheet : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, u₀),
      p.1 ∈ W_ua ∧ p.2 ∈ W_ua ∧
      ϕ₂ p.1 p.2 ∈ Ioo (-δ_ϕa) δ_ϕa ∧
      c_a p.2 0 ∈ Ioo (-δ_a) δ_a ∧
      Ψ_a (z_sheet p) ∈ V_loc_b := by
    refine Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (hWua_open.mem_nhds hu₀_Wua))
      (Filter.inter_mem (continuous_snd.continuousAt.preimage_mem_nhds (hWua_open.mem_nhds hu₀_Wua))
        (Filter.inter_mem
          (hϕ₂_cont.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds (by rw [hϕ₂_u₀]; exact ⟨neg_lt_zero.mpr hδ_ϕa_pos, hδ_ϕa_pos⟩)))
          (Filter.inter_mem
            (((continuous_apply 0).continuousAt.comp hca_snd_cont).preimage_mem_nhds
              (isOpen_Ioo.mem_nhds (by
                change c_a u₀ 0 ∈ Ioo (-δ_a) δ_a; rw [hca_u₀]
                exact ⟨neg_lt_zero.mpr hδ_a_pos, hδ_a_pos⟩)))
            (hΨ_sheet_cont.preimage_mem_nhds
              (hVb_open.mem_nhds (by dsimp; rw [hz_sheet_0, hΨa_0]; exact hq₀_Vb))))))
  obtain ⟨r₂, hr₂_pos, hball_sheet⟩ := Metric.eventually_nhds_iff.mp hev_sheet
  have hmem_ball₂ : ∀ u₁ ∈ Ioo (u₀ - r₂) (u₀ + r₂), ∀ u₂ ∈ Ioo (u₀ - r₂) (u₀ + r₂),
      dist (u₁, u₂) (u₀, u₀) < r₂ := by
    intro u₁ hu₁ u₂ hu₂
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith only [hu₁.1], by linarith only [hu₁.2]⟩,
           ⟨by linarith only [hu₂.1], by linarith only [hu₂.2]⟩⟩
  have hu₀_Jr₂ : u₀ ∈ Ioo (u₀ - r₂) (u₀ + r₂) :=
    ⟨by linarith only [hr₂_pos], by linarith only [hr₂_pos]⟩
  have hsheet_diag : ∀ u₁ ∈ Ioo (u₀ - r₂) (u₀ + r₂), F_b (Ψ_a (z_sheet (u₁, u₁))) = 0 := by
    have hdiag_eq : ∀ u : ℝ,
        0 + (Φ_int_a k₀a u - Φ_int_a k₀a u₀) = ϕ₂ u u := fun u => by dsimp [ϕ₂]; ring
    have hcl := h_clopen_a (a_j := u₀ - r₂) (b_j := u₀ + r₂)
      (ϕ_base := 0) (u_base := u₀) (k := k₀a) hk₀a_sq
      (fun u hu => (hball_sheet (hmem_ball₂ u hu u hu)).1)
      (fun u hu => by
        obtain ⟨_, _, h1, h2, h3⟩ := hball_sheet (hmem_ball₂ u hu u hu)
        rw [hdiag_eq u]
        exact ⟨h1, h2, h3⟩)
      u₀ hu₀_Jr₂
      (by
        rw [hdiag_eq u₀]
        change F_b (Ψ_a (z_sheet (u₀, u₀))) = 0
        rw [hz_sheet_0, hΨa_0]; exact hFb_q₀)
    intro u₁ hu₁
    have h1 := hcl u₁ hu₁
    rwa [hdiag_eq u₁] at h1
  have hsheet_all : ∀ u₁ ∈ Ioo (u₀ - r₂) (u₀ + r₂), ∀ u₂ ∈ Ioo (u₀ - r₂) (u₀ + r₂),
      F_b (Ψ_a (z_sheet (u₁, u₂))) = 0 := by
    intro u₁ hu₁
    have hrow_eq : ∀ u₂ : ℝ,
        (Φ_int_a k₀a u₁ - Φ_int_a k₀a u₀) + (Φ_int_a (-k₀a) u₂ - Φ_int_a (-k₀a) u₁) =
          ϕ₂ u₁ u₂ := fun _ => rfl
    exact h_clopen_a (a_j := u₀ - r₂) (b_j := u₀ + r₂)
      (ϕ_base := Φ_int_a k₀a u₁ - Φ_int_a k₀a u₀) (u_base := u₁) (k := -k₀a)
      (by rw [neg_sq]; exact hk₀a_sq)
      (fun u₂ hu₂ => (hball_sheet (hmem_ball₂ u₁ hu₁ u₂ hu₂)).2.1)
      (fun u₂ hu₂ => by
        obtain ⟨_, _, h1, h2, h3⟩ := hball_sheet (hmem_ball₂ u₁ hu₁ u₂ hu₂)
        exact ⟨h1, h2, h3⟩)
      u₁ hu₁ (hsheet_diag u₁ hu₁)
  -- Explicit closed-form inversion of `(u₁, u₂) ↦ (ϕ₂ u₁ u₂, c_a u₂ 0)` around `(0, 0)`
  let u₁_inv_fn : ℝ × ℝ → ℝ := fun p =>
    (p.1 - (Φ_int_a (-k₀a) (u_inv_a p.2) - Φ_int_a k₀a u₀)) / (2 * k₀a)
  have hu₁_inv_0 : u₁_inv_fn ((0 : ℝ), (0 : ℝ)) = u₀ := by
    change (0 - (Φ_int_a (-k₀a) u₀ - Φ_int_a k₀a u₀)) / (2 * k₀a) = u₀
    have hdiff0 := hΦa_diff k₀a u₀
    have hk_ne : 2 * k₀a ≠ 0 := by linarith only [hk₀a_pos]
    rw [div_eq_iff hk_ne]
    linarith only [hdiff0]
  have hu_inva_cont0 : ContinuousAt u_inv_a (0 : ℝ) :=
    hu_inva_cd.continuousOn.continuousAt (hIya_open.mem_nhds (hIcca_Iy h0_cc_a))
  have hu_snd_cont0 : ContinuousAt (fun p : ℝ × ℝ => u_inv_a p.2) ((0 : ℝ), (0 : ℝ)) :=
    ContinuousAt.comp (g := u_inv_a) (f := Prod.snd) (x := ((0 : ℝ), (0 : ℝ)))
      hu_inva_cont0 continuous_snd.continuousAt
  have hu₁_inv_cont0 : ContinuousAt u₁_inv_fn ((0 : ℝ), (0 : ℝ)) := by
    have hΦ_comp : ContinuousAt (fun p : ℝ × ℝ => Φ_int_a (-k₀a) (u_inv_a p.2)) ((0 : ℝ), (0 : ℝ)) :=
      ContinuousAt.comp (g := Φ_int_a (-k₀a)) (f := fun p : ℝ × ℝ => u_inv_a p.2)
        (x := ((0 : ℝ), (0 : ℝ))) ((hΦa_cd (-k₀a)).continuous.continuousAt) hu_snd_cont0
    have hsub : ContinuousAt
        (fun p : ℝ × ℝ => p.1 - (Φ_int_a (-k₀a) (u_inv_a p.2) - Φ_int_a k₀a u₀))
        ((0 : ℝ), (0 : ℝ)) :=
      continuous_fst.continuousAt.sub (hΦ_comp.sub continuousAt_const)
    exact hsub.div_const (2 * k₀a)
  have hev_ϕy : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      p.2 ∈ I_ya ∧
      u_inv_a p.2 ∈ Ioo (u₀ - r₂) (u₀ + r₂) ∧
      u₁_inv_fn p ∈ Ioo (u₀ - r₂) (u₀ + r₂) := by
    refine Filter.inter_mem
      (continuous_snd.continuousAt.preimage_mem_nhds (hIya_open.mem_nhds (hIcca_Iy h0_cc_a)))
      (Filter.inter_mem
        (hu_snd_cont0.preimage_mem_nhds (isOpen_Ioo.mem_nhds hu₀_Jr₂))
        (hu₁_inv_cont0.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by rw [hu₁_inv_0]; exact hu₀_Jr₂))))
  obtain ⟨r_ϕy, hr_ϕy_pos, hball_ϕy⟩ := Metric.eventually_nhds_iff.mp hev_ϕy
  have hFb_zero_on_ga : ∀ ϕ ∈ Ioo (-r_ϕy) r_ϕy, ∀ y ∈ Ioo (-r_ϕy) r_ϕy,
      F_b (Ψ_a ![ϕ, y, g_a y]) = 0 := by
    intro ϕ hϕ y hy
    have hdist : dist (ϕ, y) ((0 : ℝ), (0 : ℝ)) < r_ϕy := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_lt, abs_lt]
      exact ⟨hϕ, hy⟩
    obtain ⟨hy_Iy, hu₂_J, hu₁_J⟩ := hball_ϕy hdist
    let u₁ := u₁_inv_fn (ϕ, y)
    let u₂ := u_inv_a y
    have hϕ_eq : ϕ₂ u₁ u₂ = ϕ := by
      have hdiff1 := hΦa_diff k₀a u₁
      have hlin : ϕ₂ u₁ u₂ =
          (Φ_int_a k₀a u₁ - Φ_int_a (-k₀a) u₁) + (Φ_int_a (-k₀a) u₂ - Φ_int_a k₀a u₀) := by
        dsimp [ϕ₂]; ring
      rw [hlin, hdiff1]
      dsimp [u₁, u₂, u₁_inv_fn]
      have hk_ne : 2 * k₀a ≠ 0 := by linarith only [hk₀a_pos]
      field_simp [hk_ne]
      ring
    have hcu₂ : c_a u₂ = ![y, g_a y] := hca_uinv y hy_Iy
    have hz_eq : z_sheet (u₁, u₂) = ![ϕ, y, g_a y] := by
      ext i; fin_cases i
      · exact hϕ_eq
      · change c_a u₂ 0 = y; rw [hcu₂]; rfl
      · change c_a u₂ 1 = g_a y; rw [hcu₂]; rfl
    rw [← hz_eq]
    exact hsheet_all u₁ hu₁_J u₂ hu₂_J
  -- Compute `pderiv3 2 (F_b ∘ Ψ_a) 0 = -1 < 0`
  have h0_Bzb : (0 : Vec3) ∈ B_zb := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.zero_apply]
    · exact ⟨neg_lt_zero.mpr hδ_ϕb_pos, hδ_ϕb_pos⟩
    · exact ⟨by linarith only [hδ_b_pos, hδ_b_lt_ry], by linarith only [hδ_b_pos, hδ_b_lt_ry]⟩
    · exact ⟨neg_lt_zero.mpr hr_sb_pos, hr_sb_pos⟩
  have h0_Bzb' : (0 : Vec3) ∈ B_zb' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.zero_apply]
    · exact ⟨neg_lt_zero.mpr hδ_ϕb_pos, hδ_ϕb_pos⟩
    · exact ⟨neg_lt_zero.mpr hδ_b_pos, hδ_b_pos⟩
    · exact ⟨neg_lt_zero.mpr hr_sb_pos, hr_sb_pos⟩
  have hBzb'_open : IsOpen B_zb' :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have hFb_d_q₀ : DifferentiableAt ℝ F_b q₀ :=
    ((hFb_cd.contDiffAt (hVb_open.mem_nhds hq₀_Vb)).of_le (by simp)).differentiableAt one_ne_zero
  have hdir_Fb_L : dirDeriv3 F_b q₀ (L.mulVec ![0, 0, 1]) = -1 := by
    let F_bz : Vec3 → ℝ := fun z => z 2 - g_b (z 1)
    have hgb_d0 : DifferentiableAt ℝ g_b ((0 : Vec3) 1) :=
      ((hgb_cd.contDiffAt (hIyb_open.mem_nhds
        (hIccb_Iy ⟨by simp; linarith only [hδ_b_pos], by simp; exact hδ_b_pos.le⟩))).of_le
          (by simp)).differentiableAt one_ne_zero
    have hFbz_fd : HasFDerivAt F_bz (coordCLM3 2 - (deriv g_b ((0 : Vec3) 1)) • coordCLM3 1) 0 :=
      (coordCLM3 2).hasFDerivAt.sub
        (hgb_d0.hasDerivAt.comp_hasFDerivAt (0 : Vec3) (coordCLM3 1).hasFDerivAt)
    have hp0_b : pderiv3 0 F_bz 0 = 0 := by
      unfold pderiv3; rw [hFbz_fd.fderiv]; simp [coordCLM3, basisVec3]
    have hp2_b : pderiv3 2 F_bz 0 = 1 := by
      unfold pderiv3; rw [hFbz_fd.fderiv]; simp [coordCLM3, basisVec3]
    have hev_b : (fun w => F_b (Ψ_b w)) =ᶠ[𝓝 (0 : Vec3)] F_bz := by
      filter_upwards [hBzb'_open.mem_nhds h0_Bzb'] with w hw
      have hw_Bzb : w ∈ B_zb :=
        ⟨hw.1, ⟨by linarith only [hw.2.1.1, hδ_b_lt_ry],
          by linarith only [hw.2.1.2, hδ_b_lt_ry]⟩, hw.2.2⟩
      dsimp [F_b, F_bz]; rw [hleft_b w hw_Bzb]
    have hΨb_d0 : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ_b w i) 0 := fun i =>
      (((hΨb_cd i).contDiffAt (hBzb_open.mem_nhds h0_Bzb)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp_pull_b : ∀ a_idx : Fin 3,
        pderiv3 a_idx F_bz 0 = ∑ i : Fin 3, jacMatrix3 Ψ_b 0 i a_idx * pderiv3 i F_b q₀ := by
      intro a_idx
      rw [← pderiv3_eq_of_eventuallyEq hev_b a_idx]
      have h := pderiv3_comp_vec3 (by rw [hΨb_0]; exact hFb_d_q₀) hΨb_d0 a_idx
      rwa [hΨb_0] at h
    have hdir_Zb : dirDeriv3 F_b q₀ (Z₃_b q₀) = 0 := by
      have h0 := hp_pull_b 0
      rw [hp0_b] at h0
      have hcol0 : ∀ i : Fin 3, jacMatrix3 Ψ_b 0 i 0 = Z₃_b q₀ i := by
        intro i
        have hp := hΨb_p0 0 h0_Bzb i
        rw [hΨb_0] at hp; exact hp
      simp_rw [hcol0] at h0
      unfold dirDeriv3; exact h0.symm
    have hdir_col2 : dirDeriv3 F_b q₀ ((jacMatrix3 Ψ_b 0).mulVec ![0, 0, 1]) = 1 := by
      have h2 := hp_pull_b 2
      rw [hp2_b] at h2
      have hmul2 : ∀ i : Fin 3, ((jacMatrix3 Ψ_b 0).mulVec ![0, 0, 1]) i = jacMatrix3 Ψ_b 0 i 2 := by
        intro i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      unfold dirDeriv3; simp_rw [hmul2]; exact h2.symm
    have hflip_e2 : L_flip.mulVec ![0, 0, 1] = -(L.mulVec ![0, 0, 1]) := by
      dsimp [L_flip]; rw [← Matrix.mulVec_mulVec, hD_e2, Matrix.mulVec_neg]
    rw [hjac_b_col2, hflip_e2] at hdir_col2
    have hlin : dirDeriv3 F_b q₀ (-(L.mulVec ![0, 0, 1]) + α_sb • Z₃_b q₀) =
        -dirDeriv3 F_b q₀ (L.mulVec ![0, 0, 1]) + α_sb * dirDeriv3 F_b q₀ (Z₃_b q₀) := by
      unfold dirDeriv3
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hdir_Zb, mul_zero, add_zero] at hdir_col2
    linarith only [hdir_col2]
  let W_ab : Set Vec3 := {z ∈ B_za | Ψ_a z ∈ V_loc_b}
  have hWab_open : IsOpen W_ab :=
    (continuousOn_pi.mpr fun i => (hΨa_cd i).continuousOn).isOpen_inter_preimage hBza_open hVb_open
  have h0_Wab : (0 : Vec3) ∈ W_ab := ⟨h0_Bza, by rw [hΨa_0]; exact hq₀_Vb⟩
  let G_ab : Vec3 → ℝ := fun z => F_b (Ψ_a z)
  have hGab_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_ab W_ab :=
    hFb_cd.comp ((contDiffOn_pi.mpr hΨa_cd).mono inter_subset_left) (fun _ hz => hz.2)
  have hΨa_d0 : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ_a w i) 0 := fun i =>
    (((hΨa_cd i).contDiffAt (hBza_open.mem_nhds h0_Bza)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hdir_Za : dirDeriv3 F_b q₀ (Z₃_a q₀) = 0 := by
    let r_t : ℝ := min r_ϕy δ_ϕa
    have hr_t_pos : 0 < r_t := lt_min hr_ϕy_pos hδ_ϕa_pos
    have hGab_d0 : DifferentiableAt ℝ G_ab 0 :=
      ((hGab_cd.contDiffAt (hWab_open.mem_nhds h0_Wab)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hline_hd : HasDerivAt (fun t : ℝ => G_ab (![t, 0, 0] : Vec3)) (pderiv3 0 G_ab 0) 0 := by
      have hz0 : (![(0 : ℝ), 0, 0] : Vec3) = 0 := by ext i; fin_cases i <;> rfl
      have hGab_d0' : DifferentiableAt ℝ G_ab (![(0 : ℝ), 0, 0] : Vec3) := by
        rw [hz0]; exact hGab_d0
      have hd := hasDerivAt_comp_vec3 (γ := fun t : ℝ => (![t, 0, 0] : Vec3))
        (v := basisVec3 0) hGab_d0' fun i => by
          fin_cases i
          · exact hasDerivAt_id (0 : ℝ)
          · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
          · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      refine hd.congr_deriv ?_
      rw [hz0]; unfold dirDeriv3; simp [basisVec3]
    have hev_t0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => G_ab (![t, 0, 0] : Vec3)) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_t_pos) hr_t_pos] with t ht
      have ht_ϕy : t ∈ Ioo (-r_ϕy) r_ϕy :=
        ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
      have h0_ϕy : (0 : ℝ) ∈ Ioo (-r_ϕy) r_ϕy := ⟨neg_lt_zero.mpr hr_ϕy_pos, hr_ϕy_pos⟩
      have h := (hFb_zero_on_ga t ht_ϕy 0 h0_ϕy).symm
      rw [hga_0] at h
      exact h
    have hp0_Gab : pderiv3 0 G_ab 0 = 0 :=
      hline_hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_t0.symm)
    have hcomp0 := pderiv3_comp_vec3 (by rw [hΨa_0]; exact hFb_d_q₀) hΨa_d0 0
    rw [hΨa_0] at hcomp0
    change pderiv3 0 G_ab 0 = _ at hcomp0
    rw [hp0_Gab] at hcomp0
    have hcol0 : ∀ i : Fin 3, jacMatrix3 Ψ_a 0 i 0 = Z₃_a q₀ i := by
      intro i; have hp := hΨa_p0 0 h0_Bza i; rw [hΨa_0] at hp; exact hp
    simp_rw [hcol0] at hcomp0
    unfold dirDeriv3; exact hcomp0.symm
  have hp2_Gab_0 : pderiv3 2 G_ab 0 = -1 := by
    have hcomp2 := pderiv3_comp_vec3 (by rw [hΨa_0]; exact hFb_d_q₀) hΨa_d0 2
    rw [hΨa_0] at hcomp2
    change pderiv3 2 G_ab 0 = _ at hcomp2
    have hmul2 : ∀ i : Fin 3, ((jacMatrix3 Ψ_a 0).mulVec ![0, 0, 1]) i = jacMatrix3 Ψ_a 0 i 2 := by
      intro i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hsum : (∑ i : Fin 3, jacMatrix3 Ψ_a 0 i 2 * pderiv3 i F_b q₀) =
        dirDeriv3 F_b q₀ ((jacMatrix3 Ψ_a 0).mulVec ![0, 0, 1]) := by
      unfold dirDeriv3; simp_rw [hmul2]
    rw [hcomp2, hsum, hjac_a_col2]
    have hlin : dirDeriv3 F_b q₀ (L.mulVec ![0, 0, 1] + α_sa • Z₃_a q₀) =
        dirDeriv3 F_b q₀ (L.mulVec ![0, 0, 1]) + α_sa * dirDeriv3 F_b q₀ (Z₃_a q₀) := by
      unfold dirDeriv3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hdir_Fb_L, hdir_Za, mul_zero, add_zero]
  -- Shrink to a sub-box `B_za'` where `pderiv3 2 G_ab < 0` and `|g_a y| < r_s'`
  have hp2_Gab_cont0 : ContinuousAt (fun z => pderiv3 2 G_ab z) 0 := by
    have hfd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ G_ab z (basisVec3 2)) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 2)).contDiff.contDiffAt).comp 0
        ((hGab_cd.contDiffAt (hWab_open.mem_nhds h0_Wab)).fderiv_right (by simp))
    exact hfd_cd.continuousAt
  have hev_neg : ∀ᶠ z in 𝓝 (0 : Vec3), z ∈ W_ab ∧ pderiv3 2 G_ab z < 0 :=
    Filter.inter_mem (hWab_open.mem_nhds h0_Wab)
      (hp2_Gab_cont0.preimage_mem_nhds
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by rw [hp2_Gab_0]; norm_num)))
  obtain ⟨r_box_z, hr_box_z_pos, hball_z⟩ := Metric.eventually_nhds_iff.mp hev_neg
  let δ_ϕ' : ℝ := min δ_ϕa (min (r_ϕy / 2) (r_box_z / 2))
  have hδ_ϕ'_pos : 0 < δ_ϕ' :=
    lt_min hδ_ϕa_pos (lt_min (half_pos hr_ϕy_pos) (half_pos hr_box_z_pos))
  have hδ_ϕ'_le : δ_ϕ' ≤ δ_ϕa := min_le_left _ _
  let r_s' : ℝ := min r_sa (r_box_z / 2)
  have hr_s'_pos : 0 < r_s' := lt_min hr_sa_pos (half_pos hr_box_z_pos)
  have hr_s'_le : r_s' ≤ r_sa := min_le_left _ _
  have hga_cont0 : ContinuousAt g_a 0 :=
    hga_cd.continuousOn.continuousAt (hIya_open.mem_nhds (hIcca_Iy h0_cc_a))
  have hev_ga : ∀ᶠ y in 𝓝 (0 : ℝ), g_a y ∈ Ioo (-r_s') r_s' :=
    hga_cont0.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [hga_0]; exact ⟨neg_lt_zero.mpr hr_s'_pos, hr_s'_pos⟩))
  obtain ⟨r_gy, hr_gy_pos, hball_gy⟩ := Metric.eventually_nhds_iff.mp hev_ga
  let δ' : ℝ := min δ_a (min (r_ϕy / 2) (min (r_box_z / 2) (r_gy / 2)))
  have hδ'_pos : 0 < δ' :=
    lt_min hδ_a_pos (lt_min (half_pos hr_ϕy_pos) (lt_min (half_pos hr_box_z_pos) (half_pos hr_gy_pos)))
  have hδ'_le : δ' ≤ δ_a := min_le_left _ _
  let B_za' : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ') δ_ϕ' ∧ z 1 ∈ Ioo (-δ') δ' ∧ z 2 ∈ Ioo (-r_s') r_s'}
  have hBza'_ball : ∀ z ∈ B_za', dist z 0 < r_box_z := by
    intro z hz
    rw [dist_zero_right, pi_norm_lt_iff hr_box_z_pos]
    intro i; rw [Real.norm_eq_abs, abs_lt]
    have h0_le : δ_ϕ' ≤ r_box_z / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h1_le : δ' ≤ r_box_z / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2_le : r_s' ≤ r_box_z / 2 := min_le_right _ _
    fin_cases i
    · change -r_box_z < z 0 ∧ z 0 < r_box_z
      exact ⟨by linarith only [hz.1.1, h0_le, hr_box_z_pos],
             by linarith only [hz.1.2, h0_le, hr_box_z_pos]⟩
    · change -r_box_z < z 1 ∧ z 1 < r_box_z
      exact ⟨by linarith only [hz.2.1.1, h1_le, hr_box_z_pos],
             by linarith only [hz.2.1.2, h1_le, hr_box_z_pos]⟩
    · change -r_box_z < z 2 ∧ z 2 < r_box_z
      exact ⟨by linarith only [hz.2.2.1, h2_le, hr_box_z_pos],
             by linarith only [hz.2.2.2, h2_le, hr_box_z_pos]⟩
  -- Assemble the sub-box photon-surface package on `V_loc = {q ∈ U_fl_a | Ψ_inv_a q ∈ B_za'}`
  obtain ⟨hVloc_open, hq₀_Vloc, hVloc_erg, hFa_cd, hFa_q₀, hFa_zero_fr, hFa_grad_ne,
    hFa_lift, hFa_init⟩ :=
    optical_subbox_4d_lift_and_initiation hUa_open hq₀_Ua (fun _ hq => (hUa_erg hq).1)
      hr_sa_pos hδ_a_pos hδ_a_lt_ry hv_Sa_0 hv_Sa_abs hΨa_cd hΨa_inv_cd
      hmaps_Bza_Ua hleft_a hright_a hdet_Bza hΨa_inv_q0 hBza_graph
      hρa_cd hρa_pos hβa_cd hqa_cd hqa_symm hqa_det hmet_a_le
      hca_cd hca_U₂ hca_hd hvca_hd hca_geod hquada_eq hquada0_pos hvca0_ge
      hIya_open hIcca_Iy hmapsa_inv hlefta_inv hca_uinv hu_inva_cd hga_cd hva_eq_g
      hδ_ϕ'_pos hδ_ϕ'_le hδ'_pos hδ'_le hr_s'_pos hr_s'_le
  let V_loc : Set Vec3 := {q ∈ U_fl_a | Ψ_inv_a q ∈ B_za'}
  let F_a : Vec3 → ℝ := fun q => (Ψ_inv_a q) 2 - g_a ((Ψ_inv_a q) 1)
  refine ⟨V_loc, F_a, hVloc_open, hq₀_Vloc, hVloc_erg, hFa_cd, hFa_q₀, ?_,
    hFa_grad_ne, hFa_lift, hFa_init⟩
  intro q hq
  refine ⟨fun hq_fr => ?_, hFa_zero_fr q hq⟩
  have hq_H : q ∈ H := hfr_sub_H hq_fr
  let z := Ψ_inv_a q
  have hz_Bza' : z ∈ B_za' := hq.2
  have hΨz : Ψ_a z = q := hright_a q hq.1
  have hz_Wab : z ∈ W_ab := (hball_z (hBza'_ball z hz_Bza')).1
  by_contra hFa_ne
  rcases lt_or_gt_of_ne hFa_ne with hFa_lt | hFa_gt
  · have hz1_cc : z 1 ∈ Icc (-δ_a) δ_a :=
      ⟨by linarith only [hz_Bza'.2.1.1, hδ'_le], by linarith only [hz_Bza'.2.1.2, hδ'_le]⟩
    have hz2_lt : z 2 < g_a (z 1) := by
      dsimp [F_a] at hFa_lt
      change z 2 - g_a (z 1) < 0 at hFa_lt
      linarith only [hFa_lt]
    exact hFa_neg_notH z hz_Wab.1 hz1_cc hz2_lt (by rwa [hΨz])
  · have hz2_gt : g_a (z 1) < z 2 := by
      dsimp [F_a] at hFa_gt
      change 0 < z 2 - g_a (z 1) at hFa_gt
      linarith only [hFa_gt]
    have hy_gy : dist (z 1) 0 < r_gy := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have hle : δ' ≤ r_gy / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith only [hz_Bza'.2.1.1, hle, hr_gy_pos],
             by linarith only [hz_Bza'.2.1.2, hle, hr_gy_pos]⟩
    have hga_rs' : g_a (z 1) ∈ Ioo (-r_s') r_s' := hball_gy hy_gy
    have hseg_Bza' : ∀ s ∈ Icc (g_a (z 1)) (z 2), (![z 0, z 1, s] : Vec3) ∈ B_za' := fun s hs =>
      ⟨hz_Bza'.1, hz_Bza'.2.1, ⟨lt_of_lt_of_le hga_rs'.1 hs.1, lt_of_le_of_lt hs.2 hz_Bza'.2.2.2⟩⟩
    let φ_s : ℝ → ℝ := fun s => G_ab ![z 0, z 1, s]
    have hφ_hd : ∀ s ∈ Icc (g_a (z 1)) (z 2),
        HasDerivAt φ_s (pderiv3 2 G_ab ![z 0, z 1, s]) s := by
      intro s hs
      have hw_Wab : (![z 0, z 1, s] : Vec3) ∈ W_ab :=
        (hball_z (hBza'_ball _ (hseg_Bza' s hs))).1
      have hGab_ds : DifferentiableAt ℝ G_ab ![z 0, z 1, s] :=
        ((hGab_cd.contDiffAt (hWab_open.mem_nhds hw_Wab)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hd := hasDerivAt_comp_vec3 (γ := fun r : ℝ => (![z 0, z 1, r] : Vec3))
        (v := basisVec3 2) hGab_ds fun i => by
          fin_cases i
          · exact hasDerivAt_const s (z 0)
          · exact hasDerivAt_const s (z 1)
          · exact hasDerivAt_id s
      refine hd.congr_deriv ?_
      unfold dirDeriv3; simp [basisVec3]
    have hanti : StrictAntiOn φ_s (Icc (g_a (z 1)) (z 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (g_a (z 1)) (z 2))
        (fun s hs => (hφ_hd s hs).continuousAt.continuousWithinAt) ?_
      intro s hs
      have hs_cc : s ∈ Icc (g_a (z 1)) (z 2) := by
        rw [interior_Icc] at hs; exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      rw [(hφ_hd s hs_cc).deriv]
      exact (hball_z (hBza'_ball _ (hseg_Bza' s hs_cc))).2
    have hφ_z0 : φ_s (g_a (z 1)) = 0 := by
      have h0_ϕy : z 0 ∈ Ioo (-r_ϕy) r_ϕy := by
        have hle : δ_ϕ' ≤ r_ϕy / 2 := (min_le_right _ _).trans (min_le_left _ _)
        exact ⟨by linarith only [hz_Bza'.1.1, hle, hr_ϕy_pos],
               by linarith only [hz_Bza'.1.2, hle, hr_ϕy_pos]⟩
      have h1_ϕy : z 1 ∈ Ioo (-r_ϕy) r_ϕy := by
        have hle : δ' ≤ r_ϕy / 2 := (min_le_right _ _).trans (min_le_left _ _)
        exact ⟨by linarith only [hz_Bza'.2.1.1, hle, hr_ϕy_pos],
               by linarith only [hz_Bza'.2.1.2, hle, hr_ϕy_pos]⟩
      exact hFb_zero_on_ga (z 0) h0_ϕy (z 1) h1_ϕy
    have hlt_0 : φ_s (z 2) < 0 := by
      rw [← hφ_z0]
      exact hanti ⟨le_rfl, hz2_gt.le⟩ ⟨hz2_gt.le, le_rfl⟩ hz2_gt
    have hz_eta : (![z 0, z 1, z 2] : Vec3) = z := by ext i; fin_cases i <;> rfl
    have hFb_lt0 : F_b q < 0 := by
      dsimp [φ_s, G_ab] at hlt_0
      rwa [hz_eta, hΨz] at hlt_0
    exact hFb_neg_notH q (by rw [← hΨz]; exact hz_Wab.2) hFb_lt0 hq_H

/-- **Local Smooth Timelike Photon-Surface Structure of `∂H ∩ {g(T, T) > 0}`**:
for any Zorn-maximal extension `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`) and any boundary point
`q₀ ∈ frontier H ∩ S.openErgoregion3`, there exist an open neighborhood `V_loc ⊆ S.openErgoregion3`
of `q₀` and a `C^∞` defining function `F : Vec3 → ℝ` (`F q₀ = 0`, `dF ≠ 0` on `V_loc`) such that
`frontier H ∩ V_loc = {q ∈ V_loc | F q = 0}`, every tangent `4D` unit-Euclidean `T`-orthogonal
null `(p, v₀)` over `{F = 0}` extends to a two-sided `IsEuclidUnitTOrthNullGeodOn4` inside
`π⁻¹(frontier H ∩ V_loc)`, and `spacetimePoint4 0 q₀` initiates such a boundary null geodesic. -/
theorem maximal_ext_local_smooth_photon_surface4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3) :
    ∃ (V_loc : Set Vec3) (F : Vec3 → ℝ),
      IsOpen V_loc ∧ q₀ ∈ V_loc ∧ V_loc ⊆ S.openErgoregion3 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F V_loc ∧ F q₀ = 0 ∧
      (∀ q ∈ V_loc, (q ∈ frontier H ↔ F q = 0)) ∧
      (∀ q ∈ V_loc, ∃ i : Fin 3, pderiv3 i F q ≠ 0) ∧
      (∀ (p v₀ : Vec4),
        spatialProj4 p ∈ V_loc →
        F (spatialProj4 p) = 0 →
        euclidSq4 v₀ = 1 →
        quadForm4 (S.g p) v₀ = 0 →
        bilinForm4 (S.g p) (stationaryVec4 p) v₀ = 0 →
        dirDeriv3 F (spatialProj4 p) (spatialProj4 v₀) = 0 →
        ∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
          0 < η₄ ∧
          IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
          γ_surf 0 = p ∧
          v_surf 0 = v₀ ∧
          (∀ τ ∈ Icc (-η₄) η₄,
            spatialProj4 (γ_surf τ) ∈ V_loc ∧ F (spatialProj4 (γ_surf τ)) = 0)) ∧
      (∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
        0 < η₄ ∧
        IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
        γ_surf 0 = spacetimePoint4 0 q₀ ∧
        (∀ τ ∈ Icc (-η₄) η₄,
          spatialProj4 (γ_surf τ) ∈ V_loc ∧ F (spatialProj4 (γ_surf τ)) = 0)) := by
  have hno_supp := maximal_ext_no_strict_T_null_convex_support4 hε₀ hfam hmax hq₀
  rcases cone_pointed_or_isLineCone_of_no_support4 hε₀ hfam hq₀ hno_supp with hpointed | hline
  · obtain ⟨L, ρ_x, δ_s, C', K_lip, v, hL, hρ_x_pos, hδ_s_pos, hC'_nn, hK_pos,
      hbox_erg, hbox_ext, hv0, hv_abs, hv_lip, hv_conv, hv_H_iff, hv_fr_iff⟩ :=
      maximal_ext_local_semiconvex_graph_pointed hε₀ hfam hq₀ hpointed
    have hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v :=
      { det_unit := hL
        ρ_pos := hρ_x_pos
        δ_pos := hδ_s_pos
        C'_nonneg := hC'_nn
        K_pos := hK_pos
        box_in_erg := hbox_erg
        v_zero := hv0
        v_abs_le := hv_abs
        v_lip := hv_lip
        v_semiconvex := hv_conv
        under_in_ext := fun x hx s hs hlt =>
          (hbox_ext x hx s hs).mp fun hH => not_le_of_gt hlt ((hv_H_iff x hx s hs).mp hH)
        graph_in_frontier := fun x hx =>
          have hvs : v x ∈ Ioo (-δ_s) δ_s := by
            have habs := abs_le.mp (hv_abs x hx)
            exact ⟨by linarith only [habs.1, hδ_s_pos], by linarith only [habs.2, hδ_s_pos]⟩
          (hv_fr_iff x hx (v x) hvs).mpr rfl }
    obtain ⟨U_fl, _, _, _, δ_ϕ, r_y, r_s, _, δ,
      Ψ_flow, Ψ_flow_inv, v_S, ρ_sq, β_fl, q_opt,
      c, vc, ac, I_y, u_inv, g_chord,
      hU_open, hq₀_Ufl, hU_erg, _, _,
      hδ_ϕ_pos, _, hr_s_pos, _, hδ_pos, hδ_lt_ry,
      hv_S_0, hv_S_abs, hΨ_cd, hΨ_inv_cd,
      hmaps_Bz_Ufl, _, hleft_fl, hright_fl, hdet_Bz,
      _, hΨ_inv_q0, _, _, _, hBz_graph, hBz_pointed,
      hρ_cd, hρ_pos, hβ_cd, hq_cd, hq_symm, hq_det, _,
      hmet_le, hc_cd, hc_U₂, hc_hd, hvc_hd, hc_geod,
      hquad_eq, hquad0_pos, hvc0_ge,
      hIy_open, hIcc_Iy, hmaps_inv, hleft_inv, hc_uinv,
      hu_inv_cd, hg_cd, hv_eq_g⟩ :=
      one_sided_graph_smooth_optical_geodesic4 hε₀ hfam hmax hq₀ hbox
    obtain ⟨hVloc_open, hq₀_Vloc, hVloc_erg, hF_cd, hF_q₀, hF_zero_fr, hF_grad,
      hF_lift, hF_init⟩ :=
      optical_subbox_4d_lift_and_initiation hU_open hq₀_Ufl (fun _ hq => (hU_erg hq).1)
        hr_s_pos hδ_pos hδ_lt_ry hv_S_0 hv_S_abs hΨ_cd hΨ_inv_cd
        hmaps_Bz_Ufl hleft_fl hright_fl hdet_Bz hΨ_inv_q0 hBz_graph
        hρ_cd hρ_pos hβ_cd hq_cd hq_symm hq_det hmet_le
        hc_cd hc_U₂ hc_hd hvc_hd hc_geod hquad_eq hquad0_pos hvc0_ge
        hIy_open hIcc_Iy hmaps_inv hleft_inv hc_uinv hu_inv_cd hg_cd hv_eq_g
        hδ_ϕ_pos le_rfl hδ_pos le_rfl hr_s_pos le_rfl
    let B_z' : Set Vec3 :=
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-δ) δ ∧ z 2 ∈ Ioo (-r_s) r_s}
    let V_loc : Set Vec3 := {q ∈ U_fl | Ψ_flow_inv q ∈ B_z'}
    let F : Vec3 → ℝ := fun q => (Ψ_flow_inv q) 2 - g_chord ((Ψ_flow_inv q) 1)
    refine ⟨V_loc, F, hVloc_open, hq₀_Vloc, hVloc_erg, hF_cd, hF_q₀, ?_,
      hF_grad, hF_lift, hF_init⟩
    intro q hq
    refine ⟨fun hq_fr => ?_, hF_zero_fr q hq⟩
    let z := Ψ_flow_inv q
    have hz_Bz : z ∈ {w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s} :=
      ⟨hq.2.1, ⟨by linarith only [hq.2.2.1.1, hδ_lt_ry],
        by linarith only [hq.2.2.1.2, hδ_lt_ry]⟩, hq.2.2.2⟩
    have hz1_cc : z 1 ∈ Icc (-δ) δ := ⟨le_of_lt hq.2.2.1.1, le_of_lt hq.2.2.1.2⟩
    have hz_fr : Ψ_flow z ∈ frontier H := by rwa [hright_fl q hq.1]
    have hz2_eq : z 2 = v_S (z 1) := ((hBz_pointed hv_H_iff).2 z hz_Bz).mp hz_fr
    rw [hv_eq_g (z 1) hz1_cc] at hz2_eq
    dsimp [F]; change z 2 - g_chord (z 1) = 0; linarith only [hz2_eq]
  · exact line_cone_local_photon_surface4 hε₀ hfam hmax hq₀ hline


/-! ### 4. Boundary `T`-orthogonal null geodesic initiation & continuation (Radu Proposition 4.2) -/

/-- **Radu Proposition 4.2** (`arXiv:2609.23872v3`, Subsection 4.1, statement on page 32, proof on
pages 47–48):
for any Zorn-maximal extension `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`):
1. **Initiation**: Every boundary point `q₀ ∈ frontier H ∩ S.openErgoregion3` initiates a two-sided
   Euclidean-arclength `T`-orthogonal null geodesic segment `(γ, v)` on `[-η₄, η₄]` (`η₄ > 0`)
   starting at `spacetimePoint4 0 q₀` with `π(γ([-η₄, η₄])) ⊆ frontier H ∩ S.openErgoregion3`;
2. **Continuation**: Every Euclidean-arclength `T`-orthogonal null geodesic `(γ, v)` on `(a, s₀)`
   (`a < s₀`) inside `π⁻¹(frontier H)` converges as `s ↑ s₀` to a limit `(γ_ext s₀, v_ext s₀)` with
   `π(γ_ext s₀) ∈ frontier H`, and if `π(γ_ext s₀) ∈ S.openErgoregion3`, then `(γ, v)` continues
   smoothly to `(a, s₀ + δ_ext)` (`δ_ext > 0`) as a Euclidean-arclength `T`-orthogonal null
   geodesic remaining inside `π⁻¹(frontier H)` on the entire extended interval `(a, s₀ + δ_ext)`. -/
theorem maximal_ext_boundary_null_geodesic_initiation_and_continuation4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H) :
    (∀ q₀ ∈ frontier H ∩ S.openErgoregion3,
      ∃ (η₄ : ℝ) (γ_surf v_surf : ℝ → Vec4),
        0 < η₄ ∧
        IsEuclidUnitTOrthNullGeodOn4 S (-η₄) η₄ γ_surf v_surf ∧
        γ_surf 0 = spacetimePoint4 0 q₀ ∧
        (∀ τ ∈ Icc (-η₄) η₄,
          spatialProj4 (γ_surf τ) ∈ frontier H ∩ S.openErgoregion3)) ∧
    (∀ {a s₀ : ℝ}, a < s₀ →
      ∀ (γ v : ℝ → Vec4),
        (∀ s ∈ Ioo a s₀, ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v s μ) s) →
        (∀ s ∈ Ioo a s₀, ∀ μ : Fin 4,
          HasDerivAt (fun t => v t μ) (euclidGeodAccelVec4 S.g (γ s) (v s) μ) s) →
        (∀ s ∈ Ioo a s₀,
          euclidSq4 (v s) = 1 ∧
          quadForm4 (S.g (γ s)) (v s) = 0 ∧
          bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0) →
        (∀ s ∈ Ioo a s₀, spatialProj4 (γ s) ∈ frontier H) →
        ∃ (ε : ℝ) (γ_ext v_ext : ℝ → Vec4),
          0 < ε ∧
          (∀ s ∈ Ioo a s₀, γ_ext s = γ s ∧ v_ext s = v s) ∧
          spatialProj4 (γ_ext s₀) ∈ frontier H ∧
          Tendsto γ (𝓝[<] s₀) (𝓝 (γ_ext s₀)) ∧
          Tendsto v (𝓝[<] s₀) (𝓝 (v_ext s₀)) ∧
          (∀ s ∈ Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Q) ∧
          (∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4, HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s) ∧
          (∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4,
            HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s) ∧
          (∀ s ∈ Ioo a (s₀ + ε),
            euclidSq4 (v_ext s) = 1 ∧
            quadForm4 (S.g (γ_ext s)) (v_ext s) = 0 ∧
            bilinForm4 (S.g (γ_ext s)) (stationaryVec4 (γ_ext s)) (v_ext s) = 0) ∧
          (spatialProj4 (γ_ext s₀) ∈ S.openErgoregion3 →
            ∃ δ_ext ∈ Ioo 0 ε,
              ∀ s ∈ Ioo a (s₀ + δ_ext), spatialProj4 (γ_ext s) ∈ frontier H)) := by
  refine ⟨?_, ?_⟩
  -- 1. Initiation at any `q₀ ∈ frontier H ∩ S.openErgoregion3`
  · intro q₀ hq₀
    obtain ⟨V_loc, F, _, _, hVloc_erg, _, _, hF_fr_iff, _, _,
      ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo, hγ0, hmem⟩⟩ :=
      maximal_ext_local_smooth_photon_surface4 hε₀ hfam hmax hq₀
    refine ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo, hγ0, fun τ hτ => ?_⟩
    obtain ⟨hV_τ, hF_τ⟩ := hmem τ hτ
    exact ⟨(hF_fr_iff _ hV_τ).mpr hF_τ, hVloc_erg hV_τ⟩
  -- 2. Right-endpoint convergence and boundary continuation inside `π⁻¹(frontier H)`
  · intro a s₀ has₀ γ v hγ_hd hv_hd h_constr hγ_fr
    have hfr_sub_H : frontier H ⊆ H := frontier_subset_iff_isClosed.mpr hfam.H_compact.isClosed
    have hfr_cpt : IsCompact (frontier H) :=
      hfam.H_compact.of_isClosed_subset isClosed_frontier hfr_sub_H
    have hfr_Q : frontier H ⊆ S.Q := fun _ hq => (hfam.H_sub_H0 (hfr_sub_H hq)).1.1
    obtain ⟨ε, γ_ext, v_ext, hε_pos, hext_lt, hq₀_fr, htend_γ, htend_v,
      hext_Q, hext_γ_hd, hext_v_hd, hext_constr⟩ :=
      euclidUnitTOrthNullGeod_continue_right S hfr_cpt hfr_Q has₀ hγ_hd hv_hd h_constr hγ_fr
    refine ⟨ε, γ_ext, v_ext, hε_pos, hext_lt, hq₀_fr, htend_γ, htend_v,
      hext_Q, hext_γ_hd, hext_v_hd, hext_constr, fun hq₀_erg => ?_⟩
    let q₀ : Vec3 := spatialProj4 (γ_ext s₀)
    obtain ⟨V_loc, F, hVloc_open, hq₀_Vloc, _, hF_cd, _, hF_fr_iff, _, hF_lift, _⟩ :=
      maximal_ext_local_smooth_photon_surface4 hε₀ hfam hmax ⟨hq₀_fr, hq₀_erg⟩
    have hs₀_ext : s₀ ∈ Ioo a (s₀ + ε) := ⟨has₀, by linarith only [hε_pos]⟩
    have hsp_cont : ContinuousOn (fun s => spatialProj4 (γ_ext s)) (Ioo a (s₀ + ε)) :=
      continuousOn_pi.mpr fun i =>
        fun s hs => (hext_γ_hd s hs i.succ).continuousAt.continuousWithinAt
    have hv_cont : ContinuousOn (fun s => spatialProj4 (v_ext s)) (Ioo a (s₀ + ε)) :=
      continuousOn_pi.mpr fun i =>
        fun s hs => (hext_v_hd s hs i.succ).continuousAt.continuousWithinAt
    have hev_Vloc : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo a (s₀ + ε) ∧ spatialProj4 (γ_ext s) ∈ V_loc :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀_ext)
        ((hsp_cont.continuousAt (isOpen_Ioo.mem_nhds hs₀_ext)).preimage_mem_nhds
          (hVloc_open.mem_nhds hq₀_Vloc))
    obtain ⟨r_s, hr_s_pos, hball_Vloc⟩ := Metric.eventually_nhds_iff.mp hev_Vloc
    let δ₁ : ℝ := min (r_s / 2) (min (ε / 2) ((s₀ - a) / 2))
    have hδ₁_pos : 0 < δ₁ :=
      lt_min (half_pos hr_s_pos) (lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr has₀)))
    have hδ₁_lt_ε : δ₁ < ε :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε_pos)
    have hδ₁_lt_sa : δ₁ < s₀ - a :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (half_lt_self (sub_pos.mpr has₀))
    have hIoo_δ₁_Vloc : ∀ s ∈ Ioo (s₀ - δ₁) (s₀ + δ₁),
        s ∈ Ioo a (s₀ + ε) ∧ spatialProj4 (γ_ext s) ∈ V_loc := by
      intro s hs
      have hdist : dist s s₀ < r_s := by
        rw [Real.dist_eq, abs_lt]
        have hle : δ₁ ≤ r_s / 2 := min_le_left _ _
        exact ⟨by linarith only [hs.1, hle, hr_s_pos], by linarith only [hs.2, hle, hr_s_pos]⟩
      exact hball_Vloc hdist
    -- On `(s₀ - δ₁, s₀)`, `F (spatialProj4 (γ_ext s)) = 0`, so its derivative vanishes and tends to `0` at `s₀`
    let D_fn : ℝ → ℝ := fun s => dirDeriv3 F (spatialProj4 (γ_ext s)) (spatialProj4 (v_ext s))
    have hD_zero_left : ∀ s ∈ Ioo (s₀ - δ₁) s₀, D_fn s = 0 := by
      intro s hs
      have hs_δ₁ : s ∈ Ioo (s₀ - δ₁) (s₀ + δ₁) := ⟨hs.1, by linarith only [hs.2, hδ₁_pos]⟩
      obtain ⟨hs_ext, hsp_s_V⟩ := hIoo_δ₁_Vloc s hs_δ₁
      have hF_ds : DifferentiableAt ℝ F (spatialProj4 (γ_ext s)) :=
        ((hF_cd.contDiffAt (hVloc_open.mem_nhds hsp_s_V)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hhd_s : HasDerivAt (fun t => F (spatialProj4 (γ_ext t))) (D_fn s) s :=
        hasDerivAt_comp_vec3 hF_ds (fun i => hext_γ_hd s hs_ext i.succ)
      have hev_zero : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] (fun t => F (spatialProj4 (γ_ext t))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        have ht_lt : t ∈ Ioo a s₀ := ⟨by linarith only [ht.1, hδ₁_lt_sa], ht.2⟩
        have ht_V : spatialProj4 (γ_ext t) ∈ V_loc :=
          (hIoo_δ₁_Vloc t ⟨ht.1, by linarith only [ht.2, hδ₁_pos]⟩).2
        have ht_fr : spatialProj4 (γ_ext t) ∈ frontier H := by
          rw [(hext_lt t ht_lt).1]; exact hγ_fr t ht_lt
        exact ((hF_fr_iff _ ht_V).mp ht_fr).symm
      exact hhd_s.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_zero.symm)
    have hD_cont_s₀ : ContinuousAt D_fn s₀ := by
      have hterm : ∀ i : Fin 3,
          ContinuousAt (fun s => (spatialProj4 (v_ext s)) i *
            pderiv3 i F (spatialProj4 (γ_ext s))) s₀ := by
        intro i
        have hv_i : ContinuousAt (fun s => (spatialProj4 (v_ext s)) i) s₀ :=
          ((continuous_apply i).continuousAt).comp
            (hv_cont.continuousAt (isOpen_Ioo.mem_nhds hs₀_ext))
        have hpF_at : ContinuousAt (pderiv3 i F) q₀ := by
          have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ F q (basisVec3 i)) q₀ :=
            ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).contDiff.contDiffAt).comp q₀
              ((hF_cd.contDiffAt (hVloc_open.mem_nhds hq₀_Vloc)).fderiv_right (by simp))
          exact hfd.continuousAt
        have hpF_s : ContinuousAt (fun s => pderiv3 i F (spatialProj4 (γ_ext s))) s₀ :=
          ContinuousAt.comp (g := pderiv3 i F) (f := fun s => spatialProj4 (γ_ext s)) (x := s₀)
            hpF_at (hsp_cont.continuousAt (isOpen_Ioo.mem_nhds hs₀_ext))
        exact hv_i.mul hpF_s
      unfold D_fn dirDeriv3
      simp only [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hdir_s₀ : D_fn s₀ = 0 := by
      let seq : ℕ → ℝ := fun n => s₀ - δ₁ / ((n : ℝ) + 2)
      have hseq_tend : Tendsto seq atTop (𝓝 s₀) := by
        have h0 : Tendsto (fun n : ℕ => δ₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h0
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (s₀ - δ₁) s₀ := by
        intro n
        have hden_gt1 : (1 : ℝ) < (n : ℝ) + 2 := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith only [this]
        have hdiv_pos : 0 < δ₁ / ((n : ℝ) + 2) := div_pos hδ₁_pos (by linarith only [hden_gt1])
        have hdiv_lt : δ₁ / ((n : ℝ) + 2) < δ₁ := div_lt_self hδ₁_pos hden_gt1
        exact ⟨by dsimp [seq]; linarith only [hdiv_lt], by dsimp [seq]; linarith only [hdiv_pos]⟩
      have ht1 : Tendsto (D_fn ∘ seq) atTop (𝓝 (D_fn s₀)) := hD_cont_s₀.tendsto.comp hseq_tend
      have ht2 : Tendsto (D_fn ∘ seq) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n => (hD_zero_left (seq n) (hseq_mem n)).symm
      exact tendsto_nhds_unique ht1 ht2
    -- Match `γ_ext (s₀ + τ)` with the local photon-surface lift `(γ_surf, v_surf)` on `[-δ_ext, δ_ext]`
    obtain ⟨hu_s₀, hn_s₀, ho_s₀⟩ := hext_constr s₀ hs₀_ext
    obtain ⟨η₄, γ_surf, v_surf, hη₄_pos, hgeo_surf, hγ_surf0, hv_surf0, hsurf_mem⟩ :=
      hF_lift (γ_ext s₀) (v_ext s₀) hq₀_Vloc ((hF_fr_iff q₀ hq₀_Vloc).mp hq₀_fr)
        hu_s₀ hn_s₀ ho_s₀ hdir_s₀
    let δ_ext : ℝ := min (δ₁ / 2) η₄
    have hδ_ext_pos : 0 < δ_ext := lt_min (half_pos hδ₁_pos) hη₄_pos
    have hδ_ext_lt_ε : δ_ext < ε :=
      lt_of_le_of_lt (min_le_left _ _) ((half_lt_self hδ₁_pos).trans hδ₁_lt_ε)
    have hδ_ext_le_η₄ : δ_ext ≤ η₄ := min_le_right _ _
    have hshift_ext : ∀ τ ∈ Icc (-δ_ext) δ_ext, s₀ + τ ∈ Ioo a (s₀ + ε) := by
      intro τ hτ
      have hle1 : δ_ext ≤ δ₁ / 2 := min_le_left _ _
      exact ⟨by linarith only [hτ.1, hle1, hδ₁_pos, hδ₁_lt_sa],
             by linarith only [hτ.2, hδ_ext_lt_ε]⟩
    have hgeo_shift : IsEuclidUnitTOrthNullGeodOn4 S (-δ_ext) δ_ext
        (fun τ => γ_ext (s₀ + τ)) (fun τ => v_ext (s₀ + τ)) :=
      { le_endpoints := by linarith only [hδ_ext_pos]
        in_exterior := fun τ hτ => hext_Q (s₀ + τ) (hshift_ext τ hτ)
        deriv_pos := fun τ hτ μ => by
          have hd := (hext_γ_hd (s₀ + τ) (hshift_ext τ hτ) μ).comp τ
            ((hasDerivAt_id τ).const_add s₀)
          exact hd.congr_deriv (mul_one _)
        deriv_vel := fun τ hτ μ => by
          have hd := (hext_v_hd (s₀ + τ) (hshift_ext τ hτ) μ).comp τ
            ((hasDerivAt_id τ).const_add s₀)
          exact hd.congr_deriv (mul_one _)
        unit_speed := fun τ hτ => (hext_constr (s₀ + τ) (hshift_ext τ hτ)).1
        null_vel := fun τ hτ => (hext_constr (s₀ + τ) (hshift_ext τ hτ)).2.1
        orth_T := fun τ hτ => (hext_constr (s₀ + τ) (hshift_ext τ hτ)).2.2 }
    have h0_cc : (0 : ℝ) ∈ Icc (-δ_ext) δ_ext :=
      ⟨by linarith only [hδ_ext_pos], hδ_ext_pos.le⟩
    have huniq := euclidUnitTOrthNullGeod_unique_on_Icc4 S h0_cc hgeo_shift
      (hgeo_surf.mono (neg_le_neg hδ_ext_le_η₄) (by linarith only [hδ_ext_pos]) hδ_ext_le_η₄)
      (by rw [add_zero, hγ_surf0])
      (by rw [add_zero, hv_surf0])
    refine ⟨δ_ext, ⟨hδ_ext_pos, hδ_ext_lt_ε⟩, fun s hs => ?_⟩
    rcases lt_or_ge s s₀ with hlt | hge
    · rw [(hext_lt s ⟨hs.1, hlt⟩).1]
      exact hγ_fr s ⟨hs.1, hlt⟩
    · let τ : ℝ := s - s₀
      have hτ : τ ∈ Icc (-δ_ext) δ_ext :=
        ⟨by dsimp [τ]; linarith only [hge, hδ_ext_pos],
         by dsimp [τ]; linarith only [hs.2]⟩
      have hs_eq : s = s₀ + τ := by dsimp [τ]; ring
      rw [hs_eq, (huniq τ hτ).1]
      have hτ_η₄ : τ ∈ Icc (-η₄) η₄ :=
        ⟨(neg_le_neg hδ_ext_le_η₄).trans hτ.1, hτ.2.trans hδ_ext_le_η₄⟩
      obtain ⟨hV_τ, hF_τ⟩ := hsurf_mem τ hτ_η₄
      exact (hF_fr_iff _ hV_τ).mpr hF_τ

end TruthMines.DegenerateErgoregionKillingExtension
