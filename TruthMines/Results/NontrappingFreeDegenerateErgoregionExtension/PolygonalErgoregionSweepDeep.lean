module

public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.PolygonalErgoregionSweepClosure

/-!
# Free `S¹`-Orbits, Optical Flowbox Convexity, and Deep Polygonal Ergoregion Sweep

Completes the deep ergoregion sweep (`{δ_gram / 2 < g(T, T)}`) and assembles
`exists_nontrappingFree_ergoregion_killing_extension` on top of
`PolygonalErgoregionSweep.lean` and `PolygonalErgoregionSweepClosure.lean`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-- **Free `S¹`-Orbits on Regular `(T, Z)`-Invariant Level Sets (`periodic_flow_free_of_invariant_grad_pes`)**:
at any ergoregion point `q₀ ∈ W` (`0 < X(0, q₀)`, `0 < W[T, Z](0, q₀)`) where a `C¹` function `F`
has nonvanishing spatial gradient and is locally `(T, Z)`-flow-invariant around `(0, q₀)`, the
`2π`-periodic orbit `θ ↦ spatialProj4 (Φ θ (0, q₀))` has no nontrivial isotropy in `(0, 2π)`. -/
lemma periodic_flow_free_of_invariant_grad_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (C : S.CalibratedHawkingCollar4)
    (h_axis_H : ∃ x_ax ∈ S.horizonCylinder, C.Z_col x_ax = 0)
    {W_inv_col W : Set Vec3}
    (hWinv_open : IsOpen W_inv_col) (hWinv_ne : W_inv_col.Nonempty)
    (hWinv_col : W_inv_col ⊆ C.W_col) (hWinv_W : W_inv_col ⊆ W)
    (hWinv_maps : ∀ θ : ℝ,
      MapsTo (C.ΦZ_col θ) (stationaryCylinder4 W_inv_col) (stationaryCylinder4 W_inv_col))
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub_Q : W ⊆ S.Q)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    (hag_inv : ∀ x ∈ stationaryCylinder4 W_inv_col, Z x = C.Z_col x)
    {q₀ : Vec3} (hq₀_W : q₀ ∈ W)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀))
    (hOrb_pos : 0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q₀))
    {F : Vec4 → ℝ}
    (hF_diff : DifferentiableAt ℝ F (spacetimePoint4 0 q₀))
    (hF_T : pderiv4 0 F (spacetimePoint4 0 q₀) = 0)
    (hF_Z : dirDeriv4 F (spacetimePoint4 0 q₀) (Z (spacetimePoint4 0 q₀)) = 0)
    (hF_inv : ∀ θ t : ℝ, ∀ᶠ x in 𝓝 (spacetimePoint4 0 q₀),
      F (stationaryFlow4 t (Φ θ x)) = F x)
    (hF_grad : ∃ i : Fin 3, pderiv4 i.succ F (spacetimePoint4 0 q₀) ≠ 0) :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      spatialProj4 (Φ θ (spacetimePoint4 0 q₀)) ≠ q₀ := by
  intro θ hθ hfix_sp
  let x₀ : Vec4 := spacetimePoint4 0 q₀
  have hx₀_W : x₀ ∈ stationaryCylinder4 W := hq₀_W
  have hW_sub_Ω : W ⊆ S.Ω₃ := hW_sub_Q.trans S.Q_sub_Ω₃
  have hx₀_Ω : x₀ ∈ stationaryCylinder4 S.Ω₃ := hW_sub_Ω hx₀_W
  let U_big : Set Vec4 := stationaryCylinder4 W
  have hU_open : IsOpen U_big := isOpen_stationaryCylinder4_e4 hW_open
  have hU_conn : IsConnected U_big := isConnected_stationaryCylinder4_e4 hW_conn
  have hg_sm_W : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) U_big :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => hW_sub_Ω hz
  have hg_lor_W : IsLorentzianMetric4 S.g U_big :=
    fun x hx => S.horizon_data.vacuum.lorentzian x (hW_sub_Ω hx)
  let t₀ : ℝ := (Φ θ x₀) 0
  have hΦ_x₀ : Φ θ x₀ = spacetimePoint4 t₀ q₀ := by
    conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ x₀), hfix_sp]
  have hΦ_x₀_st : Φ θ x₀ = stationaryFlow4 t₀ x₀ := by
    dsimp only [x₀]; rw [hΦ_x₀, stationaryFlow4_spacetimePoint4_e4, zero_add]
  let Ψ : Vec4 → Vec4 := fun x => stationaryFlow4 (-t₀) (Φ θ x)
  have hΨ_fix : Ψ x₀ = x₀ := by
    dsimp only [Ψ, x₀]; rw [hΦ_x₀, stationaryFlow4_spacetimePoint4_e4, add_neg_cancel]
  have hΨ_maps : MapsTo Ψ U_big U_big := by
    intro x hx
    have h1 : Φ θ x ∈ U_big := hFlow.flow_maps θ hx
    change spatialProj4 (stationaryFlow4 (-t₀) (Φ θ x)) ∈ W
    have hsp : spatialProj4 (stationaryFlow4 (-t₀) (Φ θ x)) = spatialProj4 (Φ θ x) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ x),
        stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
    rw [hsp]; exact h1
  have hΦ_cd_τ : ∀ τ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ τ) U_big := fun τ =>
    hFlow.smooth_flow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨Set.mem_univ τ, hy⟩
  have hΦ_d0 : DifferentiableAt ℝ (Φ θ) x₀ :=
    ((hΦ_cd_τ θ).contDiffAt (hU_open.mem_nhds hx₀_W)).differentiableAt (by simp)
  have hst_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => stationaryFlow4 p.1 p.2) := by
    have hfn : (fun p : ℝ × Vec4 => stationaryFlow4 p.1 p.2) =
        fun p => spacetimePoint4 (p.2 0 + p.1) (spatialProj4 p.2) := by
      funext p
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 p.2, stationaryFlow4_spacetimePoint4_e4]
    rw [hfn]
    exact contDiff_spacetimePoint4_e4.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd).add
        contDiff_fst).prodMk (contDiff_spatialProj4_e4.comp contDiff_snd))
  have hΨ_jac_eq : jacobianMat4 Ψ x₀ = jacobianMat4 (Φ θ) x₀ := by
    ext μ ν
    unfold jacobianMat4 pderiv4
    cases μ using Fin.cases with
    | zero =>
      have hfn : (fun x : Vec4 => Ψ x 0) = fun x => Φ θ x 0 + (-t₀) := by
        funext x; dsimp only [Ψ]
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ x),
          stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_zero_coord_e4]
      rw [hfn]
      have hd1 : DifferentiableAt ℝ (fun x : Vec4 => Φ θ x 0) x₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).comp x₀ hΦ_d0
      rw [(hd1.hasFDerivAt.add_const (-t₀)).fderiv]
    | succ i =>
      have hfn : (fun x : Vec4 => Ψ x i.succ) = fun x => Φ θ x i.succ := by
        funext x; dsimp only [Ψ]
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ x),
          stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_succ_coord_e4]
        rfl
      rw [hfn]
  -- Pullback `Jᵀ * S.g x₀ * J = S.g x₀` at `x₀`
  let J : Matrix (Fin 4) (Fin 4) ℝ := jacobianMat4 Ψ x₀
  have hM_lor : IsLorentzianMatrix4 (S.g x₀) := S.horizon_data.vacuum.lorentzian x₀ hx₀_Ω
  have hpb_x₀ : J.transpose * S.g x₀ * J = S.g x₀ := by
    have h1 := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4
      hW_open hg_sm_W hg_lor_W hFlow θ x₀ hx₀_W
    unfold pullbackSym2_4 at h1
    have hg_shift : S.g (Φ θ x₀) = S.g x₀ := by
      rw [hΦ_x₀]; exact S.g_spacetimePoint4_eq (hW_sub_Ω hq₀_W) t₀
    rw [hg_shift] at h1
    dsimp only [J]; rwa [hΨ_jac_eq]
  -- `0 < J.det` by continuity of `τ ↦ (jacobianMat4 (Φ τ) x₀).det` on `[0, θ]`
  have hdet_pos : 0 < J.det := by
    have hdet_cont : Continuous (fun τ : ℝ => (jacobianMat4 (Φ τ) x₀).det) := by
      have hentry_cont : ∀ μ ν : Fin 4, Continuous (fun τ : ℝ => jacobianMat4 (Φ τ) x₀ μ ν) := by
        intro μ ν
        let f_un : ℝ × Vec4 → ℝ := fun p => Φ p.1 p.2 μ
        have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_un (Set.univ ×ˢ U_big) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.contDiffOn (s := Set.univ)).comp
            hFlow.smooth_flow (fun _ _ => Set.mem_univ _)
        have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ U_big) := isOpen_univ.prod hU_open
        let ev_ν : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 ν)
        have hfd_cont : ContinuousOn (fun p : ℝ × Vec4 => fderiv ℝ f_un p (0, basisVec4 ν))
            (Set.univ ×ˢ U_big) :=
          ((ev_ν.contDiff.contDiffOn (s := Set.univ)).comp
            (hf_cd.fderivWithin hopen_prod.uniqueDiffOn (m := 1) (by norm_num))
            (fun _ _ => Set.mem_univ _)).continuousOn.congr fun p hp => by
              simp only [Function.comp_apply, ev_ν, ContinuousLinearMap.apply_apply,
                fderivWithin_eq_fderiv (hopen_prod.uniqueDiffWithinAt hp)
                  ((hf_cd.contDiffAt (hopen_prod.mem_nhds hp)).differentiableAt (by simp))]
        have hslice : ∀ τ : ℝ,
            jacobianMat4 (Φ τ) x₀ μ ν = fderiv ℝ f_un (τ, x₀) (0, basisVec4 ν) := by
          intro τ
          have hd_un : DifferentiableAt ℝ f_un (τ, x₀) :=
            (hf_cd.contDiffAt (hopen_prod.mem_nhds ⟨Set.mem_univ τ, hx₀_W⟩)).differentiableAt
              (by simp)
          have hcomp := hd_un.hasFDerivAt.comp x₀
            ((hasFDerivAt_const τ x₀).prodMk (hasFDerivAt_id x₀))
          unfold jacobianMat4 pderiv4
          change fderiv ℝ (f_un ∘ fun y => (τ, y)) x₀ (basisVec4 ν) = _
          rw [hcomp.fderiv]; rfl
        simp_rw [hslice]
        exact hfd_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun τ => ⟨Set.mem_univ τ, hx₀_W⟩
      have hfn : (fun τ : ℝ => (jacobianMat4 (Φ τ) x₀).det) =
          fun τ => ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ μ : Fin 4, jacobianMat4 (Φ τ) x₀ (σ μ) μ := by
        ext τ; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]
      rw [hfn]
      exact continuous_finsetSum _ fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun μ _ => hentry_cont (σ μ) μ)
    have hjac_zero : jacobianMat4 (Φ 0) x₀ = 1 := by
      have hev : Φ 0 =ᶠ[𝓝 x₀] id := by
        filter_upwards [hU_open.mem_nhds hx₀_W] with z hz
        exact hFlow.flow_zero z hz
      ext μ ν; unfold jacobianMat4 pderiv4
      change fderiv ℝ (fun z : Vec4 => (Φ 0 z) μ) x₀ (basisVec4 ν) = if μ = ν then (1 : ℝ) else 0
      have hev_μ : (fun z : Vec4 => (Φ 0 z) μ) =ᶠ[𝓝 x₀] (EuclideanSpace.proj (𝕜 := ℝ) μ) :=
        hev.fun_comp (EuclideanSpace.proj (𝕜 := ℝ) μ)
      rw [hev_μ.fderiv_eq, ((EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt).fderiv]
      change basisVec4 ν μ = if μ = ν then 1 else 0
      rw [basisVec4_coord_ite ν μ]
    have hdet0 : (jacobianMat4 (Φ 0) x₀).det = 1 := by rw [hjac_zero, Matrix.det_one]
    have hne_zero : ∀ τ : ℝ, (jacobianMat4 (Φ τ) x₀).det ≠ 0 := by
      intro τ h0
      have hpb_τ := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4
        hW_open hg_sm_W hg_lor_W hFlow τ x₀ hx₀_W
      unfold pullbackSym2_4 at hpb_τ
      have hd_eq := congr_arg Matrix.det hpb_τ
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero] at hd_eq
      exact hM_lor.det_neg.ne hd_eq.symm
    dsimp only [J]; rw [hΨ_jac_eq]
    by_contra hle; push Not at hle
    have hlt : (jacobianMat4 (Φ θ) x₀).det < 0 := lt_of_le_of_ne hle (hne_zero θ)
    have h0_mem : (0 : ℝ) ∈ Icc ((jacobianMat4 (Φ θ) x₀).det) ((jacobianMat4 (Φ 0) x₀).det) :=
      ⟨hlt.le, by rw [hdet0]; exact zero_le_one⟩
    obtain ⟨τ_z, _, hτ_z⟩ :=
      intermediate_value_Icc' hθ.1.le hdet_cont.continuousOn h0_mem
    exact hne_zero τ_z hτ_z
  -- `J` fixes `e₀`, `Z x₀`, and `dF x₀`
  have hfd_mulVec : ∀ v : Vec4,
      toLeg4 (fderiv ℝ (Φ θ) x₀ v) = J.mulVec (toLeg4 v) := by
    intro v; dsimp only [J]; rw [hΨ_jac_eq]; ext μ
    have hcμ : HasFDerivAt (fun z => Φ θ z μ)
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp (fderiv ℝ (Φ θ) x₀)) x₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt).comp x₀ hΦ_d0.hasFDerivAt
    conv_lhs => rw [vec4_eq_sum_basisVec4 v]
    rw [map_sum, map_sum, Finset.sum_apply]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    unfold jacobianMat4 pderiv4; simp only [toLeg4_apply]
    rw [hcμ.fderiv]
    change v ν * ((fderiv ℝ (Φ θ) x₀) (basisVec4 ν)) μ =
      ((fderiv ℝ (Φ θ) x₀) (basisVec4 ν)) μ * v ν
    ring
  have hJe0 : J.mulVec (toLeg4 (basisVec4 0)) = toLeg4 (basisVec4 0) := by
    have hfl0 : stationaryFlow4 0 x₀ = x₀ := by
      dsimp only [x₀]; rw [stationaryFlow4_spacetimePoint4_e4, add_zero]
    have hhd1 : HasDerivAt (fun s : ℝ => stationaryFlow4 s x₀) (basisVec4 0) 0 := by
      rw [vec4_hasDerivAt_iff_coords]; intro μ; refine Fin.cases ?_ ?_ μ
      · have hfn : (fun s : ℝ => (stationaryFlow4 s x₀) 0) = fun s : ℝ => s := by
          ext s; dsimp only [x₀]; rw [stationaryFlow4_spacetimePoint4_e4, zero_add]; rfl
        rw [hfn]; exact hasDerivAt_id (0 : ℝ)
      · intro i
        have hfn : (fun s : ℝ => (stationaryFlow4 s x₀) i.succ) = fun _ : ℝ => q₀ i := by
          ext s; dsimp only [x₀]; rw [stationaryFlow4_spacetimePoint4_e4]; rfl
        have hb : (basisVec4 0) i.succ = 0 := by fin_cases i <;> rfl
        rw [hfn, hb]; exact hasDerivAt_const (0 : ℝ) (q₀ i)
    have hΦ_hd0 : HasFDerivAt (Φ θ) (fderiv ℝ (Φ θ) x₀) (stationaryFlow4 0 x₀) := by
      rw [hfl0]; exact hΦ_d0.hasFDerivAt
    have hcomp1 := hΦ_hd0.comp_hasDerivAt 0 hhd1
    have hfn_st : ((Φ θ) ∘ fun s : ℝ => stationaryFlow4 s x₀) =
        fun s : ℝ => stationaryFlow4 s (Φ θ x₀) := by
      funext s; exact hFlow.flow_stationary θ s x₀ hx₀_W
    rw [hfn_st] at hcomp1
    have hhd2 : HasDerivAt (fun s : ℝ => stationaryFlow4 s (Φ θ x₀)) (basisVec4 0) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      exact S.horizon_data.flow_generator (Φ θ x₀) (hW_sub_Ω (hFlow.flow_maps θ hx₀_W))
    rw [← hfd_mulVec, hcomp1.unique hhd2]
  have hJZ : J.mulVec (toLeg4 (Z x₀)) = toLeg4 (Z x₀) := by
    have hhd0 : HasDerivAt (fun s : ℝ => Φ s x₀) (Z x₀) 0 := by
      have h := hasDerivAt_statPeriodicFlow4 hFlow hx₀_W 0
      rwa [hFlow.flow_zero x₀ hx₀_W] at h
    have hΦ_hd0 : HasFDerivAt (Φ θ) (fderiv ℝ (Φ θ) x₀) (Φ 0 x₀) := by
      rw [hFlow.flow_zero x₀ hx₀_W]; exact hΦ_d0.hasFDerivAt
    have hcomp1 := hΦ_hd0.comp_hasDerivAt 0 hhd0
    have hfn_add : ((Φ θ) ∘ fun s : ℝ => Φ s x₀) = fun s : ℝ => Φ (θ + s) x₀ := by
      funext s; exact (hFlow.flow_add θ s x₀ hx₀_W).symm
    rw [hfn_add] at hcomp1
    have hhd2 : HasDerivAt (fun s : ℝ => Φ (θ + s) x₀) (Z (Φ θ x₀)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => Φ τ x₀) (Z (Φ (θ + 0) x₀)) (θ + 0) :=
        hasDerivAt_statPeriodicFlow4 hFlow hx₀_W (θ + 0)
      have h2 : HasDerivAt (fun s : ℝ => θ + s) 1 (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_add θ
      have h := h1.scomp (0 : ℝ) h2
      rw [add_zero, one_smul] at h; exact h
    have hZ_shift : Z (Φ θ x₀) = Z x₀ := by
      rw [hΦ_x₀]; exact stationaryEffectivePeriodicFlow4_time_indep hW_open hFlow q₀ hq₀_W t₀
    rw [hZ_shift] at hhd2
    rw [← hfd_mulVec, hcomp1.unique hhd2]
  let ξ₂ : Fin 4 → ℝ := fun μ => pderiv4 μ F x₀
  have hJ_ξ₂ : J.transpose.mulVec ξ₂ = ξ₂ := by
    have hΨ_d0 : DifferentiableAt ℝ Ψ x₀ := by
      have hst_d : DifferentiableAt ℝ (stationaryFlow4 (-t₀)) (Φ θ x₀) :=
        ((hst_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
          (by simp)).differentiableAt one_ne_zero
      exact hst_d.comp x₀ hΦ_d0
    have hev_F : F ∘ Ψ =ᶠ[𝓝 x₀] F := hF_inv θ (-t₀)
    have hF_Ψ_hd : HasFDerivAt (F ∘ Ψ) ((fderiv ℝ F x₀).comp (fderiv ℝ Ψ x₀)) x₀ := by
      have hF_hd : HasFDerivAt F (fderiv ℝ F x₀) (Ψ x₀) := by
        rw [hΨ_fix]; exact hF_diff.hasFDerivAt
      exact hF_hd.comp x₀ hΨ_d0.hasFDerivAt
    have hfd_eq : (fderiv ℝ F x₀).comp (fderiv ℝ Ψ x₀) = fderiv ℝ F x₀ := by
      rw [← hF_Ψ_hd.fderiv, hev_F.fderiv_eq]
    have hΨ_mulVec : ∀ v : Vec4,
        toLeg4 (fderiv ℝ Ψ x₀ v) = J.mulVec (toLeg4 v) := by
      intro v; dsimp only [J]; ext μ
      have hcμ : HasFDerivAt (fun z => Ψ z μ)
          ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp (fderiv ℝ Ψ x₀)) x₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt).comp x₀ hΨ_d0.hasFDerivAt
      conv_lhs => rw [vec4_eq_sum_basisVec4 v]
      rw [map_sum, map_sum, Finset.sum_apply]
      unfold Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      unfold jacobianMat4 pderiv4; simp only [toLeg4_apply]
      rw [hcμ.fderiv]
      change v ν * ((fderiv ℝ Ψ x₀) (basisVec4 ν)) μ =
        ((fderiv ℝ Ψ x₀) (basisVec4 ν)) μ * v ν
      ring
    ext ν
    have hν := congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 ν)) hfd_eq
    simp only [ContinuousLinearMap.comp_apply] at hν
    have hexp : fderiv ℝ F x₀ (fderiv ℝ Ψ x₀ (basisVec4 ν)) =
        (J.transpose.mulVec ξ₂) ν := by
      conv_lhs => rw [vec4_eq_sum_basisVec4 (fderiv ℝ Ψ x₀ (basisVec4 ν))]
      rw [map_sum]
      unfold Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, smul_eq_mul]
      have hcoord : (fderiv ℝ Ψ x₀ (basisVec4 ν)) μ = J μ ν := by
        have hm := congr_fun (hΨ_mulVec (basisVec4 ν)) μ
        simp only [toLeg4_apply] at hm
        rw [hm]; unfold Matrix.mulVec dotProduct
        have hb : ∀ σ : Fin 4, (basisVec4 ν : Vec4) σ = if σ = ν then 1 else 0 :=
          fun σ => basisVec4_coord_ite ν σ
        simp only [toLeg4_apply, hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      change (fderiv ℝ Ψ x₀ (basisVec4 ν)) μ * pderiv4 μ F x₀ = J μ ν * ξ₂ μ
      rw [hcoord]
    rw [← hexp, hν]; rfl
  have hξ₂_Z : dotProduct ξ₂ (toLeg4 (Z x₀)) = 0 := by
    rw [dotProduct_comm]; unfold dotProduct; dsimp only [ξ₂]; exact hF_Z
  have hM00_pos : 0 < S.g x₀ 0 0 := by
    have h := hX_pos; rwa [S.killingNorm_stationary_eq_g00] at h
  have hW_mat_pos :
      0 < (dotProduct ((S.g x₀).mulVec (toLeg4 (basisVec4 0)))
            (toLeg4 (Z x₀))) ^ 2 -
          S.g x₀ 0 0 * dotProduct (toLeg4 (Z x₀)) ((S.g x₀).mulVec (toLeg4 (Z x₀))) := by
    have hsym_g : ∀ a b : Fin 4, S.g x₀ a b = S.g x₀ b a := fun a b => by
      have := congr_fun (congr_fun hM_lor.isSymm b) a
      simpa only [Matrix.transpose_apply] using this
    have hdot_bil1 :
        dotProduct ((S.g x₀).mulVec (toLeg4 (basisVec4 0))) (toLeg4 (Z x₀)) =
          bilinForm4 (S.g x₀) (stationaryVec4 x₀) (Z x₀) := by
      unfold dotProduct Matrix.mulVec bilinForm4 stationaryVec4
      simp only [toLeg4_apply, Fin.sum_univ_four]
      unfold dotProduct
      simp only [toLeg4_apply, Fin.sum_univ_four]
      rw [hsym_g 1 0, hsym_g 2 0, hsym_g 3 0, hsym_g 2 1, hsym_g 3 1, hsym_g 3 2]; ring
    have hdot_bil2 :
        dotProduct (toLeg4 (Z x₀)) ((S.g x₀).mulVec (toLeg4 (Z x₀))) =
          bilinForm4 (S.g x₀) (Z x₀) (Z x₀) := by
      unfold dotProduct Matrix.mulVec bilinForm4
      simp only [toLeg4_apply, Fin.sum_univ_four]
      unfold dotProduct
      simp only [toLeg4_apply, Fin.sum_univ_four]; ring
    rw [hdot_bil1, hdot_bil2]
    have h00 : S.g x₀ 0 0 = killingNorm4 stationaryVec4 S.g x₀ :=
      (S.killingNorm_stationary_eq_g00 x₀).symm
    rw [h00]; exact hOrb_pos
  have hJ_one : J = 1 :=
    matrix4_eq_one_of_iso_fix_plane_and_orth_pes
      hM_lor hM00_pos hpb_x₀ hdet_pos hJe0 hJZ hW_mat_pos hF_T hξ₂_Z hF_grad hJ_ξ₂
  -- Apply `isometry_eq_id_on_connected_of_fix_and_jacobian_one4` to `Ψ` on `stationaryCylinder4 W`
  let U_leg : Set LegVec4 := toLeg4 '' U_big
  have hU_leg_open : IsOpen U_leg := toLeg4.toHomeomorph.isOpenMap U_big hU_open
  have hU_leg_conn : IsConnected U_leg := hU_conn.image toLeg4 toLeg4.continuous.continuousOn
  have hg_leg : TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 S.g) U_leg :=
    toLeg_isSmoothLorentzianMetric4 hU_open hg_sm_W hg_lor_W
  let Ψ_leg : LegVec4 → LegVec4 := fun y => toLeg4 (Ψ (toLeg4.symm y))
  have hΨ_cd_U : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U_big :=
    (hst_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.comp
      (hΦ_cd_τ θ) (Set.mapsTo_univ _ _)
  have hΨ_leg_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun y => Ψ_leg y m) U_leg := by
    intro m
    let pr_m : LegVec4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ ∘ ⇑toLeg4.symm) U_leg :=
      hΨ_cd_U.comp toLeg4.symm.contDiff.contDiffOn fun y hy => by
        rcases hy with ⟨x, hx, rfl⟩; rwa [toLeg4.symm_apply_apply]
    have htop : ContDiffOn ℝ (⊤ : ℕ∞) ((pr_m ∘ ⇑toLeg4) ∘ (Ψ ∘ ⇑toLeg4.symm)) U_leg :=
      (pr_m.contDiff.comp toLeg4.contDiff).comp_contDiffOn h1
    exact htop.of_le (by simp)
  have hΨ_leg_maps : ∀ y ∈ U_leg, Ψ_leg y ∈ U_leg := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [Ψ_leg]; rw [toLeg4.symm_apply_apply]
    exact ⟨Ψ x, hΨ_maps hx, rfl⟩
  have hpb_Ψ_leg : ∀ y ∈ U_leg,
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        Ψ_leg (toLegMetric4 S.g) y = toLegMetric4 S.g y := by
    rintro _ ⟨x, hx, rfl⟩
    have hΦx_W : Φ θ x ∈ U_big := hFlow.flow_maps θ hx
    have hΦx_Ω : Φ θ x ∈ stationaryCylinder4 S.Ω₃ := hW_sub_Ω hΦx_W
    have h1 := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4
      hW_open hg_sm_W hg_lor_W hFlow θ x hx
    have hΨ_jac_x : jacobianMat4 Ψ x = jacobianMat4 (Φ θ) x := by
      have hΦ_dx : DifferentiableAt ℝ (Φ θ) x :=
        ((hΦ_cd_τ θ).contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
      ext μ ν; unfold jacobianMat4 pderiv4
      cases μ using Fin.cases with
      | zero =>
        have hfn : (fun z : Vec4 => Ψ z 0) = fun z => Φ θ z 0 + (-t₀) := by
          funext z; dsimp only [Ψ]
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ z),
            stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_zero_coord_e4]
        rw [hfn]
        have hd1 : DifferentiableAt ℝ (fun z : Vec4 => Φ θ z 0) x :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).comp x hΦ_dx
        rw [(hd1.hasFDerivAt.add_const (-t₀)).fderiv]
      | succ i =>
        have hfn : (fun z : Vec4 => Ψ z i.succ) = fun z => Φ θ z i.succ := by
          funext z; dsimp only [Ψ]
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ z),
            stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_succ_coord_e4]
          rfl
        rw [hfn]
    have hg_Ψ : S.g (Ψ x) = S.g (Φ θ x) := by
      dsimp only [Ψ]
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ x),
        stationaryFlow4_spacetimePoint4_e4]
      rw [S.g_spacetimePoint4_eq hΦx_Ω ((Φ θ x) 0 + (-t₀)),
        ← S.g_spacetimePoint4_eq hΦx_Ω ((Φ θ x) 0), spacetimePoint4_spatialProj4_e4]
    have hpb_Ψ_x : pullbackSym2_4 Ψ S.g x = S.g x := by
      unfold pullbackSym2_4 at h1 ⊢
      rw [hΨ_jac_x, hg_Ψ]; exact h1
    rw [← leg_pullbackSym2_4_toLeg_conj Ψ S.g x] at hpb_Ψ_x
    exact hpb_Ψ_x
  let y₀ : LegVec4 := toLeg4 x₀
  have hy₀_U : y₀ ∈ U_leg := ⟨x₀, hx₀_W, rfl⟩
  have hΨ_leg_fix : Ψ_leg y₀ = y₀ := by
    dsimp only [Ψ_leg, y₀]; rw [toLeg4.symm_apply_apply, hΨ_fix]
  have hΨ_leg_jac :
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Ψ_leg y₀ = 1 := by
    have hΨ_eta : Ψ_leg = ⇑toLeg4 ∘ Ψ ∘ ⇑toLeg4.symm := rfl
    rw [hΨ_eta, leg_jacobianMat4_toLeg_conj Ψ x₀]; exact hJ_one
  have hid_W :=
    TruthMines.DegenerateErgoregionKillingExtension.isometry_eq_id_on_connected_of_fix_and_jacobian_one4
      hg_leg hU_leg_open hU_leg_conn.isPreconnected Subset.rfl hΨ_leg_cd
      hΨ_leg_maps hpb_Ψ_leg hy₀_U hΨ_leg_fix hΨ_leg_jac
  have hΨ_eq_id : ∀ x ∈ U_big, Ψ x = x := by
    intro x hx
    have h := hid_W (toLeg4 x) ⟨x, hx, rfl⟩
    dsimp only [Ψ_leg] at h; rw [toLeg4.symm_apply_apply] at h
    exact toLeg4.injective h
  -- Match `Ψ` with `Ψ_col(x) := stationaryFlow4 (-t₀) (C.ΦZ_col θ x)` on `W_inv_col`, then evaluate at `x_ax`
  obtain ⟨q_inv, hq_inv⟩ := hWinv_ne
  let x_inv : Vec4 := spacetimePoint4 0 q_inv
  have hx_inv_V : x_inv ∈ stationaryCylinder4 W_inv_col := hq_inv
  have hΦ_eq_col : ∀ x ∈ stationaryCylinder4 W_inv_col, Φ θ x = C.ΦZ_col θ x := by
    intro x hx
    let a : ℝ := min 0 θ
    let b : ℝ := max 0 θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left 0 θ, le_max_left 0 θ⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    exact ode_unique_on_Icc_normed hU_open (hFlow.smooth_Z.of_le (by simp)) h0_ab
      (fun u _ => hFlow.flow_maps u (hWinv_W hx))
      (fun u _ => hWinv_W (hWinv_maps u hx))
      (fun u _ => hasDerivAt_statPeriodicFlow4 hFlow (hWinv_W hx) u)
      (fun u _ => by
        rw [hag_inv _ (hWinv_maps u hx)]
        exact hasDerivAt_statPeriodicFlow4 C.stationary_periodic_flow (hWinv_col hx) u)
      (by rw [hFlow.flow_zero x (hWinv_W hx),
        C.stationary_periodic_flow.flow_zero x (hWinv_col hx)])
      θ hθ_ab
  let U_col : Set Vec4 := stationaryCylinder4 C.W_col
  have hUcol_open : IsOpen U_col := isOpen_stationaryCylinder4_e4 C.W_col_open
  have hUcol_conn : IsConnected U_col := isConnected_stationaryCylinder4_e4 C.W_col_connected
  let Ucol_leg : Set LegVec4 := toLeg4 '' U_col
  have hUcol_leg_open : IsOpen Ucol_leg := toLeg4.toHomeomorph.isOpenMap U_col hUcol_open
  have hUcol_leg_conn : IsConnected Ucol_leg :=
    hUcol_conn.image toLeg4 toLeg4.continuous.continuousOn
  have hg_sm_col : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) U_col :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono fun _ hz => C.W_col_sub hz
  have hg_lor_col : IsLorentzianMetric4 S.g U_col :=
    fun x hx => S.horizon_data.vacuum.lorentzian x (C.W_col_sub hx)
  have hg_col_leg : TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 S.g) Ucol_leg :=
    toLeg_isSmoothLorentzianMetric4 hUcol_open hg_sm_col hg_lor_col
  let Ψ_col : Vec4 → Vec4 := fun x => stationaryFlow4 (-t₀) (C.ΦZ_col θ x)
  let Ψ_col_leg : LegVec4 → LegVec4 := fun y => toLeg4 (Ψ_col (toLeg4.symm y))
  have hΦcol_cd : ContDiffOn ℝ (⊤ : ℕ∞) (C.ΦZ_col θ) U_col :=
    C.stationary_periodic_flow.smooth_flow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨Set.mem_univ θ, hy⟩
  have hΨcol_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_col U_col :=
    (hst_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.comp
      hΦcol_cd (Set.mapsTo_univ _ _)
  have hΨcol_leg_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun y => Ψ_col_leg y m) Ucol_leg := by
    intro m
    let pr_m : LegVec4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ_col ∘ ⇑toLeg4.symm) Ucol_leg :=
      hΨcol_cd.comp toLeg4.symm.contDiff.contDiffOn fun y hy => by
        rcases hy with ⟨x, hx, rfl⟩; rwa [toLeg4.symm_apply_apply]
    have htop : ContDiffOn ℝ (⊤ : ℕ∞) ((pr_m ∘ ⇑toLeg4) ∘ (Ψ_col ∘ ⇑toLeg4.symm)) Ucol_leg :=
      (pr_m.contDiff.comp toLeg4.contDiff).comp_contDiffOn h1
    exact htop.of_le (by simp)
  have hΨcol_leg_maps : ∀ y ∈ Ucol_leg, Ψ_col_leg y ∈ Ucol_leg := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [Ψ_col_leg]; rw [toLeg4.symm_apply_apply]
    refine ⟨Ψ_col x, ?_, rfl⟩
    have h1 : C.ΦZ_col θ x ∈ U_col := C.stationary_periodic_flow.flow_maps θ hx
    change spatialProj4 (stationaryFlow4 (-t₀) (C.ΦZ_col θ x)) ∈ C.W_col
    have hsp : spatialProj4 (stationaryFlow4 (-t₀) (C.ΦZ_col θ x)) =
        spatialProj4 (C.ΦZ_col θ x) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (C.ΦZ_col θ x),
        stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
    rw [hsp]; exact h1
  have hpb_Ψcol_leg : ∀ y ∈ Ucol_leg,
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        Ψ_col_leg (toLegMetric4 S.g) y = toLegMetric4 S.g y := by
    rintro _ ⟨x, hx, rfl⟩
    have hΦx_col : C.ΦZ_col θ x ∈ U_col := C.stationary_periodic_flow.flow_maps θ hx
    have hΦx_Ω : C.ΦZ_col θ x ∈ stationaryCylinder4 S.Ω₃ := C.W_col_sub hΦx_col
    have h1 := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4
      C.W_col_open hg_sm_col hg_lor_col C.stationary_periodic_flow θ x hx
    have hΨ_jac_x : jacobianMat4 Ψ_col x = jacobianMat4 (C.ΦZ_col θ) x := by
      have hΦ_dx : DifferentiableAt ℝ (C.ΦZ_col θ) x :=
        (hΦcol_cd.contDiffAt (hUcol_open.mem_nhds hx)).differentiableAt (by simp)
      ext μ ν; unfold jacobianMat4 pderiv4
      cases μ using Fin.cases with
      | zero =>
        have hfn : (fun z : Vec4 => Ψ_col z 0) = fun z => C.ΦZ_col θ z 0 + (-t₀) := by
          funext z; dsimp only [Ψ_col]
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (C.ΦZ_col θ z),
            stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_zero_coord_e4]
        rw [hfn]
        have hd1 : DifferentiableAt ℝ (fun z : Vec4 => C.ΦZ_col θ z 0) x :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).comp x hΦ_dx
        rw [(hd1.hasFDerivAt.add_const (-t₀)).fderiv]
      | succ i =>
        have hfn : (fun z : Vec4 => Ψ_col z i.succ) = fun z => C.ΦZ_col θ z i.succ := by
          funext z; dsimp only [Ψ_col]
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (C.ΦZ_col θ z),
            stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_succ_coord_e4]
          rfl
        rw [hfn]
    have hg_Ψ : S.g (Ψ_col x) = S.g (C.ΦZ_col θ x) := by
      dsimp only [Ψ_col]
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (C.ΦZ_col θ x),
        stationaryFlow4_spacetimePoint4_e4]
      rw [S.g_spacetimePoint4_eq hΦx_Ω ((C.ΦZ_col θ x) 0 + (-t₀)),
        ← S.g_spacetimePoint4_eq hΦx_Ω ((C.ΦZ_col θ x) 0), spacetimePoint4_spatialProj4_e4]
    have hpb_x : pullbackSym2_4 Ψ_col S.g x = S.g x := by
      unfold pullbackSym2_4 at h1 ⊢
      rw [hΨ_jac_x, hg_Ψ]; exact h1
    rw [← leg_pullbackSym2_4_toLeg_conj Ψ_col S.g x] at hpb_x
    exact hpb_x
  let y_inv : LegVec4 := toLeg4 x_inv
  have hy_inv_col : y_inv ∈ Ucol_leg := ⟨x_inv, hWinv_col hx_inv_V, rfl⟩
  let V_inv_leg : Set LegVec4 := toLeg4 '' stationaryCylinder4 W_inv_col
  have hV_inv_leg_open : IsOpen V_inv_leg :=
    toLeg4.toHomeomorph.isOpenMap _ (isOpen_stationaryCylinder4_e4 hWinv_open)
  have hev_col_id : Ψ_col_leg =ᶠ[𝓝 y_inv] id := by
    filter_upwards [hV_inv_leg_open.mem_nhds ⟨x_inv, hx_inv_V, rfl⟩] with y hy
    rcases hy with ⟨x, hxV, rfl⟩
    dsimp only [Ψ_col_leg, Ψ_col, id]
    rw [toLeg4.symm_apply_apply, ← hΦ_eq_col x hxV]
    exact congr_arg toLeg4 (hΨ_eq_id x (hWinv_W hxV))
  have hjac_col_one :
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Ψ_col_leg y_inv = 1 := by
    ext m b
    unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hev_m : (fun y : LegVec4 => Ψ_col_leg y m) =ᶠ[𝓝 y_inv] fun y : LegVec4 => y m :=
      hev_col_id.mono fun y hy => congr_fun hy m
    rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq hev_m b,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4_coord]
  have hid_col :=
    TruthMines.DegenerateErgoregionKillingExtension.isometry_eq_id_on_connected_of_fix_and_jacobian_one4
      hg_col_leg hUcol_leg_open hUcol_leg_conn.isPreconnected Subset.rfl hΨcol_leg_cd
      hΨcol_leg_maps hpb_Ψcol_leg hy_inv_col hev_col_id.self_of_nhds hjac_col_one
  obtain ⟨x_ax, hx_ax_H, hZ_ax0⟩ := h_axis_H
  have hx_ax_col : x_ax ∈ U_col := C.effective_periodic_flow.horizon_subset hx_ax_H
  have hΦ_ax_fix : C.ΦZ_col θ x_ax = x_ax := by
    let a : ℝ := min 0 θ
    let b : ℝ := max 0 θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left 0 θ, le_max_left 0 θ⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    exact ode_unique_on_Icc_normed hUcol_open
      (C.stationary_periodic_flow.smooth_Z.of_le (by simp)) h0_ab
      (fun u _ => C.stationary_periodic_flow.flow_maps u hx_ax_col)
      (fun _ _ => hx_ax_col)
      (fun u _ => hasDerivAt_statPeriodicFlow4 C.stationary_periodic_flow hx_ax_col u)
      (fun u _ => by rw [hZ_ax0]; exact hasDerivAt_const u x_ax)
      (C.stationary_periodic_flow.flow_zero x_ax hx_ax_col)
      θ hθ_ab
  have hΨ_ax := hid_col (toLeg4 x_ax) ⟨x_ax, hx_ax_col, rfl⟩
  dsimp only [Ψ_col_leg, Ψ_col] at hΨ_ax
  rw [toLeg4.symm_apply_apply, hΦ_ax_fix] at hΨ_ax
  have hst_ax : stationaryFlow4 (-t₀) x_ax = x_ax := toLeg4.injective hΨ_ax
  have ht₀_zero : t₀ = 0 := by
    have h0 := congr_arg (fun v : Vec4 => v 0) hst_ax
    conv_lhs at h0 =>
      rw [← spacetimePoint4_spatialProj4_e4 x_ax, stationaryFlow4_spacetimePoint4_e4,
        spacetimePoint4_zero_coord_e4]
    linarith only [h0]
  obtain ⟨x_eff, hx_eff, hne_eff⟩ := hFlow.effective_period θ hθ
  have hΨ_eff := hΨ_eq_id x_eff hx_eff
  dsimp only [Ψ] at hΨ_eff
  have hst0_eff : stationaryFlow4 (-t₀) (Φ θ x_eff) = Φ θ x_eff := by
    rw [ht₀_zero, neg_zero]
    conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ x_eff),
      stationaryFlow4_spacetimePoint4_e4, add_zero, spacetimePoint4_spatialProj4_e4]
  rw [hst0_eff] at hΨ_eff
  exact hne_eff hΨ_eff


/-- Diffeomorphism pullback of `papapetrouFourForm4` in `(t, ϕ, y, s)` flow coordinates:
if `Φ₄ : LegVec4 → Vec4` maps an open box `U₄ ⊆ LegVec4` into `stationaryCylinder4 W` (`W ⊆ S.Ω₃`
open) with `∂_0 Φ₄ = T` and `∂_1 Φ₄ = Z`, where `Z` is Killing and `(T, Z)` satisfies
Papapetrou–Carter circularity, then the pulled-back coordinate 4-forms
`e₀♭ ∧ e₁♭ ∧ d(e₀♭)` and `e₀♭ ∧ e₁♭ ∧ d(e₁♭)` vanish on `U₄`. -/
lemma papapetrou_pullback_curl_zero_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub_Ω : W ⊆ S.Ω₃)
    {Z : VecField4}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z (stationaryCylinder4 W))
    (hZ_kill : IsKillingField4 Z S.g (stationaryCylinder4 W))
    (hcirc : SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W))
    {U₄ : Set LegVec4} (hU₄_open : IsOpen U₄)
    {Φ₄ : LegVec4 → Vec4} (hΦ₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ₄ U₄)
    (hΦ₄_maps : MapsTo Φ₄ U₄ (stationaryCylinder4 W))
    (hd0 : ∀ u ∈ U₄,
      (TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u).mulVec
        (fun a : Fin 4 => if a = 0 then 1 else 0) =
      toLeg4 (stationaryVec4 (Φ₄ u)))
    (hd1 : ∀ u ∈ U₄,
      (TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u).mulVec
        (fun a : Fin 4 => if a = 1 then 1 else 0) =
      toLeg4 (Z (Φ₄ u)))
    {u₀ : LegVec4} (hu₀ : u₀ ∈ U₄) :
    let G₄ : TruthMines.DegenerateErgoregionKillingExtension.Sym2Field4 :=
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        (toLeg4 ∘ Φ₄) (toLegMetric4 S.g)
    (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        G₄ u₀ 0 (σ 0) * G₄ u₀ 1 (σ 1) *
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
            (fun u => G₄ u 0 (σ 3)) u₀ -
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
            (fun u => G₄ u 0 (σ 2)) u₀)) = 0 ∧
    (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        G₄ u₀ 0 (σ 0) * G₄ u₀ 1 (σ 1) *
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
            (fun u => G₄ u 1 (σ 3)) u₀ -
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
            (fun u => G₄ u 1 (σ 2)) u₀)) = 0 := by
  intro G₄
  let Ψ_l : LegVec4 → LegVec4 := toLeg4 ∘ Φ₄
  have hU_W_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4_e4 hW_open
  let x₀ : Vec4 := Φ₄ u₀
  have hx₀_W : x₀ ∈ stationaryCylinder4 W := hΦ₄_maps hu₀
  have hΨ_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Ψ_l u α) U₄ := fun α =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).contDiff.comp
      toLeg4.contDiff).comp_contDiffOn hΦ₄_cd
  let J₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Ψ_l u₀
  have hcol_T : ∀ u ∈ U₄, ∀ α : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 (fun w => Ψ_l w α) u =
        (stationaryVec4 (Φ₄ u)) α := by
    intro u hu α
    have hm := congr_fun (hd0 u hu) α
    unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Matrix.mulVec dotProduct at hm
    simpa only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, toLeg4_apply] using hm
  have hcol_Z : ∀ u ∈ U₄, ∀ α : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 (fun w => Ψ_l w α) u =
        (Z (Φ₄ u)) α := by
    intro u hu α
    have hm := congr_fun (hd1 u hu) α
    unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Matrix.mulVec dotProduct at hm
    simpa only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, toLeg4_apply] using hm
  have hsym_g : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ α β : Fin 4, S.g x α β = S.g x β α := by
    intro x hx α β
    have hIs := (S.horizon_data.vacuum.lorentzian x hx).isSymm
    have := congr_fun (congr_fun hIs β) α
    simpa only [Matrix.transpose_apply] using this
  have hG0_eq : ∀ u ∈ U₄, ∀ d : Fin 4,
      G₄ u 0 d = ∑ α : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d (fun w => Ψ_l w α) u *
          covectorLower4 S.g stationaryVec4 (Φ₄ u) α := by
    intro u hu d
    change (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      Ψ_l (toLegMetric4 S.g)) u 0 d = _
    unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 covectorLower4 toLegMetric4
    have hΨ_symm : toLeg4.symm (Ψ_l u) = Φ₄ u := toLeg4.symm_apply_apply (Φ₄ u)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hΨ_symm,
      hcol_T u hu, Fin.sum_univ_four]
    have hxΩ : Φ₄ u ∈ stationaryCylinder4 S.Ω₃ := hW_sub_Ω (hΦ₄_maps hu)
    rw [hsym_g _ hxΩ 1 0, hsym_g _ hxΩ 2 0, hsym_g _ hxΩ 3 0,
      hsym_g _ hxΩ 2 1, hsym_g _ hxΩ 3 1, hsym_g _ hxΩ 3 2]; ring
  have hG1_eq : ∀ u ∈ U₄, ∀ d : Fin 4,
      G₄ u 1 d = ∑ α : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d (fun w => Ψ_l w α) u *
          covectorLower4 S.g Z (Φ₄ u) α := by
    intro u hu d
    change (TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      Ψ_l (toLegMetric4 S.g)) u 1 d = _
    unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 covectorLower4 toLegMetric4
    have hΨ_symm : toLeg4.symm (Ψ_l u) = Φ₄ u := toLeg4.symm_apply_apply (Φ₄ u)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hΨ_symm,
      hcol_Z u hu, Fin.sum_univ_four]
    have hxΩ : Φ₄ u ∈ stationaryCylinder4 S.Ω₃ := hW_sub_Ω (hΦ₄_maps hu)
    rw [hsym_g _ hxΩ 1 0, hsym_g _ hxΩ 2 0, hsym_g _ hxΩ 3 0,
      hsym_g _ hxΩ 2 1, hsym_g _ hxΩ 3 1, hsym_g _ hxΩ 3 2]; ring
  -- General curl-pullback helper for any Killing field `X` on `stationaryCylinder4 W`
  have hcurl_kill : ∀ (X : VecField4) (r_idx : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 W) →
      IsKillingField4 X S.g (stationaryCylinder4 W) →
      (∀ u ∈ U₄, ∀ d : Fin 4,
        G₄ u r_idx d = ∑ α : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d (fun w => Ψ_l w α) u *
            covectorLower4 S.g X (Φ₄ u) α) →
      papapetrouFourForm4 stationaryVec4 Z X S.g x₀ = 0 →
      (∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          G₄ u₀ 0 (σ 0) * G₄ u₀ 1 (σ 1) *
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
              (fun u => G₄ u r_idx (σ 3)) u₀ -
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
              (fun u => G₄ u r_idx (σ 2)) u₀)) = 0 := by
    intro X r_idx hX_sm hX_kill hGr_eq hpap0
    have hW_cyl_sub : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hx => hW_sub_Ω hx
    have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have h2_le_top : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hX_low_cd : ∀ α : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covectorLower4 S.g X x α) (stationaryCylinder4 W) := by
      intro α; unfold covectorLower4
      refine ContDiffOn.sum fun μ _ => ?_
      exact ((S.horizon_data.vacuum.smooth α μ).mono hW_cyl_sub).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff).comp_contDiffOn hX_sm)
    have hcurl_cd : ∀ c d : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c (fun u => G₄ u r_idx d) u₀ -
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d (fun u => G₄ u r_idx c) u₀ =
          2 * ∑ γ : Fin 4, ∑ δ : Fin 4,
            J₀ γ c * J₀ δ d * covDerivCovec4 S.g X x₀ γ δ := by
      intro c d
      have hpΨ_cd : ∀ b α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun w => Ψ_l w α)) U₄ :=
        fun b α => TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_pderiv4_top
          b hU₄_open (hΨ_cd α)
      have hpΨ_d : ∀ b α : Fin 4, DifferentiableAt ℝ
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun w => Ψ_l w α)) u₀ :=
        fun b α => (((hpΨ_cd b α).contDiffAt (hU₄_open.mem_nhds hu₀)).of_le
          h1_le_top).differentiableAt one_ne_zero
      have hX_low_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun x => covectorLower4 S.g X x α) x₀ :=
        fun α => (((hX_low_cd α).contDiffAt (hU_W_open.mem_nhds hx₀_W)).of_le
          h1_le_top).differentiableAt one_ne_zero
      have hΦ₄_d : DifferentiableAt ℝ Φ₄ u₀ :=
        ((hΦ₄_cd.contDiffAt (hU₄_open.mem_nhds hu₀)).of_le h1_le_top).differentiableAt one_ne_zero
      have hXcomp_d : ∀ α : Fin 4,
          DifferentiableAt ℝ (fun u => covectorLower4 S.g X (Φ₄ u) α) u₀ :=
        fun α => (hX_low_d α).comp u₀ hΦ₄_d
      have hp_Xcomp : ∀ b α : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b
            (fun u => covectorLower4 S.g X (Φ₄ u) α) u₀ =
          ∑ γ : Fin 4, J₀ γ b * pderiv4 γ (fun x => covectorLower4 S.g X x α) x₀ := by
        intro b α
        have hΨ_d : DifferentiableAt ℝ Ψ_l u₀ :=
          differentiableAt_pi.mpr fun γ =>
            (((hΨ_cd γ).contDiffAt (hU₄_open.mem_nhds hu₀)).of_le
              h1_le_top).differentiableAt one_ne_zero
        let f_leg : LegVec4 → ℝ := fun y => covectorLower4 S.g X (toLeg4.symm y) α
        have hf_leg_d : DifferentiableAt ℝ f_leg (Ψ_l u₀) := by
          have hyx : toLeg4.symm (Ψ_l u₀) = x₀ := toLeg4.symm_apply_apply x₀
          have hd : DifferentiableAt ℝ ((fun x => covectorLower4 S.g X x α) ∘ ⇑toLeg4.symm)
              (Ψ_l u₀) := by
            refine DifferentiableAt.comp (Ψ_l u₀) ?_ toLeg4.symm.differentiableAt
            rw [hyx]; exact hX_low_d α
          exact hd
        have hchain := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_vec4
          (f := f_leg) (Φ := Ψ_l) (x := u₀) hf_leg_d hΨ_d b
        have hfn : (fun u => covectorLower4 S.g X (Φ₄ u) α) = fun z => f_leg (Ψ_l z) := by
          funext u; dsimp only [f_leg, Ψ_l, Function.comp]; rw [toLeg4.symm_apply_apply]
        rw [hfn, hchain]
        refine Finset.sum_congr rfl fun γ _ => ?_
        have hleg_pd : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 γ f_leg (Ψ_l u₀) =
            pderiv4 γ (fun x => covectorLower4 S.g X x α) x₀ :=
          leg_pderiv4_comp γ (fun x => covectorLower4 S.g X x α) x₀
        rw [hleg_pd]; dsimp only [J₀]; ring
      have hexp_pd : ∀ b e : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun u => G₄ u r_idx e) u₀ =
          ∑ α : Fin 4,
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 e (fun w => Ψ_l w α)) u₀ *
              covectorLower4 S.g X x₀ α +
            J₀ α e * ∑ γ : Fin 4, J₀ γ b *
              pderiv4 γ (fun x => covectorLower4 S.g X x α) x₀) := by
        intro b e
        have hev : (fun u => G₄ u r_idx e) =ᶠ[𝓝 u₀] fun u => ∑ α : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 e (fun w => Ψ_l w α) u *
              covectorLower4 S.g X (Φ₄ u) α :=
          Filter.eventually_of_mem (hU₄_open.mem_nhds hu₀) fun u hu => hGr_eq u hu e
        rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq hev b,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4_sum Finset.univ
            (fun α _ => (hpΨ_d e α).fun_mul (hXcomp_d α)) b]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hpΨ_d e α) (hXcomp_d α) b,
          hp_Xcomp b α]
        dsimp only [J₀, TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4, x₀]
        simp only [Matrix.of_apply]
      rw [hexp_pd c d, hexp_pd d c, ← Finset.sum_sub_distrib]
      have hcomm_Ψ : ∀ α : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d (fun w => Ψ_l w α)) u₀ =
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c (fun w => Ψ_l w α)) u₀ :=
        fun α => TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comm c d
          (((hΨ_cd α).contDiffAt (hU₄_open.mem_nhds hu₀)).of_le h2_le_top)
      have hcancel : (∑ α : Fin 4,
          ((TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d (fun w => Ψ_l w α)) u₀ *
              covectorLower4 S.g X x₀ α +
            J₀ α d * ∑ γ : Fin 4, J₀ γ c *
              pderiv4 γ (fun x => covectorLower4 S.g X x α) x₀) -
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c (fun w => Ψ_l w α)) u₀ *
              covectorLower4 S.g X x₀ α +
            J₀ α c * ∑ γ : Fin 4, J₀ γ d *
              pderiv4 γ (fun x => covectorLower4 S.g X x α) x₀))) =
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            J₀ γ c * J₀ δ d *
              (pderiv4 γ (fun x => covectorLower4 S.g X x δ) x₀ -
               pderiv4 δ (fun x => covectorLower4 S.g X x γ) x₀) := by
        simp_rw [hcomm_Ψ]
        simp only [Fin.sum_univ_four]; ring
      rw [hcancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      have hhalf := (covDerivCovec4_skew_and_half_curl_of_killing4
        hU_W_open (fun a b => (S.horizon_data.vacuum.smooth a b).mono hW_cyl_sub)
        (fun y hy => S.horizon_data.vacuum.lorentzian y (hW_sub_Ω hy))
        hX_sm hX_kill hx₀_W γ δ).2
      rw [hhalf]; ring
    -- Pull out `J₀.det` via `sum_perm_fin4_eq_sum_leviCivita4` and `sum_leviCivita4_mul_four_eq_det`
    have hperm_lc := TruthMines.DegenerateErgoregionKillingExtension.sum_perm_fin4_eq_sum_leviCivita4
      (fun a b c d =>
        G₄ u₀ 0 a * G₄ u₀ 1 b *
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c
              (fun u => G₄ u r_idx d) u₀ -
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d
              (fun u => G₄ u r_idx c) u₀))
    have hlhs_eq :
        (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            G₄ u₀ 0 (σ 0) * G₄ u₀ 1 (σ 1) *
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
                (fun u => G₄ u r_idx (σ 3)) u₀ -
              TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
                (fun u => G₄ u r_idx (σ 2)) u₀)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 a b c d *
            (G₄ u₀ 0 a * G₄ u₀ 1 b *
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c
                  (fun u => G₄ u r_idx d) u₀ -
                TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d
                  (fun u => G₄ u r_idx c) u₀)) := by
      rw [← hperm_lc]
      refine Finset.sum_congr rfl fun σ _ => ?_; ring
    rw [hlhs_eq]
    simp_rw [hcurl_cd, hG0_eq u₀ hu₀, hG1_eq u₀ hu₀]
    have hdet_pull :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 a b c d *
            ((∑ α : Fin 4,
                TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a (fun w => Ψ_l w α) u₀ *
                  covectorLower4 S.g stationaryVec4 x₀ α) *
             (∑ β : Fin 4,
                TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun w => Ψ_l w β) u₀ *
                  covectorLower4 S.g Z x₀ β) *
             (2 * ∑ γ : Fin 4, ∑ δ : Fin 4,
                J₀ γ c * J₀ δ d * covDerivCovec4 S.g X x₀ γ δ))) =
        2 * J₀.det * papapetrouFourForm4 stationaryVec4 Z X S.g x₀ := by
      have hpap_lc : papapetrouFourForm4 stationaryVec4 Z X S.g x₀ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α β γ δ *
              (covectorLower4 S.g stationaryVec4 x₀ α *
                covectorLower4 S.g Z x₀ β *
                covDerivCovec4 S.g X x₀ γ δ) := by
        unfold papapetrouFourForm4
        rw [← TruthMines.DegenerateErgoregionKillingExtension.sum_perm_fin4_eq_sum_leviCivita4]
        refine Finset.sum_congr rfl fun σ _ => ?_; ring
      rw [hpap_lc]
      have hJ_def : ∀ b α : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 b (fun w => Ψ_l w α) u₀ =
            J₀ α b := fun _ _ => rfl
      simp_rw [hJ_def]
      -- Swap `(a, b, c, d)` inside `(α, β, γ, δ)` via `Fin 4 × Fin 4 × Fin 4 × Fin 4`
      have hdet4 := fun α β γ δ : Fin 4 =>
        TruthMines.DegenerateErgoregionKillingExtension.sum_leviCivita4_mul_four_eq_det J₀ α β γ δ
      let T_v : Fin 4 → ℝ := covectorLower4 S.g stationaryVec4 x₀
      let Z_v : Fin 4 → ℝ := covectorLower4 S.g Z x₀
      let K_v : Fin 4 → Fin 4 → ℝ := covDerivCovec4 S.g X x₀
      have hprod_sum : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
          (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, f i j k l) =
          ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
        intro f
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]
      calc
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 a b c d *
            ((∑ α : Fin 4, J₀ α a * T_v α) *
             (∑ β : Fin 4, J₀ β b * Z_v β) *
             (2 * ∑ γ : Fin 4, ∑ δ : Fin 4, J₀ γ c * J₀ δ d * K_v γ δ)))
        _ = ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
                (2 * (T_v q.1 * Z_v q.2.1 * K_v q.2.2.1 q.2.2.2)) *
                  (J₀ q.1 p.1 * J₀ q.2.1 p.2.1 * J₀ q.2.2.1 p.2.2.1 * J₀ q.2.2.2 p.2.2.2 *
                    TruthMines.DegenerateErgoregionKillingExtension.leviCivita4
                      p.1 p.2.1 p.2.2.1 p.2.2.2) := by
            rw [hprod_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hinner :
                TruthMines.DegenerateErgoregionKillingExtension.leviCivita4
                  p.1 p.2.1 p.2.2.1 p.2.2.2 *
                ((∑ α : Fin 4, J₀ α p.1 * T_v α) *
                 (∑ β : Fin 4, J₀ β p.2.1 * Z_v β) *
                 (2 * ∑ γ : Fin 4, ∑ δ : Fin 4, J₀ γ p.2.2.1 * J₀ δ p.2.2.2 * K_v γ δ)) =
                ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  (2 * (T_v α * Z_v β * K_v γ δ)) *
                    (J₀ α p.1 * J₀ β p.2.1 * J₀ γ p.2.2.1 * J₀ δ p.2.2.2 *
                      TruthMines.DegenerateErgoregionKillingExtension.leviCivita4
                        p.1 p.2.1 p.2.2.1 p.2.2.2) := by
              simp only [Fin.sum_univ_four]; ring
            rw [hinner, hprod_sum]
        _ = ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              (2 * (T_v q.1 * Z_v q.2.1 * K_v q.2.2.1 q.2.2.2)) *
                (TruthMines.DegenerateErgoregionKillingExtension.leviCivita4
                  q.1 q.2.1 q.2.2.1 q.2.2.2 * J₀.det) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.mul_sum,
              ← hprod_sum (fun a b c d =>
                J₀ q.1 a * J₀ q.2.1 b * J₀ q.2.2.1 c * J₀ q.2.2.2 d *
                  TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 a b c d),
              hdet4]
        _ = 2 * J₀.det *
              ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α β γ δ *
                  (T_v α * Z_v β * K_v γ δ) := by
            rw [hprod_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_; ring
    rw [hdet_pull, hpap0, mul_zero]
  refine ⟨hcurl_kill stationaryVec4 0 contDiffOn_const
      (fun x hx μ ν => S.horizon_data.killing_T x (hW_sub_Ω hx) μ ν) hG0_eq (hcirc x₀ hx₀_W).1,
    hcurl_kill Z 1 hZ_sm hZ_kill hG1_eq (hcirc x₀ hx₀_W).2⟩


/-- **Vanishing Optical Twist Curl (`dβ_fl = 0`) from `(t, ϕ)`-Independent Pullback Circularity**:
if `G₂ : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → Matrix (Fin 4) (Fin 4) ℝ` is `C¹`
and symmetric on an open `U₂`, with `0 < ρ_sq p = (G₂ p 0 1)² - G₂ p 0 0 * G₂ p 1 1`, and its
`(t, ϕ)`-independent `4D` lift `G₄ u := G₂ ![u 2, u 3]` has vanishing Papapetrou coordinate curls
for rows `0` and `1` at `![0, 0, p₀ 0, p₀ 1]`, then `β_fl A p := -(G₂ p 0 0 * G₂ p 1 (A+2) -
G₂ p 0 1 * G₂ p 0 (A+2)) / ρ_sq p` satisfies `∂_0 (β_fl 1) p₀ = ∂_1 (β_fl 0) p₀`. -/
lemma papapetrou_pullback_dBeta_eq_zero_pes
    {U₂ : Set TruthMines.DegenerateErgoregionKillingExtension.Vec2} (hU₂_open : IsOpen U₂)
    {G₂ : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG₂_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun p => G₂ p a b) U₂)
    (hG₂_symm : ∀ p ∈ U₂, (G₂ p).IsSymm)
    {p₀ : TruthMines.DegenerateErgoregionKillingExtension.Vec2} (hp₀ : p₀ ∈ U₂)
    (hρ_pos : 0 < (G₂ p₀ 0 1) ^ 2 - G₂ p₀ 0 0 * G₂ p₀ 1 1)
    (hpap_T :
      let G₄ : LegVec4 → Matrix (Fin 4) (Fin 4) ℝ := fun u => G₂ ![u 2, u 3]
      (∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          G₄ ![0, 0, p₀ 0, p₀ 1] 0 (σ 0) * G₄ ![0, 0, p₀ 0, p₀ 1] 1 (σ 1) *
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
              (fun u => G₄ u 0 (σ 3)) ![0, 0, p₀ 0, p₀ 1] -
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
              (fun u => G₄ u 0 (σ 2)) ![0, 0, p₀ 0, p₀ 1])) = 0)
    (hpap_Z :
      let G₄ : LegVec4 → Matrix (Fin 4) (Fin 4) ℝ := fun u => G₂ ![u 2, u 3]
      (∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          G₄ ![0, 0, p₀ 0, p₀ 1] 0 (σ 0) * G₄ ![0, 0, p₀ 0, p₀ 1] 1 (σ 1) *
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
              (fun u => G₄ u 1 (σ 3)) ![0, 0, p₀ 0, p₀ 1] -
            TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
              (fun u => G₄ u 1 (σ 2)) ![0, 0, p₀ 0, p₀ 1])) = 0) :
    let ρ_sq : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → ℝ :=
      fun p => (G₂ p 0 1) ^ 2 - G₂ p 0 0 * G₂ p 1 1
    let β_fl : Fin 2 → TruthMines.DegenerateErgoregionKillingExtension.Vec2 → ℝ :=
      fun A p => -(G₂ p 0 0 * G₂ p 1 A.succ.succ - G₂ p 0 1 * G₂ p 0 A.succ.succ) / ρ_sq p
    TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (β_fl 1) p₀ =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (β_fl 0) p₀ := by
  intro ρ_sq β_fl
  let u₀ : LegVec4 := ![0, 0, p₀ 0, p₀ 1]
  have hproj_p₀ : (![u₀ 2, u₀ 3] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) = p₀ := by
    ext A; fin_cases A <;> rfl
  have hG₂_d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun p => G₂ p a b) p₀ :=
    fun a b => ((hG₂_cd a b).contDiffAt (hU₂_open.mem_nhds hp₀)).differentiableAt one_ne_zero
  have hsym0 : ∀ a b : Fin 4, G₂ p₀ a b = G₂ p₀ b a := fun a b => by
    have := congr_fun (congr_fun (hG₂_symm p₀ hp₀) b) a
    simpa only [Matrix.transpose_apply] using this
  -- Relate `pderiv4 μ (fun u => G₂ ![u 2, u 3] a b) u₀` to `pderiv2`
  let pr23 : LegVec4 →L[ℝ] TruthMines.DegenerateErgoregionKillingExtension.Vec2 :=
    ContinuousLinearMap.pi fun A : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) A.succ.succ
  have hpr23_eq : ∀ u : LegVec4, pr23 u = ![u 2, u 3] := by
    intro u; ext A; fin_cases A <;> rfl
  have hpd4_G : ∀ a b : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0
        (fun u : LegVec4 => G₂ ![u 2, u 3] a b) u₀ = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1
        (fun u : LegVec4 => G₂ ![u 2, u 3] a b) u₀ = 0 ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2
        (fun u : LegVec4 => G₂ ![u 2, u 3] a b) u₀ =
          TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p a b) p₀ ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3
        (fun u : LegVec4 => G₂ ![u 2, u 3] a b) u₀ =
          TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p a b) p₀ := by
    intro a b
    have hfn : (fun u : LegVec4 => G₂ ![u 2, u 3] a b) = (fun p => G₂ p a b) ∘ pr23 := by
      funext u; dsimp only [Function.comp]; rw [hpr23_eq]
    have hhd : HasFDerivAt ((fun p => G₂ p a b) ∘ pr23)
        ((fderiv ℝ (fun p => G₂ p a b) p₀).comp pr23) u₀ := by
      have h1 : HasFDerivAt (fun p => G₂ p a b) (fderiv ℝ (fun p => G₂ p a b) p₀) (pr23 u₀) := by
        rw [hpr23_eq, hproj_p₀]; exact (hG₂_d a b).hasFDerivAt
      exact h1.comp u₀ pr23.hasFDerivAt
    have hpr_e0 : pr23 (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0) = 0 := by
      ext A; fin_cases A <;> rfl
    have hpr_e1 : pr23 (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1) = 0 := by
      ext A; fin_cases A <;> rfl
    have hpr_e2 : pr23 (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2) =
        TruthMines.DegenerateErgoregionKillingExtension.basisVec2 0 := by
      ext A; fin_cases A <;> rfl
    have hpr_e3 : pr23 (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3) =
        TruthMines.DegenerateErgoregionKillingExtension.basisVec2 1 := by
      ext A; fin_cases A <;> rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      rw [hfn, hhd.fderiv, ContinuousLinearMap.comp_apply, hpr_e0, map_zero]
    · unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      rw [hfn, hhd.fderiv, ContinuousLinearMap.comp_apply, hpr_e1, map_zero]
    · unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2
      rw [hfn, hhd.fderiv, ContinuousLinearMap.comp_apply, hpr_e2]
    · unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2
      rw [hfn, hhd.fderiv, ContinuousLinearMap.comp_apply, hpr_e3]
  -- Symmetrize `G₂` partials at `p₀` (`G₂ p 1 0 = G₂ p 0 1` near `p₀`)
  have hpd2_10 : ∀ A : Fin 2,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A (fun p => G₂ p 1 0) p₀ =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A (fun p => G₂ p 0 1) p₀ := by
    intro A
    have hev : (fun p => G₂ p 1 0) =ᶠ[𝓝 p₀] fun p => G₂ p 0 1 := by
      filter_upwards [hU₂_open.mem_nhds hp₀] with p hp
      have := congr_fun (congr_fun (hG₂_symm p hp) 0) 1
      simpa only [Matrix.transpose_apply] using this
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv2
    rw [hev.fderiv_eq]
  -- Expand `hpap_T` and `hpap_Z` via `sum_perm_fin4_eq_sum_leviCivita4`
  have hpap_T_lc :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 a b c d *
          (G₂ ![u₀ 2, u₀ 3] 0 a * G₂ ![u₀ 2, u₀ 3] 1 b *
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c
                (fun u : LegVec4 => G₂ ![u 2, u 3] 0 d) u₀ -
              TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d
                (fun u : LegVec4 => G₂ ![u 2, u 3] 0 c) u₀))) = 0 := by
    rw [← TruthMines.DegenerateErgoregionKillingExtension.sum_perm_fin4_eq_sum_leviCivita4]
    dsimp only at hpap_T
    rw [← hpap_T]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [u₀]; ring
  have hpap_Z_lc :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 a b c d *
          (G₂ ![u₀ 2, u₀ 3] 0 a * G₂ ![u₀ 2, u₀ 3] 1 b *
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 c
                (fun u : LegVec4 => G₂ ![u 2, u 3] 1 d) u₀ -
              TruthMines.DegenerateErgoregionKillingExtension.pderiv4 d
                (fun u : LegVec4 => G₂ ![u 2, u 3] 1 c) u₀))) = 0 := by
    rw [← TruthMines.DegenerateErgoregionKillingExtension.sum_perm_fin4_eq_sum_leviCivita4]
    dsimp only at hpap_Z
    rw [← hpap_Z]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [u₀]; ring
  rw [hproj_p₀] at hpap_T_lc hpap_Z_lc
  have h3_val : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.sum_univ_four, TruthMines.DegenerateErgoregionKillingExtension.leviCivita4,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3_val,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    (hpd4_G 0 0).1, (hpd4_G 0 0).2.1, (hpd4_G 0 0).2.2.1, (hpd4_G 0 0).2.2.2,
    (hpd4_G 0 1).1, (hpd4_G 0 1).2.1, (hpd4_G 0 1).2.2.1, (hpd4_G 0 1).2.2.2,
    (hpd4_G 0 2).1, (hpd4_G 0 2).2.1, (hpd4_G 0 2).2.2.1, (hpd4_G 0 2).2.2.2,
    (hpd4_G 0 3).1, (hpd4_G 0 3).2.1, (hpd4_G 0 3).2.2.1, (hpd4_G 0 3).2.2.2,
    (hpd4_G 1 0).1, (hpd4_G 1 0).2.1, (hpd4_G 1 0).2.2.1, (hpd4_G 1 0).2.2.2,
    (hpd4_G 1 1).1, (hpd4_G 1 1).2.1, (hpd4_G 1 1).2.2.1, (hpd4_G 1 1).2.2.2,
    (hpd4_G 1 2).1, (hpd4_G 1 2).2.1, (hpd4_G 1 2).2.2.1, (hpd4_G 1 2).2.2.2,
    (hpd4_G 1 3).1, (hpd4_G 1 3).2.1, (hpd4_G 1 3).2.2.1, (hpd4_G 1 3).2.2.2,
    hsym0 1 0, hpd2_10 0, hpd2_10 1,
    sub_self, zero_mul, mul_zero, zero_div, add_zero, zero_add] at hpap_T_lc hpap_Z_lc
  -- Lift `pderiv2 A` on `Vec2` to `pderiv4 A.succ.succ` via `pr23` so `pderiv4_div` applies cleanly
  have hpd2_lift : ∀ {F : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → ℝ},
      DifferentiableAt ℝ F p₀ → ∀ A : Fin 2,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A F p₀ =
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 A.succ.succ
            (fun u : LegVec4 => F (pr23 u)) u₀ := by
    intro F hFd A
    have hhd : HasFDerivAt (fun u : LegVec4 => F (pr23 u)) ((fderiv ℝ F p₀).comp pr23) u₀ := by
      have h1 : HasFDerivAt F (fderiv ℝ F p₀) (pr23 u₀) := by
        rw [hpr23_eq, hproj_p₀]; exact hFd.hasFDerivAt
      exact h1.comp u₀ pr23.hasFDerivAt
    have hpr_A : pr23 (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 A.succ.succ) =
        TruthMines.DegenerateErgoregionKillingExtension.basisVec2 A := by
      fin_cases A <;> (ext B; fin_cases B <;> rfl)
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2
    rw [hhd.fderiv, ContinuousLinearMap.comp_apply, hpr_A]
  let N₀ : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → ℝ :=
    fun p => -(G₂ p 0 0 * G₂ p 1 2 - G₂ p 0 1 * G₂ p 0 2)
  let N₁ : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → ℝ :=
    fun p => -(G₂ p 0 0 * G₂ p 1 3 - G₂ p 0 1 * G₂ p 0 3)
  have hρ_diff2 : DifferentiableAt ℝ ρ_sq p₀ := by
    have hsq : ρ_sq = fun p => G₂ p 0 1 * G₂ p 0 1 - G₂ p 0 0 * G₂ p 1 1 := by
      funext p; dsimp only [ρ_sq]; ring
    rw [hsq]
    exact ((hG₂_d 0 1).fun_mul (hG₂_d 0 1)).fun_sub ((hG₂_d 0 0).fun_mul (hG₂_d 1 1))
  have hN₀_diff2 : DifferentiableAt ℝ N₀ p₀ :=
    (((hG₂_d 0 0).fun_mul (hG₂_d 1 2)).fun_sub ((hG₂_d 0 1).fun_mul (hG₂_d 0 2))).fun_neg
  have hN₁_diff2 : DifferentiableAt ℝ N₁ p₀ :=
    (((hG₂_d 0 0).fun_mul (hG₂_d 1 3)).fun_sub ((hG₂_d 0 1).fun_mul (hG₂_d 0 3))).fun_neg
  have hρ_ne : ρ_sq p₀ ≠ 0 := hρ_pos.ne'
  have hpr_u₀ : pr23 u₀ = p₀ := by rw [hpr23_eq, hproj_p₀]
  have hlift_diff : ∀ {F : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → ℝ},
      DifferentiableAt ℝ F p₀ → DifferentiableAt ℝ (fun u : LegVec4 => F (pr23 u)) u₀ := by
    intro F hFd
    have h1 : HasFDerivAt F (fderiv ℝ F p₀) (pr23 u₀) := by rw [hpr_u₀]; exact hFd.hasFDerivAt
    exact (h1.comp u₀ pr23.hasFDerivAt).differentiableAt
  have hG_lift_d : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun u : LegVec4 => G₂ (pr23 u) a b) u₀ :=
    fun a b => hlift_diff (hG₂_d a b)
  have hρ_lift_d : DifferentiableAt ℝ (fun u : LegVec4 => ρ_sq (pr23 u)) u₀ :=
    hlift_diff hρ_diff2
  have hN₀_lift_d : DifferentiableAt ℝ (fun u : LegVec4 => N₀ (pr23 u)) u₀ :=
    hlift_diff hN₀_diff2
  have hN₁_lift_d : DifferentiableAt ℝ (fun u : LegVec4 => N₁ (pr23 u)) u₀ :=
    hlift_diff hN₁_diff2
  have hd_G_lift : ∀ (a b : Fin 4) (A : Fin 2),
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 A.succ.succ
        (fun u : LegVec4 => G₂ (pr23 u) a b) u₀ =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A (fun p => G₂ p a b) p₀ :=
    fun a b A => (hpd2_lift (hG₂_d a b) A).symm
  have hd_ρ : ∀ A : Fin 2,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A ρ_sq p₀ =
        2 * G₂ p₀ 0 1 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A (fun p => G₂ p 0 1) p₀ -
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A (fun p => G₂ p 0 0) p₀ * G₂ p₀ 1 1 +
          G₂ p₀ 0 0 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 A (fun p => G₂ p 1 1) p₀) := by
    intro A
    rw [hpd2_lift hρ_diff2 A]
    have hρ_fn : (fun u : LegVec4 => ρ_sq (pr23 u)) =
        fun u : LegVec4 => G₂ (pr23 u) 0 1 * G₂ (pr23 u) 0 1 -
          G₂ (pr23 u) 0 0 * G₂ (pr23 u) 1 1 := by
      funext u; dsimp only [ρ_sq]; ring
    rw [hρ_fn,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4_sub
          ((hG_lift_d 0 1).fun_mul (hG_lift_d 0 1)) ((hG_lift_d 0 0).fun_mul (hG_lift_d 1 1)),
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hG_lift_d 0 1) (hG_lift_d 0 1),
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hG_lift_d 0 0) (hG_lift_d 1 1),
        hd_G_lift 0 1 A, hd_G_lift 0 0 A, hd_G_lift 1 1 A, hpr_u₀]
    ring
  have hd_β1 :
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (β_fl 1) p₀ =
        ((-(TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 0 0) p₀ * G₂ p₀ 1 3 +
              G₂ p₀ 0 0 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 1 3) p₀ -
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 0 1) p₀ * G₂ p₀ 0 3 +
                G₂ p₀ 0 1 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 0 3) p₀))) *
          ρ_sq p₀ -
          N₁ p₀ * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 ρ_sq p₀) /
        (ρ_sq p₀) ^ 2 := by
    have hβ1_d : DifferentiableAt ℝ (β_fl 1) p₀ := by
      have hfn_div : β_fl 1 = fun p => N₁ p * (ρ_sq p)⁻¹ := by
        funext p; exact div_eq_mul_inv (N₁ p) (ρ_sq p)
      rw [hfn_div]; exact hN₁_diff2.fun_mul (hρ_diff2.fun_inv hρ_ne)
    rw [hpd2_lift hβ1_d 0]
    change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (0 : Fin 2).succ.succ
      (fun u : LegVec4 => N₁ (pr23 u) / ρ_sq (pr23 u)) u₀ = _
    rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_div
      hN₁_lift_d hρ_lift_d (by rw [hpr_u₀]; exact hρ_ne)]
    rw [← hpd2_lift hρ_diff2 0]
    have hN1_eval :
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (0 : Fin 2).succ.succ
          (fun u : LegVec4 => N₁ (pr23 u)) u₀ =
        -(TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 0 0) p₀ * G₂ p₀ 1 3 +
            G₂ p₀ 0 0 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 1 3) p₀ -
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 0 1) p₀ * G₂ p₀ 0 3 +
              G₂ p₀ 0 1 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (fun p => G₂ p 0 3) p₀)) := by
      change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (0 : Fin 2).succ.succ
        (fun u : LegVec4 => -(G₂ (pr23 u) 0 0 * G₂ (pr23 u) 1 3 -
          G₂ (pr23 u) 0 1 * G₂ (pr23 u) 0 3)) u₀ = _
      rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_neg,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4_sub
            ((hG_lift_d 0 0).fun_mul (hG_lift_d 1 3)) ((hG_lift_d 0 1).fun_mul (hG_lift_d 0 3)),
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hG_lift_d 0 0) (hG_lift_d 1 3),
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hG_lift_d 0 1) (hG_lift_d 0 3),
          hd_G_lift 0 0 0, hd_G_lift 1 3 0, hd_G_lift 0 1 0, hd_G_lift 0 3 0, hpr_u₀]
    rw [hN1_eval, hpr_u₀]
  have hd_β0 :
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (β_fl 0) p₀ =
        ((-(TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 0 0) p₀ * G₂ p₀ 1 2 +
              G₂ p₀ 0 0 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 1 2) p₀ -
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 0 1) p₀ * G₂ p₀ 0 2 +
                G₂ p₀ 0 1 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 0 2) p₀))) *
          ρ_sq p₀ -
          N₀ p₀ * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 ρ_sq p₀) /
        (ρ_sq p₀) ^ 2 := by
    have hβ0_d : DifferentiableAt ℝ (β_fl 0) p₀ := by
      have hfn_div : β_fl 0 = fun p => N₀ p * (ρ_sq p)⁻¹ := by
        funext p; exact div_eq_mul_inv (N₀ p) (ρ_sq p)
      rw [hfn_div]; exact hN₀_diff2.fun_mul (hρ_diff2.fun_inv hρ_ne)
    rw [hpd2_lift hβ0_d 1]
    change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (1 : Fin 2).succ.succ
      (fun u : LegVec4 => N₀ (pr23 u) / ρ_sq (pr23 u)) u₀ = _
    rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_div
      hN₀_lift_d hρ_lift_d (by rw [hpr_u₀]; exact hρ_ne)]
    rw [← hpd2_lift hρ_diff2 1]
    have hN0_eval :
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (1 : Fin 2).succ.succ
          (fun u : LegVec4 => N₀ (pr23 u)) u₀ =
        -(TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 0 0) p₀ * G₂ p₀ 1 2 +
            G₂ p₀ 0 0 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 1 2) p₀ -
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 0 1) p₀ * G₂ p₀ 0 2 +
              G₂ p₀ 0 1 * TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (fun p => G₂ p 0 2) p₀)) := by
      change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (1 : Fin 2).succ.succ
        (fun u : LegVec4 => -(G₂ (pr23 u) 0 0 * G₂ (pr23 u) 1 2 -
          G₂ (pr23 u) 0 1 * G₂ (pr23 u) 0 2)) u₀ = _
      rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_neg,
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4_sub
            ((hG_lift_d 0 0).fun_mul (hG_lift_d 1 2)) ((hG_lift_d 0 1).fun_mul (hG_lift_d 0 2)),
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hG_lift_d 0 0) (hG_lift_d 1 2),
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4_mul (hG_lift_d 0 1) (hG_lift_d 0 2),
          hd_G_lift 0 0 1, hd_G_lift 1 2 1, hd_G_lift 0 1 1, hd_G_lift 0 2 1, hpr_u₀]
    rw [hN0_eval, hpr_u₀]
  have hcomb :
      2 * (ρ_sq p₀) ^ 2 *
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (β_fl 1) p₀ -
          TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (β_fl 0) p₀) = 0 := by
    rw [hd_β1, hd_β0, hd_ρ 0, hd_ρ 1]
    dsimp only [ρ_sq, N₀, N₁]
    field_simp [hρ_ne]
    linear_combination G₂ p₀ 0 0 * hpap_Z_lc - G₂ p₀ 0 1 * hpap_T_lc
  have hdiff0 :
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (β_fl 1) p₀ -
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (β_fl 0) p₀ = 0 :=
    (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hρ_ne))
  exact sub_eq_zero.mp hdiff0


/-! ### 3C. Free-Orbit `S¹`-Equivariant Optical Flowbox and Strict `T`-Null Convexity of `2D` Graphs -/

/-- Spatial `S¹` group action `spatialFlowS1_pes Φ θ q := spatialProj4 (Φ θ (0, q))` induced on `W`
by a stationary `2π`-periodic Killing flow `(Z, Φ)` on `stationaryCylinder4 W`. -/
def spatialFlowS1_pes (Φ : ℝ → Vec4 → Vec4) (θ : ℝ) (q : Vec3) : Vec3 :=
  spatialProj4 (Φ θ (spacetimePoint4 0 q))

/-- Group-action, smoothness, periodicity, and Jacobian-invertibility properties of
`spatialFlowS1_pes Φ`. -/
lemma periodic_spatial_flow_action_pes
    {W : Set Vec3} (hW_open : IsOpen W)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => spatialFlowS1_pes Φ p.1 p.2) (Set.univ ×ˢ W) ∧
    (∀ θ : ℝ, MapsTo (spatialFlowS1_pes Φ θ) W W) ∧
    (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W,
      spatialProj4 (Φ θ x) = spatialFlowS1_pes Φ θ (spatialProj4 x)) ∧
    (∀ q ∈ W, spatialFlowS1_pes Φ 0 q = q) ∧
    (∀ θ₁ θ₂ : ℝ, ∀ q ∈ W,
      spatialFlowS1_pes Φ (θ₁ + θ₂) q = spatialFlowS1_pes Φ θ₁ (spatialFlowS1_pes Φ θ₂ q)) ∧
    (∀ (k : ℤ) (θ : ℝ), ∀ q ∈ W,
      spatialFlowS1_pes Φ (θ + (k : ℝ) * (2 * Real.pi)) q = spatialFlowS1_pes Φ θ q) ∧
    (∀ θ : ℝ, ∀ q ∈ W, spatialFlowS1_pes Φ (-θ) (spatialFlowS1_pes Φ θ q) = q) ∧
    (∀ θ : ℝ, ∀ q ∈ W,
      IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
        (toLeg3 ∘ spatialFlowS1_pes Φ θ ∘ toLeg3.symm) (toLeg3 q)).det) := by
  let φ_S1 : ℝ → Vec3 → Vec3 := spatialFlowS1_pes Φ
  have h0_mem : ∀ {q : Vec3}, q ∈ W → spacetimePoint4 0 q ∈ stationaryCylinder4 W := by
    intro q hq
    change spatialProj4 (spacetimePoint4 0 q) ∈ W
    rwa [spatialProj4_spacetimePoint4_e4]
  have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ_S1 p.1 p.2) (Set.univ ×ˢ W) := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) :=
      contDiff_fst.prodMk (contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_snd))
    have hmap : MapsTo (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2))
        (Set.univ ×ˢ W) (Set.univ ×ˢ stationaryCylinder4 W) :=
      fun ⟨θ, _⟩ ⟨_, hq⟩ => ⟨Set.mem_univ θ, h0_mem hq⟩
    exact contDiff_spatialProj4_e4.comp_contDiffOn (hFlow.smooth_flow.comp harg.contDiffOn hmap)
  have hφ_maps : ∀ θ : ℝ, MapsTo (φ_S1 θ) W W := fun θ q hq =>
    hFlow.flow_maps θ (h0_mem hq)
  have hφ_sp : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W,
      spatialProj4 (Φ θ x) = φ_S1 θ (spatialProj4 x) := by
    intro θ x hx
    have hx_eq : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
      rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
    have hsp0 : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 W := h0_mem hx
    conv_lhs => rw [hx_eq, hFlow.flow_stationary θ (x 0) _ hsp0]
    conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ (spacetimePoint4 0 (spatialProj4 x))),
      stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
    rfl
  have hφ_zero : ∀ q ∈ W, φ_S1 0 q = q := by
    intro q hq
    dsimp only [φ_S1, spatialFlowS1_pes]
    rw [hFlow.flow_zero _ (h0_mem hq), spatialProj4_spacetimePoint4_e4]
  have hφ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ W, φ_S1 (θ₁ + θ₂) q = φ_S1 θ₁ (φ_S1 θ₂ q) := by
    intro θ₁ θ₂ q hq
    dsimp only [φ_S1, spatialFlowS1_pes]
    rw [hFlow.flow_add θ₁ θ₂ _ (h0_mem hq), hφ_sp θ₁ _ (hFlow.flow_maps θ₂ (h0_mem hq))]
    rfl
  have hφ_per1 : ∀ q ∈ W, φ_S1 (2 * Real.pi) q = q := by
    intro q hq
    dsimp only [φ_S1, spatialFlowS1_pes]
    rw [hFlow.flow_period _ (h0_mem hq), spatialProj4_spacetimePoint4_e4]
  have hφ_inv : ∀ θ : ℝ, ∀ q ∈ W, φ_S1 (-θ) (φ_S1 θ q) = q := by
    intro θ q hq
    rw [← hφ_add (-θ) θ q hq, neg_add_cancel, hφ_zero q hq]
  have hφ_per_int : ∀ (k : ℤ) (θ : ℝ), ∀ q ∈ W,
      φ_S1 (θ + (k : ℝ) * (2 * Real.pi)) q = φ_S1 θ q := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      intro θ q hq; simp only [Int.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      intro θ q hq
      have hsplit : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      have ih' := ih θ q hq; push_cast at ih'
      rw [hsplit, hφ_add _ (2 * Real.pi) q hq, hφ_per1 q hq, ih']
    | pred n ih =>
      intro θ q hq
      have hsplit : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + (-(n : ℝ)) * (2 * Real.pi)) + (-(2 * Real.pi)) := by push_cast; ring
      have hm1 : φ_S1 (-(2 * Real.pi)) q = q := by
        have h1 := hφ_inv (2 * Real.pi) q hq
        rwa [hφ_per1 q hq] at h1
      have ih' := ih θ q hq; push_cast at ih'
      rw [hsplit, hφ_add _ (-(2 * Real.pi)) q hq, hm1, ih']
  have hφ_det : ∀ θ : ℝ, ∀ q ∈ W,
      IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
        (toLeg3 ∘ φ_S1 θ ∘ toLeg3.symm) (toLeg3 q)).det := by
    intro θ q hq
    let F₁ : LegVec3 → LegVec3 := toLeg3 ∘ φ_S1 θ ∘ toLeg3.symm
    let F₂ : LegVec3 → LegVec3 := toLeg3 ∘ φ_S1 (-θ) ∘ toLeg3.symm
    let W_l : Set LegVec3 := toLeg3.symm ⁻¹' W
    have hWl_open : IsOpen W_l := hW_open.preimage toLeg3.symm.continuous
    have hql : toLeg3 q ∈ W_l := by
      change toLeg3.symm (toLeg3 q) ∈ W; rwa [toLeg3.symm_apply_apply]
    have hql_θ : F₁ (toLeg3 q) ∈ W_l := by
      change toLeg3.symm (toLeg3 (φ_S1 θ (toLeg3.symm (toLeg3 q)))) ∈ W
      rw [toLeg3.symm_apply_apply, toLeg3.symm_apply_apply]
      exact hφ_maps θ hq
    have hF_cd : ∀ τ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (toLeg3 ∘ φ_S1 τ ∘ toLeg3.symm) W_l := by
      intro τ
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun y : LegVec3 => (τ, toLeg3.symm y)) :=
        contDiff_const.prodMk toLeg3.symm.contDiff
      exact toLeg3.contDiff.comp_contDiffOn
        (hφ_cd.comp harg.contDiffOn fun y hy => ⟨Set.mem_univ τ, hy⟩)
    have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hF₁_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => F₁ y i) (toLeg3 q) := fun i =>
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
        (hF_cd θ)).contDiffAt (hWl_open.mem_nhds hql)).of_le h1_le_top).differentiableAt one_ne_zero
    have hF₂_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => F₂ y i) (F₁ (toLeg3 q)) := fun i =>
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
        (hF_cd (-θ))).contDiffAt (hWl_open.mem_nhds hql_θ)).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hmul : TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 F₂ (F₁ (toLeg3 q)) *
        TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 F₁ (toLeg3 q) = 1 := by
      ext i j
      have hchain := TruthMines.DegenerateErgoregionKillingExtension.pderiv3_comp_vec3
        (hF₂_d i) hF₁_d j
      have hev : (fun y : LegVec3 => F₂ (F₁ y) i) =ᶠ[𝓝 (toLeg3 q)] fun y => y i := by
        filter_upwards [hWl_open.mem_nhds hql] with y hy
        dsimp only [F₁, F₂, Function.comp]
        rw [toLeg3.symm_apply_apply, hφ_inv θ _ hy, toLeg3.apply_symm_apply]
      rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv3_eq_of_eventuallyEq hev] at hchain
      have hid : TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j
          (fun y : LegVec3 => y i) (toLeg3 q) = if i = j then 1 else 0 := by
        unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv3
          TruthMines.DegenerateErgoregionKillingExtension.basisVec3
        have hd := (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 i).hasFDerivAt
          (x := toLeg3 q)
        change fderiv ℝ (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 i)
          (toLeg3 q) _ = _
        rw [hd.fderiv]
        dsimp only [TruthMines.DegenerateErgoregionKillingExtension.coordCLM3]
        by_cases hij : i = j <;> simp only [ContinuousLinearMap.proj_apply, hij, eq_comm, ↓reduceIte]
      rw [hid] at hchain
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 at hchain ⊢
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hchain ⊢
      rw [hchain]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hdet1 : (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 F₂
        (F₁ (toLeg3 q))).det *
        (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 F₁ (toLeg3 q)).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hdet1; exact zero_ne_one hdet1
  exact ⟨hφ_cd, hφ_maps, hφ_sp, hφ_zero, hφ_add, hφ_per_int, hφ_inv, hφ_det⟩


/-- **`S¹`-Equivariant Tubular Flowbox Around Any Free Periodic Orbit**:
given an open `W ⊆ Vec3`, a stationary `2π`-periodic flow `(Z, Φ)` on `stationaryCylinder4 W`,
a point `q₀ ∈ W` whose `S¹`-orbit is free (`spatialProj4 (Φ θ (0, q₀)) ≠ q₀` for `0 < θ < 2π`),
and transverse vectors `v₁, v₂ : Vec3` such that `(Z₃(q₀), v₁, v₂)` is a basis of `ℝ³`, there exist
`0 < r_box`, an open `φ_S1`-invariant tubular neighborhood `V_orb ⊆ W` of `q₀`, and a smooth
`φ_S1`-invariant transverse projection `π_orb : Vec3 → Vec2` mapping `Ψ_orb ![θ, y, s]` to `![y, s]`
across `ℝ × Metric.ball 0 r_box`. -/
lemma exists_free_orbit_tubular_chart_pes
    {W : Set Vec3} (hW_open : IsOpen W)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ g (stationaryCylinder4 W))
    {q₀ : Vec3} (hq₀ : q₀ ∈ W)
    (hfree : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      spatialProj4 (Φ θ (spacetimePoint4 0 q₀)) ≠ q₀)
    (v₁ v₂ : Vec3)
    (hframe_det : IsUnit
      (Matrix.of fun i j : Fin 3 =>
        (![toLeg3 (spatialProj4 (Z (spacetimePoint4 0 q₀))),
           toLeg3 v₁, toLeg3 v₂] j) i).det) :
    let Ψ_orb : LegVec3 → Vec3 := fun z => spatialFlowS1_pes Φ (z 0) (q₀ + z 1 • v₁ + z 2 • v₂)
    ∃ (r_box : ℝ) (V_orb : Set Vec3)
      (π_orb : Vec3 → TruthMines.DegenerateErgoregionKillingExtension.Vec2),
      0 < r_box ∧
      (∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
        q₀ + p 0 • v₁ + p 1 • v₂ ∈ W) ∧
      IsOpen V_orb ∧ q₀ ∈ V_orb ∧ V_orb ⊆ W ∧
      V_orb = Ψ_orb '' {z : LegVec3 |
        ![z 1, z 2] ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box} ∧
      (∀ z : LegVec3,
        ![z 1, z 2] ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box →
        IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
          (toLeg3 ∘ Ψ_orb) z).det) ∧
      (∀ A : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => π_orb q A) V_orb) ∧
      (∀ θ : ℝ, ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
        Ψ_orb ![θ, p 0, p 1] ∈ V_orb ∧ π_orb (Ψ_orb ![θ, p 0, p 1]) = p) ∧
      (∀ q ∈ V_orb, ∀ θ : ℝ, spatialFlowS1_pes Φ θ q ∈ V_orb ∧ π_orb (spatialFlowS1_pes Φ θ q) = π_orb q) ∧
      (∀ q ∈ V_orb, ∃ θ : ℝ,
        π_orb q ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box ∧
        q = Ψ_orb ![θ, (π_orb q) 0, (π_orb q) 1]) := by
  intro Ψ_orb
  obtain ⟨hφ_cd, hφ_maps, _, hφ_zero, hφ_add, hφ_per_int, hφ_inv, hφ_det⟩ :=
    periodic_spatial_flow_action_pes hW_open hFlow
  let σ_slice : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → Vec3 :=
    fun p => q₀ + p 0 • v₁ + p 1 • v₂
  have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) σ_slice :=
    (contDiff_const.add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).smul
        contDiff_const)).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).smul
        contDiff_const)
  have hσ_zero : σ_slice 0 = q₀ := by
    dsimp only [σ_slice]; simp only [Pi.zero_apply, zero_smul, add_zero]
  -- Step 1: Open ball `Metric.ball 0 r₀` mapped into `W` by `σ_slice`
  have hσ_pre_open : IsOpen (σ_slice ⁻¹' W) := hW_open.preimage hσ_cd.continuous
  have h0_pre : (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ σ_slice ⁻¹' W := by
    change σ_slice 0 ∈ W; rwa [hσ_zero]
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hσ_pre_open 0 h0_pre
  let pr12 : LegVec3 →L[ℝ] TruthMines.DegenerateErgoregionKillingExtension.Vec2 :=
    ContinuousLinearMap.pi fun A : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) A.succ
  have hpr12_eq : ∀ z : LegVec3, pr12 z = ![z 1, z 2] := by
    intro z; ext A; fin_cases A <;> rfl
  let U_cyl0 : Set LegVec3 := pr12 ⁻¹' Metric.ball 0 r₀
  have hU_cyl0_open : IsOpen U_cyl0 := Metric.isOpen_ball.preimage pr12.continuous
  have hz0_cyl0 : (0 : LegVec3) ∈ U_cyl0 := by
    change pr12 0 ∈ Metric.ball 0 r₀
    rw [map_zero]; exact Metric.mem_ball_self hr₀_pos
  let Ψ_leg : LegVec3 → LegVec3 := toLeg3 ∘ Ψ_orb
  have hΨ_orb_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_orb U_cyl0 := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun z : LegVec3 => (z 0, σ_slice (pr12 z))) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).prodMk
        (hσ_cd.comp pr12.contDiff)
    have hmap : MapsTo (fun z : LegVec3 => (z 0, σ_slice (pr12 z))) U_cyl0 (Set.univ ×ˢ W) :=
      fun z hz => ⟨Set.mem_univ _, hr₀_sub hz⟩
    have hcomp := hφ_cd.comp harg.contDiffOn hmap
    refine hcomp.congr fun z _ => ?_
    dsimp only [Ψ_orb, σ_slice, Function.comp]
    rw [hpr12_eq]; rfl
  have hΨ_leg_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_leg z i) U_cyl0 := fun i =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp
      toLeg3.contDiff)).comp_contDiffOn hΨ_orb_cd
  -- Step 2: Compute `jacMatrix3 Ψ_leg 0` and apply `exists_smooth_local_diffeo3`
  have hjac0 : TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg 0 =
      Matrix.of fun i j : Fin 3 =>
        (![toLeg3 (spatialProj4 (Z (spacetimePoint4 0 q₀))),
           toLeg3 v₁, toLeg3 v₂] j) i := by
    have hcurve_pd : ∀ (i j : Fin 3) (c : ℝ),
        HasDerivAt (fun t : ℝ =>
          Ψ_leg ((0 : LegVec3) + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j) i)
          c 0 →
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j (fun z => Ψ_leg z i) 0 = c := by
      intro i j c hcd
      have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have hdiff : DifferentiableAt ℝ (fun z => Ψ_leg z i) 0 :=
        (((hΨ_leg_cd i).contDiffAt (hU_cyl0_open.mem_nhds hz0_cyl0)).of_le
          h1_le_top).differentiableAt one_ne_zero
      have hray : HasDerivAt
          (fun t : ℝ => (0 : LegVec3) +
            t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j)
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j) 0 := by
        have h1 : HasDerivAt
            (fun t : ℝ => t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j)
            ((1 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j) 0 :=
          (hasDerivAt_id' (0 : ℝ)).smul_const
            (TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j)
        rw [one_smul] at h1
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => zero_add _)
      have h0_eq : (0 : LegVec3) +
          (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j = 0 := by
        simp only [zero_smul, add_zero]
      have hf' : HasFDerivAt (fun z => Ψ_leg z i) (fderiv ℝ (fun z => Ψ_leg z i) 0)
          ((0 : LegVec3) +
            (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j) := by
        rw [h0_eq]; exact hdiff.hasFDerivAt
      have hcomp := hf'.comp_hasDerivAt 0 hray
      exact hcomp.unique hcd
    ext i j
    unfold TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
    simp only [Matrix.of_apply]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      apply hcurve_pd i 0
      have hfn : (fun t : ℝ =>
          Ψ_leg ((0 : LegVec3) +
            t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 0) i) =
          fun t => Φ t (spacetimePoint4 0 q₀) i.succ := by
        funext t
        have hvec : (0 : LegVec3) +
            t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 0 = ![t, 0, 0] := by
          ext k; fin_cases k <;>
            simp only [TruthMines.DegenerateErgoregionKillingExtension.basisVec3,
              Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
              mul_one, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [hvec]
        dsimp only [Ψ_leg, Ψ_orb, spatialFlowS1_pes, Function.comp]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero]
        rfl
      rw [hfn]
      have hx0_W : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 W := by
        change spatialProj4 (spacetimePoint4 0 q₀) ∈ W
        rwa [spatialProj4_spacetimePoint4_e4]
      exact hFlow.flow_generator _ hx0_W i.succ
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      apply hcurve_pd i 1
      have hev : (fun t : ℝ =>
          Ψ_leg ((0 : LegVec3) +
            t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 1) i) =ᶠ[𝓝 (0 : ℝ)]
          fun t => q₀ i + t * v₁ i := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with t ht
        have ht_norm : ‖t‖ < r₀ := by simpa only [Metric.mem_ball, dist_zero_right] using ht
        have hp_mem : (![t, 0] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈
            Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r₀ := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀_pos]
          intro A; fin_cases A
          · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using ht_norm
          · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero] using hr₀_pos
        have hq_mem : q₀ + t • v₁ ∈ W := by
          have h1 : σ_slice ![t, 0] ∈ W := hr₀_sub hp_mem
          simpa only [σ_slice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            zero_smul, add_zero] using h1
        have hvec : (0 : LegVec3) +
            t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 1 = ![0, t, 0] := by
          ext k; fin_cases k <;>
            simp only [TruthMines.DegenerateErgoregionKillingExtension.basisVec3,
              Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
              mul_one, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [hvec]
        dsimp only [Ψ_leg, Ψ_orb, Function.comp]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero]
        rw [hφ_zero _ hq_mem]; rfl
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun t : ℝ => q₀ i + t * v₁ i) (0 + 1 * v₁ i) 0 :=
        (hasDerivAt_const (0 : ℝ) (q₀ i)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (v₁ i))
      rw [zero_add, one_mul] at hd1; exact hd1
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      apply hcurve_pd i 2
      have hev : (fun t : ℝ =>
          Ψ_leg ((0 : LegVec3) +
            t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 2) i) =ᶠ[𝓝 (0 : ℝ)]
          fun t => q₀ i + t * v₂ i := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with t ht
        have ht_norm : ‖t‖ < r₀ := by simpa only [Metric.mem_ball, dist_zero_right] using ht
        have hp_mem : (![0, t] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈
            Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r₀ := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀_pos]
          intro A; fin_cases A
          · simpa only [Fin.zero_eta, Matrix.cons_val_zero, norm_zero] using hr₀_pos
          · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using ht_norm
        have hq_mem : q₀ + t • v₂ ∈ W := by
          have h1 : σ_slice ![0, t] ∈ W := hr₀_sub hp_mem
          simpa only [σ_slice, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_smul, add_zero] using h1
        have hvec : (0 : LegVec3) +
            t • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 2 = ![0, 0, t] := by
          ext k; fin_cases k <;>
            simp only [TruthMines.DegenerateErgoregionKillingExtension.basisVec3,
              Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
              mul_one, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [hvec]
        dsimp only [Ψ_leg, Ψ_orb, Function.comp]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero]
        rw [hφ_zero _ hq_mem]; rfl
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun t : ℝ => q₀ i + t * v₂ i) (0 + 1 * v₂ i) 0 :=
        (hasDerivAt_const (0 : ℝ) (q₀ i)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (v₂ i))
      rw [zero_add, one_mul] at hd1; exact hd1
  have hdet0 : IsUnit
      (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg 0).det := by
    rwa [hjac0]
  obtain ⟨V_z0, V_q0, Ψ_inv0, hVz0_open, hz0_Vz0, hVz0_sub, hVq0_open, _,
      hΨ_maps0, _, hleft_inv0, hright_inv0, hdet_Vz0, hΨ_inv0_cd⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.exists_smooth_local_diffeo3
      hU_cyl0_open hΨ_leg_cd hz0_cyl0 hdet0
  -- Step 3: Cylindrical box `(-ε_θ, ε_θ) × Metric.ball 0 r₁ ⊆ V_z0` & global Jacobian invertibility
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp hVz0_open 0 hz0_Vz0
  let ε_θ : ℝ := min (ε₁ / 2) (Real.pi / 4)
  have hε_θ_pos : 0 < ε_θ := lt_min (half_pos hε₁_pos) (by positivity)
  have hε_θ_lt_ε₁ : ε_θ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁_pos)
  have hε_θ_lt_pi2 : ε_θ < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  let r₁ : ℝ := min (ε₁ / 2) (r₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hε₁_pos) (half_pos hr₀_pos)
  have hr₁_lt_ε₁ : r₁ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁_pos)
  have hr₁_lt_r₀ : r₁ < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
  have hbox_in_Vz0 : ∀ (θ : ℝ) (p : TruthMines.DegenerateErgoregionKillingExtension.Vec2),
      |θ| < ε_θ → p ∈ Metric.ball 0 r₁ → (![θ, p 0, p 1] : LegVec3) ∈ V_z0 := by
    intro θ p hθ hp
    apply hε₁_sub
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε₁_pos]
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₁_pos] at hp
    intro i; fin_cases i
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs] using
        lt_trans hθ hε_θ_lt_ε₁
    · exact lt_trans (hp 0) hr₁_lt_ε₁
    · exact lt_trans (hp 1) hr₁_lt_ε₁
  have hdet_all_r₁ : ∀ z : LegVec3,
      ![z 1, z 2] ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r₁ →
      IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z).det := by
    intro z hz_r₁
    let θ₀ : ℝ := z 0
    let p_z : TruthMines.DegenerateErgoregionKillingExtension.Vec2 := ![z 1, z 2]
    let z_base : LegVec3 := ![0, z 1, z 2]
    have hz_base_Vz0 : z_base ∈ V_z0 :=
      hbox_in_Vz0 0 p_z (by simpa only [abs_zero] using hε_θ_pos) hz_r₁
    have hdet_base : IsUnit
        (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z_base).det :=
      hdet_Vz0 z_base hz_base_Vz0
    let F_θ : LegVec3 → LegVec3 := toLeg3 ∘ spatialFlowS1_pes Φ θ₀ ∘ toLeg3.symm
    let τ_sh : LegVec3 → LegVec3 := fun w => ![w 0 - θ₀, w 1, w 2]
    have hτ_z : τ_sh z = z_base := by
      ext i; fin_cases i <;> dsimp only [τ_sh, z_base, θ₀]
      · exact sub_self (z 0)
      · rfl
      · rfl
    have hz_cyl : z ∈ U_cyl0 :=
      Metric.ball_subset_ball (le_of_lt hr₁_lt_r₀) hz_r₁
    have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hτ_cd : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun w => τ_sh w i) := by
      intro i; fin_cases i
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).sub
          contDiff_const
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
    let G_mid : LegVec3 → LegVec3 := Ψ_leg ∘ τ_sh
    have hG_mid_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => G_mid w i) U_cyl0 := fun i =>
      (hΨ_leg_cd i).comp (contDiff_pi.mpr hτ_cd).contDiffOn fun w hw => hw
    have hF_θ_cd : ∀ i : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F_θ y i) (toLeg3.symm ⁻¹' W) := fun i => by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun y : LegVec3 => (θ₀, toLeg3.symm y)) :=
        contDiff_const.prodMk toLeg3.symm.contDiff
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp
        toLeg3.contDiff)).comp_contDiffOn
        (hφ_cd.comp harg.contDiffOn fun y hy => ⟨Set.mem_univ θ₀, hy⟩)
    have hG_mid_z_mem : G_mid z ∈ toLeg3.symm ⁻¹' W := by
      change toLeg3.symm (Ψ_leg (τ_sh z)) ∈ W
      rw [hτ_z]
      dsimp only [Ψ_leg, Ψ_orb, Function.comp, z_base]
      rw [toLeg3.symm_apply_apply]
      exact hφ_maps 0 (hr₀_sub (Metric.ball_subset_ball (le_of_lt hr₁_lt_r₀) hz_r₁))
    have hW_l_open : IsOpen (toLeg3.symm ⁻¹' W) := hW_open.preimage toLeg3.symm.continuous
    have hF_θ_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => F_θ y i) (G_mid z) := fun i =>
      (((hF_θ_cd i).contDiffAt (hW_l_open.mem_nhds hG_mid_z_mem)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hG_mid_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => G_mid w i) z := fun i =>
      (((hG_mid_cd i).contDiffAt (hU_cyl0_open.mem_nhds hz_cyl)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hΨ_base_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ_leg w i) (τ_sh z) := fun i => by
      rw [hτ_z]
      exact (((hΨ_leg_cd i).contDiffAt (hU_cyl0_open.mem_nhds (hVz0_sub hz_base_Vz0))).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hτ_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => τ_sh w i) z := fun i =>
      ((hτ_cd i).contDiffAt.of_le h1_le_top).differentiableAt one_ne_zero
    have hjac_τ : TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 τ_sh z = 1 := by
      ext i j
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3
      simp only [Matrix.of_apply, Matrix.one_apply]
      fin_cases i
      · have hd : HasFDerivAt (fun w : LegVec3 => w 0 - θ₀)
            (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 0) z := by
          have hd0 := ((TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 0).hasFDerivAt
            (x := z)).fun_sub (hasFDerivAt_const θ₀ z)
          rw [sub_zero] at hd0; exact hd0
        change fderiv ℝ (fun w : LegVec3 => w 0 - θ₀) z _ = _
        rw [hd.fderiv]; fin_cases j <;> rfl
      · have hd := (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 1).hasFDerivAt
          (x := z)
        change fderiv ℝ (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 1) z _ = _
        rw [hd.fderiv]; fin_cases j <;> rfl
      · have hd := (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 2).hasFDerivAt
          (x := z)
        change fderiv ℝ (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 2) z _ = _
        rw [hd.fderiv]; fin_cases j <;> rfl
    have hjac_Gmid : TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 G_mid z =
        TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z_base := by
      have hmul_G : TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 G_mid z =
          TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg (τ_sh z) *
            TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 τ_sh z := by
        ext i j
        have hc := TruthMines.DegenerateErgoregionKillingExtension.pderiv3_comp_vec3
          (hΨ_base_d i) hτ_d j
        unfold TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 at hc ⊢
        simp only [Matrix.mul_apply, Matrix.of_apply] at hc ⊢
        change TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j
          (fun w => Ψ_leg (τ_sh w) i) z = _
        rw [hc]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hmul_G, hjac_τ, Matrix.mul_one, hτ_z]
    have hjac_Ψ : TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z =
        TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 F_θ (G_mid z) *
          TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 G_mid z := by
      ext i j
      have hc := TruthMines.DegenerateErgoregionKillingExtension.pderiv3_comp_vec3
        (hF_θ_d i) hG_mid_d j
      have hev : (fun w : LegVec3 => F_θ (G_mid w) i) =ᶠ[𝓝 z] fun w => Ψ_leg w i := by
        filter_upwards [hU_cyl0_open.mem_nhds hz_cyl] with w hw
        dsimp only [F_θ, G_mid, Ψ_leg, Ψ_orb, τ_sh, Function.comp]
        rw [toLeg3.symm_apply_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hqw : q₀ + w 1 • v₁ + w 2 • v₂ ∈ W := hr₀_sub hw
        rw [← hφ_add θ₀ (w 0 - θ₀) _ hqw, add_sub_cancel]
      rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv3_eq_of_eventuallyEq hev] at hc
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 at hc ⊢
      simp only [Matrix.mul_apply, Matrix.of_apply] at hc ⊢
      rw [hc]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hjac_Ψ, hjac_Gmid, Matrix.det_mul]
    have hG_eq_q : G_mid z = toLeg3 (spatialFlowS1_pes Φ 0 (σ_slice p_z)) := by
      change Ψ_leg (τ_sh z) = _
      rw [hτ_z]; rfl
    rw [hG_eq_q]
    exact IsUnit.mul
      (hφ_det θ₀ _ (hφ_maps 0 (hr₀_sub (Metric.ball_subset_ball (le_of_lt hr₁_lt_r₀) hz_r₁))))
      hdet_base
  -- Step 4: Finite-subcover Tube Lemma on `Icc ε_θ (2π - ε_θ)` to preclude non-trivial returns
  let B_r₁ : Set TruthMines.DegenerateErgoregionKillingExtension.Vec2 := Metric.ball 0 r₁
  let U_dom : Set (ℝ × (TruthMines.DegenerateErgoregionKillingExtension.Vec2 ×
      TruthMines.DegenerateErgoregionKillingExtension.Vec2)) :=
    Set.univ ×ˢ (B_r₁ ×ˢ B_r₁)
  have hU_dom_open : IsOpen U_dom :=
    isOpen_univ.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  let D_ret : ℝ × (TruthMines.DegenerateErgoregionKillingExtension.Vec2 ×
      TruthMines.DegenerateErgoregionKillingExtension.Vec2) → Vec3 :=
    fun x => spatialFlowS1_pes Φ x.1 (σ_slice x.2.2) - σ_slice x.2.1
  have hD_cont : ContinuousOn D_ret U_dom := by
    have h1 : ContinuousOn (fun x : ℝ × (TruthMines.DegenerateErgoregionKillingExtension.Vec2 ×
        TruthMines.DegenerateErgoregionKillingExtension.Vec2) => spatialFlowS1_pes Φ x.1 (σ_slice x.2.2)) U_dom :=
      hφ_cd.continuousOn.comp (continuous_fst.prodMk (hσ_cd.continuous.comp
        (continuous_snd.comp continuous_snd))).continuousOn
        fun x hx => ⟨Set.mem_univ _, hr₀_sub (Metric.ball_subset_ball (le_of_lt hr₁_lt_r₀) hx.2.2)⟩
    exact h1.sub ((hσ_cd.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn)
  let U_pos : Set (ℝ × (TruthMines.DegenerateErgoregionKillingExtension.Vec2 ×
      TruthMines.DegenerateErgoregionKillingExtension.Vec2)) :=
    {x ∈ U_dom | D_ret x ≠ 0}
  have hU_pos_open : IsOpen U_pos :=
    hD_cont.isOpen_inter_preimage hU_dom_open isOpen_ne
  let K_Icc : Set ℝ := Icc ε_θ (2 * Real.pi - ε_θ)
  have hK_nhds : ∀ θ ∈ K_Icc, ∃ δ > (0 : ℝ),
      Metric.ball θ δ ×ˢ (Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) δ ×ˢ
        Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) δ) ⊆ U_pos := by
    intro θ hθ
    have hθ_Ioo : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
      ⟨lt_of_lt_of_le hε_θ_pos hθ.1, lt_of_le_of_lt hθ.2 (by linarith [hε_θ_pos])⟩
    have hmem_pos : (θ, ((0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2),
        (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2))) ∈ U_pos := by
      refine ⟨⟨Set.mem_univ θ, Metric.mem_ball_self hr₁_pos, Metric.mem_ball_self hr₁_pos⟩, ?_⟩
      dsimp only [D_ret]
      rw [hσ_zero]
      exact sub_ne_zero.mpr (hfree θ hθ_Ioo)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_pos_open _ hmem_pos
    refine ⟨δ, hδ_pos, ?_⟩
    rintro ⟨θ', p₁, p₂⟩ ⟨hθ', hp₁, hp₂⟩
    apply hδ_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hθ', ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hp₁, hp₂⟩
  choose δ_fn hδ_pos_fn hδ_sub_fn using hK_nhds
  let ρ_step : ℝ → ℝ := by
    classical
    exact fun θ => if h : θ ∈ K_Icc then δ_fn θ h else r₁
  have hρ_step_pos : ∀ θ : ℝ, 0 < ρ_step θ := by
    intro θ; dsimp only [ρ_step]
    split_ifs with h
    · exact hδ_pos_fn θ h
    · exact hr₁_pos
  obtain ⟨t_fin, ht_sub, ht_cover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun θ : ℝ => Metric.ball θ (ρ_step θ))
    (fun θ _ => Metric.ball_mem_nhds θ (hρ_step_pos θ))
  let r_box : ℝ :=
    if hne : t_fin.Nonempty then min r₁ (t_fin.inf' hne ρ_step) else r₁
  have hr_box_pos : 0 < r_box := by
    dsimp only [r_box]
    split_ifs with hne
    · exact lt_min hr₁_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => hρ_step_pos θ)
    · exact hr₁_pos
  have hr_box_le_r₁ : r_box ≤ r₁ := by
    dsimp only [r_box]
    split_ifs with hne
    · exact min_le_left _ _
    · exact le_rfl
  have hr_box_lt_r₀ : r_box < r₀ := lt_of_le_of_lt hr_box_le_r₁ hr₁_lt_r₀
  have hno_ret_Icc : ∀ θ ∈ K_Icc,
      ∀ p₁ ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      ∀ p₂ ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      spatialFlowS1_pes Φ θ (σ_slice p₂) ≠ σ_slice p₁ := by
    intro θ hθ p₁ hp₁ p₂ hp₂
    have hcov := ht_cover hθ
    rw [Set.mem_iUnion₂] at hcov
    obtain ⟨θ_c, hθ_c_fin, hθ_in_c⟩ := hcov
    have hc : θ_c ∈ K_Icc := ht_sub θ_c hθ_c_fin
    have hne : t_fin.Nonempty := ⟨θ_c, hθ_c_fin⟩
    have hr_le_c : r_box ≤ ρ_step θ_c := by
      dsimp only [r_box]
      split_ifs
      exact le_trans (min_le_right _ _) (Finset.inf'_le ρ_step hθ_c_fin)
    have hρ_eq : ρ_step θ_c = δ_fn θ_c hc := by
      dsimp only [ρ_step]
      split_ifs
      rfl
    rw [hρ_eq] at hθ_in_c hr_le_c
    have hmem_U : (θ, (p₁, p₂)) ∈ U_pos :=
      hδ_sub_fn θ_c hc ⟨hθ_in_c,
        Metric.ball_subset_ball hr_le_c hp₁,
        Metric.ball_subset_ball hr_le_c hp₂⟩
    exact sub_ne_zero.mp hmem_U.2
  -- Deduce transverse uniqueness: `Ψ_orb ![θ₁, p₁] = Ψ_orb ![θ₂, p₂]` on `ball 0 r_box` implies `p₁ = p₂`
  have hΨ_p_unique : ∀ (θ₁ θ₂ : ℝ)
      (p₁ p₂ : TruthMines.DegenerateErgoregionKillingExtension.Vec2),
      p₁ ∈ Metric.ball 0 r_box → p₂ ∈ Metric.ball 0 r_box →
      Ψ_orb ![θ₁, p₁ 0, p₁ 1] = Ψ_orb ![θ₂, p₂ 0, p₂ 1] → p₁ = p₂ := by
    intro θ₁ θ₂ p₁ p₂ hp₁ hp₂ heq
    have hp₁_W : σ_slice p₁ ∈ W := hr₀_sub (Metric.ball_subset_ball (le_of_lt hr_box_lt_r₀) hp₁)
    have hp₂_W : σ_slice p₂ ∈ W := hr₀_sub (Metric.ball_subset_ball (le_of_lt hr_box_lt_r₀) hp₂)
    have hshift : σ_slice p₁ = spatialFlowS1_pes Φ (θ₂ - θ₁) (σ_slice p₂) := by
      have h1 := congr_arg (spatialFlowS1_pes Φ (-θ₁)) heq
      dsimp only [Ψ_orb] at h1
      change spatialFlowS1_pes Φ (-θ₁) (spatialFlowS1_pes Φ θ₁ (σ_slice p₁)) = spatialFlowS1_pes Φ (-θ₁) (spatialFlowS1_pes Φ θ₂ (σ_slice p₂)) at h1
      rw [hφ_inv θ₁ _ hp₁_W, ← hφ_add (-θ₁) θ₂ _ hp₂_W, neg_add_eq_sub] at h1
      exact h1
    let Δθ : ℝ := θ₂ - θ₁
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor ((Δθ + Real.pi) / (2 * Real.pi))
    let Δθ₀ : ℝ := Δθ - (k : ℝ) * (2 * Real.pi)
    have hΔθ₀_lo : -Real.pi ≤ Δθ₀ := by
      have hfl := (le_div_iff₀ h2pi_pos).mp (Int.floor_le ((Δθ + Real.pi) / (2 * Real.pi)))
      dsimp only [Δθ₀, k] at hfl ⊢; linarith
    have hΔθ₀_hi : Δθ₀ < Real.pi := by
      have hfl := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one ((Δθ + Real.pi) / (2 * Real.pi)))
      dsimp only [Δθ₀, k] at hfl ⊢; linarith
    have hshift₀ : σ_slice p₁ = spatialFlowS1_pes Φ Δθ₀ (σ_slice p₂) := by
      have hsplit : Δθ = Δθ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp only [Δθ₀]; ring
      rw [hshift]
      change _ = spatialFlowS1_pes Φ Δθ₀ (σ_slice p₂)
      conv_lhs => change spatialFlowS1_pes Φ Δθ (σ_slice p₂); rw [hsplit, hφ_per_int k Δθ₀ _ hp₂_W]
    by_cases habs : |Δθ₀| < ε_θ
    · have hz₁_V : (![0, p₁ 0, p₁ 1] : LegVec3) ∈ V_z0 :=
        hbox_in_Vz0 0 p₁ (by simpa only [abs_zero] using hε_θ_pos)
          (Metric.ball_subset_ball hr_box_le_r₁ hp₁)
      have hz₂_V : (![Δθ₀, p₂ 0, p₂ 1] : LegVec3) ∈ V_z0 :=
        hbox_in_Vz0 Δθ₀ p₂ habs (Metric.ball_subset_ball hr_box_le_r₁ hp₂)
      have hΨ_eq : Ψ_leg ![0, p₁ 0, p₁ 1] = Ψ_leg ![Δθ₀, p₂ 0, p₂ 1] := by
        dsimp only [Ψ_leg, Ψ_orb, Function.comp]
        change toLeg3 (spatialFlowS1_pes Φ 0 (σ_slice p₁)) = toLeg3 (spatialFlowS1_pes Φ Δθ₀ (σ_slice p₂))
        rw [hφ_zero _ hp₁_W, hshift₀]
      have hz_eq : (![0, p₁ 0, p₁ 1] : LegVec3) = ![Δθ₀, p₂ 0, p₂ 1] := by
        rw [← hleft_inv0 _ hz₁_V, hΨ_eq, hleft_inv0 _ hz₂_V]
      ext A; fin_cases A
      · exact congr_fun hz_eq 1
      · exact congr_fun hz_eq 2
    · exfalso
      push Not at habs
      by_cases hnonneg : 0 ≤ Δθ₀
      · have hlo : ε_θ ≤ Δθ₀ := by rwa [abs_of_nonneg hnonneg] at habs
        have hmem_K : Δθ₀ ∈ K_Icc := ⟨hlo, by linarith [hΔθ₀_hi, hε_θ_lt_pi2]⟩
        exact hno_ret_Icc Δθ₀ hmem_K p₁ hp₁ p₂ hp₂ hshift₀.symm
      · push Not at hnonneg
        have hlo : ε_θ ≤ -Δθ₀ := by rwa [abs_of_neg hnonneg] at habs
        let θ_pos : ℝ := Δθ₀ + 2 * Real.pi
        have hmem_K : θ_pos ∈ K_Icc :=
          ⟨by dsimp only [θ_pos]; linarith [hΔθ₀_lo, hε_θ_lt_pi2],
           by dsimp only [θ_pos]; linarith [hlo]⟩
        have hper_pos : spatialFlowS1_pes Φ θ_pos (σ_slice p₂) = σ_slice p₁ := by
          have h1 : θ_pos = Δθ₀ + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
            dsimp only [θ_pos]; norm_num
          rw [h1, hφ_per_int 1 Δθ₀ _ hp₂_W, ← hshift₀]
        exact hno_ret_Icc θ_pos hmem_K p₁ hp₁ p₂ hp₂ hper_pos
  -- Step 5: Open chart `U_slice0` at `θ = 0`, its `S¹`-orbit union `V_orb`, and smooth `π_orb`
  let π_loc : Vec3 → TruthMines.DegenerateErgoregionKillingExtension.Vec2 :=
    fun q => pr12 (Ψ_inv0 (toLeg3 q))
  have hπ_loc_cd : ContDiffOn ℝ (⊤ : ℕ∞) π_loc (toLeg3 ⁻¹' V_q0) :=
    pr12.contDiff.comp_contDiffOn
      ((contDiffOn_pi.mpr hΨ_inv0_cd).comp toLeg3.contDiff.contDiffOn fun _ hq => hq)
  let U_slice0 : Set Vec3 :=
    {q ∈ toLeg3 ⁻¹' V_q0 |
      (Ψ_inv0 (toLeg3 q)) 0 ∈ Ioo (-ε_θ) ε_θ ∧
      π_loc q ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box}
  have hU_slice0_open : IsOpen U_slice0 := by
    have hV_open : IsOpen (toLeg3 ⁻¹' V_q0) := hVq0_open.preimage toLeg3.continuous
    have hc0 : ContinuousOn (fun q : Vec3 => (Ψ_inv0 (toLeg3 q)) 0) (toLeg3 ⁻¹' V_q0) :=
      ((hΨ_inv0_cd 0).comp toLeg3.contDiff.contDiffOn fun _ hq => hq).continuousOn
    have hopen1 : IsOpen {q ∈ toLeg3 ⁻¹' V_q0 | (Ψ_inv0 (toLeg3 q)) 0 ∈ Ioo (-ε_θ) ε_θ} :=
      hc0.isOpen_inter_preimage hV_open isOpen_Ioo
    have hopen2 : IsOpen {q ∈ toLeg3 ⁻¹' V_q0 |
        π_loc q ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box} :=
      hπ_loc_cd.continuousOn.isOpen_inter_preimage hV_open Metric.isOpen_ball
    have heq_set : U_slice0 =
        {q ∈ toLeg3 ⁻¹' V_q0 | (Ψ_inv0 (toLeg3 q)) 0 ∈ Ioo (-ε_θ) ε_θ} ∩
        {q ∈ toLeg3 ⁻¹' V_q0 |
          π_loc q ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box} := by
      ext q; simp only [U_slice0, Set.mem_inter_iff, Set.mem_sep_iff]
      tauto
    rw [heq_set]; exact hopen1.inter hopen2
  have hU_slice0_eq : ∀ q : Vec3, q ∈ U_slice0 ↔
      ∃ τ ∈ Ioo (-ε_θ) ε_θ,
        ∃ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
          q = Ψ_orb ![τ, p 0, p 1] ∧ π_loc q = p := by
    intro q; constructor
    · rintro ⟨hq_Vq, hτ_Ioo, hp_ball⟩
      let z := Ψ_inv0 (toLeg3 q)
      have hτ_abs : |z 0| < ε_θ := abs_lt.mpr hτ_Ioo
      have hz_V : (![z 0, (π_loc q) 0, (π_loc q) 1] : LegVec3) ∈ V_z0 :=
        hbox_in_Vz0 (z 0) (π_loc q) hτ_abs (Metric.ball_subset_ball hr_box_le_r₁ hp_ball)
      have hz_eta : (![z 0, (π_loc q) 0, (π_loc q) 1] : LegVec3) = z := by
        ext i; fin_cases i <;> rfl
      rw [hz_eta] at hz_V
      have hΨ_z : Ψ_orb z = q := by
        apply toLeg3.injective
        exact hright_inv0 (toLeg3 q) hq_Vq
      have hq_eq' : q = Ψ_orb ![z 0, (π_loc q) 0, (π_loc q) 1] := by
        calc q = Ψ_orb z := hΨ_z.symm
          _ = Ψ_orb ![z 0, (π_loc q) 0, (π_loc q) 1] := by rw [hz_eta]
      exact ⟨z 0, hτ_Ioo, π_loc q, hp_ball, hq_eq', rfl⟩
    · rintro ⟨τ, hτ_Ioo, p, hp_ball, rfl, _⟩
      have hz_V : (![τ, p 0, p 1] : LegVec3) ∈ V_z0 :=
        hbox_in_Vz0 τ p (abs_lt.mpr hτ_Ioo) (Metric.ball_subset_ball hr_box_le_r₁ hp_ball)
      have hq_Vq : toLeg3 (Ψ_orb ![τ, p 0, p 1]) ∈ V_q0 := hΨ_maps0 hz_V
      have hinv_eq : Ψ_inv0 (toLeg3 (Ψ_orb ![τ, p 0, p 1])) = ![τ, p 0, p 1] :=
        hleft_inv0 _ hz_V
      have hπ_eq : π_loc (Ψ_orb ![τ, p 0, p 1]) = p := by
        dsimp only [π_loc]; rw [hinv_eq, hpr12_eq]
        ext A; fin_cases A <;> rfl
      refine ⟨hq_Vq, ?_, ?_⟩
      · rw [hinv_eq]; simpa only [Matrix.cons_val_zero] using hτ_Ioo
      · rwa [hπ_eq]
  have hΨ_in_Uslice0 : ∀ τ ∈ Ioo (-ε_θ) ε_θ,
      ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      Ψ_orb ![τ, p 0, p 1] ∈ U_slice0 ∧ π_loc (Ψ_orb ![τ, p 0, p 1]) = p := by
    intro τ hτ p hp
    have hz_V : (![τ, p 0, p 1] : LegVec3) ∈ V_z0 :=
      hbox_in_Vz0 τ p (abs_lt.mpr hτ) (Metric.ball_subset_ball hr_box_le_r₁ hp)
    have hinv_eq : Ψ_inv0 (toLeg3 (Ψ_orb ![τ, p 0, p 1])) = ![τ, p 0, p 1] := hleft_inv0 _ hz_V
    have hπ_eq : π_loc (Ψ_orb ![τ, p 0, p 1]) = p := by
      dsimp only [π_loc]; rw [hinv_eq, hpr12_eq]
      ext A; fin_cases A <;> rfl
    exact ⟨(hU_slice0_eq _).mpr ⟨τ, hτ, p, hp, rfl, hπ_eq⟩, hπ_eq⟩
  let V_θ : ℝ → Set Vec3 := fun θ => {q ∈ W | spatialFlowS1_pes Φ (-θ) q ∈ U_slice0}
  have hV_θ_open : ∀ θ : ℝ, IsOpen (V_θ θ) := fun θ => by
    have hc : ContinuousOn (spatialFlowS1_pes Φ (-θ)) W :=
      hφ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun q hq => ⟨Set.mem_univ (-θ), hq⟩
    exact hc.isOpen_inter_preimage hW_open hU_slice0_open
  let V_orb : Set Vec3 := ⋃ θ : ℝ, V_θ θ
  have hV_orb_open : IsOpen V_orb := isOpen_iUnion hV_θ_open
  have hV_orb_sub_W : V_orb ⊆ W := Set.iUnion_subset fun _ _ hq => hq.1
  have hσ_in_W : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      q₀ + p 0 • v₁ + p 1 • v₂ ∈ W :=
    fun p hp => hr₀_sub (Metric.ball_subset_ball (le_of_lt hr_box_lt_r₀) hp)
  have hV_orb_eq_img : V_orb = Ψ_orb '' {z : LegVec3 |
      ![z 1, z 2] ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box} := by
    ext q; constructor
    · intro hq
      rw [Set.mem_iUnion] at hq
      obtain ⟨θ, hq_W, hq_U⟩ := hq
      obtain ⟨τ, _, p, hp, heq_φ, _⟩ := (hU_slice0_eq _).mp hq_U
      refine ⟨![θ + τ, p 0, p 1], hp, ?_⟩
      have h1 := congr_arg (spatialFlowS1_pes Φ θ) heq_φ
      have hneg_inv : spatialFlowS1_pes Φ θ (spatialFlowS1_pes Φ (-θ) q) = q := by
        simpa only [neg_neg] using hφ_inv (-θ) q hq_W
      rw [hneg_inv] at h1
      dsimp only [Ψ_orb] at h1 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h1 ⊢
      rw [hφ_add θ τ _ (hσ_in_W p hp), h1]
    · rintro ⟨z, hz_ball, rfl⟩
      rw [Set.mem_iUnion]
      let p : TruthMines.DegenerateErgoregionKillingExtension.Vec2 := ![z 1, z 2]
      refine ⟨z 0, hφ_maps (z 0) (hσ_in_W p hz_ball), ?_⟩
      dsimp only [Ψ_orb]
      change spatialFlowS1_pes Φ (-z 0)
        (spatialFlowS1_pes Φ (z 0) (q₀ + p 0 • v₁ + p 1 • v₂)) ∈ U_slice0
      rw [hφ_inv (z 0) _ (hσ_in_W p hz_ball)]
      have h0_Ioo : (0 : ℝ) ∈ Ioo (-ε_θ) ε_θ := ⟨by linarith [hε_θ_pos], hε_θ_pos⟩
      have h0_eq : q₀ + p 0 • v₁ + p 1 • v₂ = Ψ_orb ![0, p 0, p 1] := by
        dsimp only [Ψ_orb]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        exact (hφ_zero _ (hσ_in_W p hz_ball)).symm
      rw [h0_eq]
      exact (hΨ_in_Uslice0 0 h0_Ioo p hz_ball).1
  have hq₀_in_V : q₀ ∈ V_orb := by
    rw [hV_orb_eq_img]
    refine ⟨![0, 0, 0], ?_, ?_⟩
    · change (![(0 : ℝ), 0] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈
        Metric.ball 0 r_box
      have h02 : (![(0 : ℝ), 0] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) = 0 := by
        ext A; fin_cases A <;> rfl
      rw [h02]; exact Metric.mem_ball_self hr_box_pos
    · dsimp only [Ψ_orb]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero]
      exact hφ_zero q₀ hq₀
  -- Define `π_orb` via `Classical.choose` on `V_orb` and verify chart agreement `π_orb q = π_loc (spatialFlowS1_pes Φ (-θ) q)`
  open scoped Classical in
  let π_orb : Vec3 → TruthMines.DegenerateErgoregionKillingExtension.Vec2 := fun q =>
    if h : q ∈ V_orb then
      let z := Classical.choose ((Set.ext_iff.mp hV_orb_eq_img q).mp h)
      ![z 1, z 2]
    else 0
  have hπ_orb_eval : ∀ (θ : ℝ) (p : TruthMines.DegenerateErgoregionKillingExtension.Vec2),
      p ∈ Metric.ball 0 r_box →
      Ψ_orb ![θ, p 0, p 1] ∈ V_orb ∧ π_orb (Ψ_orb ![θ, p 0, p 1]) = p := by
    intro θ p hp
    have hmem : Ψ_orb ![θ, p 0, p 1] ∈ V_orb := by
      rw [hV_orb_eq_img]
      refine ⟨![θ, p 0, p 1], ?_, rfl⟩
      change (![p 0, p 1] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈
        Metric.ball 0 r_box
      have hp_eta : (![p 0, p 1] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) = p := by
        ext A; fin_cases A <;> rfl
      rwa [hp_eta]
    refine ⟨hmem, ?_⟩
    have hπ_def : π_orb (Ψ_orb ![θ, p 0, p 1]) =
        let z := Classical.choose
          ((Set.ext_iff.mp hV_orb_eq_img (Ψ_orb ![θ, p 0, p 1])).mp hmem)
        ![z 1, z 2] := by
      dsimp only [π_orb]
      split_ifs
      rfl
    rw [hπ_def]
    have hspec := Classical.choose_spec ((Set.ext_iff.mp hV_orb_eq_img (Ψ_orb ![θ, p 0, p 1])).mp hmem)
    let z_c := Classical.choose ((Set.ext_iff.mp hV_orb_eq_img (Ψ_orb ![θ, p 0, p 1])).mp hmem)
    have hzc_eta : Ψ_orb ![z_c 0, (![z_c 1, z_c 2] :
        TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0,
        (![z_c 1, z_c 2] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 1] = Ψ_orb z_c := by
      congr 1; ext i; fin_cases i <;> rfl
    have heq_Ψ : Ψ_orb ![z_c 0, (![z_c 1, z_c 2] :
        TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0,
        (![z_c 1, z_c 2] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 1] =
        Ψ_orb ![θ, p 0, p 1] := hzc_eta.trans hspec.2
    exact hΨ_p_unique (z_c 0) θ ![z_c 1, z_c 2] p hspec.1 hp heq_Ψ
  have hπ_orb_chart : ∀ (θ : ℝ), ∀ q ∈ V_θ θ, π_orb q = π_loc (spatialFlowS1_pes Φ (-θ) q) := by
    intro θ q ⟨hq_W, hq_U⟩
    obtain ⟨τ, _, p, hp, heq_φ, hπ_eq⟩ := (hU_slice0_eq _).mp hq_U
    have hq_eq : q = Ψ_orb ![θ + τ, p 0, p 1] := by
      have h1 := congr_arg (spatialFlowS1_pes Φ θ) heq_φ
      have hneg_inv : spatialFlowS1_pes Φ θ (spatialFlowS1_pes Φ (-θ) q) = q := by
        simpa only [neg_neg] using hφ_inv (-θ) q hq_W
      rw [hneg_inv] at h1
      rw [h1]; dsimp only [Ψ_orb]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← hφ_add θ τ _ (hσ_in_W p hp)]
    rw [hπ_eq, hq_eq, (hπ_orb_eval (θ + τ) p hp).2]
  have hπ_orb_cd : ∀ A : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => π_orb q A) V_orb := by
    intro A q hq
    have hq' := hq
    rw [Set.mem_iUnion] at hq'
    obtain ⟨θ, hq_θ⟩ := hq'
    have hchart_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q' => (π_loc (spatialFlowS1_pes Φ (-θ) q')) A) (V_θ θ) := by
      have harg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (spatialFlowS1_pes Φ (-θ)) (V_θ θ) :=
        (hφ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun q' hq' => ⟨Set.mem_univ (-θ), hq'.1⟩)
      have hcomp := hπ_loc_cd.comp harg_cd fun q' hq' => hq'.2.1
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) A).contDiff).comp_contDiffOn
        hcomp
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' => π_orb q' A) q := by
      refine (hchart_cd.contDiffAt ((hV_θ_open θ).mem_nhds hq_θ)).congr_of_eventuallyEq ?_
      filter_upwards [(hV_θ_open θ).mem_nhds hq_θ] with q' hq'
      rw [hπ_orb_chart θ q' hq']
    exact hca.contDiffWithinAt
  have hπ_orb_decomp : ∀ q ∈ V_orb, ∃ θ : ℝ,
      π_orb q ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box ∧
      q = Ψ_orb ![θ, (π_orb q) 0, (π_orb q) 1] := by
    intro q hq
    have hq_img := (Set.ext_iff.mp hV_orb_eq_img q).mp hq
    obtain ⟨z, hz_ball, hq_eq⟩ := hq_img
    let p : TruthMines.DegenerateErgoregionKillingExtension.Vec2 := ![z 1, z 2]
    have hz_eta : Ψ_orb z = Ψ_orb ![z 0, p 0, p 1] := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hz_eta] at hq_eq
    have hπ_eq : π_orb q = p := by
      rw [← hq_eq]; exact (hπ_orb_eval (z 0) p hz_ball).2
    refine ⟨z 0, ?_, ?_⟩
    · rwa [hπ_eq]
    · rw [hπ_eq]; exact hq_eq.symm
  have hπ_orb_inv : ∀ q ∈ V_orb, ∀ θ : ℝ, spatialFlowS1_pes Φ θ q ∈ V_orb ∧ π_orb (spatialFlowS1_pes Φ θ q) = π_orb q := by
    intro q hq θ
    obtain ⟨θ₀, hp_ball, hq_eq⟩ := hπ_orb_decomp q hq
    let p := π_orb q
    have hφ_eq : spatialFlowS1_pes Φ θ q = Ψ_orb ![θ + θ₀, p 0, p 1] := by
      conv_lhs => rw [hq_eq]
      dsimp only [Ψ_orb, p]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← hφ_add θ θ₀ _ (hσ_in_W (π_orb q) hp_ball)]
    rw [hφ_eq]
    exact hπ_orb_eval (θ + θ₀) p hp_ball
  exact ⟨r_box, V_orb, π_orb, hr_box_pos, hσ_in_W, hV_orb_open, hq₀_in_V, hV_orb_sub_W,
    hV_orb_eq_img, fun z hz => hdet_all_r₁ z (Metric.ball_subset_ball hr_box_le_r₁ hz),
    hπ_orb_cd, hπ_orb_eval, hπ_orb_inv, hπ_orb_decomp⟩


/-- `4D` `(t, θ, y, s)` flowbox parametrization around `(0, q₀)` with transverse slice
`q₀ + y • v₁ + s • v₂`. -/
def flowboxMap4_pes (Φ : ℝ → Vec4 → Vec4) (q₀ v₁ v₂ : Vec3) (u : LegVec4) : Vec4 :=
  stationaryFlow4 (u 0) (Φ (u 1) (spacetimePoint4 0 (q₀ + u 2 • v₁ + u 3 • v₂)))

/-- Explicit `4 × 4` frame matrix `[T(x_p), Z(x_p), (0, v₁), (0, v₂)]` on the `2D` transverse slice
`x_p = spacetimePoint4 0 (q₀ + p 0 • v₁ + p 1 • v₂)`. -/
def flowboxFrame4_pes (Z : VecField4) (q₀ v₁ v₂ : Vec3)
    (p : TruthMines.DegenerateErgoregionKillingExtension.Vec2) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x_p : Vec4 := spacetimePoint4 0 (q₀ + p 0 • v₁ + p 1 • v₂)
  Matrix.of fun μ ν : Fin 4 =>
    (![toLeg4 (stationaryVec4 x_p), toLeg4 (Z x_p),
       toLeg4 (spacetimePoint4 0 v₁), toLeg4 (spacetimePoint4 0 v₂)] ν) μ

/-- `(t, θ)`-independent `4 × 4` pullback metric `G₂(y, s) = F_pᵀ * g(x_p) * F_p` on the transverse
`2D` slice. -/
def flowboxMetric2_pes (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (Z : VecField4) (q₀ v₁ v₂ : Vec3)
    (p : TruthMines.DegenerateErgoregionKillingExtension.Vec2) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x_p : Vec4 := spacetimePoint4 0 (q₀ + p 0 • v₁ + p 1 • v₂)
  let F_p := flowboxFrame4_pes Z q₀ v₁ v₂ p
  F_p.transpose * S.g x_p * F_p

/-- Orbit-area factor `ρ_sq(y, s) = (G₂ 0 1)² - G₂ 0 0 * G₂ 1 1 = W[T, Z](0, σ_slice(y, s))`. -/
def flowboxRhoSq_pes (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (Z : VecField4) (q₀ v₁ v₂ : Vec3)
    (p : TruthMines.DegenerateErgoregionKillingExtension.Vec2) : ℝ :=
  let G := flowboxMetric2_pes S Z q₀ v₁ v₂ p
  (G 0 1) ^ 2 - G 0 0 * G 1 1

/-- Optical connection 1-form `β_fl A p` (`A ∈ Fin 2`) on the `2D` transverse slice. -/
def flowboxBeta_pes (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (Z : VecField4) (q₀ v₁ v₂ : Vec3) (A : Fin 2)
    (p : TruthMines.DegenerateErgoregionKillingExtension.Vec2) : ℝ :=
  let G := flowboxMetric2_pes S Z q₀ v₁ v₂ p
  (-(G 0 0 * G 1 A.succ.succ - G 0 1 * G 0 A.succ.succ)) / flowboxRhoSq_pes S Z q₀ v₁ v₂ p

/-- `2D` Riemannian optical quotient metric `q_opt(y, s)` on the transverse slice. -/
def flowboxOptMetric2_pes (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    (Z : VecField4) (q₀ v₁ v₂ : Vec3) :
    TruthMines.DegenerateErgoregionKillingExtension.Sym2Field2 :=
  fun p =>
    let G := flowboxMetric2_pes S Z q₀ v₁ v₂ p
    let r2 := flowboxRhoSq_pes S Z q₀ v₁ v₂ p
    let b0 := flowboxBeta_pes S Z q₀ v₁ v₂ 0 p
    let b1 := flowboxBeta_pes S Z q₀ v₁ v₂ 1 p
    let b : Fin 2 → ℝ := ![b0, b1]
    Matrix.of fun A B : Fin 2 =>
      (G 0 0 * G A.succ.succ B.succ.succ - G 0 A.succ.succ * G 0 B.succ.succ) / r2 + b A * b B

/-- **Exact Optical Warped Decomposition & `dβ_fl = 0` on Any Transverse Flowbox Slice**:
relates the `4D` `(t, θ, y, s)` pullback metric to `flowboxMetric2_pes`, identifies the `3D`
pullback of `quotientMetric3_pes S` with `opticalWarpedMetric3`, establishes smoothness,
symmetry, `ρ_sq > 0`, `IsUnit (q_opt p).det`, and `pderiv2 0 (β_fl 1) = pderiv2 1 (β_fl 0)`. -/
lemma optical_pullback_from_4d_slice_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub_Ω : W ⊆ S.Ω₃)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    (hcirc : SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W))
    {q₀ : Vec3} (v₁ v₂ : Vec3) {r_box : ℝ}
    (hσ_in_W : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      q₀ + p 0 • v₁ + p 1 • v₂ ∈ W)
    (hX_pos : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (q₀ + p 0 • v₁ + p 1 • v₂)))
    (hOrb_pos : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g
        (spacetimePoint4 0 (q₀ + p 0 • v₁ + p 1 • v₂)))
    (hJ_unit : ∀ z : LegVec3,
      ![z 1, z 2] ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box →
      IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
        (fun w => toLeg3 (spatialFlowS1_pes Φ (w 0) (q₀ + w 1 • v₁ + w 2 • v₂))) z).det) :
    let B₂ := Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box
    let ρ_sq := flowboxRhoSq_pes S Z q₀ v₁ v₂
    let β_fl := flowboxBeta_pes S Z q₀ v₁ v₂
    let q_opt := flowboxOptMetric2_pes S Z q₀ v₁ v₂
    let Ψ_leg : LegVec3 → LegVec3 :=
      fun z => toLeg3 (spatialFlowS1_pes Φ (z 0) (q₀ + z 1 • v₁ + z 2 • v₂))
    ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq B₂ ∧
    (∀ A : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl A) B₂) ∧
    (∀ A B : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p A B) B₂) ∧
    (∀ p ∈ B₂, 0 < ρ_sq p) ∧
    (∀ p ∈ B₂, (q_opt p).IsSymm) ∧
    (∀ p ∈ B₂, IsUnit (q_opt p).det) ∧
    (∀ p ∈ B₂,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (β_fl 1) p =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (β_fl 0) p) ∧
    (∀ z : LegVec3, ![z 1, z 2] ∈ B₂ →
      TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
        (quotientMetric3_pes S) Ψ_leg z =
      TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3
        ρ_sq β_fl q_opt z) := by
  intro B₂ ρ_sq β_fl q_opt Ψ_leg
  let σ_slice : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → Vec3 :=
    fun p => q₀ + p 0 • v₁ + p 1 • v₂
  let x_sl : TruthMines.DegenerateErgoregionKillingExtension.Vec2 → Vec4 :=
    fun p => spacetimePoint4 0 (σ_slice p)
  have hx_sl_W : ∀ p ∈ B₂, x_sl p ∈ stationaryCylinder4 W := by
    intro p hp
    change spatialProj4 (spacetimePoint4 0 (σ_slice p)) ∈ W
    rw [spatialProj4_spacetimePoint4_e4]; exact hσ_in_W p hp
  have hW_cyl_sub : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => hW_sub_Ω hx
  have hx_sl_cd : ContDiff ℝ (⊤ : ℕ∞) x_sl := by
    have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) σ_slice :=
      (contDiff_const.add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).smul
          contDiff_const)).add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).smul
          contDiff_const)
    exact contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk hσ_cd)
  let G₂ := flowboxMetric2_pes S Z q₀ v₁ v₂
  -- Smoothness and symmetry of `G₂`, `ρ_sq`, `β_fl`, `q_opt` on `B₂`
  have hF_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => flowboxFrame4_pes Z q₀ v₁ v₂ p μ ν) B₂ := by
    intro μ ν
    unfold flowboxFrame4_pes
    simp only [Matrix.of_apply]
    fin_cases ν
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact contDiffOn_const
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff).comp_contDiffOn
        (hFlow.smooth_Z.comp hx_sl_cd.contDiffOn hx_sl_W))
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact contDiffOn_const
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact contDiffOn_const
  have hG₂_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => G₂ p a b) B₂ := by
    intro a b
    have hfn : (fun p => G₂ p a b) = fun p =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          flowboxFrame4_pes Z q₀ v₁ v₂ p μ a *
            S.g (x_sl p) μ ν *
            flowboxFrame4_pes Z q₀ v₁ v₂ p ν b := by
      funext p
      change ((flowboxFrame4_pes Z q₀ v₁ v₂ p).transpose * S.g (x_sl p) *
        flowboxFrame4_pes Z q₀ v₁ v₂ p) a b = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hfn]
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => S.g (x_sl p) μ ν) B₂ :=
      ((S.horizon_data.vacuum.smooth μ ν).mono hW_cyl_sub).comp hx_sl_cd.contDiffOn hx_sl_W
    exact ((hF_cd μ a).mul hg_cd).mul (hF_cd ν b)
  have hG₂_symm : ∀ p ∈ B₂, (G₂ p).IsSymm := by
    intro p hp
    ext a b
    have hgs := (S.horizon_data.vacuum.lorentzian _ (hW_cyl_sub (hx_sl_W p hp))).isSymm
    have hgs_entry : ∀ μ ν : Fin 4, S.g (x_sl p) μ ν = S.g (x_sl p) ν μ := fun μ ν => by
      have := congr_fun (congr_fun hgs ν) μ
      simpa only [Matrix.transpose_apply] using this
    dsimp only [G₂, flowboxMetric2_pes]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hgs_entry 1 0, hgs_entry 2 0, hgs_entry 3 0,
      hgs_entry 2 1, hgs_entry 3 1, hgs_entry 3 2]
    ring
  have hρ_eq_orb : ∀ p : TruthMines.DegenerateErgoregionKillingExtension.Vec2,
      ρ_sq p = orbitAreaInvariant4 stationaryVec4 Z S.g (x_sl p) := by
    intro p
    have hG01 : G₂ p 0 1 = bilinForm4 (S.g (x_sl p)) (stationaryVec4 (x_sl p)) (Z (x_sl p)) := by
      change ((flowboxFrame4_pes Z q₀ v₁ v₂ p).transpose * S.g (x_sl p) *
        flowboxFrame4_pes Z q₀ v₁ v₂ p) 0 1 = _
      unfold flowboxFrame4_pes bilinForm4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, toLeg4_apply, Fin.sum_univ_four]
      ring
    have hG00 : G₂ p 0 0 = killingNorm4 stationaryVec4 S.g (x_sl p) := by
      change ((flowboxFrame4_pes Z q₀ v₁ v₂ p).transpose * S.g (x_sl p) *
        flowboxFrame4_pes Z q₀ v₁ v₂ p) 0 0 = _
      unfold flowboxFrame4_pes killingNorm4 quadForm4 bilinForm4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, toLeg4_apply, Fin.sum_univ_four]
      ring
    have hG11 : G₂ p 1 1 = killingNorm4 Z S.g (x_sl p) := by
      change ((flowboxFrame4_pes Z q₀ v₁ v₂ p).transpose * S.g (x_sl p) *
        flowboxFrame4_pes Z q₀ v₁ v₂ p) 1 1 = _
      unfold flowboxFrame4_pes killingNorm4 quadForm4 bilinForm4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, toLeg4_apply, Fin.sum_univ_four]
      ring
    change (G₂ p 0 1) ^ 2 - G₂ p 0 0 * G₂ p 1 1 = _
    rw [hG01, hG00, hG11]; rfl
  have hρ_pos_B₂ : ∀ p ∈ B₂, 0 < ρ_sq p := by
    intro p hp; rw [hρ_eq_orb]; exact hOrb_pos p hp
  have hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq B₂ :=
    ((hG₂_cd 0 1).pow 2).sub ((hG₂_cd 0 0).mul (hG₂_cd 1 1))
  have hβ_cd : ∀ A : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl A) B₂ := by
    intro A
    dsimp only [β_fl, flowboxBeta_pes]
    exact ((((hG₂_cd 0 0).mul (hG₂_cd 1 A.succ.succ)).sub
      ((hG₂_cd 0 1).mul (hG₂_cd 0 A.succ.succ))).neg).div hρ_cd fun p hp => (hρ_pos_B₂ p hp).ne'
  have hq_cd : ∀ A B : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p A B) B₂ := by
    intro A B
    have hfn : (fun p => q_opt p A B) = fun p =>
        (G₂ p 0 0 * G₂ p A.succ.succ B.succ.succ - G₂ p 0 A.succ.succ * G₂ p 0 B.succ.succ) /
          ρ_sq p + β_fl A p * β_fl B p := by
      funext p
      dsimp only [q_opt, flowboxOptMetric2_pes, G₂, ρ_sq, β_fl]
      simp only [Matrix.of_apply]
      fin_cases A <;> fin_cases B <;> rfl
    rw [hfn]
    exact ((((hG₂_cd 0 0).mul (hG₂_cd A.succ.succ B.succ.succ)).sub
      ((hG₂_cd 0 A.succ.succ).mul (hG₂_cd 0 B.succ.succ))).div hρ_cd
        fun p hp => (hρ_pos_B₂ p hp).ne').add ((hβ_cd A).mul (hβ_cd B))
  have hq_symm : ∀ p ∈ B₂, (q_opt p).IsSymm := by
    intro p hp
    have hGs := hG₂_symm p hp
    have hGe : ∀ a b : Fin 4, G₂ p a b = G₂ p b a := fun a b => by
      have := congr_fun (congr_fun hGs b) a
      simpa only [Matrix.transpose_apply] using this
    ext A B
    dsimp only [q_opt, flowboxOptMetric2_pes]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    fin_cases A <;> fin_cases B
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (G₂ p 0 0 * G₂ p 3 2 - G₂ p 0 3 * G₂ p 0 2) / ρ_sq p + β_fl 1 p * β_fl 0 p =
        (G₂ p 0 0 * G₂ p 2 3 - G₂ p 0 2 * G₂ p 0 3) / ρ_sq p + β_fl 0 p * β_fl 1 p
      rw [hGe 3 2]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      change (G₂ p 0 0 * G₂ p 2 3 - G₂ p 0 2 * G₂ p 0 3) / ρ_sq p + β_fl 0 p * β_fl 1 p =
        (G₂ p 0 0 * G₂ p 3 2 - G₂ p 0 3 * G₂ p 0 2) / ρ_sq p + β_fl 1 p * β_fl 0 p
      rw [hGe 3 2]; ring
    · rfl
  -- Relate `flowboxMap4_pes` pullback `G₄` on `U₄ := {u | ![u 2, u 3] ∈ B₂}` to `G₂ ![u 2, u 3]`
  let pr23 : LegVec4 →L[ℝ] TruthMines.DegenerateErgoregionKillingExtension.Vec2 :=
    ContinuousLinearMap.pi fun A : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) A.succ.succ
  have hpr23_eq : ∀ u : LegVec4, pr23 u = ![u 2, u 3] := by
    intro u; ext A; fin_cases A <;> rfl
  let U₄ : Set LegVec4 := pr23 ⁻¹' B₂
  have hU₄_open : IsOpen U₄ := Metric.isOpen_ball.preimage pr23.continuous
  let Φ₄ : LegVec4 → Vec4 := flowboxMap4_pes Φ q₀ v₁ v₂
  have hΦ₄_maps : MapsTo Φ₄ U₄ (stationaryCylinder4 W) := by
    intro u hu
    have hx_u : x_sl (pr23 u) ∈ stationaryCylinder4 W := hx_sl_W (pr23 u) hu
    have hΦ_u : Φ (u 1) (x_sl (pr23 u)) ∈ stationaryCylinder4 W := hFlow.flow_maps (u 1) hx_u
    dsimp only [Φ₄, flowboxMap4_pes]
    have hpr_sl : spacetimePoint4 0 (q₀ + u 2 • v₁ + u 3 • v₂) = x_sl (pr23 u) := by
      dsimp only [x_sl, σ_slice]; rw [hpr23_eq]; rfl
    rw [hpr_sl]
    change spatialProj4 (stationaryFlow4 (u 0) (Φ (u 1) (x_sl (pr23 u)))) ∈ W
    have hsp : spatialProj4 (stationaryFlow4 (u 0) (Φ (u 1) (x_sl (pr23 u)))) =
        spatialProj4 (Φ (u 1) (x_sl (pr23 u))) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ (u 1) (x_sl (pr23 u))),
        stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
    rw [hsp]; exact hΦ_u
  have hst_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => stationaryFlow4 p.1 p.2) := by
    have hfn : (fun p : ℝ × Vec4 => stationaryFlow4 p.1 p.2) =
        fun p => spacetimePoint4 (p.2 0 + p.1) (spatialProj4 p.2) := by
      funext p
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 p.2, stationaryFlow4_spacetimePoint4_e4]
    rw [hfn]
    exact contDiff_spacetimePoint4_e4.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd).add
        contDiff_fst).prodMk (contDiff_spatialProj4_e4.comp contDiff_snd))
  have hΦ₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ₄ U₄ := by
    have harg1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : LegVec4 => (u 1, x_sl (pr23 u))) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff).prodMk
        (hx_sl_cd.comp pr23.contDiff)
    have hΦ1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : LegVec4 => Φ (u 1) (x_sl (pr23 u))) U₄ :=
      hFlow.smooth_flow.comp harg1.contDiffOn fun u hu => ⟨Set.mem_univ _, hx_sl_W (pr23 u) hu⟩
    have hcomp := hst_cd.comp_contDiffOn
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffOn).prodMk
        hΦ1_cd)
    refine hcomp.congr fun u _ => ?_
    dsimp only [Φ₄, flowboxMap4_pes, x_sl, σ_slice, Function.comp_apply]; rw [hpr23_eq]; rfl
  -- Directional derivative helper on `U₄`
  have hcurve_pd4 : ∀ (u : LegVec4) (_ : u ∈ U₄) (μ ν : Fin 4) (c : ℝ),
      HasDerivAt (fun t : ℝ =>
        toLeg4 (Φ₄ (u + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν)) μ) c 0 →
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν
        (fun w => (toLeg4 ∘ Φ₄) w μ) u = c := by
    intro u hu μ ν c hcd
    have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hcoord_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (toLeg4 ∘ Φ₄) w μ) U₄ :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
        toLeg4.contDiff)).comp_contDiffOn hΦ₄_cd
    have hdiff : DifferentiableAt ℝ (fun w => (toLeg4 ∘ Φ₄) w μ) u :=
      ((hcoord_cd.contDiffAt (hU₄_open.mem_nhds hu)).of_le h1_le_top).differentiableAt one_ne_zero
    have hray : HasDerivAt
        (fun t : ℝ => u + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν)
        (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν) 0 := by
      have h1 : HasDerivAt
          (fun t : ℝ => t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν)
          ((1 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν)
      rw [one_smul] at h1
      have h2 := (hasDerivAt_const (0 : ℝ) u).fun_add h1
      rw [zero_add] at h2
      exact h2
    have h0_eq : u + (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν = u := by
      simp only [zero_smul, add_zero]
    have hf' : HasFDerivAt (fun w => (toLeg4 ∘ Φ₄) w μ)
        (fderiv ℝ (fun w => (toLeg4 ∘ Φ₄) w μ) u)
        (u + (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν) := by
      rw [h0_eq]; exact hdiff.hasFDerivAt
    have hcomp_d : HasDerivAt
        ((fun w => (toLeg4 ∘ Φ₄) w μ) ∘
          fun t : ℝ => u + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν)
        (fderiv ℝ (fun w => (toLeg4 ∘ Φ₄) w μ) u
          (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 ν)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hf' hray
    exact hcomp_d.unique hcd
  have hd0_all : ∀ u ∈ U₄,
      (TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u).mulVec
        (fun a : Fin 4 => if a = 0 then 1 else 0) =
      toLeg4 (stationaryVec4 (Φ₄ u)) := by
    intro u hu
    ext μ
    unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Matrix.mulVec dotProduct
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    apply hcurve_pd4 u hu μ 0
    let y_u : Vec4 := Φ (u 1) (spacetimePoint4 0 (q₀ + u 2 • v₁ + u 3 • v₂))
    have hfn : (fun t : ℝ =>
        toLeg4 (Φ₄ (u + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0)) μ) =
        fun t => (spacetimePoint4 (y_u 0 + (u 0 + t)) (spatialProj4 y_u)) μ := by
      funext t
      have hu_t : u + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 0 =
          ![u 0 + t, u 1, u 2, u 3] := by
        ext k; fin_cases k <;>
          simp only [TruthMines.DegenerateErgoregionKillingExtension.basisVec4,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      rw [hu_t]
      change toLeg4 (stationaryFlow4 (u 0 + t) y_u) μ = _
      rw [toLeg4_apply]
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 y_u, stationaryFlow4_spacetimePoint4_e4]
    rw [hfn]
    cases μ using Fin.cases with
    | zero =>
      have hfn0 : (fun t : ℝ => (spacetimePoint4 (y_u 0 + (u 0 + t)) (spatialProj4 y_u)) 0) =
          fun t => (y_u 0 + u 0) + t := by
        funext t; rw [spacetimePoint4_zero_coord_e4]; ring
      rw [hfn0]
      have hst0 : toLeg4 (stationaryVec4 (Φ₄ u)) 0 = 1 := by
        unfold stationaryVec4; simp only [toLeg4_apply, basisVec4_coord_ite, ↓reduceIte]
      rw [hst0]
      have hadd := (hasDerivAt_const (0 : ℝ) (y_u 0 + u 0)).fun_add (hasDerivAt_id' (0 : ℝ))
      rw [zero_add] at hadd
      exact hadd
    | succ i =>
      have hfni : (fun t : ℝ => (spacetimePoint4 (y_u 0 + (u 0 + t)) (spatialProj4 y_u)) i.succ) =
          fun _ => (spatialProj4 y_u) i := by
        funext t; exact spacetimePoint4_succ_coord_e4 _ _ i
      rw [hfni]
      have hsti : toLeg4 (stationaryVec4 (Φ₄ u)) i.succ = 0 := by
        unfold stationaryVec4
        simp only [toLeg4_apply, basisVec4_coord_ite, Fin.succ_ne_zero, ↓reduceIte]
      rw [hsti]
      exact hasDerivAt_const (0 : ℝ) _
  have hd1_all : ∀ u ∈ U₄,
      (TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u).mulVec
        (fun a : Fin 4 => if a = 1 then 1 else 0) =
      toLeg4 (Z (Φ₄ u)) := by
    intro u hu
    ext μ
    unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Matrix.mulVec dotProduct
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    apply hcurve_pd4 u hu μ 1
    let x_u : Vec4 := spacetimePoint4 0 (q₀ + u 2 • v₁ + u 3 • v₂)
    have hx_u_W : x_u ∈ stationaryCylinder4 W := by
      have hpr_sl : x_u = x_sl (pr23 u) := by
        dsimp only [x_u, x_sl, σ_slice]; rw [hpr23_eq]; rfl
      rw [hpr_sl]; exact hx_sl_W (pr23 u) hu
    let x_st : Vec4 := stationaryFlow4 (u 0) x_u
    have hx_st_W : x_st ∈ stationaryCylinder4 W := by
      dsimp only [x_st, x_u]
      rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
      change spatialProj4 (spacetimePoint4 (u 0) _) ∈ W
      rw [spatialProj4_spacetimePoint4_e4]
      exact hx_u_W
    have hfn : (fun t : ℝ =>
        toLeg4 (Φ₄ (u + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1)) μ) =
        fun t => Φ (u 1 + t) x_st μ := by
      funext t
      have hu_t : u + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 1 =
          ![u 0, u 1 + t, u 2, u 3] := by
        ext k; fin_cases k <;>
          simp only [TruthMines.DegenerateErgoregionKillingExtension.basisVec4,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      rw [hu_t]
      dsimp only [Φ₄, flowboxMap4_pes, x_st, x_u]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, toLeg4_apply]
      rw [hFlow.flow_stationary (u 1 + t) (u 0) x_u hx_u_W]
    rw [hfn]
    have hderiv_vec := hasDerivAt_statPeriodicFlow4 hFlow hx_st_W (u 1)
    have hderiv_μ : HasDerivAt (fun τ : ℝ => Φ τ x_st μ) (Z (Φ (u 1) x_st) μ) (u 1) :=
      (vec4_hasDerivAt_iff_coords.mp hderiv_vec) μ
    have hlin : HasDerivAt (fun t : ℝ => u 1 + t) 1 0 := by
      have hadd := (hasDerivAt_const (0 : ℝ) (u 1)).fun_add (hasDerivAt_id' (0 : ℝ))
      rw [zero_add] at hadd
      exact hadd
    have h0_add : u 1 + (0 : ℝ) = u 1 := add_zero (u 1)
    have hderiv_at0 : HasDerivAt (fun τ : ℝ => Φ τ x_st μ) (Z (Φ (u 1) x_st) μ) (u 1 + 0) := by
      rwa [h0_add]
    have hc := HasDerivAt.comp (h := fun t : ℝ => u 1 + t) (0 : ℝ) hderiv_at0 hlin
    rw [mul_one] at hc
    have hΦ_eq : Φ (u 1) x_st = Φ₄ u := by
      dsimp only [x_st, Φ₄, flowboxMap4_pes, x_u]
      exact hFlow.flow_stationary (u 1) (u 0) _ hx_u_W
    rw [hΦ_eq] at hc
    exact hc
  -- Compute `jacobianMat4 (toLeg4 ∘ Φ₄) ![0, 0, p 0, p 1] = flowboxFrame4_pes Z q₀ v₁ v₂ p`
  have hjac_base : ∀ p ∈ B₂,
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄)
        ![0, 0, p 0, p 1] =
      flowboxFrame4_pes Z q₀ v₁ v₂ p := by
    intro p hp
    let u_p : LegVec4 := ![0, 0, p 0, p 1]
    have hu_p : u_p ∈ U₄ := by
      change pr23 u_p ∈ B₂
      have hpr_p : pr23 u_p = p := by ext A; fin_cases A <;> rfl
      rwa [hpr_p]
    have hΦ_up : Φ₄ u_p = x_sl p := by
      change stationaryFlow4 0 (Φ 0 (x_sl p)) = x_sl p
      rw [hFlow.flow_zero _ (hx_sl_W p hp)]
      dsimp only [x_sl]
      rw [stationaryFlow4_spacetimePoint4_e4, add_zero]
    ext μ ν
    fin_cases ν
    · have h0 := congr_fun (hd0_all u_p hu_p) μ
      unfold Matrix.mulVec dotProduct at h0
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 at h0 ⊢
      simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Fin.zero_eta] at h0 ⊢
      rw [h0, hΦ_up]
      unfold flowboxFrame4_pes; simp only [Matrix.of_apply, Matrix.cons_val_zero]; rfl
    · have h1 := congr_fun (hd1_all u_p hu_p) μ
      unfold Matrix.mulVec dotProduct at h1
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 at h1 ⊢
      simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Fin.mk_one] at h1 ⊢
      rw [h1, hΦ_up]
      unfold flowboxFrame4_pes
      simp only [Matrix.of_apply, Matrix.cons_val_one]; rfl
    · unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 flowboxFrame4_pes
      simp only [Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      apply hcurve_pd4 u_p hu_p μ 2
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
      have hev : (fun t : ℝ =>
          toLeg4 (Φ₄ (u_p + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2)) μ)
          =ᶠ[𝓝 (0 : ℝ)] fun t => (x_sl p) μ + t * (spacetimePoint4 0 v₁) μ := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
        have ht_norm : ‖t‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ht
        have hp_t : (![p 0 + t, p 1] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ := by
          apply hδ_sub
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ_pos]
          intro A; fin_cases A
          · simpa only [Fin.zero_eta, Pi.sub_apply, Matrix.cons_val_zero, add_sub_cancel_left]
              using ht_norm
          · simpa only [Fin.mk_one, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              sub_self, norm_zero] using hδ_pos
        have hu_t : u_p + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 2 =
            ![0, 0, p 0 + t, p 1] := by
          ext k; fin_cases k <;>
            simp only [u_p, TruthMines.DegenerateErgoregionKillingExtension.basisVec4,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
              Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        rw [hu_t]
        dsimp only [Φ₄, flowboxMap4_pes]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        have hx_pt_W : spacetimePoint4 0 (q₀ + (p 0 + t) • v₁ + p 1 • v₂) ∈
            stationaryCylinder4 W := hx_sl_W ![p 0 + t, p 1] hp_t
        rw [hFlow.flow_zero _ hx_pt_W, stationaryFlow4_spacetimePoint4_e4, add_zero]
        cases μ using Fin.cases with
        | zero =>
          simp only [toLeg4_apply, x_sl, spacetimePoint4_zero_coord_e4, mul_zero, add_zero]
        | succ i =>
          simp only [toLeg4_apply, x_sl, σ_slice, spacetimePoint4_succ_coord_e4,
            WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun t : ℝ => (x_sl p) μ + t * (spacetimePoint4 0 v₁) μ)
          (0 + 1 * (spacetimePoint4 0 v₁) μ) 0 :=
        (hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const _)
      rw [zero_add, one_mul] at hd1; exact hd1
    · unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 flowboxFrame4_pes
      simp only [Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val]
      apply hcurve_pd4 u_p hu_p μ 3
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
      have hev : (fun t : ℝ =>
          toLeg4 (Φ₄ (u_p + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3)) μ)
          =ᶠ[𝓝 (0 : ℝ)] fun t => (x_sl p) μ + t * (spacetimePoint4 0 v₂) μ := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
        have ht_norm : ‖t‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ht
        have hp_t : (![p 0, p 1 + t] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ := by
          apply hδ_sub
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ_pos]
          intro A; fin_cases A
          · simpa only [Fin.zero_eta, Pi.sub_apply, Matrix.cons_val_zero,
              sub_self, norm_zero] using hδ_pos
          · simpa only [Fin.mk_one, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
              add_sub_cancel_left] using ht_norm
        have hu_t : u_p + t • TruthMines.DegenerateErgoregionKillingExtension.basisVec4 3 =
            ![0, 0, p 0, p 1 + t] := by
          ext k; fin_cases k <;>
            simp only [u_p, TruthMines.DegenerateErgoregionKillingExtension.basisVec4,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
              Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        rw [hu_t]
        dsimp only [Φ₄, flowboxMap4_pes]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        have hx_pt_W : spacetimePoint4 0 (q₀ + p 0 • v₁ + (p 1 + t) • v₂) ∈
            stationaryCylinder4 W := hx_sl_W ![p 0, p 1 + t] hp_t
        rw [hFlow.flow_zero _ hx_pt_W, stationaryFlow4_spacetimePoint4_e4, add_zero]
        cases μ using Fin.cases with
        | zero =>
          simp only [toLeg4_apply, x_sl, spacetimePoint4_zero_coord_e4, mul_zero, add_zero]
        | succ i =>
          simp only [toLeg4_apply, x_sl, σ_slice, spacetimePoint4_succ_coord_e4,
            WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hd1 : HasDerivAt (fun t : ℝ => (x_sl p) μ + t * (spacetimePoint4 0 v₂) μ)
          (0 + 1 * (spacetimePoint4 0 v₂) μ) 0 :=
        (hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const _)
      rw [zero_add, one_mul] at hd1; exact hd1
  -- Show `(t, θ)`-independence `G₄ u = G₂ ![u 2, u 3]` for all `u ∈ U₄`
  have hG₄_eq_G₂ : ∀ u ∈ U₄,
      TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        (toLeg4 ∘ Φ₄) (toLegMetric4 S.g) u =
      G₂ ![u 2, u 3] := by
    intro u hu
    let p : TruthMines.DegenerateErgoregionKillingExtension.Vec2 := ![u 2, u 3]
    have hp : p ∈ B₂ := hu
    let t₀ : ℝ := u 0
    let θ₀ : ℝ := u 1
    let u_base : LegVec4 := ![0, 0, p 0, p 1]
    have hu_base : u_base ∈ U₄ := hp
    have hΦ_base : Φ₄ u_base = x_sl p := by
      change stationaryFlow4 0 (Φ 0 (x_sl p)) = x_sl p
      rw [hFlow.flow_zero _ (hx_sl_W p hp)]
      dsimp only [x_sl]
      rw [stationaryFlow4_spacetimePoint4_e4, add_zero]
    let I_vec : Vec4 → Vec4 := fun x => stationaryFlow4 t₀ (Φ θ₀ x)
    let I_leg : LegVec4 → LegVec4 := toLeg4 ∘ I_vec ∘ toLeg4.symm
    let τ_u : LegVec4 → LegVec4 := fun w => ![w 0 - t₀, w 1 - θ₀, w 2, w 3]
    have hτ_at_u : τ_u u = u_base := by
      ext k; fin_cases k <;> dsimp only [τ_u, u_base, p, t₀, θ₀]
      · exact sub_self (u 0)
      · exact sub_self (u 1)
      · rfl
      · rfl
    have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ_u := by
      refine contDiff_pi.mpr fun k => ?_
      fin_cases k
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff).sub
          contDiff_const
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff).sub
          contDiff_const
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff
    have hjac_τ : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 τ_u u = 1 := by
      ext a b
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      simp only [Matrix.of_apply, Matrix.one_apply]
      let pr4 (k : Fin 4) : LegVec4 →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k
      fin_cases a
      · have hd0 := ((pr4 0).hasFDerivAt (x := u)).fun_sub (hasFDerivAt_const t₀ u)
        rw [sub_zero] at hd0
        change fderiv ℝ (fun i : LegVec4 => (pr4 0) i - t₀) u _ = _
        rw [hd0.fderiv]; fin_cases b <;> rfl
      · have hd1 := ((pr4 1).hasFDerivAt (x := u)).fun_sub (hasFDerivAt_const θ₀ u)
        rw [sub_zero] at hd1
        change fderiv ℝ (fun i : LegVec4 => (pr4 1) i - θ₀) u _ = _
        rw [hd1.fderiv]; fin_cases b <;> rfl
      · have hd2 := (pr4 2).hasFDerivAt (x := u)
        change fderiv ℝ (pr4 2) u _ = _
        rw [hd2.fderiv]; fin_cases b <;> rfl
      · have hd3 := (pr4 3).hasFDerivAt (x := u)
        change fderiv ℝ (pr4 3) u _ = _
        rw [hd3.fderiv]; fin_cases b <;> rfl
    let G_mid4 : LegVec4 → LegVec4 := (toLeg4 ∘ Φ₄) ∘ τ_u
    have hΨ4_d_base : DifferentiableAt ℝ (toLeg4 ∘ Φ₄) (τ_u u) := by
      rw [hτ_at_u]
      exact ((toLeg4.contDiff.comp_contDiffOn hΦ₄_cd).contDiffAt
        (hU₄_open.mem_nhds hu_base) |>.of_le h1_le_top).differentiableAt one_ne_zero
    have hτ_diff : Differentiable ℝ τ_u := (hτ_cd.of_le h1_le_top).differentiable one_ne_zero
    have hG_mid4_d : DifferentiableAt ℝ G_mid4 u :=
      hΨ4_d_base.comp u (hτ_diff u)
    have hU_W_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4_e4 hW_open
    have hI_vec_cd : ContDiffOn ℝ (⊤ : ℕ∞) I_vec (stationaryCylinder4 W) :=
      hst_cd.comp_contDiffOn (contDiffOn_const.prodMk
        (hFlow.smooth_flow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun y hy => ⟨Set.mem_univ θ₀, hy⟩))
    have hI_leg_cd : ContDiffOn ℝ (⊤ : ℕ∞) I_leg (toLeg4.symm ⁻¹' stationaryCylinder4 W) :=
      toLeg4.contDiff.comp_contDiffOn (hI_vec_cd.comp toLeg4.symm.contDiff.contDiffOn fun _ hy => hy)
    have hG_mid4_mem : G_mid4 u ∈ toLeg4.symm ⁻¹' stationaryCylinder4 W := by
      change toLeg4.symm (toLeg4 (Φ₄ (τ_u u))) ∈ stationaryCylinder4 W
      rw [toLeg4.symm_apply_apply, hτ_at_u, hΦ_base]
      exact hx_sl_W p hp
    have hI_leg_d : DifferentiableAt ℝ I_leg (G_mid4 u) :=
      ((hI_leg_cd.contDiffAt ((hU_W_open.preimage toLeg4.symm.continuous).mem_nhds hG_mid4_mem)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hjac_comp : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u =
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 I_leg (toLeg4 (x_sl p)) *
          flowboxFrame4_pes Z q₀ v₁ v₂ p := by
      have hmid_jac : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 G_mid4 u =
          flowboxFrame4_pes Z q₀ v₁ v₂ p := by
        have h1 : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 G_mid4 u =
            TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) (τ_u u) *
              TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 τ_u u := by
          ext μ ν
          have hcoord_d : DifferentiableAt ℝ (fun y => (toLeg4 ∘ Φ₄) y μ) (τ_u u) :=
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt).comp
              (τ_u u) hΨ4_d_base)
          have hc := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_vec4
            hcoord_d (hτ_diff u) ν
          unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 at hc ⊢
          simp only [Matrix.mul_apply, Matrix.of_apply] at hc ⊢
          exact hc
        rw [h1, hjac_τ, Matrix.mul_one, hτ_at_u, hjac_base p hp]
      have h2 : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u =
          TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 I_leg (G_mid4 u) *
            TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 G_mid4 u := by
        ext μ ν
        have hI_μ_d : DifferentiableAt ℝ (fun y => I_leg y μ) (G_mid4 u) :=
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt).comp
            (G_mid4 u) hI_leg_d)
        have hc := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_vec4
          hI_μ_d hG_mid4_d ν
        have hev : (fun w : LegVec4 => I_leg (G_mid4 w) μ) =ᶠ[𝓝 u]
            fun w => (toLeg4 ∘ Φ₄) w μ := by
          filter_upwards [hU₄_open.mem_nhds hu] with w hw
          dsimp only [I_leg, I_vec, G_mid4, τ_u, Φ₄, flowboxMap4_pes, Function.comp]
          rw [toLeg4.symm_apply_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
          have hxw_W : spacetimePoint4 0 (q₀ + w 2 • v₁ + w 3 • v₂) ∈ stationaryCylinder4 W :=
            hx_sl_W ![w 2, w 3] hw
          rw [hFlow.flow_stationary θ₀ (w 0 - t₀) _ (hFlow.flow_maps (w 1 - θ₀) hxw_W),
            ← hFlow.flow_add θ₀ (w 1 - θ₀) _ hxw_W, add_sub_cancel]
          conv_lhs =>
            rw [← spacetimePoint4_spatialProj4_e4 (Φ (w 1) _),
              stationaryFlow4_spacetimePoint4_e4, stationaryFlow4_spacetimePoint4_e4]
          conv_rhs =>
            rw [← spacetimePoint4_spatialProj4_e4 (Φ (w 1) _),
              stationaryFlow4_spacetimePoint4_e4]
          have ht_add : (Φ (w 1) (spacetimePoint4 0 (q₀ + w 2 • v₁ + w 3 • v₂))) 0 + (w 0 - t₀) + t₀ =
              (Φ (w 1) (spacetimePoint4 0 (q₀ + w 2 • v₁ + w 3 • v₂))) 0 + w 0 := by ring
          rw [ht_add]
        rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq hev] at hc
        unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 at hc ⊢
        simp only [Matrix.mul_apply, Matrix.of_apply] at hc ⊢
        exact hc
      have hG_mid_eq : G_mid4 u = toLeg4 (x_sl p) := by
        dsimp only [G_mid4, Function.comp]; rw [hτ_at_u, hΦ_base]
      rw [h2, hmid_jac, hG_mid_eq]
    -- `I_leg` is an isometry of `toLegMetric4 S.g` at `toLeg4 (x_sl p)`
    have hI_jac_eq : TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 I_leg
        (toLeg4 (x_sl p)) =
        jacobianMat4 (Φ θ₀) (x_sl p) := by
      have hΦ_d0 : DifferentiableAt ℝ (Φ θ₀) (x_sl p) :=
        (((hFlow.smooth_flow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun y hy => ⟨Set.mem_univ θ₀, hy⟩).contDiffAt
          (hU_W_open.mem_nhds (hx_sl_W p hp))).of_le h1_le_top).differentiableAt one_ne_zero
      have hI_jac_vec : jacobianMat4 I_vec (x_sl p) = jacobianMat4 (Φ θ₀) (x_sl p) := by
        ext μ ν
        unfold jacobianMat4 pderiv4
        cases μ using Fin.cases with
        | zero =>
          have hfn : (fun x : Vec4 => I_vec x 0) = fun x => Φ θ₀ x 0 + t₀ := by
            funext x; dsimp only [I_vec]
            conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ₀ x),
              stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_zero_coord_e4]
          rw [hfn]
          have hd1 : DifferentiableAt ℝ (fun x : Vec4 => Φ θ₀ x 0) (x_sl p) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).comp (x_sl p) hΦ_d0
          rw [(hd1.hasFDerivAt.add_const t₀).fderiv]
        | succ i =>
          have hfn : (fun x : Vec4 => I_vec x i.succ) = fun x => Φ θ₀ x i.succ := by
            funext x; dsimp only [I_vec]
            conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ₀ x),
              stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_succ_coord_e4]
            rfl
          rw [hfn]
      rw [← hI_jac_vec]
      ext μ ν
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 jacobianMat4
      simp only [Matrix.of_apply]
      exact leg_pderiv4_comp ν (fun x => I_vec x μ) (x_sl p)
    have hg_sm_W : ∀ μ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) (stationaryCylinder4 W) :=
      fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hW_cyl_sub
    have hg_lor_W : IsLorentzianMetric4 S.g (stationaryCylinder4 W) :=
      fun x hx => S.horizon_data.vacuum.lorentzian x (hW_cyl_sub hx)
    have hΦ_iso := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4
      hW_open hg_sm_W hg_lor_W hFlow θ₀ (x_sl p) (hx_sl_W p hp)
    unfold pullbackSym2_4 at hΦ_iso
    have hg_Φu : toLegMetric4 S.g (toLeg4 (Φ₄ u)) = S.g (Φ θ₀ (x_sl p)) := by
      unfold toLegMetric4
      rw [toLeg4.symm_apply_apply]
      have hΦ4_eq : Φ₄ u = stationaryFlow4 t₀ (Φ θ₀ (x_sl p)) := by
        dsimp only [Φ₄, flowboxMap4_pes, t₀, θ₀, x_sl, σ_slice, p]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hΦ4_eq]
      have hΦ_mem_Ω : spatialProj4 (Φ θ₀ (x_sl p)) ∈ S.Ω₃ :=
        hW_sub_Ω (hFlow.flow_maps θ₀ (hx_sl_W p hp))
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ₀ (x_sl p)),
        stationaryFlow4_spacetimePoint4_e4]
      conv_rhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ₀ (x_sl p))]
      rw [(S.g_spacetimePoint4_eq hΦ_mem_Ω ((Φ θ₀ (x_sl p)) 0 + t₀)),
        (S.g_spacetimePoint4_eq hΦ_mem_Ω ((Φ θ₀ (x_sl p)) 0))]
    unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
    change (TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u).transpose *
        toLegMetric4 S.g (toLeg4 (Φ₄ u)) *
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u = G₂ p
    rw [hjac_comp, hg_Φu, hI_jac_eq, Matrix.transpose_mul]
    calc
      (flowboxFrame4_pes Z q₀ v₁ v₂ p).transpose * (jacobianMat4 (Φ θ₀) (x_sl p)).transpose *
          S.g (Φ θ₀ (x_sl p)) *
          (jacobianMat4 (Φ θ₀) (x_sl p) * flowboxFrame4_pes Z q₀ v₁ v₂ p)
        = (flowboxFrame4_pes Z q₀ v₁ v₂ p).transpose *
            ((jacobianMat4 (Φ θ₀) (x_sl p)).transpose * S.g (Φ θ₀ (x_sl p)) *
              jacobianMat4 (Φ θ₀) (x_sl p)) *
            flowboxFrame4_pes Z q₀ v₁ v₂ p := by
          simp only [Matrix.mul_assoc]
      _ = G₂ p := by rw [hΦ_iso]; rfl
  -- Deduce `dβ_fl = 0` on `B₂` via `papapetrou_pullback_curl_zero_pes` + `papapetrou_pullback_dBeta_eq_zero_pes`
  have hdβ_zero : ∀ p ∈ B₂,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv2 0 (β_fl 1) p =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv2 1 (β_fl 0) p := by
    intro p hp
    let u₀ : LegVec4 := ![0, 0, p 0, p 1]
    have hu₀ : u₀ ∈ U₄ := hp
    obtain ⟨hcurl_T, hcurl_Z⟩ := papapetrou_pullback_curl_zero_pes S hW_open hW_sub_Ω
      hFlow.smooth_Z hFlow.killing_Z hcirc hU₄_open hΦ₄_cd hΦ₄_maps hd0_all hd1_all hu₀
    have hev_G₄ : ∀ a b : Fin 4,
        (fun u : LegVec4 =>
          TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
            (toLeg4 ∘ Φ₄) (toLegMetric4 S.g) u a b) =ᶠ[𝓝 u₀]
        (fun u : LegVec4 => G₂ ![u 2, u 3] a b) := fun a b =>
      Filter.eventually_of_mem (hU₄_open.mem_nhds hu₀) fun u hu =>
        congr_fun (congr_fun (hG₄_eq_G₂ u hu) a) b
    have hpap_T' :
        (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            G₂ ![(![0, 0, p 0, p 1] : LegVec4) 2, (![0, 0, p 0, p 1] : LegVec4) 3] 0 (σ 0) *
            G₂ ![(![0, 0, p 0, p 1] : LegVec4) 2, (![0, 0, p 0, p 1] : LegVec4) 3] 1 (σ 1) *
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
                (fun u => G₂ ![u 2, u 3] 0 (σ 3)) ![0, 0, p 0, p 1] -
              TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
                (fun u => G₂ ![u 2, u 3] 0 (σ 2)) ![0, 0, p 0, p 1])) = 0 := by
      refine Eq.trans ?_ hcurl_T
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h0 : TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
          (toLeg4 ∘ Φ₄) (toLegMetric4 S.g) u₀ = G₂ ![u₀ 2, u₀ 3] := hG₄_eq_G₂ u₀ hu₀
      have hp1 := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq
        (hev_G₄ 0 (σ 3)) (σ 2)
      have hp2 := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq
        (hev_G₄ 0 (σ 2)) (σ 3)
      dsimp only [u₀] at h0 hp1 hp2 ⊢
      rw [← h0, ← hp1, ← hp2]
    have hpap_Z' :
        (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            G₂ ![(![0, 0, p 0, p 1] : LegVec4) 2, (![0, 0, p 0, p 1] : LegVec4) 3] 0 (σ 0) *
            G₂ ![(![0, 0, p 0, p 1] : LegVec4) 2, (![0, 0, p 0, p 1] : LegVec4) 3] 1 (σ 1) *
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 2)
                (fun u => G₂ ![u 2, u 3] 1 (σ 3)) ![0, 0, p 0, p 1] -
              TruthMines.DegenerateErgoregionKillingExtension.pderiv4 (σ 3)
                (fun u => G₂ ![u 2, u 3] 1 (σ 2)) ![0, 0, p 0, p 1])) = 0 := by
      refine Eq.trans ?_ hcurl_Z
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h0 : TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
          (toLeg4 ∘ Φ₄) (toLegMetric4 S.g) u₀ = G₂ ![u₀ 2, u₀ 3] := hG₄_eq_G₂ u₀ hu₀
      have hp1 := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq
        (hev_G₄ 1 (σ 3)) (σ 2)
      have hp2 := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq
        (hev_G₄ 1 (σ 2)) (σ 3)
      dsimp only [u₀] at h0 hp1 hp2 ⊢
      rw [← h0, ← hp1, ← hp2]
    have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    exact papapetrou_pullback_dBeta_eq_zero_pes Metric.isOpen_ball
      (fun a b => (hG₂_cd a b).of_le h1_le_top) hG₂_symm hp (hρ_pos_B₂ p hp) hpap_T' hpap_Z'
  -- Exact `3D` pullback identity `pullbackMetric3 (quotientMetric3_pes S) Ψ_leg z = opticalWarpedMetric3`
  have hpb3_eq : ∀ z : LegVec3, ![z 1, z 2] ∈ B₂ →
      TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
        (quotientMetric3_pes S) Ψ_leg z =
      TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3
        ρ_sq β_fl q_opt z := by
    intro z hz
    let p : TruthMines.DegenerateErgoregionKillingExtension.Vec2 := ![z 1, z 2]
    have hp : p ∈ B₂ := hz
    let u_z : LegVec4 := ![0, z 0, z 1, z 2]
    have hu_z : u_z ∈ U₄ := hz
    let emb34 : LegVec3 →L[ℝ] LegVec4 :=
      ContinuousLinearMap.pi fun μ : Fin 4 =>
        Fin.cases (0 : LegVec3 →L[ℝ] ℝ)
          (fun i => TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 i) μ
    have hemb34_eq : ∀ w : LegVec3, emb34 w = ![0, w 0, w 1, w 2] := by
      intro w; ext μ; fin_cases μ <;> rfl
    have hemb_z : emb34 z = u_z := hemb34_eq z
    have hΨ_col_eq : ∀ (i a : Fin 3),
        TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z i a =
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
          (toLeg4 ∘ Φ₄) u_z i.succ a.succ := by
      intro i a
      have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have hcoord4_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (toLeg4 ∘ Φ₄) u i.succ) U₄ :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).contDiff.comp
          toLeg4.contDiff)).comp_contDiffOn hΦ₄_cd
      have hcoord4_d : DifferentiableAt ℝ (fun u => (toLeg4 ∘ Φ₄) u i.succ) (emb34 z) := by
        rw [hemb_z]
        exact ((hcoord4_cd.contDiffAt (hU₄_open.mem_nhds hu_z)).of_le
          h1_le_top).differentiableAt one_ne_zero
      have hfn_eq : (fun w : LegVec3 => Ψ_leg w i) =
          fun w => (toLeg4 ∘ Φ₄) (emb34 w) i.succ := by
        funext w
        rw [hemb34_eq]
        dsimp only [Ψ_leg, spatialFlowS1_pes, Φ₄, flowboxMap4_pes, Function.comp]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        conv_rhs =>
          rw [← spacetimePoint4_spatialProj4_e4 (Φ (w 0) _),
            stationaryFlow4_spacetimePoint4_e4, toLeg4_apply,
            spacetimePoint4_succ_coord_e4]
        rfl
      have hhd : HasFDerivAt (fun w : LegVec3 => (toLeg4 ∘ Φ₄) (emb34 w) i.succ)
          ((fderiv ℝ (fun u => (toLeg4 ∘ Φ₄) u i.succ) (emb34 z)).comp emb34) z :=
        hcoord4_d.hasFDerivAt.comp z emb34.hasFDerivAt
      have hemb_basis : emb34 (TruthMines.DegenerateErgoregionKillingExtension.basisVec3 a) =
          TruthMines.DegenerateErgoregionKillingExtension.basisVec4 a.succ := by
        fin_cases a <;> (ext μ; fin_cases μ <;> rfl)
      unfold TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3
        TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4
      simp only [Matrix.of_apply]
      rw [hfn_eq, hhd.fderiv, ContinuousLinearMap.comp_apply, hemb_basis, hemb_z]
    let J₄ := TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 (toLeg4 ∘ Φ₄) u_z
    let col4 (a : Fin 4) : Vec4 := toLeg4.symm (fun μ => J₄ μ a)
    have hcol0_T : col4 0 = stationaryVec4 (Φ₄ u_z) := by
      apply toLeg4.injective
      rw [toLeg4.apply_symm_apply]
      have h0 := hd0_all u_z hu_z
      ext μ
      have h0μ := congr_fun h0 μ
      unfold Matrix.mulVec dotProduct at h0μ
      simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] using h0μ
    let q_z : Vec3 := toLeg3.symm (Ψ_leg z)
    have hqz_eq : q_z = spatialProj4 (Φ₄ u_z) := by
      dsimp only [q_z, Ψ_leg, spatialFlowS1_pes, Φ₄, flowboxMap4_pes, u_z]
      rw [toLeg3.symm_apply_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      conv_rhs =>
        rw [← spacetimePoint4_spatialProj4_e4 (Φ (z 0) _),
          stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
    have hqz_Ω : q_z ∈ S.Ω₃ := by
      rw [hqz_eq]; exact hW_sub_Ω (hΦ₄_maps hu_z)
    have hg_qz_eq : S.g (spacetimePoint4 0 q_z) = S.g (Φ₄ u_z) := by
      conv_rhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ₄ u_z)]
      rw [← hqz_eq, (S.g_spacetimePoint4_eq hqz_Ω ((Φ₄ u_z) 0))]
    have hG₄_entry : ∀ c d : Fin 4,
        bilinForm4 (S.g (spacetimePoint4 0 q_z)) (col4 c) (col4 d) = G₂ p c d := by
      intro c d
      have hGu := congr_fun (congr_fun (hG₄_eq_G₂ u_z hu_z) c) d
      have hp_uz : (![u_z 2, u_z 3] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) = p := rfl
      rw [hp_uz] at hGu
      rw [← hGu, hg_qz_eq]
      have hc1 : ∀ μ : Fin 4, (col4 c) μ = J₄ μ c := fun μ => by
        change toLeg4 (col4 c) μ = J₄ μ c; rw [toLeg4.apply_symm_apply]
      have hc2 : ∀ ν : Fin 4, (col4 d) ν = J₄ ν d := fun ν => by
        change toLeg4 (col4 d) ν = J₄ ν d; rw [toLeg4.apply_symm_apply]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
        toLegMetric4 bilinForm4
      simp only [Function.comp_apply, toLeg4.symm_apply_apply, Matrix.mul_apply,
        Matrix.transpose_apply, hc1, hc2]
      change (∑ μ : Fin 4, ∑ ν : Fin 4, S.g (Φ₄ u_z) μ ν * J₄ μ c * J₄ ν d) =
        ∑ ν : Fin 4, (∑ μ : Fin 4, J₄ μ c * S.g (Φ₄ u_z) μ ν) * J₄ ν d
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      ring
    ext a b
    have hlhs_bilin :
        TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
          (quotientMetric3_pes S) Ψ_leg z a b =
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
          (quotientMetric3_pes S (toLeg3 q_z))
          (toLeg3 (spatialProj4 (col4 a.succ)))
          (toLeg3 (spatialProj4 (col4 b.succ))) := by
      have hto_qz : toLeg3 q_z = Ψ_leg z := toLeg3.apply_symm_apply _
      rw [hto_qz]
      have hc_sp : ∀ k : Fin 3, ∀ i : Fin 3,
          toLeg3 (spatialProj4 (col4 k.succ)) i =
            TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z i k := by
        intro k i
        rw [hΨ_col_eq i k]
        change (col4 k.succ) i.succ = J₄ i.succ k.succ
        change toLeg4 (col4 k.succ) i.succ = J₄ i.succ k.succ
        rw [toLeg4.apply_symm_apply]
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hc_sp, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hlhs_bilin, quotientMetric3_pullback_eq_pes S hqz_Ω]
    have hT_const : stationaryVec4 (spacetimePoint4 0 q_z) = col4 0 := by
      rw [hcol0_T]; rfl
    have hkn_00 : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_z) = G₂ p 0 0 := by
      unfold killingNorm4; rw [hT_const]; exact hG₄_entry 0 0
    rw [hkn_00, hT_const, hG₄_entry a.succ b.succ, hG₄_entry 0 a.succ, hG₄_entry 0 b.succ]
    -- Match all 9 entries with `opticalWarpedMetric3 ρ_sq β_fl q_opt z a b`
    have hρ_ne : ρ_sq p ≠ 0 := (hρ_pos_B₂ p hp).ne'
    have hproj_z : TruthMines.DegenerateErgoregionKillingExtension.projYS3 z = p := rfl
    have hGe21 : G₂ p 2 1 = G₂ p 1 2 := by
      have := congr_fun (congr_fun (hG₂_symm p hp) 1) 2
      simpa only [Matrix.transpose_apply] using this
    have hGe31 : G₂ p 3 1 = G₂ p 1 3 := by
      have := congr_fun (congr_fun (hG₂_symm p hp) 1) 3
      simpa only [Matrix.transpose_apply] using this
    unfold TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3
    rw [hproj_z]
    have hρ_val : ρ_sq p = (G₂ p 0 1) ^ 2 - G₂ p 0 0 * G₂ p 1 1 := rfl
    have hq_entry : ∀ A B : Fin 2,
        q_opt p A B =
          (G₂ p 0 0 * G₂ p A.succ.succ B.succ.succ - G₂ p 0 A.succ.succ * G₂ p 0 B.succ.succ) /
            ρ_sq p + β_fl A p * β_fl B p := by
      intro A B; dsimp only [q_opt, flowboxOptMetric2_pes, G₂, ρ_sq, β_fl]
      fin_cases A <;> fin_cases B <;> rfl
    have hβ_entry : ∀ A : Fin 2,
        β_fl A p = (-(G₂ p 0 0 * G₂ p 1 A.succ.succ - G₂ p 0 1 * G₂ p 0 A.succ.succ)) / ρ_sq p :=
      fun _ => rfl
    have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    have hsucc12 : (1 : Fin 2).succ.succ = (3 : Fin 4) := rfl
    have hsucc02 : (0 : Fin 2).succ.succ = (2 : Fin 4) := rfl
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      (try rw [hq_entry]) <;> (try rw [hβ_entry 0]) <;> (try rw [hβ_entry 1]) <;>
      (try rw [Fin.succ_zero_eq_one]) <;> (try rw [Fin.succ_one_eq_two]) <;>
      (try rw [hsucc2]) <;> (try rw [hsucc02]) <;> (try rw [hsucc12]) <;>
      (try rw [hGe21]) <;> (try rw [hGe31]) <;>
      field_simp [hρ_ne] <;> rw [hρ_val] <;> ring
  -- Deduce `IsUnit (q_opt p).det` from `det (opticalWarpedMetric3) = -(ρ_sq p)^3 * (q_opt p).det ≠ 0`
  have hq_det_unit : ∀ p ∈ B₂, IsUnit (q_opt p).det := by
    intro p hp
    let z₀ : LegVec3 := ![0, p 0, p 1]
    have hz₀ : ![z₀ 1, z₀ 2] ∈ B₂ := by
      have hp_eta : (![z₀ 1, z₀ 2] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) = p := by
        ext A; fin_cases A <;> rfl
      rwa [hp_eta]
    have hpb_det : (TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
        (quotientMetric3_pes S) Ψ_leg z₀).det ≠ 0 := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hJ_ne : (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z₀).det ≠ 0 :=
        isUnit_iff_ne_zero.mp (hJ_unit z₀ hz₀)
      have hΨ_z0 : Ψ_leg z₀ = toLeg3 (σ_slice p) := by
        dsimp only [Ψ_leg, z₀, σ_slice]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [(periodic_spatial_flow_action_pes hW_open hFlow).2.2.2.1 _ (hσ_in_W p hp)]
      rw [hΨ_z0]
      have hlor3 := isLorentzianMatrix3_quotientMetric3_pes S
        (hW_sub_Ω (hσ_in_W p hp)) (hX_pos p hp)
      exact mul_ne_zero (mul_ne_zero hJ_ne hlor3.det_neg.ne) hJ_ne
    rw [hpb3_eq z₀ hz₀] at hpb_det
    have hopt_det :
        (TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3
          ρ_sq β_fl q_opt z₀).det =
        -(ρ_sq p) ^ 3 * (q_opt p).det := by
      have hproj_z0 : TruthMines.DegenerateErgoregionKillingExtension.projYS3 z₀ = p := by
        ext A; fin_cases A <;> rfl
      unfold TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3
      rw [hproj_z0, Matrix.det_fin_three, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hopt_det] at hpb_det
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hpb_det)
  exact ⟨hρ_cd, hβ_cd, hq_cd, hρ_pos_B₂, hq_symm, hq_det_unit, hdβ_zero, hpb3_eq⟩


/-- Inward transverse velocity `-∂_s` pushed forward to `(θ₀, y₀, s₀)` in a tubular orbit flowbox;
independent of any graph `w`, so it serves as a common inward direction at `union` corners. -/
def flowboxNegSVec_pes (Φ : ℝ → Vec4 → Vec4) (q₀ v₁ v₂ : Vec3) (θ₀ y₀ s₀ : ℝ) : Vec3 :=
  deriv (fun τ : ℝ => spatialFlowS1_pes Φ θ₀ (q₀ + y₀ • v₁ + (s₀ - τ) • v₂)) 0

private lemma covHessian3_eq_of_eventuallyEq_pes
    {h₁ h₂ : TruthMines.DegenerateErgoregionKillingExtension.Sym2Field3}
    {f₁ f₂ : LegVec3 → ℝ} {z : LegVec3}
    (hh : h₁ =ᶠ[𝓝 z] h₂) (hf : f₁ =ᶠ[𝓝 z] f₂) (u v : LegVec3) :
    TruthMines.DegenerateErgoregionKillingExtension.covHessian3 h₁ f₁ z u v =
      TruthMines.DegenerateErgoregionKillingExtension.covHessian3 h₂ f₂ z u v := by
  have hh_z : h₁ z = h₂ z := hh.self_of_nhds
  have hph_z : ∀ c d e : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 c (fun y => h₁ y d e) z =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 c (fun y => h₂ y d e) z :=
    fun c d e => TruthMines.DegenerateErgoregionKillingExtension.pderiv3_eq_of_eventuallyEq
      (hh.mono fun _ hy => congr_fun (congr_fun hy d) e) c
  have hchr : ∀ k i j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.christoffel3 h₁ z k i j =
        TruthMines.DegenerateErgoregionKillingExtension.christoffel3 h₂ z k i j := by
    intro k i j
    unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel3
    rw [hh_z]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    rw [hph_z i j m, hph_z j i m, hph_z m i j]
  have hpf_ev : ∀ j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₁ =ᶠ[𝓝 z]
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₂ :=
    fun j => hf.eventually_nhds.mono fun _ hy =>
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3_eq_of_eventuallyEq hy j
  have hpf_z : ∀ j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₁ z =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₂ z :=
    fun j => (hpf_ev j).self_of_nhds
  have hppf_z : ∀ i j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₁) z =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₂) z :=
    fun i j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3_eq_of_eventuallyEq
      (hpf_ev j) i
  unfold TruthMines.DegenerateErgoregionKillingExtension.covHessian3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hppf_z i j]
  have hcsum :
      (∑ k : Fin 3, TruthMines.DegenerateErgoregionKillingExtension.christoffel3 h₁ z k i j *
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₁ z) =
      (∑ k : Fin 3, TruthMines.DegenerateErgoregionKillingExtension.christoffel3 h₂ z k i j *
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₂ z) :=
    Finset.sum_congr rfl fun k _ => by rw [hchr k i j, hpf_z k]
  rw [hcsum]

/-- **Strict `T`-Null Convexity of Optical Flowbox Graphs (`optical_flowbox_graph_strict_T_null_convex_pes`)**:
for any smooth graph `w : ℝ → ℝ` in a free-orbit tubular flowbox `(r_box, V_orb, π_orb)` inside the
ergoregion (`0 < X₃` on `V_orb`, `0 < W[T, Z]` on the transverse slice), the `(T, Z)`-invariant
defining function `f₄(y) = (π_orb (spatialProj4 y)) 1 - w ((π_orb (spatialProj4 y)) 0)` is `C^∞`
on `stationaryCylinder4 V_orb`, has `dirDeriv4 f₄ = -1 < 0` along the `w`-independent inward
vector `flowboxNegSVec_pes`, and is strictly `T`-null convex at every graph point `(θ₀, y₀, w y₀)`
satisfying `optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀) < deriv (deriv w) y₀`. -/
lemma optical_flowbox_graph_strict_T_null_convex_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub_Ω : W ⊆ S.Ω₃)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    (hcirc : SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W))
    {q₀ : Vec3} (v₁ v₂ : Vec3) {r_box : ℝ} {V_orb : Set Vec3}
    {π_orb : Vec3 → TruthMines.DegenerateErgoregionKillingExtension.Vec2}
    (hV_open : IsOpen V_orb) (hV_sub_W : V_orb ⊆ W)
    (hσ_in_W : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      q₀ + p 0 • v₁ + p 1 • v₂ ∈ W)
    (hX_pos_V : ∀ q ∈ V_orb, 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q))
    (hOrb_pos : ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g
        (spacetimePoint4 0 (q₀ + p 0 • v₁ + p 1 • v₂)))
    (hJ_unit : ∀ z : LegVec3,
      ![z 1, z 2] ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box →
      IsUnit (TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3
        (fun w => toLeg3 (spatialFlowS1_pes Φ (w 0) (q₀ + w 1 • v₁ + w 2 • v₂))) z).det)
    (hπ_cd : ∀ A : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => π_orb q A) V_orb)
    (hπ_eval : ∀ θ : ℝ,
      ∀ p ∈ Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box,
        spatialFlowS1_pes Φ θ (q₀ + p 0 • v₁ + p 1 • v₂) ∈ V_orb ∧
        π_orb (spatialFlowS1_pes Φ θ (q₀ + p 0 • v₁ + p 1 • v₂)) = p)
    (hπ_inv : ∀ q ∈ V_orb, ∀ θ : ℝ,
      spatialFlowS1_pes Φ θ q ∈ V_orb ∧ π_orb (spatialFlowS1_pes Φ θ q) = π_orb q)
    {w : ℝ → ℝ} (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w) :
    let B₂ := Metric.ball (0 : TruthMines.DegenerateErgoregionKillingExtension.Vec2) r_box
    let f₄ : Vec4 → ℝ := fun y => (π_orb (spatialProj4 y)) 1 - w ((π_orb (spatialProj4 y)) 0)
    ContDiffOn ℝ (⊤ : ℕ∞) f₄ (stationaryCylinder4 V_orb) ∧
    (∀ x ∈ stationaryCylinder4 V_orb, dirDeriv4 f₄ x (stationaryVec4 x) = 0) ∧
    (∀ x ∈ stationaryCylinder4 V_orb, ∀ θ : ℝ,
      Φ θ x ∈ stationaryCylinder4 V_orb ∧ f₄ (Φ θ x) = f₄ x) ∧
    (∀ t θ : ℝ, ∀ p ∈ B₂,
      f₄ (spacetimePoint4 t (spatialFlowS1_pes Φ θ (q₀ + p 0 • v₁ + p 1 • v₂))) =
        p 1 - w (p 0)) ∧
    (∀ θ₀ y₀ s₀ : ℝ, (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ →
      dirDeriv4 f₄
        (spacetimePoint4 0 (spatialFlowS1_pes Φ θ₀ (q₀ + y₀ • v₁ + s₀ • v₂)))
        (spacetimePoint4 0 (flowboxNegSVec_pes Φ q₀ v₁ v₂ θ₀ y₀ s₀)) = -1) ∧
    (∀ θ₀ y₀ : ℝ, (![y₀, w y₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ →
      TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS
          (flowboxOptMetric2_pes S Z q₀ v₁ v₂) y₀ (w y₀) (deriv w y₀) <
        deriv (deriv w) y₀ →
      IsStrictlyTNullConvexAt4 S.g stationaryVec4 f₄
        (spacetimePoint4 0 (spatialFlowS1_pes Φ θ₀ (q₀ + y₀ • v₁ + (w y₀) • v₂)))) := by
  intro B₂ f₄
  have h1_le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h2_le_top : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hV_cyl_open : IsOpen (stationaryCylinder4 V_orb) := isOpen_stationaryCylinder4_e4 hV_open
  have hf₃_vec_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (π_orb q) 1 - w ((π_orb q) 0)) V_orb :=
    (hπ_cd 1).sub (hw_cd.comp_contDiffOn (hπ_cd 0))
  have hf₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₄ (stationaryCylinder4 V_orb) :=
    hf₃_vec_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hx => hx
  let sp_clm : Vec4 →L[ℝ] Vec3 :=
    toLeg3.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).comp
          toLeg4.toContinuousLinearMap)
  have hsp_clm_eq : ∀ y : Vec4, sp_clm y = spatialProj4 y := by
    intro y; ext i; rfl
  have hf₄_T : ∀ x ∈ stationaryCylinder4 V_orb, dirDeriv4 f₄ x (stationaryVec4 x) = 0 := by
    intro x hx
    have hq_V : spatialProj4 x ∈ V_orb := hx
    have hf₃_d : DifferentiableAt ℝ (fun q : Vec3 => (π_orb q) 1 - w ((π_orb q) 0))
        (spatialProj4 x) :=
      ((hf₃_vec_cd.contDiffAt (hV_open.mem_nhds hq_V)).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hf₃_hd_sp : HasFDerivAt (fun q : Vec3 => (π_orb q) 1 - w ((π_orb q) 0))
        (fderiv ℝ (fun q : Vec3 => (π_orb q) 1 - w ((π_orb q) 0)) (spatialProj4 x)) (sp_clm x) := by
      rw [hsp_clm_eq]; exact hf₃_d.hasFDerivAt
    have hf₄_hd : HasFDerivAt f₄ ((fderiv ℝ (fun q : Vec3 => (π_orb q) 1 - w ((π_orb q) 0))
        (spatialProj4 x)).comp sp_clm) x := by
      have hfn : f₄ = (fun q : Vec3 => (π_orb q) 1 - w ((π_orb q) 0)) ∘ sp_clm := by
        funext y; dsimp only [f₄, Function.comp_apply]; rw [hsp_clm_eq]
      rw [hfn]
      exact hf₃_hd_sp.comp x sp_clm.hasFDerivAt
    rw [dirDeriv4_eq_fderiv_apply, hf₄_hd.fderiv, ContinuousLinearMap.comp_apply,
      hsp_clm_eq]
    have hsp_T : spatialProj4 (stationaryVec4 x) = 0 := by
      ext i
      change (basisVec4 0) i.succ = 0
      rw [basisVec4_coord_ite]
      simp only [Fin.succ_ne_zero, ↓reduceIte]
    rw [hsp_T, ContinuousLinearMap.map_zero]
  have hf₄_Φ : ∀ x ∈ stationaryCylinder4 V_orb, ∀ θ : ℝ,
      Φ θ x ∈ stationaryCylinder4 V_orb ∧ f₄ (Φ θ x) = f₄ x := by
    intro x hx θ
    have hq_V : spatialProj4 x ∈ V_orb := hx
    have hx0_W : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 W := by
      change spatialProj4 (spacetimePoint4 0 (spatialProj4 x)) ∈ W
      rw [spatialProj4_spacetimePoint4_e4]; exact hV_sub_W hq_V
    have hΦ_st : Φ θ x = stationaryFlow4 (x 0) (Φ θ (spacetimePoint4 0 (spatialProj4 x))) := by
      have hx_st : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x]
        rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
      conv_lhs => rw [hx_st]
      exact hFlow.flow_stationary θ (x 0) _ hx0_W
    have hsp_Φ : spatialProj4 (Φ θ x) = spatialFlowS1_pes Φ θ (spatialProj4 x) := by
      rw [hΦ_st]
      conv_lhs =>
        rw [← spacetimePoint4_spatialProj4_e4 (Φ θ (spacetimePoint4 0 (spatialProj4 x))),
          stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4]
      rfl
    obtain ⟨hmem_V, hπ_eq⟩ := hπ_inv (spatialProj4 x) hq_V θ
    refine ⟨?_, ?_⟩
    · change spatialProj4 (Φ θ x) ∈ V_orb; rwa [hsp_Φ]
    · dsimp only [f₄]; rw [hsp_Φ, hπ_eq]
  have hf₄_eval : ∀ t θ : ℝ, ∀ p ∈ B₂,
      f₄ (spacetimePoint4 t (spatialFlowS1_pes Φ θ (q₀ + p 0 • v₁ + p 1 • v₂))) =
        p 1 - w (p 0) := by
    intro t θ p hp
    dsimp only [f₄]
    rw [spatialProj4_spacetimePoint4_e4, (hπ_eval θ p hp).2]
  have hf₄_negS : ∀ θ₀ y₀ s₀ : ℝ,
      (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ →
      dirDeriv4 f₄
        (spacetimePoint4 0 (spatialFlowS1_pes Φ θ₀ (q₀ + y₀ • v₁ + s₀ • v₂)))
        (spacetimePoint4 0 (flowboxNegSVec_pes Φ q₀ v₁ v₂ θ₀ y₀ s₀)) = -1 := by
    intro θ₀ y₀ s₀ hp₀
    obtain ⟨hφ_cd, _, _, _, _, _, _, _⟩ := periodic_spatial_flow_action_pes hW_open hFlow
    let c_p : ℝ → TruthMines.DegenerateErgoregionKillingExtension.Vec2 :=
      fun τ => ![y₀, s₀ - τ]
    have hcp_cont : Continuous c_p :=
      continuous_pi fun A => by
        fin_cases A
        · exact continuous_const
        · exact continuous_const.sub continuous_id
    have hcp_0 : c_p 0 = ![y₀, s₀] := by
      ext A; fin_cases A
      · rfl
      · dsimp only [c_p]; simp only [sub_zero]
    have hev_B₂ : ∀ᶠ τ : ℝ in 𝓝 0, c_p τ ∈ B₂ :=
      hcp_cont.continuousAt.preimage_mem_nhds (by rw [hcp_0]; exact Metric.isOpen_ball.mem_nhds hp₀)
    let σ_τ : ℝ → Vec3 := fun τ => q₀ + y₀ • v₁ + (s₀ - τ) • v₂
    have hσ_cd_τ : ContDiff ℝ (⊤ : ℕ∞) σ_τ :=
      contDiff_const.add ((contDiff_const.sub contDiff_id).smul contDiff_const)
    have hσ_0_W : σ_τ 0 ∈ W := by
      have : σ_τ 0 = q₀ + (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 0 • v₁ +
          (![y₀, s₀] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) 1 • v₂ := by
        dsimp only [σ_τ]; simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [this]; exact hσ_in_W _ hp₀
    let γ₃ : ℝ → Vec3 := fun τ => spatialFlowS1_pes Φ θ₀ (σ_τ τ)
    have hγ₃_d : DifferentiableAt ℝ γ₃ 0 := by
      have hφ_θ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (spatialFlowS1_pes Φ θ₀) W :=
        hφ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun q hq => ⟨Set.mem_univ θ₀, hq⟩
      have hφ_d : DifferentiableAt ℝ (spatialFlowS1_pes Φ θ₀) (σ_τ 0) :=
        ((hφ_θ_cd.contDiffAt (hW_open.mem_nhds hσ_0_W)).of_le h1_le_top).differentiableAt
          one_ne_zero
      exact hφ_d.comp 0 ((hσ_cd_τ.of_le h1_le_top).differentiable one_ne_zero 0)
    have hγ₃_hd : HasDerivAt γ₃ (flowboxNegSVec_pes Φ q₀ v₁ v₂ θ₀ y₀ s₀) 0 := hγ₃_d.hasDerivAt
    let emb0 : Vec3 →L[ℝ] Vec4 :=
      toLeg4.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          (Fin.cases (0 : Vec3 →L[ℝ] ℝ) fun i : Fin 3 =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
              toLeg3.toContinuousLinearMap))
    have hemb0_apply : ∀ q : Vec3, emb0 q = spacetimePoint4 0 q := by
      intro q; ext μ; cases μ using Fin.cases <;> rfl
    have hγ₄_hd : HasDerivAt (fun τ => spacetimePoint4 0 (γ₃ τ))
        (spacetimePoint4 0 (flowboxNegSVec_pes Φ q₀ v₁ v₂ θ₀ y₀ s₀)) 0 := by
      have hc := emb0.hasFDerivAt.comp_hasDerivAt 0 hγ₃_hd
      have hfn : emb0 ∘ γ₃ = fun τ => spacetimePoint4 0 (γ₃ τ) := funext fun τ => hemb0_apply (γ₃ τ)
      rwa [hfn, hemb0_apply] at hc
    have hγ₃_0 : γ₃ 0 = spatialFlowS1_pes Φ θ₀ (q₀ + y₀ • v₁ + s₀ • v₂) := by
      dsimp only [γ₃, σ_τ]; rw [sub_zero]
    have hx₀_V : spacetimePoint4 0 (γ₃ 0) ∈ stationaryCylinder4 V_orb := by
      change spatialProj4 (spacetimePoint4 0 (γ₃ 0)) ∈ V_orb
      rw [spatialProj4_spacetimePoint4_e4, hγ₃_0]
      exact (hπ_eval θ₀ ![y₀, s₀] hp₀).1
    have hf₄_d0 : DifferentiableAt ℝ f₄ (spacetimePoint4 0 (γ₃ 0)) :=
      ((hf₄_cd.contDiffAt (hV_cyl_open.mem_nhds hx₀_V)).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hcomp := hf₄_d0.hasFDerivAt.comp_hasDerivAt 0 hγ₄_hd
    rw [hγ₃_0,
      ← dirDeriv4_eq_fderiv_apply (spacetimePoint4 0 (flowboxNegSVec_pes Φ q₀ v₁ v₂ θ₀ y₀ s₀))]
      at hcomp
    have hev_val : (fun τ : ℝ => f₄ (spacetimePoint4 0 (γ₃ τ))) =ᶠ[𝓝 0]
        fun τ => (s₀ - τ) - w y₀ := by
      filter_upwards [hev_B₂] with τ hτ
      have hγ_eq : γ₃ τ = spatialFlowS1_pes Φ θ₀ (q₀ + (c_p τ) 0 • v₁ + (c_p τ) 1 • v₂) := rfl
      rw [hγ_eq, hf₄_eval 0 θ₀ (c_p τ) hτ]
      rfl
    have hlin_hd : HasDerivAt (fun τ : ℝ => (s₀ - τ) - w y₀) (-1) 0 :=
      (((hasDerivAt_const (0 : ℝ) s₀).fun_sub (hasDerivAt_id' (0 : ℝ))).fun_sub
        (hasDerivAt_const (0 : ℝ) (w y₀))).congr_deriv (by ring)
    exact hcomp.unique (hlin_hd.congr_of_eventuallyEq hev_val)
  refine ⟨hf₄_cd, hf₄_T, hf₄_Φ, hf₄_eval, hf₄_negS, ?_⟩
  intro θ₀ y₀ hp₀ hrhs_lt
  obtain ⟨hρ_cd, hβ_cd, hq_cd, hρ_pos_B₂, hq_symm, hq_det_unit, hdβ_zero, hpb3_eq⟩ :=
    optical_pullback_from_4d_slice_pes S hW_open hW_sub_Ω hFlow hcirc v₁ v₂
      hσ_in_W
      (fun p hp => hX_pos_V _ (by
        have h0 := (hπ_eval 0 p hp).1
        rwa [(periodic_spatial_flow_action_pes hW_open hFlow).2.2.2.1 _ (hσ_in_W p hp)] at h0))
      hOrb_pos hJ_unit
  let ρ_sq := flowboxRhoSq_pes S Z q₀ v₁ v₂
  let β_fl := flowboxBeta_pes S Z q₀ v₁ v₂
  let q_opt := flowboxOptMetric2_pes S Z q₀ v₁ v₂
  let Ψ_leg : LegVec3 → LegVec3 :=
    fun z => toLeg3 (spatialFlowS1_pes Φ (z 0) (q₀ + z 1 • v₁ + z 2 • v₂))
  let f₃ : LegVec3 → ℝ :=
    fun y_leg => (π_orb (toLeg3.symm y_leg)) 1 - w ((π_orb (toLeg3.symm y_leg)) 0)
  let p₀ : TruthMines.DegenerateErgoregionKillingExtension.Vec2 := ![y₀, w y₀]
  let z₀ : LegVec3 := ![θ₀, y₀, w y₀]
  let q_star : Vec3 := spatialFlowS1_pes Φ θ₀ (q₀ + y₀ • v₁ + (w y₀) • v₂)
  let x_star : Vec4 := spacetimePoint4 0 q_star
  have hsp_x : spatialProj4 x_star = q_star := spatialProj4_spacetimePoint4_e4 0 q_star
  have hq_star_V : q_star ∈ V_orb := (hπ_eval θ₀ p₀ hp₀).1
  have hΨ_z₀ : Ψ_leg z₀ = toLeg3 q_star := rfl
  let U_q : Set LegVec3 := toLeg3.symm ⁻¹' V_orb
  have hU_q_open : IsOpen U_q := hV_open.preimage toLeg3.symm.continuous
  have hq_leg_Uq : toLeg3 q_star ∈ U_q := by
    change toLeg3.symm (toLeg3 q_star) ∈ V_orb
    rw [toLeg3.symm_apply_apply]; exact hq_star_V
  have hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ U_q :=
    hf₃_vec_cd.comp toLeg3.symm.contDiff.contDiffOn fun _ hy => hy
  have hf₃_cd2 : ContDiffAt ℝ 2 f₃ (toLeg3 q_star) :=
    (hf₃_cd.contDiffAt (hU_q_open.mem_nhds hq_leg_Uq)).of_le h2_le_top
  let pr12 : LegVec3 →L[ℝ] TruthMines.DegenerateErgoregionKillingExtension.Vec2 :=
    ContinuousLinearMap.pi fun A : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) A.succ
  have hpr12_eq : ∀ z : LegVec3, pr12 z = ![z 1, z 2] := by
    intro z; ext A; fin_cases A <;> rfl
  let U_z : Set LegVec3 := pr12 ⁻¹' B₂
  have hU_z_open : IsOpen U_z := Metric.isOpen_ball.preimage pr12.continuous
  have hz₀_Uz : z₀ ∈ U_z := by
    change pr12 z₀ ∈ B₂; rw [hpr12_eq]; exact hp₀
  have hΨ_maps : MapsTo Ψ_leg U_z U_q := by
    intro z hz
    change toLeg3.symm (Ψ_leg z) ∈ V_orb
    dsimp only [Ψ_leg]; rw [toLeg3.symm_apply_apply]
    have hz_B₂ : (![z 1, z 2] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ := by
      rw [← hpr12_eq]; exact hz
    exact (hπ_eval (z 0) ![z 1, z 2] hz_B₂).1
  obtain ⟨hφ_cd, _, _, _, _, _, _, _⟩ := periodic_spatial_flow_action_pes hW_open hFlow
  have hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_leg z i) U_z := by
    have hσ3_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : LegVec3 => (z 0, q₀ + z 1 • v₁ + z 2 • v₂)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).prodMk
        ((contDiff_const.add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff).smul
            contDiff_const)).add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff).smul
            contDiff_const))
    have htot : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_leg U_z :=
      toLeg3.contDiff.comp_contDiffOn
        (hφ_cd.comp hσ3_cd.contDiffOn fun z hz =>
          ⟨Set.mem_univ _, hσ_in_W (pr12 z) hz⟩)
    intro i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).comp_contDiffOn
      htot
  let F_gr : LegVec3 → ℝ := fun z => z 2 - w (z 1)
  have hf₃_comp_eq : ∀ z ∈ U_z, f₃ (Ψ_leg z) = F_gr z := by
    intro z hz
    have hz_B₂ : (![z 1, z 2] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ := by
      rw [← hpr12_eq]; exact hz
    dsimp only [f₃, Ψ_leg, F_gr]
    rw [toLeg3.symm_apply_apply]
    have hp_eq := (hπ_eval (z 0) ![z 1, z 2] hz_B₂).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp_eq
    rw [hp_eq]
    rfl
  have hcomp_ev : (fun z => f₃ (Ψ_leg z)) =ᶠ[𝓝 z₀] F_gr :=
    Filter.eventually_of_mem (hU_z_open.mem_nhds hz₀_Uz) hf₃_comp_eq
  have hpb_ev : TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
      (quotientMetric3_pes S) Ψ_leg =ᶠ[𝓝 z₀]
      TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3 ρ_sq β_fl q_opt := by
    filter_upwards [hU_z_open.mem_nhds hz₀_Uz] with z hz
    have hz_B₂ : (![z 1, z 2] : TruthMines.DegenerateErgoregionKillingExtension.Vec2) ∈ B₂ := by
      rw [← hpr12_eq]; exact hz
    exact hpb3_eq z hz_B₂
  -- Partial derivatives of `F_gr(z) = z 2 - w (z 1)` at `z₀`
  have hw_d0 : DifferentiableAt ℝ w y₀ :=
    ((hw_cd.of_le h1_le_top).differentiable one_ne_zero y₀)
  have hF_gr_hd : HasFDerivAt F_gr
      (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 2 -
        (deriv w y₀) • TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 1) z₀ :=
    (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 2).hasFDerivAt.sub
      (hw_d0.hasDerivAt.comp_hasFDerivAt z₀
        (TruthMines.DegenerateErgoregionKillingExtension.coordCLM3 1).hasFDerivAt)
  have hpF0 : TruthMines.DegenerateErgoregionKillingExtension.pderiv3 0 F_gr z₀ = 0 := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv3
    rw [hF_gr_hd.fderiv]
    change (0 : ℝ) - deriv w y₀ * 0 = 0; ring
  have hpF1 : TruthMines.DegenerateErgoregionKillingExtension.pderiv3 1 F_gr z₀ = -deriv w y₀ := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv3
    rw [hF_gr_hd.fderiv]
    change (0 : ℝ) - deriv w y₀ * 1 = -deriv w y₀; ring
  have hpF2 : TruthMines.DegenerateErgoregionKillingExtension.pderiv3 2 F_gr z₀ = 1 := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv3
    rw [hF_gr_hd.fderiv]
    change (1 : ℝ) - deriv w y₀ * 0 = 1; ring
  have hf₃_d : DifferentiableAt ℝ f₃ (Ψ_leg z₀) := by
    rw [hΨ_z₀]; exact (hf₃_cd2.of_le one_le_two).differentiableAt one_ne_zero
  have hΨ_d0 : ∀ i : Fin 3, DifferentiableAt ℝ (fun z => Ψ_leg z i) z₀ := fun i =>
    (((hΨ_cd i).contDiffAt (hU_z_open.mem_nhds hz₀_Uz)).of_le h1_le_top).differentiableAt
      one_ne_zero
  have hp_chain : ∀ a : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 a F_gr z₀ =
        ∑ i : Fin 3,
          TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z₀ i a *
            TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i f₃ (toLeg3 q_star) := by
    intro a
    rw [← TruthMines.DegenerateErgoregionKillingExtension.pderiv3_eq_of_eventuallyEq hcomp_ev a,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3_comp_vec3 hf₃_d hΨ_d0 a, hΨ_z₀]
  have hf₃_grad : ∃ i : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i f₃ (toLeg3 q_star) ≠ 0 := by
    by_contra hall; push Not at hall
    have h2 := hp_chain 2
    simp only [hpF2, hall, mul_zero, Finset.sum_const_zero] at h2
    exact one_ne_zero h2
  have hf₄_eq_sub0 : f₄ = fun y => f₃ (toLeg3 (spatialProj4 y)) - 0 := by
    funext y; dsimp only [f₄, f₃]; rw [toLeg3.symm_apply_apply, sub_zero]
  rw [hf₄_eq_sub0]
  refine isStrictlyTNullConvexAt4_of_quotientMetric3_pes S 0
    (by rw [hsp_x]; exact hW_sub_Ω (hV_sub_W hq_star_V))
    (by rw [hsp_x]; exact hX_pos_V q_star hq_star_V)
    (by rw [hsp_x]; exact hf₃_cd2)
    (by rw [hsp_x]; exact hf₃_grad) ?_
  rw [hsp_x]
  intro u hu_ne hdir_u hnull_u
  let J₀ := TruthMines.DegenerateErgoregionKillingExtension.jacMatrix3 Ψ_leg z₀
  have hJ₀_unit : IsUnit J₀.det := hJ_unit z₀ hp₀
  let u_z : LegVec3 := J₀⁻¹.mulVec u
  have hJ₀_uz : J₀.mulVec u_z = u := by
    dsimp only [u_z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J₀ hJ₀_unit, Matrix.one_mulVec]
  have huz_ne : u_z ≠ 0 := fun h0 => hu_ne (by rw [← hJ₀_uz, h0, Matrix.mulVec_zero])
  have hdir_F : TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3 F_gr z₀ u_z = 0 := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3 at hdir_u ⊢
    simp_rw [hp_chain]
    have hswap :
        (∑ a : Fin 3, u_z a * ∑ i : Fin 3, J₀ i a *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i f₃ (toLeg3 q_star)) =
        ∑ i : Fin 3, (J₀.mulVec u_z) i *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i f₃ (toLeg3 q_star) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hswap, hJ₀_uz]; exact hdir_u
  have htan_uz : u_z 2 = deriv w y₀ * u_z 1 := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3 at hdir_F
    simp only [Fin.sum_univ_three, hpF0, hpF1, hpF2] at hdir_F
    linarith only [hdir_F]
  have hnull_opt : TruthMines.DegenerateErgoregionKillingExtension.quadForm3
      (TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3
        ρ_sq β_fl q_opt z₀) u_z = 0 := by
    rw [← hpb3_eq z₀ hp₀]
    have hpb_q : TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        (TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
          (quotientMetric3_pes S) Ψ_leg z₀) u_z =
        TruthMines.DegenerateErgoregionKillingExtension.quadForm3
          (quotientMetric3_pes S (toLeg3 q_star)) (J₀.mulVec u_z) := by
      dsimp only [J₀]
      rw [← hΨ_z₀]
      unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
        TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    rw [hpb_q, hJ₀_uz]; exact hnull_u
  have huz1_ne : u_z 1 ≠ 0 := by
    intro h10
    have h20 : u_z 2 = 0 := by rw [htan_uz, h10, mul_zero]
    have hqf := TruthMines.DegenerateErgoregionKillingExtension.opticalWarpedMetric3_quadForm
      ρ_sq β_fl q_opt z₀ u_z
    have hpz : TruthMines.DegenerateErgoregionKillingExtension.projYS3 z₀ = p₀ := by
      ext A; fin_cases A <;> rfl
    dsimp only at hqf
    rw [hnull_opt, hpz, h10, h20] at hqf
    have hqf2_0 : TruthMines.DegenerateErgoregionKillingExtension.quadForm2 (q_opt p₀) ![0, 0] = 0 := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm2
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    rw [hqf2_0, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hqf
    have h00 : u_z 0 = 0 := by
      have hsq0 : (u_z 0) ^ 2 = 0 := by
        nlinarith [hρ_pos_B₂ p₀ hp₀, hqf]
      exact sq_eq_zero_iff.mp hsq0
    apply huz_ne
    ext i; fin_cases i
    · exact h00
    · exact h10
    · exact h20
  have hUq_sub_img : U_q ⊆ toLeg3 '' S.Ω₃ := by
    intro q_leg hql
    exact ⟨toLeg3.symm q_leg, hW_sub_Ω (hV_sub_W hql), toLeg3.apply_symm_apply q_leg⟩
  have hh_cd_Uq : ∀ i j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q_leg => quotientMetric3_pes S q_leg i j) U_q :=
    fun i j => (contDiffOn_quotientMetric3_pes S i j).mono hUq_sub_img
  have hh_lor_Uq : ∀ q_leg ∈ U_q,
      TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix3
        (quotientMetric3_pes S q_leg) := by
    intro q_leg hql
    have hq_eq : q_leg = toLeg3 (toLeg3.symm q_leg) := (toLeg3.apply_symm_apply q_leg).symm
    rw [hq_eq]
    exact isLorentzianMatrix3_quotientMetric3_pes S (hW_sub_Ω (hV_sub_W hql)) (hX_pos_V _ hql)
  have hpb_hess := TruthMines.DegenerateErgoregionKillingExtension.covHessian3_pullbackMetric3_eq
    hU_z_open hU_q_open hΨ_maps hh_cd_Uq
    (fun q_leg hql => (hh_lor_Uq q_leg hql).symm)
    (fun q_leg hql => isUnit_iff_ne_zero.mpr (hh_lor_Uq q_leg hql).det_neg.ne)
    hΨ_cd hz₀_Uz hJ₀_unit (by rw [hΨ_z₀]; exact hf₃_cd2) u_z u_z
  rw [hΨ_z₀] at hpb_hess
  change TruthMines.DegenerateErgoregionKillingExtension.covHessian3
      (TruthMines.DegenerateErgoregionKillingExtension.pullbackMetric3
        (quotientMetric3_pes S) Ψ_leg)
      (fun w => f₃ (Ψ_leg w)) z₀ u_z u_z =
    TruthMines.DegenerateErgoregionKillingExtension.covHessian3
      (quotientMetric3_pes S) f₃ (toLeg3 q_star) (J₀.mulVec u_z) (J₀.mulVec u_z) at hpb_hess
  rw [hJ₀_uz] at hpb_hess
  rw [← hpb_hess, covHessian3_eq_of_eventuallyEq_pes hpb_ev hcomp_ev]
  have hopt_hess :=
    TruthMines.DegenerateErgoregionKillingExtension.covHessian3_opticalWarpedMetric3_graph_eq
      (hw_cd.contDiffAt.of_le h2_le_top)
      (hρ_pos_B₂ p₀ hp₀)
      (((hρ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hp₀)).of_le h1_le_top).differentiableAt
        one_ne_zero)
      (fun A => (((hβ_cd A).contDiffAt (Metric.isOpen_ball.mem_nhds hp₀)).of_le
        h1_le_top).differentiableAt one_ne_zero)
      (fun A B => (((hq_cd A B).contDiffAt (Metric.isOpen_ball.mem_nhds hp₀)).of_le
        h1_le_top).differentiableAt one_ne_zero)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp₀) hq_symm)
      (hq_det_unit p₀ hp₀)
      (hdβ_zero p₀ hp₀)
      htan_uz hnull_opt
  rw [hopt_hess]
  have hsq_pos : 0 < (u_z 1) ^ 2 := sq_pos_of_ne_zero huz1_ne
  have hdiff_pos : 0 < deriv (deriv w) y₀ -
      TruthMines.DegenerateErgoregionKillingExtension.optGraphGeodRHS q_opt y₀ (w y₀) (deriv w y₀) :=
    sub_pos.mpr hrhs_lt
  linarith [mul_pos hsq_pos hdiff_pos]

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

