module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.OpticalMetricCalculus4

/-!
# Optical geodesic convexity in a flow chart

Lift a short excursion to a quotient null pregeodesic. Use short-null
convexity of the maximal extension on the compact limit of its interior lifts.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian

/-- Short null convexity also controls quotient pregeodesics continuous at the
two endpoints, with the differential equations imposed only on the open chord.
We lift inside intervals and use compactness of the cut-off geodesic flow. -/
private lemma short_closed_quotient_chord
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {u₁ u₀ u₂ : ℝ} (hu₁_nn : 0 ≤ u₁) (hu₂_le : u₂ ≤ 1)
    (hu₁_lt_u0 : u₁ < u₀) (hu0_lt_u2 : u₀ < u₂)
    {γ V A_raw : ℝ → Vec3} {K_q0 : Set Vec3}
    (hK_q0_cpt : IsCompact K_q0) (hK_q0_sub_Q : K_q0 ⊆ S.Q)
    (hγ_K : MapsTo γ (Icc u₁ u₂) K_q0)
    (hγ_cont_Icc : ContinuousOn γ (Icc u₁ u₂))
    (hγ_cd_exc : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo u₁ u₂))
    (hγ_erg_exc : ∀ t ∈ Ioo u₁ u₂, γ t ∈ S.openErgoregion3)
    (hγ_hd_exc : ∀ t ∈ Ioo u₁ u₂, ∀ i, HasDerivAt (fun r => γ r i) (V t i) t)
    (hV_hd_exc : ∀ t ∈ Ioo u₁ u₂, ∀ i, HasDerivAt (fun r => V r i) (A_raw t i) t)
    (hV_ne_exc : ∀ t ∈ Ioo u₁ u₂, V t ≠ 0)
    (hV_null_exc : ∀ t ∈ Ioo u₁ u₂, quadForm3 (quotientMetric3 S (γ t)) (V t) = 0)
    (hV_pre_exc : ∀ t ∈ Ioo u₁ u₂, ∃ κ : ℝ, ∀ m : Fin 3,
      A_raw t m + ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 (quotientMetric3 S) (γ t) m i j * V t i * V t j = κ * V t m)
    (hX₄_le : ∀ t ∈ Ioo u₁ u₂, Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t))) ≤ ε₀ / 2)
    (hγu1_H : γ u₁ ∈ H) (hγu2_H : γ u₂ ∈ H) : γ u₀ ∈ H := by
  let a_n : ℕ → ℝ := fun n => u₁ + (u₀ - u₁) / ((n : ℝ) + 2)
  let b_n : ℕ → ℝ := fun n => u₂ - (u₂ - u₀) / ((n : ℝ) + 2)
  have hab_props : ∀ n : ℕ,
      u₁ < a_n n ∧ a_n n < u₀ ∧ u₀ < b_n n ∧ b_n n < u₂ := by
    intro n
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1_lt : (1 : ℝ) < (n : ℝ) + 2 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith only [hnn]
    have hfp1 : 0 < (u₀ - u₁) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hu₁_lt_u0) hden
    have hfl1 : (u₀ - u₁) / ((n : ℝ) + 2) < u₀ - u₁ :=
      div_lt_self (sub_pos.mpr hu₁_lt_u0) h1_lt
    have hfp2 : 0 < (u₂ - u₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hu0_lt_u2) hden
    have hfl2 : (u₂ - u₀) / ((n : ℝ) + 2) < u₂ - u₀ :=
      div_lt_self (sub_pos.mpr hu0_lt_u2) h1_lt
    exact ⟨by dsimp [a_n]; linarith only [hfp1], by dsimp [a_n]; linarith only [hfl1],
           by dsimp [b_n]; linarith only [hfl2], by dsimp [b_n]; linarith only [hfp2]⟩
  have han_tend : Tendsto a_n atTop (𝓝 u₁) := by
    have hd : Tendsto (fun n : ℕ => (u₀ - u₁) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := u₀ - u₁)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a_n] using (tendsto_const_nhds (x := u₁)).add hd
  have hbn_tend : Tendsto b_n atTop (𝓝 u₂) := by
    have hd : Tendsto (fun n : ℕ => (u₂ - u₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := u₂ - u₀)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b_n] using (tendsto_const_nhds (x := u₂)).sub hd
  let mk8 : (ℝ × Vec3) × Vec4 → (Fin 8 → ℝ) :=
    fun p => pack44 (spacetimePoint4 p.1.1 p.1.2) p.2
  have hmk8_cont : Continuous mk8 := by
    refine continuous_pi fun k => ?_
    dsimp [mk8, pack44]
    split_ifs with hk
    · exact ((continuous_apply (⟨k.1, hk⟩ : Fin 4)).comp
        contDiff_spacetimePoint4.continuous).comp continuous_fst
    · exact (continuous_apply (⟨k.1 - 4, by omega⟩ : Fin 4)).comp continuous_snd
  let K_8 : Set (Fin 8 → ℝ) :=
    mk8 '' ((Icc (-(ε₀ / 2)) (ε₀ / 2) ×ˢ K_q0) ×ˢ euclidSphere4)
  have hK_8_cpt : IsCompact K_8 :=
    ((isCompact_Icc.prod hK_q0_cpt).prod isCompact_euclidSphere4).image hmk8_cont
  let U_8 : Set (Fin 8 → ℝ) := {w | unpackX44 w ∈ stationaryCylinder4 S.Ω₃}
  have hU_8_open : IsOpen U_8 :=
    (isOpen_stationaryCylinder4 S.isOpen_Ω₃).preimage contDiff_unpackX44.continuous
  have hK_8_sub_U_8 : K_8 ⊆ U_8 := by
    intro _ hw
    rcases hw with ⟨p8, hmem, rfl⟩
    have hq : p8.1.2 ∈ K_q0 := hmem.1.2
    show unpackX44 (pack44 (spacetimePoint4 p8.1.1 p8.1.2) p8.2) ∈ stationaryCylinder4 S.Ω₃
    rw [unpackX44_pack44]
    exact (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ p8.1.1 p8.1.2).mpr
      (S.Q_sub_Ω₃ (hK_q0_sub_Q hq))
  obtain ⟨V₁_8, F_cut_8, Φ_8, hV₁_8_open, hK8_V₁8, _, hF_cut_8_cd, hF_cut_8_eq,
    hΦ_8_cd, hΦ_8_zero, _, hΦ_8_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU_8_open hK_8_cpt hK_8_sub_U_8
      (contDiffOn_euclidGeodVec8 S)
  have hlift_seq : ∀ n : ℕ,
      ∃ (S_n s_mid_n : ℝ) (v_init_n : Vec4),
        0 ≤ s_mid_n ∧ s_mid_n ≤ S_n ∧ S_n ≤ ε₀ / 2 ∧
        v_init_n ∈ euclidSphere4 ∧
        quadForm4 (S.g (spacetimePoint4 0 (γ (a_n n)))) v_init_n = 0 ∧
        bilinForm4 (S.g (spacetimePoint4 0 (γ (a_n n))))
          (stationaryVec4 (spacetimePoint4 0 (γ (a_n n)))) v_init_n = 0 ∧
        (∀ s ∈ Icc 0 S_n,
          Φ_8 s (pack44 (spacetimePoint4 0 (γ (a_n n))) v_init_n) ∈ K_8) ∧
        spatialProj4
          (unpackX44 (Φ_8 S_n (pack44 (spacetimePoint4 0 (γ (a_n n))) v_init_n))) =
            γ (b_n n) ∧
        spatialProj4
          (unpackX44 (Φ_8 s_mid_n (pack44 (spacetimePoint4 0 (γ (a_n n))) v_init_n))) =
            γ u₀ := by
    intro n
    obtain ⟨h1, h2, h3, h4⟩ := hab_props n
    have hab_le : a_n n ≤ b_n n := le_of_lt (lt_trans h2 h3)
    obtain ⟨hSn_nn, _, γ_raw, v_raw, hsp0, hspS, hproj_in, hproj_hit, hγ_raw_hd, hv_raw_hd,
      hconstr_raw⟩ :=
      lift_quotientNullPregeodesic3_to_euclidUnitTOrthNullGeod4 S h1 hab_le h4
        hγ_cd_exc hγ_erg_exc hγ_hd_exc hV_hd_exc hV_ne_exc hV_null_exc hV_pre_exc
    let S_n : ℝ := ∫ t in a_n n..b_n n, Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t)))
    have hSn_le : S_n ≤ ε₀ / 2 := by
      have hX_cont : ContinuousOn
          (fun t => Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t)))) (Icc (a_n n) (b_n n)) := by
        have hsub_exc : Icc (a_n n) (b_n n) ⊆ Ioo u₁ u₂ :=
          fun t ht => ⟨lt_of_lt_of_le h1 ht.1, lt_of_le_of_lt ht.2 h4⟩
        have hV_cd_exc : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo u₁ u₂) := by
          rw [contDiffOn_pi]; intro i t ht
          have hγi : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => γ r i) t :=
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
              hγ_cd_exc).contDiffAt (isOpen_Ioo.mem_nhds ht))
          have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => fderiv ℝ (fun s => γ s i) r 1) t :=
            (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
              (hγi.fderiv_right (by simp))
          have hev : (fun r => V r i) =ᶠ[𝓝 t] fun r => fderiv ℝ (fun s => γ s i) r 1 := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
            rw [(hγ_hd_exc r hr i).hasFDerivAt.fderiv]; simp
          exact (hfd.congr_of_eventuallyEq hev).contDiffWithinAt
        have hhor_cont : ContinuousOn (fun t => horLift4 S (γ t) (V t)) (Ioo u₁ u₂) := by
          refine continuousOn_pi.mpr fun μ => ?_
          refine Fin.cases ?_ (fun i => ?_) μ
          · have hpt : ContinuousOn (fun t => spacetimePoint4 0 (γ t)) (Ioo u₁ u₂) :=
              contDiff_spacetimePoint4.continuous.comp_continuousOn
                (continuousOn_const.prodMk hγ_cd_exc.continuousOn)
            have hmaps_pt : MapsTo (fun t => spacetimePoint4 0 (γ t)) (Ioo u₁ u₂)
                (stationaryCylinder4 S.Ω₃) :=
              fun t ht => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
                (S.Q_sub_Ω₃ (hγ_erg_exc t ht).1)
            have hnum : ContinuousOn
                (fun t => -(∑ j : Fin 3, S.g (spacetimePoint4 0 (γ t)) 0 j.succ * V t j))
                (Ioo u₁ u₂) :=
              (continuousOn_finsetSum Finset.univ fun j _ =>
                ((S.vacuum.smooth 0 j.succ).continuousOn.comp hpt hmaps_pt).mul
                  ((continuous_apply j).comp_continuousOn hV_cd_exc.continuousOn)).neg
            have hden : ContinuousOn (fun t => S.g (spacetimePoint4 0 (γ t)) 0 0) (Ioo u₁ u₂) :=
              (S.vacuum.smooth 0 0).continuousOn.comp hpt hmaps_pt
            exact hnum.div hden fun t ht => by
              have hp := (hγ_erg_exc t ht).2
              rw [S.killingNorm_stationary_eq_g00] at hp; exact ne_of_gt hp
          · exact (continuous_apply i).comp_continuousOn hV_cd_exc.continuousOn
        have heucl4_cont : Continuous (euclidSq4 : Vec4 → ℝ) :=
          continuous_finsetSum Finset.univ fun μ _ =>
            (continuous_pow 2).comp (continuous_apply μ)
        exact (Real.continuous_sqrt.comp heucl4_cont).comp_continuousOn
          (hhor_cont.mono hsub_exc)
      have hint_le : S_n ≤ ∫ _ in a_n n..b_n n, (ε₀ / 2) :=
        intervalIntegral.integral_mono_on hab_le
          (by
            have hX_u : ContinuousOn
                (fun t => Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t)))) (uIcc (a_n n) (b_n n)) := by
              rwa [uIcc_of_le hab_le]
            exact hX_u.intervalIntegrable)
          intervalIntegrable_const
          (fun t ht => hX₄_le t ⟨lt_of_lt_of_le h1 ht.1, lt_of_le_of_lt ht.2 h4⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      have hba_le : b_n n - a_n n ≤ 1 := by
        linarith [h1, h4, hu₁_nn, hu₂_le]
      calc S_n ≤ (b_n n - a_n n) * (ε₀ / 2) := hint_le
        _ ≤ 1 * (ε₀ / 2) := mul_le_mul_of_nonneg_right hba_le (by linarith [hε₀])
        _ = ε₀ / 2 := one_mul _
    obtain ⟨s_mid_n, hs_mid_Icc, hsp_mid⟩ := hproj_hit u₀ ⟨le_of_lt h2, le_of_lt h3⟩
    let γ_sh : ℝ → Vec4 := fun s => stationaryFlow4 (-γ_raw 0 0) (γ_raw s)
    have hsp_sh : ∀ s : ℝ, spatialProj4 (γ_sh s) = spatialProj4 (γ_raw s) := by
      intro s; ext i; simp [γ_sh, stationaryFlow4, spatialProj4]
    have hγ_sh_0 : γ_sh 0 = spacetimePoint4 0 (γ (a_n n)) := by
      ext μ; refine Fin.cases ?_ (fun i => ?_) μ
      · simp [γ_sh, stationaryFlow4, spacetimePoint4]
      · have := congr_fun hsp0 i
        simpa [γ_sh, stationaryFlow4, spacetimePoint4, spatialProj4] using this
    have hγ_sh_K8 : ∀ s ∈ Icc 0 S_n, pack44 (γ_sh s) (v_raw s) ∈ K_8 := by
      intro s hs
      obtain ⟨t, ht_ab, hsp_eq⟩ := hproj_in s hs
      have hsp_Kq0 : spatialProj4 (γ_sh s) ∈ K_q0 := by
        rw [hsp_sh, hsp_eq]
        exact hγ_K ⟨le_trans (le_of_lt h1) ht_ab.1, le_trans ht_ab.2 (le_of_lt h4)⟩
      have ht_bound : γ_sh s 0 ∈ Icc (-(ε₀ / 2)) (ε₀ / 2) := by
        have hmvt : ‖γ_raw s 0 - γ_raw 0 0‖ ≤ 1 * ‖s - 0‖ :=
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun r => γ_raw r 0) (f' := fun r => v_raw r 0) (C := 1)
            (fun r hr => (hγ_raw_hd r ⟨hr.1, le_trans hr.2 hs.2⟩ 0).hasDerivWithinAt)
            (fun r hr => by
              rw [Real.norm_eq_abs]
              exact abs_coord_le_one_of_mem_euclidSphere4
                (hconstr_raw r ⟨hr.1, le_trans hr.2 hs.2⟩).1 0)
            (convex_Icc 0 s) ⟨le_refl 0, hs.1⟩ ⟨hs.1, le_refl s⟩
        rw [sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
        have h0_eq : γ_sh s 0 = γ_raw s 0 - γ_raw 0 0 := by
          simp [γ_sh, stationaryFlow4]; ring
        rw [h0_eq]
        exact abs_le.mp (le_trans (le_trans hmvt hs.2) hSn_le)
      refine ⟨((γ_sh s 0, spatialProj4 (γ_sh s)), v_raw s),
        ⟨⟨ht_bound, hsp_Kq0⟩, (hconstr_raw s hs).1⟩, ?_⟩
      dsimp [mk8]; rw [spacetimePoint4_eta]
    have hΦ_eq_sh : ∀ s ∈ Icc 0 S_n,
        Φ_8 s (pack44 (spacetimePoint4 0 (γ (a_n n))) (v_raw 0)) =
          pack44 (γ_sh s) (v_raw s) := by
      intro s hs
      have hF_cd1 : ContDiffOn ℝ 1 F_cut_8 Set.univ := (hF_cut_8_cd.of_le (by simp)).contDiffOn
      refine (ode_unique_on_Icc isOpen_univ hF_cd1
        (γ₁ := fun r => pack44 (γ_sh r) (v_raw r))
        (γ₂ := fun r => Φ_8 r (pack44 (spacetimePoint4 0 (γ (a_n n))) (v_raw 0)))
        (a := 0) (b := S_n) (t₀ := 0) ⟨le_refl 0, hSn_nn⟩
        (fun _ _ => trivial) (fun _ _ => trivial)
        (fun r hr k_idx => ?_)
        (fun r _ k_idx => hΦ_8_ode r _ k_idx)
        (by rw [hΦ_8_zero, hγ_sh_0])
        s hs).symm
      have hr_V1 : pack44 (γ_sh r) (v_raw r) ∈ V₁_8 := hK8_V₁8 (hγ_sh_K8 r hr)
      rw [hF_cut_8_eq _ hr_V1]
      dsimp [pack44, euclidGeodVec8]
      rw [unpackX44_pack44, unpackV44_pack44]
      split_ifs with hk_lt
      · let μ : Fin 4 := ⟨k_idx.1, hk_lt⟩
        change HasDerivAt (fun w => γ_sh w μ) (v_raw r μ) r
        refine Fin.cases ?_ (fun i => ?_) μ
        · have hfn : (fun w => γ_sh w 0) = fun w => γ_raw w 0 - γ_raw 0 0 := by
            ext w; simp [γ_sh, stationaryFlow4]; ring
          rw [hfn]; simpa using (hγ_raw_hd r hr 0).sub_const (γ_raw 0 0)
        · have hfn : (fun w => γ_sh w i.succ) = fun w => γ_raw w i.succ := by
            ext w; simp [γ_sh, stationaryFlow4, spatialProj4]
          rw [hfn]; exact hγ_raw_hd r hr i.succ
      · let μ : Fin 4 := ⟨k_idx.1 - 4, by omega⟩
        have hr_Ω : γ_raw r ∈ stationaryCylinder4 S.Ω₃ := by
          obtain ⟨t, ht_ab, hsp_eq⟩ := hproj_in r hr
          show spatialProj4 (γ_raw r) ∈ S.Ω₃
          rw [hsp_eq]
          exact S.Q_sub_Ω₃ (hγ_erg_exc t ⟨lt_of_lt_of_le h1 ht_ab.1, lt_of_le_of_lt ht_ab.2 h4⟩).1
        rw [show γ_sh r = stationaryFlow4 (-γ_raw 0 0) (γ_raw r) from rfl,
            euclidGeodAccelVec4_stationaryFlow4 S (-γ_raw 0 0) hr_Ω]
        exact hv_raw_hd r hr μ
    have hc0_raw := hconstr_raw 0 ⟨le_refl 0, hSn_nn⟩
    have h0_Ω : γ_raw 0 ∈ stationaryCylinder4 S.Ω₃ := by
      show spatialProj4 (γ_raw 0) ∈ S.Ω₃
      rw [hsp0]
      exact S.Q_sub_Ω₃ (hγ_erg_exc (a_n n) ⟨h1, lt_trans h2 (lt_trans h3 h4)⟩).1
    have hg_sh0 : S.g (spacetimePoint4 0 (γ (a_n n))) = S.g (γ_raw 0) := by
      rw [← hγ_sh_0]
      exact S.metric_stationaryFlow4_eq h0_Ω (-γ_raw 0 0)
    refine ⟨S_n, s_mid_n, v_raw 0, hs_mid_Icc.1, hs_mid_Icc.2, hSn_le,
      hc0_raw.1,
      by rw [hg_sh0]; exact hc0_raw.2.1,
      by
        have hst : stationaryVec4 (spacetimePoint4 0 (γ (a_n n))) = stationaryVec4 (γ_raw 0) := rfl
        rw [hg_sh0, hst]; exact hc0_raw.2.2,
      fun s hs => by rw [hΦ_eq_sh s hs]; exact hγ_sh_K8 s hs,
      by rw [hΦ_eq_sh S_n ⟨hSn_nn, le_refl S_n⟩, unpackX44_pack44, hsp_sh, hspS],
      by rw [hΦ_eq_sh s_mid_n hs_mid_Icc, unpackX44_pack44, hsp_sh, hsp_mid]⟩
  choose S_n s_mid_n v_init_n hsmid_nn hsmid_le hSn_le hv_sph hv_null0 hv_orth0
    hΦ_in_K8 hΦ_end hΦ_mid using hlift_seq
  let K_param : Set ((Vec4 × ℝ) × ℝ) :=
    (euclidSphere4 ×ˢ Icc 0 (ε₀ / 2)) ×ˢ Icc 0 (ε₀ / 2)
  have hK_param_cpt : IsCompact K_param :=
    (isCompact_euclidSphere4.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨⟨⟨v_lim0, S_lim⟩, s_mid⟩, hlim_mem, φ, hφ_mono, hφ_tend⟩ :=
    hK_param_cpt.tendsto_subseq (x := fun n => ((v_init_n n, S_n n), s_mid_n n)) fun n =>
      ⟨⟨hv_sph n, le_trans (hsmid_nn n) (hsmid_le n), hSn_le n⟩,
       hsmid_nn n, le_trans (hsmid_le n) (hSn_le n)⟩
  have hv_tend : Tendsto (fun m => v_init_n (φ m)) atTop (𝓝 v_lim0) :=
    (continuous_fst.comp continuous_fst).tendsto _ |>.comp hφ_tend
  have hS_tend : Tendsto (fun m => S_n (φ m)) atTop (𝓝 S_lim) :=
    (continuous_snd.comp continuous_fst).tendsto _ |>.comp hφ_tend
  have hsmid_tend : Tendsto (fun m => s_mid_n (φ m)) atTop (𝓝 s_mid) :=
    continuous_snd.tendsto _ |>.comp hφ_tend
  have hsmid_Icc : s_mid ∈ Icc 0 S_lim :=
    ⟨hlim_mem.2.1, le_of_tendsto_of_tendsto hsmid_tend hS_tend
      (Eventually.of_forall fun m => hsmid_le (φ m))⟩
  have hSlim_le : S_lim ≤ ε₀ / 2 := hlim_mem.1.2.2
  have hSlim_nn : 0 ≤ S_lim := hlim_mem.1.2.1
  have hγ_an_tend : Tendsto (fun m => γ (a_n (φ m))) atTop (𝓝 (γ u₁)) := by
    have ha_sub : Tendsto (a_n ∘ φ) atTop (𝓝 u₁) := han_tend.comp hφ_mono.tendsto_atTop
    exact (hγ_cont_Icc.continuousWithinAt ⟨le_refl u₁, le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2)⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha_sub, Eventually.of_forall fun m => by
        obtain ⟨h1, h2, h3, h4⟩ := hab_props (φ m)
        exact ⟨le_of_lt h1, le_of_lt (lt_trans h2 (lt_trans h3 h4))⟩⟩)
  have hγ_bn_tend : Tendsto (fun m => γ (b_n (φ m))) atTop (𝓝 (γ u₂)) := by
    have hb_sub : Tendsto (b_n ∘ φ) atTop (𝓝 u₂) := hbn_tend.comp hφ_mono.tendsto_atTop
    exact (hγ_cont_Icc.continuousWithinAt ⟨le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2), le_refl u₂⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hb_sub, Eventually.of_forall fun m => by
        obtain ⟨h1, h2, h3, h4⟩ := hab_props (φ m)
        exact ⟨le_of_lt (lt_trans h1 (lt_trans h2 h3)), le_of_lt h4⟩⟩)
  let z_init_n : ℕ → (Fin 8 → ℝ) :=
    fun n => pack44 (spacetimePoint4 0 (γ (a_n n))) (v_init_n n)
  let z_init_lim : Fin 8 → ℝ := pack44 (spacetimePoint4 0 (γ u₁)) v_lim0
  have hz_init_tend : Tendsto (fun m => z_init_n (φ m)) atTop (𝓝 z_init_lim) := by
    have h1 : Tendsto (fun m => (((0 : ℝ), γ (a_n (φ m))), v_init_n (φ m)))
        atTop (𝓝 (((0 : ℝ), γ u₁), v_lim0)) :=
      (tendsto_const_nhds.prodMk_nhds hγ_an_tend).prodMk_nhds hv_tend
    exact hmk8_cont.tendsto _ |>.comp h1
  let γ_lim : ℝ → Vec4 := fun s => unpackX44 (Φ_8 s z_init_lim)
  let v_lim : ℝ → Vec4 := fun s => unpackV44 (Φ_8 s z_init_lim)
  have hΦ_lim_K8 : ∀ s ∈ Icc 0 S_lim, Φ_8 s z_init_lim ∈ K_8 := by
    intro s hs
    let s_cl : ℕ → ℝ := fun m => min s (S_n (φ m))
    have hs_cl_tend : Tendsto s_cl atTop (𝓝 s) := by
      have ht := (tendsto_const_nhds (x := s)).min hS_tend
      rwa [min_eq_left hs.2] at ht
    have hmem_m : ∀ m : ℕ, Φ_8 (s_cl m) (z_init_n (φ m)) ∈ K_8 := fun m =>
      hΦ_in_K8 (φ m) (s_cl m)
        ⟨le_min hs.1 (le_trans (hsmid_nn (φ m)) (hsmid_le (φ m))), min_le_right _ _⟩
    have hΦ_t : Tendsto (fun m => Φ_8 (s_cl m) (z_init_n (φ m))) atTop
        (𝓝 (Φ_8 s z_init_lim)) :=
      hΦ_8_cd.continuous.tendsto _ |>.comp (hs_cl_tend.prodMk_nhds hz_init_tend)
    exact hK_8_cpt.isClosed.mem_of_tendsto hΦ_t (Eventually.of_forall hmem_m)
  have hγ_lim_0 : γ_lim 0 = spacetimePoint4 0 (γ u₁) := by
    dsimp [γ_lim, z_init_lim]; rw [hΦ_8_zero, unpackX44_pack44]
  have hv_lim_0 : v_lim 0 = v_lim0 := by
    dsimp [v_lim, z_init_lim]; rw [hΦ_8_zero, unpackV44_pack44]
  have hγ_lim_Q : ∀ s ∈ Icc 0 S_lim, γ_lim s ∈ stationaryCylinder4 S.Q := by
    intro s hs
    rcases hΦ_lim_K8 s hs with ⟨p8, hmem, heq⟩
    show spatialProj4 (unpackX44 (Φ_8 s z_init_lim)) ∈ S.Q
    rw [← heq]; dsimp [mk8]; rw [unpackX44_pack44, spatialProj4_spacetimePoint4]
    exact hK_q0_sub_Q hmem.1.2
  have hγ_lim_ode : ∀ s ∈ Icc 0 S_lim,
      (∀ μ : Fin 4, HasDerivAt (fun r => γ_lim r μ) (v_lim s μ) s) ∧
      (∀ μ : Fin 4,
        HasDerivAt (fun r => v_lim r μ) (euclidGeodAccelVec4 S.g (γ_lim s) (v_lim s) μ) s) := by
    intro s hs
    have hs_V1 : Φ_8 s z_init_lim ∈ V₁_8 := hK8_V₁8 (hΦ_lim_K8 s hs)
    refine ⟨fun μ => ?_, fun μ => ?_⟩
    · have hd := hΦ_8_ode s z_init_lim ⟨μ.1, by omega⟩
      rw [hF_cut_8_eq _ hs_V1] at hd
      simpa [γ_lim, v_lim, unpackX44, unpackV44, euclidGeodVec8, pack44, μ.2] using hd
    · have hd := hΦ_8_ode s z_init_lim ⟨μ.1 + 4, by omega⟩
      rw [hF_cut_8_eq _ hs_V1] at hd
      have hnot : ¬ (μ.1 + 4 < 4) := by omega
      simpa [γ_lim, v_lim, unpackX44, unpackV44, euclidGeodVec8, pack44, hnot] using hd
  have hpt_an_tend : Tendsto (fun m => spacetimePoint4 0 (γ (a_n (φ m))))
      atTop (𝓝 (spacetimePoint4 0 (γ u₁))) :=
    contDiff_spacetimePoint4.continuous.tendsto _ |>.comp
      (tendsto_const_nhds.prodMk_nhds hγ_an_tend)
  have hu₁_Ω : spacetimePoint4 0 (γ u₁) ∈ stationaryCylinder4 S.Ω₃ :=
    (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
      (S.Q_sub_Ω₃ (hK_q0_sub_Q (hγ_K (left_mem_Icc.mpr (hu₁_lt_u0.trans hu0_lt_u2).le))))
  have hg_an_tend : ∀ μ ν : Fin 4,
      Tendsto (fun m => S.g (spacetimePoint4 0 (γ (a_n (φ m)))) μ ν)
        atTop (𝓝 (S.g (spacetimePoint4 0 (γ u₁)) μ ν)) := fun μ ν =>
    ((S.vacuum.smooth μ ν).continuousOn.continuousAt
      ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hu₁_Ω)).tendsto.comp hpt_an_tend
  have hnull_lim0 : quadForm4 (S.g (γ_lim 0)) (v_lim 0) = 0 := by
    rw [hγ_lim_0, hv_lim_0]
    have ht : Tendsto
        (fun m => quadForm4 (S.g (spacetimePoint4 0 (γ (a_n (φ m))))) (v_init_n (φ m)))
        atTop (𝓝 (quadForm4 (S.g (spacetimePoint4 0 (γ u₁))) v_lim0)) := by
      unfold quadForm4 bilinForm4
      exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ =>
        (((continuous_apply μ).tendsto _ |>.comp hv_tend).mul (hg_an_tend μ ν)).mul
          ((continuous_apply ν).tendsto _ |>.comp hv_tend)
    exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun m => hv_null0 (φ m)))
      tendsto_const_nhds
  have horth_lim0 : bilinForm4 (S.g (γ_lim 0)) (stationaryVec4 (γ_lim 0)) (v_lim 0) = 0 := by
    rw [hγ_lim_0, hv_lim_0]
    have ht : Tendsto
        (fun m => bilinForm4 (S.g (spacetimePoint4 0 (γ (a_n (φ m)))))
          (stationaryVec4 (spacetimePoint4 0 (γ (a_n (φ m))))) (v_init_n (φ m)))
        atTop (𝓝 (bilinForm4 (S.g (spacetimePoint4 0 (γ u₁)))
          (stationaryVec4 (spacetimePoint4 0 (γ u₁))) v_lim0)) := by
      unfold bilinForm4 stationaryVec4
      exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ =>
        ((tendsto_const_nhds (x := basisVec4 0 μ)).mul (hg_an_tend μ ν)).mul
          ((continuous_apply ν).tendsto _ |>.comp hv_tend)
    exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun m => hv_orth0 (φ m)))
      tendsto_const_nhds
  have hconstr_lim := euclidGeod_preserves_constraints4 S
    (a := 0) (b := S_lim) (s₀ := 0) ⟨le_refl 0, hSlim_nn⟩
    (fun s hs => S.Q_sub_Ω₃ (hγ_lim_Q s hs))
    (fun s hs => (hγ_lim_ode s hs).1)
    (fun s hs => (hγ_lim_ode s hs).2)
    (by rw [hv_lim_0]; exact hlim_mem.1.1)
    hnull_lim0 horth_lim0
  have hgeod_lim : IsEuclidUnitTOrthNullGeodOn4 S 0 S_lim γ_lim v_lim :=
    { le_endpoints := hSlim_nn
      in_exterior := hγ_lim_Q
      deriv_pos := fun s hs => (hγ_lim_ode s hs).1
      deriv_vel := fun s hs => (hγ_lim_ode s hs).2
      unit_speed := fun s hs => (hconstr_lim s hs).1
      null_vel := fun s hs => (hconstr_lim s hs).2.1
      orth_T := fun s hs => (hconstr_lim s hs).2.2 }
  have hsp_cont : Continuous (fun w : Fin 8 → ℝ => spatialProj4 (unpackX44 w)) :=
    (continuous_pi fun i : Fin 3 => continuous_apply i.succ).comp contDiff_unpackX44.continuous
  have hsp_lim0 : spatialProj4 (γ_lim 0) = γ u₁ := by
    rw [hγ_lim_0, spatialProj4_spacetimePoint4]
  have hsp_limS : spatialProj4 (γ_lim S_lim) = γ u₂ := by
    have ht1 : Tendsto
        (fun m => spatialProj4 (unpackX44 (Φ_8 (S_n (φ m)) (z_init_n (φ m)))))
        atTop (𝓝 (spatialProj4 (γ_lim S_lim))) :=
      (hsp_cont.comp hΦ_8_cd.continuous).tendsto _ |>.comp
        (hS_tend.prodMk_nhds hz_init_tend)
    exact tendsto_nhds_unique
      (ht1.congr' (Eventually.of_forall fun m => hΦ_end (φ m))) hγ_bn_tend
  have hsp_lim_mid : spatialProj4 (γ_lim s_mid) = γ u₀ := by
    have ht1 : Tendsto
        (fun m => spatialProj4 (unpackX44 (Φ_8 (s_mid_n (φ m)) (z_init_n (φ m)))))
        atTop (𝓝 (spatialProj4 (γ_lim s_mid))) :=
      (hsp_cont.comp hΦ_8_cd.continuous).tendsto _ |>.comp
        (hsmid_tend.prodMk_nhds hz_init_tend)
    exact tendsto_nhds_unique
      (ht1.congr' (Eventually.of_forall fun m => hΦ_mid (φ m))) tendsto_const_nhds
  rw [← hsp_lim_mid]
  exact hfam.H_short_null_convex hgeod_lim (by linarith [hSlim_le, hε₀])
    (by rw [hsp_lim0]; exact hγu1_H)
    (by rw [hsp_limS]; exact hγu2_H)
    s_mid hsmid_Icc

/-- Metric compatibility gives conservation of the squared speed, without
expanding any entries of the inverse metric. -/
private lemma optical_speed_constant
    {U₂ : Set Vec2} (hU₂_open : IsOpen U₂) {q_opt : Sym2Field2}
    (hq_opt_cd : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂)
    (hq_opt_symm : ∀ p ∈ U₂, (q_opt p).IsSymm)
    (hq_opt_det : ∀ p ∈ U₂, IsUnit (q_opt p).det)
    {I_dom : Set ℝ} (hconv : Convex ℝ I_dom) (h0_dom : 0 ∈ I_dom)
    {c vc ac : ℝ → Vec2} (hc_U₂ : MapsTo c I_dom U₂)
    (hc_hd : ∀ u ∈ I_dom, ∀ a, HasDerivAt (fun r => c r a) (vc u a) u)
    (hvc_hd : ∀ u ∈ I_dom, ∀ a, HasDerivAt (fun r => vc r a) (ac u a) u)
    (hc_geod : ∀ u ∈ I_dom, ∀ d, ac u d + ∑ a, ∑ b,
      christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) (u : ℝ) (hu : u ∈ I_dom) :
    quadForm2 (q_opt (c u)) (vc u) = quadForm2 (q_opt (c 0)) (vc 0) := by
  let f_spd : ℝ → ℝ := fun u => quadForm2 (q_opt (c u)) (vc u)
  have hf_spd_hd : ∀ u ∈ I_dom, HasDerivAt f_spd 0 u := by
    intro u hu
    have hcu_U₂ : c u ∈ U₂ := hc_U₂ hu
    have hq_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun p => q_opt p a b) (c u) := fun a b =>
      (((hq_opt_cd a b).contDiffAt (hU₂_open.mem_nhds hcu_U₂)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hqc_hd : ∀ a b : Fin 2,
        HasDerivAt (fun r => q_opt (c r) a b)
          (∑ e : Fin 2, vc u e * pderiv2 e (fun p => q_opt p a b) (c u)) u := by
      exact fun a b => hasDerivAt_comp_vec2 (hq_d a b) (hc_hd u hu)
    have hsum_hd : HasDerivAt
        (fun r => ∑ a : Fin 2, ∑ b : Fin 2, (q_opt (c r) a b * vc r a) * vc r b)
        (∑ a : Fin 2, ∑ b : Fin 2,
          (((∑ e : Fin 2, vc u e * pderiv2 e (fun p => q_opt p a b) (c u)) * vc u a +
            q_opt (c u) a b * ac u a) * vc u b +
           (q_opt (c u) a b * vc u a) * ac u b)) u :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
        (((hqc_hd a b).mul (hvc_hd u hu a)).mul (hvc_hd u hu b))
    have hp (e a b : Fin 2) :
        pderiv2 e (fun p => q_opt p a b) (c u) =
          (∑ j, q_opt (c u) b j * christoffel2 q_opt (c u) j e a) +
          (∑ j, q_opt (c u) a j * christoffel2 q_opt (c u) j e b) :=
      Coordinate.metric_compatible basisVec2 (g := q_opt) hU₂_open hq_opt_symm hcu_U₂
        (hq_opt_det (c u) hcu_U₂).ne_zero e a b
    have ha (d : Fin 2) :
        ac u d = -(∑ a, ∑ b, christoffel2 q_opt (c u) d a b * vc u a * vc u b) :=
      eq_neg_of_add_eq_zero_left (hc_geod u hu d)
    have hq10 : q_opt (c u) 1 0 = q_opt (c u) 0 1 := by
      have hm := congr_fun (congr_fun (hq_opt_symm (c u) hcu_U₂) 0) 1
      simpa [Matrix.transpose_apply] using hm
    have hzero :
        (∑ a : Fin 2, ∑ b : Fin 2,
          (((∑ e : Fin 2, vc u e * pderiv2 e (fun p => q_opt p a b) (c u)) * vc u a +
            q_opt (c u) a b * ac u a) * vc u b +
           (q_opt (c u) a b * vc u a) * ac u b)) = 0 := by
      simp only [hp, ha, Fin.sum_univ_two, hq10]
      ring
    rw [hzero] at hsum_hd
    have hfn : f_spd = fun r => ∑ a : Fin 2, ∑ b : Fin 2, (q_opt (c r) a b * vc r a) * vc r b := by
      ext r; unfold f_spd quadForm2 bilinForm2; simp only [Fin.sum_univ_two]; ring
    rwa [hfn]
  have hseg : uIcc 0 u ⊆ I_dom := hconv.ordConnected.uIcc_subset h0_dom hu
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f_spd) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun r hr => (hf_spd_hd r (hseg hr)).hasDerivWithinAt)
    (fun _ _ => by simp) (convex_uIcc 0 u) right_mem_uIcc left_mem_uIcc
  simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
  exact hmvt.symm

/-- The negative excursion containing `t` is bounded by two zeros. -/
private lemma negative_excursion {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (h0 : 0 ≤ g 0) (h1 : 0 ≤ g 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hneg : g t < 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < t ∧ t < b ∧ g a = 0 ∧ g b = 0 ∧
      ∀ s ∈ Ioo a b, g s < 0 := by
  have zeros (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) : IsCompact {s ∈ Icc x y | g s = 0} :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono (Icc_subset_Icc hx hy)).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ)))) fun _ hs => hs.1
  have left (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) (hxg : 0 ≤ g x) :
      ∃ s ∈ Icc x t, g s = 0 :=
    intermediate_value_Icc' hxt (hc.mono (Icc_subset_Icc hx ht.2)) ⟨hneg.le, hxg⟩
  have right (x : ℝ) (hx : x ≤ 1) (htx : t ≤ x) (hxg : 0 ≤ g x) :
      ∃ s ∈ Icc t x, g s = 0 :=
    intermediate_value_Icc htx (hc.mono (Icc_subset_Icc ht.1 hx)) ⟨hneg.le, hxg⟩
  obtain ⟨a, ha, hmax⟩ := (zeros 0 t le_rfl ht.2).exists_isMaxOn
    (left 0 le_rfl ht.1 h0) continuousOn_id
  obtain ⟨b, hb, hmin⟩ := (zeros t 1 ht.1 le_rfl).exists_isMinOn
    (right 1 le_rfl ht.2 h1) continuousOn_id
  have hat := lt_of_le_of_ne ha.1.2 fun he => hneg.ne (he ▸ ha.2)
  have htb := lt_of_le_of_ne hb.1.1 fun he => hneg.ne (he.symm ▸ hb.2)
  refine ⟨a, b, ha.1.1, hb.1.2, hat, htb, ha.2, hb.2, ?_⟩
  intro s hs
  by_contra! h
  rcases le_total s t with hst | hts
  · obtain ⟨r, hr, hr0⟩ := left s (ha.1.1.trans hs.1.le) hst h
    exact (hs.1.trans_le hr.1).not_ge (hmax ⟨⟨ha.1.1.trans (hs.1.le.trans hr.1), hr.2⟩, hr0⟩)
  · obtain ⟨r, hr, hr0⟩ := right s (hs.2.le.trans hb.1.2) hts h
    exact (hr.2.trans_lt hs.2).not_ge (hmin ⟨⟨hr.1, hr.2.trans (hs.2.le.trans hb.1.2)⟩, hr0⟩)

/-- Local primitive for the angle in the optical lift. The derivative is only
needed inside the chord domain. -/
private lemma local_angle_primitive {I : Set ℝ} {g : ℝ → ℝ} (hop : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0 ∈ I) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g I) :
    ∃ ϕ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) ϕ I ∧ ϕ 0 = 0 ∧
      ∀ t ∈ I, HasDerivAt ϕ (g t) t := by
  let ϕ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g r
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt ϕ (g t) t := by
    have h := hg.continuousOn
    exact intervalIntegral.integral_hasDerivAt_right
      (h.mono (hc.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
      (h.stronglyMeasurableAtFilter hop t ht) (h.continuousAt (hop.mem_nhds ht))
  refine ⟨ϕ, ?_, intervalIntegral.integral_same, hd⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen hop]
  exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
    hg.congr fun t ht => (hd t ht).deriv⟩

/-- Entrywise bound on the optical norm. -/
private lemma optical_speed_le {q : Matrix (Fin 2) (Fin 2) ℝ} (hs : q.IsSymm)
    {M r : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hm : Real.sqrt (|q 0 0| + 2 * |q 0 1| + |q 1 1|) ≤ M)
    (v : Vec2) (hv : euclidNorm2 v ≤ 4 * r) :
    Real.sqrt (quadForm2 q v) ≤ 4 * M * r := by
  have he (i j : Fin 2) : q i j * v i * v j ≤ |q i j| * (4 * r) ^ 2 := by
    have hv' (k : Fin 2) : |v k| ≤ 4 * r := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm v k).trans ((norm_pi_le_euclidNorm2 _).trans hv)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hv' i) (hv' j) (abs_nonneg _) (by positivity))
      (abs_nonneg _)
  have h10 : q 1 0 = q 0 1 := congr_fun (congr_fun hs 0) 1
  have hq : |q 0 0| + 2 * |q 0 1| + |q 1 1| ≤ M ^ 2 :=
    (Real.sqrt_le_iff.mp hm).2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (|q 0 0| + 2 * |q 0 1| + |q 1 1|) * (4 * r) ^ 2 := by
      simp only [quadForm2, bilinForm2, Fin.sum_univ_two, h10]
      linarith only [he 0 0, he 0 1, he 1 1]
    _ ≤ M ^ 2 * (4 * r) ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    _ = _ := by ring

/-- Short `q_opt`-geodesic convexity of `C = {p | v_S (p 0) ≤ p 1}` inside an optical flow chart
`(Ψ_flow, ρ_sq, β_fl, q_opt)` (Step 8 of Radu Lemma 4.6). -/
lemma optical_flow_chart_short_geod_convexity4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {δ_ϕ r_y r_s : ℝ} (hδ_ϕ_pos : 0 < δ_ϕ) (hr_y_pos : 0 < r_y) (hr_s_pos : 0 < r_s)
    {Ψ_flow : Vec3 → Vec3} {v_S : ℝ → ℝ}
    {ρ_sq : Vec2 → ℝ} {β_fl : Fin 2 → Vec2 → ℝ} {q_opt : Sym2Field2}
    (hBz_erg : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      Ψ_flow z ∈ S.openErgoregion3)
    (hΨ_cd_Bz : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i)
      {w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s})
    (hdet_Bz : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      IsUnit (jacMatrix3 Ψ_flow z).det)
    (hv_S_cont : ContinuousOn v_S (Ioo (-r_y) r_y))
    (hBz_under : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      z 2 < v_S (z 1) → Ψ_flow z ∈ extDomain3 S P H)
    (hBz_graph : ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
      z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H)
    (hρ_sq_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hρ_sq_pos : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}), 0 < ρ_sq p)
    (hβ_fl_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b)
      {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s})
    (hq_opt_symm : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}), (q_opt p).IsSymm)
    (hq_opt_det : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}), IsUnit (q_opt p).det)
    (hq_opt_posDef : ∀ p ∈ ({w : Vec2 | w 0 ∈ Ioo (-r_y) r_y ∧ w 1 ∈ Ioo (-r_s) r_s}),
      ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u)
    (hmetric_chr_beta_on_le :
      ∀ z ∈ ({w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}),
        z 2 ≤ v_S (z 1) →
          pullbackMetric3 (quotientMetric3 S) Ψ_flow z =
            opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
          (∀ k a b : Fin 3,
            christoffel3 (pullbackMetric3 (quotientMetric3 S) Ψ_flow) z k a b =
              christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
          pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z)) :
    ∃ r_conv : ℝ,
      0 < r_conv ∧ r_conv < r_y ∧ r_conv < r_s ∧
      euclidClosedBall2 0 r_conv ⊆ {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s} ∧
      ∀ (c vc ac : ℝ → Vec2),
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
        ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1 := by
  let h : Sym2Field3 := quotientMetric3 S
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  let h_fl : Sym2Field3 := pullbackMetric3 h Ψ_flow
  let h_opt3 : Sym2Field3 := opticalWarpedMetric3 ρ_sq β_fl q_opt
  -- Step 8: Uniform optical-to-4D horizontal lift bounds and short `q_opt`-geodesic convexity
  let r_p0 : ℝ := min (r_y / 2) (r_s / 2)
  have hr_p0_pos : 0 < r_p0 := lt_min (half_pos hr_y_pos) (half_pos hr_s_pos)
  let K_p0 : Set Vec2 := euclidClosedBall2 0 r_p0
  have hK_p0_cpt : IsCompact K_p0 := isCompact_euclidClosedBall2 0 r_p0
  have h0_Kp0 : (0 : Vec2) ∈ K_p0 := by
    show euclidSqFin 2 ((0 : Vec2) - 0) ≤ r_p0 ^ 2
    rw [sub_zero, euclidSq2_zero]; positivity
  have hKp0_sub_U₂ : K_p0 ⊆ U₂ := by
    intro p hp
    have hsq : euclidSqFin 2 p ≤ r_p0 ^ 2 := by simpa [K_p0, euclidClosedBall2] using hp
    have h0_le : |p 0| ≤ r_p0 := by
      have h1 : (p 0) ^ 2 ≤ r_p0 ^ 2 := by
        refine le_trans ?_ hsq
        unfold euclidSqFin; simp [Fin.sum_univ_two, sq_nonneg]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hr_p0_pos)] at h2
    have h1_le : |p 1| ≤ r_p0 := by
      have h1 : (p 1) ^ 2 ≤ r_p0 ^ 2 := by
        refine le_trans ?_ hsq
        unfold euclidSqFin; simp [Fin.sum_univ_two, sq_nonneg]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hr_p0_pos)] at h2
    have hr0_y : r_p0 ≤ r_y / 2 := min_le_left _ _
    have hr0_s : r_p0 ≤ r_s / 2 := min_le_right _ _
    exact ⟨abs_lt.mp (by linarith [hr_y_pos]), abs_lt.mp (by linarith [hr_s_pos])⟩
  let f_qβ : Vec2 → ℝ := fun p =>
    Real.sqrt (|q_opt p 0 0| + 2 * |q_opt p 0 1| + |q_opt p 1 1|) +
      |β_fl 0 p| + |β_fl 1 p| + 1
  have hf_qβ_cont : ContinuousOn f_qβ K_p0 := by
    have hq00 : ContinuousOn (fun p => |q_opt p 0 0|) K_p0 :=
      continuous_abs.comp_continuousOn ((hq_opt_cd 0 0).continuousOn.mono hKp0_sub_U₂)
    have hq01 : ContinuousOn (fun p => 2 * |q_opt p 0 1|) K_p0 :=
      continuousOn_const.mul
        (continuous_abs.comp_continuousOn ((hq_opt_cd 0 1).continuousOn.mono hKp0_sub_U₂))
    have hq11 : ContinuousOn (fun p => |q_opt p 1 1|) K_p0 :=
      continuous_abs.comp_continuousOn ((hq_opt_cd 1 1).continuousOn.mono hKp0_sub_U₂)
    have hb0 : ContinuousOn (fun p => |β_fl 0 p|) K_p0 :=
      continuous_abs.comp_continuousOn ((hβ_fl_cd 0).continuousOn.mono hKp0_sub_U₂)
    have hb1 : ContinuousOn (fun p => |β_fl 1 p|) K_p0 :=
      continuous_abs.comp_continuousOn ((hβ_fl_cd 1).continuousOn.mono hKp0_sub_U₂)
    exact (((Real.continuous_sqrt.comp_continuousOn ((hq00.add hq01).add hq11)).add hb0).add hb1).add
      continuousOn_const
  obtain ⟨p_qβ, hp_qβ_K, hp_qβ_max⟩ := hK_p0_cpt.exists_isMaxOn ⟨0, h0_Kp0⟩ hf_qβ_cont
  let M_qβ : ℝ := f_qβ p_qβ
  have hM_qβ_ge : 1 ≤ M_qβ := by
    dsimp [M_qβ, f_qβ]
    have h1 := Real.sqrt_nonneg (|q_opt p_qβ 0 0| + 2 * |q_opt p_qβ 0 1| + |q_opt p_qβ 1 1|)
    have h2 := abs_nonneg (β_fl 0 p_qβ)
    have h3 := abs_nonneg (β_fl 1 p_qβ)
    linarith
  let mkZ3 : ℝ × Vec2 → Vec3 := fun p => ![p.1, p.2 0, p.2 1]
  have hmkZ3_cont : Continuous mkZ3 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 1).comp continuous_snd
  let K_z0 : Set Vec3 := mkZ3 '' (Icc (-δ_ϕ / 2) (δ_ϕ / 2) ×ˢ K_p0)
  have hK_z0_cpt : IsCompact K_z0 :=
    (isCompact_Icc.prod hK_p0_cpt).image hmkZ3_cont
  have h0_Kz0 : (0 : Vec3) ∈ K_z0 := by
    refine ⟨(0, 0), ⟨⟨by linarith [hδ_ϕ_pos], by linarith [hδ_ϕ_pos]⟩, h0_Kp0⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  have hKz0_sub_Bz : K_z0 ⊆ B_z := by
    intro _ hz
    rcases hz with ⟨p_z, hmem, rfl⟩
    have hϕ₀ : p_z.1 ∈ Icc (-δ_ϕ / 2) (δ_ϕ / 2) := hmem.1
    have hpU : p_z.2 ∈ U₂ := hKp0_sub_U₂ hmem.2
    refine ⟨⟨?_, ?_⟩, hpU.1, hpU.2⟩
    · change -δ_ϕ < p_z.1; linarith only [hϕ₀.1, hδ_ϕ_pos]
    · change p_z.1 < δ_ϕ; linarith only [hϕ₀.2, hδ_ϕ_pos]
  let f_J : Vec3 → ℝ := fun z =>
    (∑ i : Fin 3, ∑ j : Fin 3, |jacMatrix3 Ψ_flow z i j|) + 1
  have hf_J_cont : ContinuousOn f_J K_z0 :=
    (continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
        continuous_abs.comp_continuousOn
          ((contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz i j).continuousOn.mono hKz0_sub_Bz)).add
      continuousOn_const
  obtain ⟨z_J, hz_J_K, hz_J_max⟩ := hK_z0_cpt.exists_isMaxOn ⟨0, h0_Kz0⟩ hf_J_cont
  let M_J : ℝ := f_J z_J
  have hM_J_ge : 1 ≤ M_J := by
    dsimp [M_J, f_J]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |jacMatrix3 Ψ_flow z_J i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let f_g0 : Vec3 → ℝ := fun z =>
    (∑ i : Fin 3, |S.g (spacetimePoint4 0 (Ψ_flow z)) 0 i.succ|) /
      S.g (spacetimePoint4 0 (Ψ_flow z)) 0 0 + 1
  have hΨ_pt_cont : ContinuousOn (fun z => spacetimePoint4 0 (Ψ_flow z)) K_z0 :=
    contDiff_spacetimePoint4.continuous.comp_continuousOn
      (continuousOn_const.prodMk ((contDiffOn_pi.mpr hΨ_cd_Bz).continuousOn.mono hKz0_sub_Bz))
  have hKz0_pt_Ω : MapsTo (fun z => spacetimePoint4 0 (Ψ_flow z)) K_z0 (stationaryCylinder4 S.Ω₃) :=
    fun z hz => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
      (S.Q_sub_Ω₃ (hBz_erg _ (hKz0_sub_Bz hz)).1)
  have hg00_pos_Bz : ∀ z ∈ B_z, 0 < S.g (spacetimePoint4 0 (Ψ_flow z)) 0 0 := by
    intro z hz
    have hpos := (hBz_erg z hz).2
    rwa [S.killingNorm_stationary_eq_g00] at hpos
  have hf_g0_cont : ContinuousOn f_g0 K_z0 := by
    have hnum : ContinuousOn
        (fun z => ∑ i : Fin 3, |S.g (spacetimePoint4 0 (Ψ_flow z)) 0 i.succ|) K_z0 :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        continuous_abs.comp_continuousOn
          ((S.vacuum.smooth 0 i.succ).continuousOn.comp hΨ_pt_cont hKz0_pt_Ω)
    have hden : ContinuousOn (fun z => S.g (spacetimePoint4 0 (Ψ_flow z)) 0 0) K_z0 :=
      (S.vacuum.smooth 0 0).continuousOn.comp hΨ_pt_cont hKz0_pt_Ω
    exact (hnum.div hden fun z hz => ne_of_gt (hg00_pos_Bz z (hKz0_sub_Bz hz))).add continuousOn_const
  obtain ⟨z_g0, hz_g0_K, hz_g0_max⟩ := hK_z0_cpt.exists_isMaxOn ⟨0, h0_Kz0⟩ hf_g0_cont
  let M_g0 : ℝ := f_g0 z_g0
  have hM_g0_ge : 1 ≤ M_g0 := by
    dsimp [M_g0, f_g0]
    have : 0 ≤ (∑ i : Fin 3, |S.g (spacetimePoint4 0 (Ψ_flow z_g0)) 0 i.succ|) /
        S.g (spacetimePoint4 0 (Ψ_flow z_g0)) 0 0 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (le_of_lt (hg00_pos_Bz z_g0 (hKz0_sub_Bz hz_g0_K)))
    linarith
  let K_vel : ℝ := 16 * M_g0 * M_J * M_qβ
  have hK_vel_pos : 0 < K_vel := by
    have hm1 : 0 < M_g0 := by linarith only [hM_g0_ge]
    have hm2 : 0 < M_J := by linarith only [hM_J_ge]
    have hm3 : 0 < M_qβ := by linarith only [hM_qβ_ge]
    dsimp [K_vel]; positivity
  let r_conv : ℝ := min (min (r_p0 / 2) (δ_ϕ / (32 * M_qβ))) (ε₀ / (2 * K_vel))
  have hr_conv_pos : 0 < r_conv :=
    lt_min
      (lt_min (half_pos hr_p0_pos) (div_pos hδ_ϕ_pos (by linarith [hM_qβ_ge])))
      (div_pos hε₀ (by linarith [hK_vel_pos]))
  have hr_conv_lt_ry : r_conv < r_y := by
    have h1 : r_conv ≤ r_p0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : r_p0 ≤ r_y / 2 := min_le_left _ _
    linarith [hr_y_pos]
  have hr_conv_lt_rs : r_conv < r_s := by
    have h1 : r_conv ≤ r_p0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : r_p0 ≤ r_s / 2 := min_le_right _ _
    linarith [hr_s_pos]
  have hr_conv_sub_Kp0 : euclidClosedBall2 0 r_conv ⊆ K_p0 := by
    intro p hp
    show euclidSqFin 2 (p - 0) ≤ r_p0 ^ 2
    have h1 : euclidSqFin 2 (p - 0) ≤ r_conv ^ 2 := hp
    have h2 : r_conv ≤ r_p0 :=
      le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith only [hr_p0_pos])
    have h3 : r_conv ^ 2 ≤ r_p0 ^ 2 := by
      rw [sq, sq]; exact mul_le_mul h2 h2 (le_of_lt hr_conv_pos) (le_of_lt hr_p0_pos)
    exact le_trans h1 h3
  have hr_conv_sub_U₂ : euclidClosedBall2 0 r_conv ⊆ U₂ :=
    hr_conv_sub_Kp0.trans hKp0_sub_U₂
  have hconv_geod : ∀ (c vc ac : ℝ → Vec2),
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
      ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1 := by
    intro c vc ac hc_cd hc_in hc_hd hvc_hd hc_geod hvc_bd hc0 hc1
    by_contra hnot
    push Not at hnot
    obtain ⟨u₀, hu₀_Icc, hu₀_lt⟩ := hnot
    let I_dom : Set ℝ := Ioo (-1 / 4 : ℝ) (5 / 4)
    have hIcc_sub_dom : Icc (0 : ℝ) 1 ⊆ I_dom :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hc_Kp0 : ∀ u ∈ I_dom, c u ∈ K_p0 := fun u hu =>
      hr_conv_sub_Kp0 (le_of_lt (hc_in u hu).2)
    have hc_U₂ : ∀ u ∈ I_dom, c u ∈ U₂ := fun u hu => hKp0_sub_U₂ (hc_Kp0 u hu)
    have h0_dom : (0 : ℝ) ∈ I_dom := ⟨by norm_num, by norm_num⟩
    have hvc_cd : ContDiffOn ℝ (⊤ : ℕ∞) vc I_dom := by
      rw [contDiffOn_pi]
      intro a
      have hc := contDiffOn_pi.mp hc_cd a
      exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hc).2.congr
        fun t ht => (hc_hd t ht a).deriv.symm
    -- `q_opt`-speed conservation along `(c, vc)`
    let f_spd : ℝ → ℝ := fun u => quadForm2 (q_opt (c u)) (vc u)
    have hf_spd_eq : ∀ u ∈ I_dom, f_spd u = f_spd 0 :=
      optical_speed_constant hU₂_open hq_opt_cd hq_opt_symm hq_opt_det
        (convex_Ioo _ _) h0_dom (fun _ ht => hc_U₂ _ ht) hc_hd hvc_hd hc_geod
    have hvc0_ne : vc 0 ≠ 0 := by
      intro h0
      have hf0 : f_spd 0 = 0 := by
        dsimp [f_spd]; rw [h0]; unfold quadForm2 bilinForm2; simp
      have hvc_zero : ∀ u ∈ Icc (0 : ℝ) 1, vc u = 0 := by
        intro u hu
        by_contra hne
        have hpos := hq_opt_posDef (c u) (hc_U₂ u (hIcc_sub_dom hu)) (vc u) hne
        have heq := hf_spd_eq u (hIcc_sub_dom hu)
        dsimp [f_spd] at heq hf0; linarith
      have hc_eq : ∀ a : Fin 2, c u₀ a = c 0 a := by
        intro a
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r => c r a) (f' := fun _ => (0 : ℝ)) (C := 0)
          (fun r hr => by
            have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, le_trans hr.2 hu₀_Icc.2⟩
            have hd := hc_hd r (hIcc_sub_dom hr_Icc) a
            rw [hvc_zero r hr_Icc] at hd
            exact hd.hasDerivWithinAt)
          (fun _ _ => by simp) (convex_Icc 0 u₀) ⟨le_refl 0, hu₀_Icc.1⟩ ⟨hu₀_Icc.1, le_refl u₀⟩
        simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
        exact hmvt
      have hc_u0_0 : c u₀ = c 0 := by ext a; exact hc_eq a
      rw [hc_u0_0] at hu₀_lt
      linarith [hc0]
    have hvc_ne : ∀ u ∈ I_dom, vc u ≠ 0 := by
      intro u hu h0
      have hfu : f_spd u = 0 := by
        dsimp [f_spd]; rw [h0]; unfold quadForm2 bilinForm2; simp
      have hpos := hq_opt_posDef (c 0) (hc_U₂ 0 ⟨by norm_num, by norm_num⟩) (vc 0) hvc0_ne
      have heq := hf_spd_eq u hu
      dsimp [f_spd] at heq hfu; linarith
    let k : ℝ := Real.sqrt (f_spd 0)
    have hk_sq : ∀ u ∈ I_dom, k ^ 2 = quadForm2 (q_opt (c u)) (vc u) := by
      intro u hu
      have hpos := hq_opt_posDef (c 0) (hc_U₂ 0 ⟨by norm_num, by norm_num⟩) (vc 0) hvc0_ne
      dsimp [k]; rw [Real.sq_sqrt (le_of_lt hpos)]
      exact (hf_spd_eq u hu).symm
    -- Excursion subinterval `(u₁, u₂) ⊆ (0, 1)` around `u₀`
    let g_exc : ℝ → ℝ := fun u => c u 1 - v_S (c u 0)
    have hc_cont_Icc : ContinuousOn c (Icc (0 : ℝ) 1) := hc_cd.continuousOn.mono hIcc_sub_dom
    have hg_exc_cont : ContinuousOn g_exc (Icc (0 : ℝ) 1) := by
      have hc0_cont : ContinuousOn (fun u => c u 0) (Icc (0 : ℝ) 1) :=
        (continuous_apply 0).comp_continuousOn hc_cont_Icc
      have hc1_cont : ContinuousOn (fun u => c u 1) (Icc (0 : ℝ) 1) :=
        (continuous_apply 1).comp_continuousOn hc_cont_Icc
      exact hc1_cont.sub (hv_S_cont.comp hc0_cont fun u hu => (hc_U₂ u (hIcc_sub_dom hu)).1)
    have hg_u0_neg : g_exc u₀ < 0 := by dsimp [g_exc]; linarith [hu₀_lt]
    obtain ⟨u₁, u₂, hu₁_nn, hu₂_le, hu₁_lt_u0, hu0_lt_u2, hg_u1_zero, hg_u2_zero, hneg⟩ :=
      negative_excursion hg_exc_cont (sub_nonneg.mpr hc0) (sub_nonneg.mpr hc1) hu₀_Icc hg_u0_neg
    have hg_lt_on_exc : ∀ u ∈ Ioo u₁ u₂, c u 1 < v_S (c u 0) :=
      fun _ hu => sub_neg.mp (hneg _ hu)
    -- Smooth phase lift
    let g_ϕ : ℝ → ℝ := fun u => k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1)
    have hg_ϕ_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_ϕ I_dom := by
      have hb0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => β_fl 0 (c u)) I_dom :=
        (hβ_fl_cd 0).comp hc_cd hc_U₂
      have hb1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => β_fl 1 (c u)) I_dom :=
        (hβ_fl_cd 1).comp hc_cd hc_U₂
      have hv0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => vc u 0) I_dom :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).comp_contDiffOn
          hvc_cd
      have hv1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => vc u 1) I_dom :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).comp_contDiffOn
          hvc_cd
      exact contDiffOn_const.sub ((hb0.mul hv0).add (hb1.mul hv1))
    obtain ⟨ϕ, hϕ_cd, hϕ_0, hd⟩ :=
      local_angle_primitive isOpen_Ioo (convex_Ioo _ _) h0_dom hg_ϕ_cd
    have hϕ_hd_on : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), HasDerivAt ϕ (g_ϕ t) t :=
      fun t ht => hd t ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    -- Bounds on `k`, `g_ϕ`, `ϕ`, and the `3D`/`4D` lifted velocities
    have hk_bd : k ≤ 4 * M_qβ * r_conv := by
      have hc0_K : c 0 ∈ K_p0 := hc_Kp0 0 h0_dom
      have hmax0 : f_qβ (c 0) ≤ M_qβ := hp_qβ_max hc0_K
      have hrt_le : Real.sqrt (|q_opt (c 0) 0 0| + 2 * |q_opt (c 0) 0 1| + |q_opt (c 0) 1 1|) ≤ M_qβ := by
        dsimp [f_qβ] at hmax0
        linarith [abs_nonneg (β_fl 0 (c 0)), abs_nonneg (β_fl 1 (c 0))]
      exact optical_speed_le (hq_opt_symm _ (hc_U₂ 0 h0_dom)) hr_conv_pos
        (zero_lt_one.trans_le hM_qβ_ge) hrt_le _ (hvc_bd 0 h0_dom)
    have hg_ϕ_abs : ∀ u ∈ I_dom, |g_ϕ u| ≤ 8 * M_qβ * r_conv := by
      intro u hu
      have hmax_u : f_qβ (c u) ≤ M_qβ := hp_qβ_max (hc_Kp0 u hu)
      have hb_sum : |β_fl 0 (c u)| + |β_fl 1 (c u)| ≤ M_qβ := by
        dsimp [f_qβ] at hmax_u
        have hnn := Real.sqrt_nonneg (|q_opt (c u) 0 0| + 2 * |q_opt (c u) 0 1| + |q_opt (c u) 1 1|)
        linarith only [hmax_u, hnn]
      have hv0_le : |vc u 0| ≤ 4 * r_conv :=
        le_trans (by simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (vc u) 0).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd u hu)
      have hv1_le : |vc u 1| ≤ 4 * r_conv :=
        le_trans (by simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (vc u) 1).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd u hu)
      have hβv : |β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1| ≤ 4 * M_qβ * r_conv := by
        calc |β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1|
            ≤ |β_fl 0 (c u) * vc u 0| + |β_fl 1 (c u) * vc u 1| := abs_add_le _ _
          _ = |β_fl 0 (c u)| * |vc u 0| + |β_fl 1 (c u)| * |vc u 1| := by rw [abs_mul, abs_mul]
          _ ≤ |β_fl 0 (c u)| * (4 * r_conv) + |β_fl 1 (c u)| * (4 * r_conv) :=
                add_le_add (mul_le_mul_of_nonneg_left hv0_le (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hv1_le (abs_nonneg _))
          _ = (|β_fl 0 (c u)| + |β_fl 1 (c u)|) * (4 * r_conv) := (add_mul _ _ _).symm
          _ ≤ M_qβ * (4 * r_conv) := mul_le_mul_of_nonneg_right hb_sum (by positivity)
          _ = 4 * M_qβ * r_conv := by ring
      have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
      dsimp [g_ϕ]
      calc |k - (β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1)|
          ≤ |k| + |β_fl 0 (c u) * vc u 0 + β_fl 1 (c u) * vc u 1| := abs_sub _ _
        _ ≤ 4 * M_qβ * r_conv + 4 * M_qβ * r_conv := by
              rw [abs_of_nonneg hk_nn]; exact add_le_add hk_bd hβv
        _ = 8 * M_qβ * r_conv := by ring
    have hϕ_in_box : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), ϕ t ∈ Icc (-δ_ϕ / 2) (δ_ϕ / 2) := by
      intro t ht
      have h0_mem : (0 : ℝ) ∈ Icc (-1 / 8 : ℝ) (9 / 8) := ⟨by norm_num, by norm_num⟩
      have hseg : uIcc 0 t ⊆ Icc (-1 / 8 : ℝ) (9 / 8) :=
        (convex_Icc (-1 / 8 : ℝ) (9 / 8)).ordConnected.uIcc_subset h0_mem ht
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ϕ) (f' := g_ϕ) (C := 8 * M_qβ * r_conv)
        (fun r hr => (hϕ_hd_on r (hseg hr)).hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs]
          exact hg_ϕ_abs r ⟨by linarith only [(hseg hr).1], by linarith only [(hseg hr).2]⟩)
        (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
      rw [hϕ_0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hr_le : r_conv ≤ δ_ϕ / (32 * M_qβ) :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have hM_qβ_pos : 0 < M_qβ := lt_of_lt_of_le zero_lt_one hM_qβ_ge
      have h16 : 16 * M_qβ * r_conv ≤ δ_ϕ / 2 := by
        have h1 : 16 * M_qβ * r_conv ≤ 16 * M_qβ * (δ_ϕ / (32 * M_qβ)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
        have h2 : 16 * M_qβ * (δ_ϕ / (32 * M_qβ)) = δ_ϕ / 2 := by
          field_simp [ne_of_gt hM_qβ_pos]; ring
        linarith only [h1, h2]
      have hϕ_abs : |ϕ t| ≤ δ_ϕ / 2 := by
        calc |ϕ t|
            ≤ 8 * M_qβ * r_conv * |t| := hmvt
          _ ≤ 8 * M_qβ * r_conv * 2 :=
              mul_le_mul_of_nonneg_left ht_abs (by positivity)
          _ = 16 * M_qβ * r_conv := by ring
          _ ≤ δ_ϕ / 2 := h16
      obtain ⟨h1, h2⟩ := abs_le.mp hϕ_abs
      exact ⟨by linarith only [h1], h2⟩
    let z_c : ℝ → Vec3 := fun t => ![ϕ t, c t 0, c t 1]
    let vz_c : ℝ → Vec3 := fun t => ![g_ϕ t, vc t 0, vc t 1]
    let aϕ_c : ℝ → ℝ := fun t =>
      -((∑ a : Fin 2, ∑ b : Fin 2, pderiv2 a (β_fl b) (c t) * vc t a * vc t b) +
        (β_fl 0 (c t) * ac t 0 + β_fl 1 (c t) * ac t 1))
    let az_c : ℝ → Vec3 := fun t => ![aϕ_c t, ac t 0, ac t 1]
    have hz_Kz0 : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), z_c t ∈ K_z0 := fun t ht =>
      ⟨(ϕ t, c t), ⟨hϕ_in_box t ht, hc_Kp0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
       by ext i; fin_cases i <;> rfl⟩
    have hz_Bz : ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), z_c t ∈ B_z :=
      fun t ht => hKz0_sub_Bz (hz_Kz0 t ht)
    let γ : ℝ → Vec3 := fun t => Ψ_flow (z_c t)
    let V : ℝ → Vec3 := fun t => (jacMatrix3 Ψ_flow (z_c t)).mulVec (vz_c t)
    let A_raw : ℝ → Vec3 := fun t =>
      fun m =>
        (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d * az_c t d) +
        (∑ a : Fin 3, ∑ b : Fin 3,
          pderiv3 a (pderiv3 b (fun w => Ψ_flow w m)) (z_c t) * vz_c t a * vz_c t b)
    have hIoo_exc_sub : Ioo u₁ u₂ ⊆ Icc (-1 / 8 : ℝ) (9 / 8) :=
      fun t ht => ⟨by linarith [ht.1, hu₁_nn], by linarith [ht.2, hu₂_le]⟩
    have hIcc_exc_sub : Icc u₁ u₂ ⊆ Icc (-1 / 8 : ℝ) (9 / 8) :=
      fun t ht => ⟨by linarith [ht.1, hu₁_nn], by linarith [ht.2, hu₂_le]⟩
    have hz_cd_sub : ContDiffOn ℝ (⊤ : ℕ∞) z_c (Ioo (-1 / 8 : ℝ) (9 / 8)) := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hsub : Ioo (-1 / 8 : ℝ) (9 / 8) ⊆ I_dom :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      fin_cases i
      · exact hϕ_cd.mono hsub
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).comp_contDiffOn
          hc_cd).mono hsub
      · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).comp_contDiffOn
          hc_cd).mono hsub
    have hγ_cd_sub : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-1 / 8 : ℝ) (9 / 8)) :=
      (contDiffOn_pi.mpr hΨ_cd_Bz).comp hz_cd_sub fun t ht => hz_Bz t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hγ_cd_exc : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo u₁ u₂) :=
      hγ_cd_sub.mono fun t ht => ⟨by linarith [ht.1, hu₁_nn], by linarith [ht.2, hu₂_le]⟩
    have hγ_erg_exc : ∀ t ∈ Ioo u₁ u₂, γ t ∈ S.openErgoregion3 :=
      fun t ht => hBz_erg (z_c t) (hz_Bz t (hIoo_exc_sub ht))
    have hopt_lift_exc : ∀ t ∈ Ioo u₁ u₂,
        (∀ i : Fin 3, HasDerivAt (fun r => z_c r i) (vz_c t i) t) ∧
        (∀ i : Fin 3, HasDerivAt (fun r => vz_c r i) (az_c t i) t) ∧
        quadForm3 (h_opt3 (z_c t)) (vz_c t) = 0 ∧
        ∃ κ : ℝ, ∀ m : Fin 3,
          az_c t m + ∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 h_opt3 (z_c t) m i j * vz_c t i * vz_c t j =
          κ * vz_c t m := by
      intro t ht
      have ht_dom : t ∈ I_dom := ⟨by linarith [ht.1, hu₁_nn], by linarith [ht.2, hu₂_le]⟩
      have hct_U₂ : c t ∈ U₂ := hc_U₂ t ht_dom
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hz_t_le : z_c t 2 ≤ v_S (z_c t 1) := le_of_lt (hg_lt_on_exc t ht)
      have hdβ_t : pderiv2 0 (β_fl 1) (c t) = pderiv2 1 (β_fl 0) (c t) := by
        have hpr : projYS3 (z_c t) = c t := by ext a; fin_cases a <;> rfl
        rw [← hpr]; exact (hmetric_chr_beta_on_le (z_c t) hz_t_Bz hz_t_le).2.2
      obtain ⟨hz_hd_t, hgϕ_hd_t, hnull_t, hpre_t⟩ :=
        opticalWarpedMetric3_null_pregeodesic
          (hρ_sq_pos (c t) hct_U₂)
          (((hρ_sq_cd.contDiffAt (hU₂_open.mem_nhds hct_U₂)).of_le (by simp)).differentiableAt
            one_ne_zero)
          (fun a => (((hβ_fl_cd a).contDiffAt (hU₂_open.mem_nhds hct_U₂)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (fun a b => (((hq_opt_cd a b).contDiffAt (hU₂_open.mem_nhds hct_U₂)).of_le
            (by simp)).differentiableAt one_ne_zero)
          (by filter_upwards [hU₂_open.mem_nhds hct_U₂] with w hw; exact hq_opt_symm w hw)
          (hq_opt_det (c t) hct_U₂)
          hdβ_t
          (by filter_upwards [isOpen_Ioo.mem_nhds ht_dom] with r hr; exact hc_hd r hr)
          (hvc_hd t ht_dom)
          (hc_geod t ht_dom)
          (hk_sq t ht_dom)
          (hϕ_hd_on t (hIoo_exc_sub ht))
      refine ⟨hz_hd_t, ?_, hnull_t, hpre_t⟩
      intro i; fin_cases i
      · exact hgϕ_hd_t
      · exact hvc_hd t ht_dom 0
      · exact hvc_hd t ht_dom 1
    have hγ_hd_exc : ∀ t ∈ Ioo u₁ u₂, ∀ i : Fin 3, HasDerivAt (fun r => γ r i) (V t i) t := by
      intro t ht i
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hΨ_d : DifferentiableAt ℝ (fun w => Ψ_flow w i) (z_c t) :=
        (((hΨ_cd_Bz i).contDiffAt (hBz_open.mem_nhds hz_t_Bz)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc := hasDerivAt_comp_vec3 hΨ_d (hopt_lift_exc t ht).1
      have hval : dirDeriv3 (fun w => Ψ_flow w i) (z_c t) (vz_c t) = V t i := by
        unfold dirDeriv3 V jacMatrix3
        simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rwa [hval] at hc
    have hV_hd_exc : ∀ t ∈ Ioo u₁ u₂, ∀ m : Fin 3, HasDerivAt (fun r => V r m) (A_raw t m) t := by
      intro t ht m
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hJ_hd : ∀ d : Fin 3,
          HasDerivAt (fun r => jacMatrix3 Ψ_flow (z_c r) m d)
            (∑ a : Fin 3, vz_c t a * pderiv3 a (pderiv3 d (fun w => Ψ_flow w m)) (z_c t)) t := by
        intro d
        have hJ_d : DifferentiableAt ℝ (fun w => jacMatrix3 Ψ_flow w m d) (z_c t) :=
          (((contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz m d).contDiffAt
            (hBz_open.mem_nhds hz_t_Bz)).of_le (by simp)).differentiableAt one_ne_zero
        exact hasDerivAt_comp_vec3 hJ_d (hopt_lift_exc t ht).1
      have hsum : HasDerivAt
          (fun r => ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c r) m d * vz_c r d)
          (∑ d : Fin 3,
            ((∑ a : Fin 3, vz_c t a * pderiv3 a (pderiv3 d (fun w => Ψ_flow w m)) (z_c t)) *
              vz_c t d +
             jacMatrix3 Ψ_flow (z_c t) m d * az_c t d)) t :=
        HasDerivAt.fun_sum fun d _ => (hJ_hd d).mul ((hopt_lift_exc t ht).2.1 d)
      have heq_val :
          (∑ d : Fin 3,
            ((∑ a : Fin 3, vz_c t a * pderiv3 a (pderiv3 d (fun w => Ψ_flow w m)) (z_c t)) *
              vz_c t d +
             jacMatrix3 Ψ_flow (z_c t) m d * az_c t d)) = A_raw t m := by
        dsimp [A_raw]; simp only [Fin.sum_univ_three]; ring
      rw [heq_val] at hsum
      have hfn : (fun r => V r m) = fun r => ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c r) m d * vz_c r d := by
        ext r; dsimp [V]; simp [Matrix.mulVec, dotProduct]
      rwa [hfn]
    have hV_ne_exc : ∀ t ∈ Ioo u₁ u₂, V t ≠ 0 := by
      intro t ht h0
      have ht_dom : t ∈ I_dom := ⟨by linarith [ht.1, hu₁_nn], by linarith [ht.2, hu₂_le]⟩
      have hvz_ne : vz_c t ≠ 0 := by
        intro hz0
        apply hvc_ne t ht_dom
        ext a; fin_cases a
        · exact congr_fun hz0 1
        · exact congr_fun hz0 2
      have hJ_unit : IsUnit (jacMatrix3 Ψ_flow (z_c t)).det :=
        hdet_Bz (z_c t) (hz_Bz t (hIoo_exc_sub ht))
      have := congr_arg (jacMatrix3 Ψ_flow (z_c t))⁻¹.mulVec h0
      dsimp [V] at this
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact hvz_ne this
    have hV_null_exc : ∀ t ∈ Ioo u₁ u₂, quadForm3 (h (γ t)) (V t) = 0 := by
      intro t ht
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hz_t_le : z_c t 2 ≤ v_S (z_c t 1) := le_of_lt (hg_lt_on_exc t ht)
      have hpull : quadForm3 (h (γ t)) (V t) = quadForm3 (h_fl (z_c t)) (vz_c t) := by
        dsimp [γ, V, h_fl]; unfold pullbackMetric3 quadForm3 bilinForm3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; ring
      dsimp [h_fl, h] at hpull
      rw [hpull, (hmetric_chr_beta_on_le (z_c t) hz_t_Bz hz_t_le).1]
      exact (hopt_lift_exc t ht).2.2.1
    have hV_pre_exc : ∀ t ∈ Ioo u₁ u₂, ∃ κ : ℝ, ∀ m : Fin 3,
        A_raw t m + ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 h (γ t) m i j * V t i * V t j = κ * V t m := by
      intro t ht
      have hz_t_Bz : z_c t ∈ B_z := hz_Bz t (hIoo_exc_sub ht)
      have hz_t_le : z_c t 2 ≤ v_S (z_c t 1) := le_of_lt (hg_lt_on_exc t ht)
      obtain ⟨κ, hκ⟩ := (hopt_lift_exc t ht).2.2.2
      refine ⟨κ, fun m => ?_⟩
      have hJ_unit : IsUnit (jacMatrix3 Ψ_flow (z_c t)).det :=
        hdet_Bz (z_c t) hz_t_Bz
      have hmaps_Bz_erg : MapsTo Ψ_flow B_z S.openErgoregion3 := fun w hw => hBz_erg w hw
      have hchr_mul : ∀ a b : Fin 3,
          pderiv3 a (pderiv3 b (fun w => Ψ_flow w m)) (z_c t) +
            ∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 h (γ t) m i j *
                jacMatrix3 Ψ_flow (z_c t) i a * jacMatrix3 Ψ_flow (z_c t) j b =
            ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
              christoffel3 h_opt3 (z_c t) d a b := by
        intro a b
        have hc1 := christoffel3_pullbackMetric3_mulVec hBz_open S.isOpen_openErgoregion3
          hmaps_Bz_erg (fun i j => (hh_cd_Ω i j).mono fun _ hq => S.Q_sub_Ω₃ hq.1)
          hh_symm_erg hh_det_erg hΨ_cd_Bz hz_t_Bz hJ_unit m a b
        rw [← hc1]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp [h, h_opt3]
        rw [(hmetric_chr_beta_on_le (z_c t) hz_t_Bz hz_t_le).2.1 d a b]
      have hlhs :
          A_raw t m + ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h (γ t) m i j * V t i * V t j =
            ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
              (az_c t d + ∑ a : Fin 3, ∑ b : Fin 3,
                christoffel3 h_opt3 (z_c t) d a b * vz_c t a * vz_c t b) := by
        calc A_raw t m + ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h (γ t) m i j * V t i * V t j
            = (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d * az_c t d) +
              ∑ a : Fin 3, ∑ b : Fin 3,
                (pderiv3 a (pderiv3 b (fun w => Ψ_flow w m)) (z_c t) +
                  ∑ i : Fin 3, ∑ j : Fin 3,
                    christoffel3 h (γ t) m i j *
                      jacMatrix3 Ψ_flow (z_c t) i a * jacMatrix3 Ψ_flow (z_c t) j b) *
                vz_c t a * vz_c t b := by
              dsimp [A_raw, V]
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
          _ = (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d * az_c t d) +
              ∑ a : Fin 3, ∑ b : Fin 3,
                (∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
                  christoffel3 h_opt3 (z_c t) d a b) * vz_c t a * vz_c t b := by
              simp_rw [hchr_mul]
          _ = ∑ d : Fin 3, jacMatrix3 Ψ_flow (z_c t) m d *
              (az_c t d + ∑ a : Fin 3, ∑ b : Fin 3,
                christoffel3 h_opt3 (z_c t) d a b * vz_c t a * vz_c t b) := by
              simp only [Fin.sum_univ_three]; ring
      rw [hlhs]; simp_rw [hκ]
      dsimp [V]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    -- Bound on `Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t))) ≤ ε₀ / 2` on `Ioo u₁ u₂`
    have hX₄_le : ∀ t ∈ Ioo u₁ u₂,
        Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t))) ≤ ε₀ / 2 := by
      intro t ht
      have ht_dom : t ∈ I_dom := ⟨by linarith only [ht.1, hu₁_nn], by linarith only [ht.2, hu₂_le]⟩
      have hz_K : z_c t ∈ K_z0 := hz_Kz0 t (hIoo_exc_sub ht)
      have hz_B : z_c t ∈ B_z := hKz0_sub_Bz hz_K
      have hM_qβ_pos : 0 < M_qβ := lt_of_lt_of_le zero_lt_one hM_qβ_ge
      let B_vz : ℝ := 8 * M_qβ * r_conv
      have hB_vz_nn : 0 ≤ B_vz := by dsimp [B_vz]; positivity
      have h4r_le_Bvz : 4 * r_conv ≤ B_vz := by
        dsimp [B_vz]
        have h1 : 1 * (4 * r_conv) ≤ (2 * M_qβ) * (4 * r_conv) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM_qβ_ge]) (by positivity)
        have h2 : (2 * M_qβ) * (4 * r_conv) = 8 * M_qβ * r_conv := by ring
        linarith only [h1, h2]
      have hvz_le : ∀ j : Fin 3, |vz_c t j| ≤ B_vz := by
        intro j; fin_cases j
        · exact hg_ϕ_abs t ht_dom
        · have hv0 : |vc t 0| ≤ 4 * r_conv :=
            le_trans (by simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (vc t) 0).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd t ht_dom)
          dsimp [vz_c]; exact hv0.trans h4r_le_Bvz
        · have hv1 : |vc t 1| ≤ 4 * r_conv :=
            le_trans (by simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (vc t) 1).trans (norm_pi_le_euclidNorm2 _)) (hvc_bd t ht_dom)
          dsimp [vz_c]; exact hv1.trans h4r_le_Bvz
      have hrt : Real.sqrt (euclidSq4 (horLift4 S (γ t) (V t))) ≤ K_vel * r_conv := by
        have hsc : K_vel * r_conv = 2 * M_g0 * M_J * B_vz := by dsimp [K_vel, B_vz]; ring
        rw [hsc]
        refine horLift4_mulVec_bound (L := jacMatrix3 Ψ_flow (z_c t)) (J := M_J)
          (hg00_pos_Bz (z_c t) hz_B) hM_g0_ge
          ?_ ?_ hB_vz_nn hvz_le
        · exact (le_add_of_nonneg_right zero_le_one).trans
            (show f_g0 (z_c t) ≤ M_g0 from hz_g0_max hz_K)
        · exact (le_add_of_nonneg_right zero_le_one).trans
            (show f_J (z_c t) ≤ M_J from hz_J_max hz_K)
      refine hrt.trans ?_
      have hr_le : r_conv ≤ ε₀ / (2 * K_vel) := min_le_right _ _
      rw [le_div_iff₀ (by positivity : 0 < 2 * K_vel)] at hr_le
      linarith only [hr_le]
    let K_q0 : Set Vec3 := Ψ_flow '' K_z0
    have hK_q0_cpt : IsCompact K_q0 :=
      hK_z0_cpt.image_of_continuousOn ((contDiffOn_pi.mpr hΨ_cd_Bz).continuousOn.mono hKz0_sub_Bz)
    have hK_q0_sub_Q : K_q0 ⊆ S.Q := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hBz_erg _ (hKz0_sub_Bz hz)).1
    have hγ_cont_Icc : ContinuousOn γ (Icc u₁ u₂) :=
      hγ_cd_sub.continuousOn.mono fun t ht =>
        ⟨by linarith [ht.1, hu₁_nn], by linarith [ht.2, hu₂_le]⟩
    have hγu1_H : γ u₁ ∈ H := by
      have hfr : γ u₁ ∈ frontier H :=
        hBz_graph (z_c u₁)
          (hz_Bz u₁ (hIcc_exc_sub ⟨le_refl u₁, le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2)⟩))
          (by dsimp [z_c]; linarith [hg_u1_zero])
      rw [← hfam.H_compact.isClosed.closure_eq]; exact hfr.1
    have hγu2_H : γ u₂ ∈ H := by
      have hfr : γ u₂ ∈ frontier H :=
        hBz_graph (z_c u₂)
          (hz_Bz u₂ (hIcc_exc_sub ⟨le_of_lt (lt_trans hu₁_lt_u0 hu0_lt_u2), le_refl u₂⟩))
          (by dsimp [z_c]; linarith [hg_u2_zero])
      rw [← hfam.H_compact.isClosed.closure_eq]; exact hfr.1
    have hγu0_H : γ u₀ ∈ H :=
      short_closed_quotient_chord hε₀ hfam hu₁_nn hu₂_le hu₁_lt_u0 hu0_lt_u2
        hK_q0_cpt hK_q0_sub_Q (fun t ht => ⟨z_c t, hz_Kz0 t (hIcc_exc_sub ht), rfl⟩)
        hγ_cont_Icc hγ_cd_exc hγ_erg_exc hγ_hd_exc hV_hd_exc hV_ne_exc hV_null_exc
        hV_pre_exc hX₄_le hγu1_H hγu2_H
    have hγu0_ext : γ u₀ ∈ extDomain3 S P H :=
      hBz_under (z_c u₀)
        (hz_Bz u₀ (hIcc_exc_sub ⟨le_of_lt hu₁_lt_u0, le_of_lt hu0_lt_u2⟩))
        hu₀_lt
    exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 (γ u₀) hγu0_H hγu0_ext
  exact ⟨r_conv, hr_conv_pos, hr_conv_lt_ry, hr_conv_lt_rs, hr_conv_sub_U₂, hconv_geod⟩

end TruthMines.DegenerateErgoregionKillingExtension
