module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetricAndSlowRotation
import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs of Cosmological (`Λ > 0`) Stationary Axisymmetric Boundary & Horizon Uniqueness, `E = 0`-Free Frame-Defect & Four-Current Rigidity, Area-Metric Slow-Rotation Uniqueness, and All-Spin `N = 2` Petrov Type-D Theory

Proves the four flagship claims of `TruthMines.Results.KerrDeSitterUniqueness.Statement`
in exact 1-to-1 correspondence with `Claim.*`:
- `stationaryAxisymmetricMazurBoundaryUniqueness`
- `frameDefectAndFourCurrentZeroFreeRigidity`
- `areaMetricAndSlowRotationUniqueness`
- `allSpinPetrovTypeDRigidity`
-/

namespace TruthMines.Results.KerrDeSitterUniqueness

open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter

private theorem kds_mem_exteriorDomain_of_vieta
    {Λ l rm rp rc M a : ℝ} {p : OrbitPlane}
    (hl : 0 < l) (hΛ_eq : Λ = 3 * l)
    (hrm : 0 ≤ rm) (hm_le_p : rm ≤ rp) (hrp : 0 < rp) (_hp_lt_c : rp < rc)
    (ha2 : a ^ 2 = l * (rm * rp * rc * (rm + rp + rc)))
    (h2M : 2 * M = l * ((rp + rc) * (rm + rp) * (rm + rc)))
    (h1 : 1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a ^ 2)
    (hp : p ∈ Ioo rp rc ×ˢ Ioo (-1 : ℝ) 1) :
    p ∈ kdsExteriorDomain Λ M a := by
  have hr : 0 < p.1 := lt_trans hrp hp.1.1
  have hu : p.2 ^ 2 < 1 := by nlinarith [hp.2.1, hp.2.2]
  have hDr : 0 < kdsDeltaR Λ M a p := by
    unfold kdsDeltaR
    have hl_div : Λ / 3 = l := by linarith
    rw [hl_div, kds_vieta_quartic_factorization p.1 ha2 h2M h1]
    have h1_pos : 0 < p.1 - rm := by linarith [hp.1.1]
    have h2_pos : 0 < p.1 - rp := sub_pos.mpr hp.1.1
    have h3_pos : 0 < rc - p.1 := sub_pos.mpr hp.1.2
    have h4_pos : 0 < p.1 + rm + rp + rc := by linarith [hp.1.1, hp.1.2]
    have hprod : 0 < l * (p.1 - rm) * (p.1 - rp) * (rc - p.1) * (p.1 + rm + rp + rc) := by
      positivity
    linarith
  exact ⟨hr, hu, hDr⟩

/-- Proof of `Claim.stationaryAxisymmetricMazurBoundaryUniqueness`. -/
public theorem stationaryAxisymmetricMazurBoundaryUniqueness :
    Claim.stationaryAxisymmetricMazurBoundaryUniqueness := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro M₁ M₂ _ _ _ _ _ _ g₁ D₁ hgm₁ ht₁ c₁ g₂ D₂ hgm₂ ht₂ c₂
      Λ a₁ b₁ a₂ b₂ t₁ φ₁ t₂ φ₂ a₀ a₁w Ω X₁ w₁ Y₁ X₂ w₂ Y₂ hΛ h₁ h₂ hFlux
    exact global_native_de_sitter_mazur_uniqueness hΛ h₁ h₂ hFlux
  · intro Λ l rm rp rc M a p hl hΛ_eq hrm hm_le_p hrp hp_lt_c ha2 h2M h1 hp
    have hmem := kds_mem_exteriorDomain_of_vieta hl hΛ_eq hrm hm_le_p hrp hp_lt_c ha2 h2M h1 hp
    have hΛ_nn : 0 ≤ Λ := by linarith
    have hM_nn : 0 ≤ M := by
      have : 0 < rc := lt_trans hrp hp_lt_c
      have : 0 ≤ 2 * M := by rw [h2M]; positivity
      linarith
    exact ⟨hmem, kds_current_divergence_eq_source hΛ_nn hM_nn hmem,
      kds_lorentzian_signature hΛ_nn hM_nn hmem⟩
  · intro l rm rp rc a2 hl hrm hm_le_p hrp hp_le_c ha2 h1
    rcases kds_subextremal_spin_lt_horizon_and_coulomb_boost_pos hl hrm hm_le_p hrp hp_le_c ha2 h1 with
      ⟨hspin, hPQ⟩
    refine ⟨hspin, fun Λ M a p hΛ hM hr hu hDr => ?_⟩
    rcases hPQ Λ M a p hΛ hM hr hu hDr with ⟨h1, _, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · refine ⟨?_, ?_⟩
    · intro Λ s k u Y hΛ hk hk2 hu hu2
      exact routhian_geodesic_second_deriv hΛ hk hk2 hu hu2
    · intro μ Λ a₁ b₁ a₂ b₂ U₁ V₁ a₁f Y₁ dk du₀ dY₀ Hent hμ
        hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ ha₁f hUV_pos heqV heqU heqY hFp hFlux
      exact horizon_area_density_relative_entropy_uniqueness hμ
        hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ ha₁f hUV_pos heqV heqU heqY hFp hFlux

/-- Proof of `Claim.frameDefectAndFourCurrentZeroFreeRigidity`. -/
public theorem frameDefectAndFourCurrentZeroFreeRigidity :
    Claim.frameDefectAndFourCurrentZeroFreeRigidity := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro μ Λ U V a Y lam p hμ hΛ hU2 hV2 ha2 hY2 hlam2 hUp hVp heqV heqU heqY heqA hCoul
    rcases conformal_wirtinger_b3_b4_of_einstein hμ hU2 hV2 ha2 hY2 hlam2 hUp hVp
      heqV heqU heqY heqA hCoul with ⟨hB4a, hB4b, _, _, hB3⟩
    exact ⟨hB4a, hB4b, hB3, weyl_pos_at_coulombShear_zero μ Λ U V a Y lam p hΛ⟩
  · intro μ Λ U V a Y p hμ hU hV hYx
    exact theorem6_opposite_imWeyl_along_axes hμ hU hV hYx
  · intro μ Λ S U V a Y lam hμ hO hU3 hV3 ha3 hY3 hlam3 hUne hVne
      heqV heqU heqY heqA hvirS hvirI hCoul
    dsimp only
    intro p hp
    rcases einstein_implies_full_frame_defect_and_bochner_system hμ hO
      hU3 hV3 ha3 hY3 hlam3 hUne hVne heqV heqU heqY heqA hvirS hvirI hCoul p hp with
      ⟨hB1, _, hL34, hEq12, _, hDivRe, hDivIm⟩
    exact ⟨hB1, hL34, hEq12, hDivRe, hDivIm⟩
  · intro μ a₁ b₁ a₂ b₂ ρ lam a n2 E Np Nm L Sz jz beta A C T₁ T₂ Mp Mm Ω hμ
      hF0 hF1 hρ hlam hT1 hT2 hΩ hρ_pos hdbar_rho hbeta hA hC hEqI hEqII hCoerc hFlux
      hEre hEim hAc hCc hLc hMp hMm hL3 hL4 hB1z hB1zb hEx
    exact frame_defect_vanishing_and_typeD_of_omega_coercive hμ
      hF0 hF1 hρ hlam hT1 hT2 hΩ hρ_pos hdbar_rho hbeta hA hC hEqI hEqII hCoerc hFlux
      hEre hEim hAc hCc hLc hMp hMm hL3 hL4 hB1z hB1zb hEx
  · intro n2 L Sz jz hn2 hL hReE hjz
    exact theorem8_reE_nonneg_low_twist_coercive hn2 hL hReE hjz
  · intro n2 L Sz jz hn2 hL hReE hjz
    exact theorem11_negative_reE_barrier_coercive hn2 hL hReE hjz
  · intro μ lam₁ lam₂ μc νc a₁ b₁ a₂ b₂ ρ a n2 E Np Nm L beta A C T₁ T₂ Mp Mm
      hμ hlam₁ hlam₂ hF0 hF1 hρ hA1 hC1 hT1 hT2 hρ_pos hdbar_rho hdz_rho
      hB3A hB3C hEqI hEqII hCoerc hFlux hEre hEim hLc hMp hMm hL3 hL4 hB1z hB1zb hEx
    exact theorem10_four_current_vanishing_and_typeD hμ hlam₁ hlam₂
      hF0 hF1 hρ hA1 hC1 hT1 hT2 hρ_pos hdbar_rho hdz_rho
      hB3A hB3C hEqI hEqII hCoerc hFlux hEre hEim hLc hMp hMm hL3 hL4 hB1z hB1zb hEx
  · intro μ Λ U V a Y Ωopen p hμ hΛ hO hp hU3 hV3 ha2 hY2 hUne hVne
      heqV heqU heqY heqA hvirS hvirI
    exact theorem12_hyperbolic_curvature_cosmo_weight hμ hΛ hO hp hU3 hV3 ha2 hY2 hUne hVne
      heqV heqU heqY heqA hvirS hvirI
  · intro μ p hμ hs1 hs2
    exact theorem17_trig_hyperbolic_supersolution hμ hs1 hs2
  · intro μ Λ U V a Y lam hS
    dsimp only
    refine ⟨smoothTwoHorizon_gaussBonnet_weyl_integral_and_nonvanishing hS,
      fun Ω_shift hΩ_c1 hΩ_pole hCoerc =>
        smoothTwoHorizon_omega_coercive_petrovTypeD hS Ω_shift hΩ_c1 hΩ_pole hCoerc,
      fun hCone => smoothTwoHorizon_reE_or_negativeBarrier_petrovTypeD hS hCone,
      fun lam₁ lam₂ μc νc hlam₁ hlam₂ hCoerc =>
        smoothTwoHorizon_fourCurrent_petrovTypeD hlam₁ hlam₂ hS hCoerc⟩

/-- Proof of `Claim.areaMetricAndSlowRotationUniqueness`. -/
public theorem areaMetricAndSlowRotationUniqueness :
    Claim.areaMetricAndSlowRotationUniqueness := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro μ Λ U V a Y Ωopen p hμ hO hp hU2 hV2 hUV heqV heqU heqA hvirS hvirI
    exact (bakry_emery_four_ricci_identities_and_lower_bound (Λ := Λ) (a := a) (Y := Y)
      hμ hO hp hU2 hV2 hUV).2.2.2 heqV heqU heqA hvirS hvirI
  · intro μ Λ c U V a Y p hU2 hV2 hY2 hUp hVp heqV heqY
    rcases area_metric_r6_and_r7_twist_identities μ Λ c (a := a) hU2 hV2 hY2 hUp.ne' hVp.ne' with
      ⟨hR6, hR6_sq, hR7⟩
    refine ⟨?_, hR6_sq hUp hVp heqV heqY, ?_⟩
    · rw [heqV, heqY] at hR6
      simp only [zero_div, mul_zero, sub_zero] at hR6
      linarith
    · rw [heqV, heqY] at hR7
      linarith
  · intro μ Λ a₁ b₁ a₂ b₂ B w q a jSq hΛ h₁ h₂ hB hqc hq2 hw1 hwp hjnn hBnd hPDE
    exact area_metric_r7_quotient_max_principle μ Λ hΛ h₁ h₂ hB hqc hq2 hw1 hwp hjnn hBnd hPDE
  · intro ω₀ ℓ σ σ' σ'' hω hℓ hωℓ h0 h'0 h1 h2 hc hODE
    exact duhamel_geodesic_variation_of_constants hω hℓ hωℓ h0 h'0 h1 h2 hc hODE
  · intro μ Λ Ab Ac J θ u a₁ b₁ a₂ b₂ ρ lam a E Np Nm L Sz jz beta A C T₁ T₂ Mp Mm
      hμ hΛ hAb hAc hJ hθ_nn h4θ hu_nn hu_le
      x Nstar n2 hF0 hF1 hρ hlam hT1 hT2 hρ_pos hdbar_rho hbeta hA hC hEqI hEqII hBounds hFlux
      hEre hEim hAc_c hCc_c hLc_c hMp hMm hL3 hL4 hB1z hB1zb hEx
    have hscale := theorem16b_slow_rotation_threshold_scaling hΛ hAb hAc hJ
    have hθ_le : θ ≤ 1 / 100 := by
      have : 4 * θ * Λ ≤ 4 * (1 / 100) * Λ := h4θ.trans hscale.2
      nlinarith
    have h16a := theorem16a_gap_closure_and_coercivity hΛ hθ_nn hθ_le hu_nn hu_le
    refine ⟨h16a.2.2.2.1, ?_⟩
    have hΩ_c1 :
        ContDiffOn ℝ 1 (fun q : OrbitPlane => ((0 : ℂ)).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
        ContDiffOn ℝ 1 (fun q : OrbitPlane => ((0 : ℂ)).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) :=
      ⟨contDiffOn_const, contDiffOn_const⟩
    have hCoerc : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        0 < frameDefectHermitianK11
              (Complex.normSq (L p) + (Λ / 3) * Real.exp (2 * a p)) (Sz p) (jz p) 0 ∧
        0 < frameDefectHermitianK22
              (Complex.normSq (L p) + (Λ / 3) * Real.exp (2 * a p)) (Sz p) (jz p) 0 ∧
        Complex.normSq
            (frameDefectHermitianK12 (L p) (Sz p) (jz p) 0
              (dbarConformal μ (fun _ => (0 : ℂ)) p)) <
          frameDefectHermitianK11
              (Complex.normSq (L p) + (Λ / 3) * Real.exp (2 * a p)) (Sz p) (jz p) 0 *
            frameDefectHermitianK22
              (Complex.normSq (L p) + (Λ / 3) * Real.exp (2 * a p)) (Sz p) (jz p) 0 := by
      intro p hp
      have hdbar0 : dbarConformal μ (fun _ : OrbitPlane => (0 : ℂ)) p = 0 := by
        unfold dbarConformal
        have hx0 : dxConformal (fun _ : OrbitPlane => ((0 : ℂ)).re) p = 0 := directional_const _
        have hy0 : dyConformal (fun _ : OrbitPlane => ((0 : ℂ)).re) p = 0 := directional_const _
        have hxi : dxConformal (fun _ : OrbitPlane => ((0 : ℂ)).im) p = 0 := directional_const _
        have hyi : dyConformal (fun _ : OrbitPlane => ((0 : ℂ)).im) p = 0 := directional_const _
        rw [hx0, hy0, hxi, hyi]; simp
      rw [hdbar0]
      exact h16a.2.2.2.2.2.2.2 (Real.exp (2 * a p)) (L p) (Sz p) (jz p) (Real.exp_pos _)
        (hBounds p hp).1 (hBounds p hp).2
    exact frame_defect_vanishing_and_typeD_of_omega_coercive (Ω := fun _ => (0 : ℂ)) hμ
      hF0 hF1 hρ hlam hT1 hT2 hΩ_c1 hρ_pos hdbar_rho hbeta hA hC hEqI hEqII hCoerc hFlux
      hEre hEim hAc_c hCc_c hLc_c hMp hMm hL3 hL4 hB1z hB1zb hEx
  · intro μ Λ Ab Ac J u U V a Y lam hS hAb hAc hJ hu_nn hu_le hjz_bd hReE_fl
    exact smoothTwoHorizon_slowRotation_petrovTypeD hS hAb hAc hJ hu_nn hu_le hjz_bd hReE_fl
  · intro Λ c₁ C₃ hΛ hc₁ hC₃
    exact all_spin_universal_komar_angular_momentum_bound hΛ hc₁ hC₃

/-- Proof of `Claim.allSpinPetrovTypeDRigidity`. -/
public theorem allSpinPetrovTypeDRigidity :
    Claim.allSpinPetrovTypeDRigidity := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro μ a₁ b₁ a₂ b₂ normSqV Qr Qi a W tau h₁ h₂ hCont hNonneg hBnd hC2 hS8
    exact half_plane_gradient_free_typeD_uniqueness μ h₁ h₂ hCont hNonneg hBnd hC2 hS8
  · intro μ a₁ b₁ a₂ b₂ δv a W h₁ h₂ hCont hδv hW_pos hDir hPDE
    exact infinitesimal_non_bifurcation_dirichlet μ h₁ h₂ hCont hδv hW_pos hDir hPDE
  · intro μ Λ a₁ b₁ a₂ b₂ U a ReE h₁ h₂ hO hSub ha hReE hEqA hNx hNy
    exact weyl_re_gauss_bonnet_mean_value μ Λ h₁ h₂ hO hSub ha hReE hEqA hNx hNy
  · intro μ a₁ b₁ a₂ b₂ U a logAbsE K Qr WL h₁ h₂ hO hSub ha hlogE hQr_c hWL_p
      hGauss hBianchi hNxA hNyA hNxE hNyE
    exact petrov_qr_mean_value_and_halfspace_uniqueness μ h₁ h₂ hO hSub ha hlogE hQr_c hWL_p
      hGauss hBianchi hNxA hNyA hNxE hNyE
  · intro μ a₁ b₁ a₂ b₂ U c Xp v Rp Rm ϑ w₁ w₂ hμ h₁ h₂ hO hSub hFre hFim
      hv_c hXp_c hRp_c hRm_c hϑ_c hw₁_c hw₂_c hv_bnd hDbar hw_pos hPhase
    exact phase_rotated_s7_integral_uniqueness hμ h₁ h₂ hO hSub hFre hFim
      hv_c hXp_c hRp_c hRm_c hϑ_c hw₁_c hw₂_c hv_bnd hDbar hw_pos hPhase
  · intro a₁ b₁ a₂ b₂ w gp gt zr zi WL hzr hzi hw hgp hgt hw_nn hQr_dom
      hDivRe hDivIm hDivGp hCone hFlux
    exact global_magic_square_typeD_exhaustion hzr hzi hw hgp hgt hw_nn hQr_dom
      hDivRe hDivIm hDivGp hCone hFlux
  · intro Λ l rm rp rc M a p hl hΛ_eq hrm hm_le_p hrp hp_lt_c ha2 h2M h1 hp
    have hmem := kds_mem_exteriorDomain_of_vieta hl hΛ_eq hrm hm_le_p hrp hp_lt_c ha2 h2M h1 hp
    exact kds_strictly_inside_magic_square_cone hl hΛ_eq hrm hm_le_p hrp hp_lt_c.le
      hp.1.1.le hmem.2.1 hmem.2.2 ha2 h2M h1
  · intro μ a₁ b₁ a₂ b₂ U Qr a logAbsEW K WL EWr b₀ b₁d h₁ h₂ hO hSub
      hQr_c hQr ha hlogE hWL_p hEWr_nn hQr_bnd hStatic hGauss hBianchi hNxA hNyA hNxE hNyE
    exact static_cone_free_typeD_on_rect μ h₁ h₂ hO hSub
      hQr_c hQr ha hlogE hWL_p hEWr_nn hQr_bnd hStatic hGauss hBianchi hNxA hNyA hNxE hNyE
  · intro K zr zi coneLHS WL hK hzr_c hzi_c hLHS_c hWL_c hBase hTD_in hCone_imp
    exact connected_family_all_spin_typeD_rigidity hK hzr_c hzi_c hLHS_c hWL_c hBase hTD_in hCone_imp
  · intro μ a₁ b₁ a₂ b₂ U a logAbsEW K Qr WL hμ h₁ h₂ hO hSub ha hlogE
      hGauss hBianchi hNxA hNyA hNxE hNyE hTD
    exact (upsilon_const_on_rect_of_typeD hμ h₁ h₂ hO hSub ha hlogE
      hGauss hBianchi hNxA hNyA hNxE hNyE hTD).2
  · intro dbarRp dbarRm dbarUp jz Qc Vz Vb hPlus hMinus hTD
    exact golden_master_chiral_sum_holomorphic_of_typeD dbarRp dbarRm dbarUp jz Qc Vz Vb hPlus hMinus hTD
  · intro a₂ b₂ k₀ β Q K₂ hab hk₀ hQ_c hQ_d hQ'_d hK_d hODE hQa hQb hQpos hSlopes
    exact cmetric_acceleration_eq_zero_of_equal_axis_slopes hab hk₀ hQ_c hQ_d hQ'_d hK_d hODE
      hQa hQb hQpos hSlopes

end TruthMines.Results.KerrDeSitterUniqueness
