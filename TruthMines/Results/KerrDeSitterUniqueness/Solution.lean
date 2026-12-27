module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement
import TruthMines.Results.KerrDeSitterUniqueness.AllSpinCompactnessAndThroatRigidity
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetricAndSlowRotation
import TruthMines.Results.KerrDeSitterUniqueness.DualVariationalAndWitness
import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
import TruthMines.Results.KerrDeSitterUniqueness.HorizonIndexAndConstraintPropagation
import TruthMines.Results.KerrDeSitterUniqueness.DotsSmallSpinNonCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs of Cosmological (`Λ > 0`) Stationary Axisymmetric Mazur Comparison, Dual Routhian Variational Principle, `E = 0`-Free Frame-Defect & Four-Current Petrov Type-D Rigidity, and Area-Metric Curvature Theory

Proves the six claims of `TruthMines.Results.KerrDeSitterUniqueness.Statement`
in exact 1-to-1 correspondence with `Claim.*`:
- `mazurComparisonAndDualRouthianVariationalPrinciple`
- `frameDefectAndFourCurrentPetrovTypeDRigidity`
- `areaMetricCurvatureAndConditionalSlowRotationRigidity`
- `chiralDiracAndMagicSquarePetrovTypeDCriteria`
- `allSpinCompactnessConservationAndSolitonCoreExclusion`
- `horizonIndexWronskianAndVirasoroConstraintPropagation`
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
    (hrm : 0 ≤ rm) (_hm_le_p : rm ≤ rp) (hrp : 0 < rp) (_hp_lt_c : rp < rc)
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

/-- Proof of `Claim.mazurComparisonAndDualRouthianVariationalPrinciple`. -/
public theorem mazurComparisonAndDualRouthianVariationalPrinciple :
    Claim.mazurComparisonAndDualRouthianVariationalPrinciple := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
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
  · intro Λ s k u Y hΛ hk hk2 hu hu2
    exact routhian_geodesic_second_deriv hΛ hk hk2 hu hu2
  · intro μ Λ a₁ b₁ a₂ b₂ U₁ V₁ a₁f Y₁ dk du₀ dY₀ Hent hμ
      hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ ha₁f hUV_pos heqV heqU heqY hFp hFlux
    exact horizon_area_density_relative_entropy_uniqueness hμ
      hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ ha₁f hUV_pos heqV heqU heqY hFp hFlux
  · intro μ Λ S U V a Y p hμ hO hp hU2 hV2 ha2 hY2 hUp hVp
    exact routhian_euler_lagrange_and_virasoro_equivalence hμ hO hp hU2 hV2 ha2 hY2 hUp hVp
  · intro μ Λ S ρ k u Y p hμ hO hp hρ3 hk2 hu2 hY2
    exact dbar_routhianQuadraticDiffQ_noether_identity hμ hO hp hρ3 hk2 hu2 hY2
  · intro Λ ρ q u k hΛ hρ hq
    exact dual_functional_pointwise_k_maximization hΛ hρ hq u k
  · intro D2G B lam hB hlam hSteklov
    exact dual_functional_second_variation_steklov_coercivity hB hlam hSteklov
  · intro L₀ b s_m hb hsm_nn hsm_lt
    exact lukewarm_kerrNariai_pitchfork_spin_threshold hb hsm_nn hsm_lt

/-- Proof of `Claim.frameDefectAndFourCurrentPetrovTypeDRigidity`. -/
public theorem frameDefectAndFourCurrentPetrovTypeDRigidity :
    Claim.frameDefectAndFourCurrentPetrovTypeDRigidity := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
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
  · intro μ Λ U V a Y lam hS
    dsimp only
    refine ⟨smoothTwoHorizon_gaussBonnet_weyl_integral_and_nonvanishing hS,
      fun Ω_shift hΩ_c1 hΩ_pole hCoerc =>
        smoothTwoHorizon_omega_coercive_petrovTypeD hS Ω_shift hΩ_c1 hΩ_pole hCoerc,
      fun hCone => smoothTwoHorizon_reE_or_negativeBarrier_petrovTypeD hS hCone,
      fun lam₁ lam₂ μc νc hlam₁ hlam₂ hCoerc =>
        smoothTwoHorizon_fourCurrent_petrovTypeD hlam₁ hlam₂ hS hCoerc⟩
  · intro Λ hΛ
    exact staticNariai_smoothTwoHorizon_witness hΛ

/-- Proof of `Claim.areaMetricCurvatureAndConditionalSlowRotationRigidity`. -/
public theorem areaMetricCurvatureAndConditionalSlowRotationRigidity :
    Claim.areaMetricCurvatureAndConditionalSlowRotationRigidity := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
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
  · intro μ Λ S U V a Y p hO hp hU2 hV2 ha2 hUp hVp heqV heqU heqA
    rcases areaSquaredConformalMetric_gaussianCurvature_and_factor_of_two_diameter
      hO hp hU2 hV2 ha2 hUp hVp heqV heqU heqA with ⟨hK, hLow, hDiam⟩
    exact ⟨hK, fun θ ρ_max => hLow, fun dist_h B R₀ => hDiam dist_h B R₀⟩
  · intro ω₀ ℓ σ σ' σ'' hω hℓ hωℓ h0 h'0 h1 h2 hc hODE
    exact duhamel_geodesic_variation_of_constants hω hℓ hωℓ h0 h'0 h1 h2 hc hODE
  · intro μ Λ Y_axis1 Y_axis2 u U V a Y lam hS
    dsimp only
    intro _hAxisSlope _hY_traces hJ hu_nn hu_le hjz_bd hReE_fl
    rcases smoothTwoHorizon_horizonAreas_pos hS with ⟨hAb, hAc⟩
    exact ⟨hAb, hAc,
      smoothTwoHorizon_slowRotation_petrovTypeD hS hAb hAc hJ hu_nn hu_le hjz_bd hReE_fl⟩

/-- Proof of `Claim.chiralDiracAndMagicSquarePetrovTypeDCriteria`. -/
public theorem chiralDiracAndMagicSquarePetrovTypeDCriteria :
    Claim.chiralDiracAndMagicSquarePetrovTypeDCriteria := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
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
  · intro a₂ b₂ k₀ β Q K₂ hab hk₀ hQ_c hQ_d hQ'_d hK_d hODE hQa hQb hQpos hSlopes
    exact cmetric_acceleration_eq_zero_of_equal_axis_slopes hab hk₀ hQ_c hQ_d hQ'_d hK_d hODE
      hQa hQb hQpos hSlopes

/-- Proof of `Claim.allSpinCompactnessConservationAndSolitonCoreExclusion`. -/
public theorem allSpinCompactnessConservationAndSolitonCoreExclusion :
    Claim.allSpinCompactnessConservationAndSolitonCoreExclusion := by
  refine ⟨⟨?_, ?_⟩, ⟨neck_ultracold_spin_ceiling_and_throat_area_excess,
    hyperbolic_throat_geodesic_convexity_and_exp_defect⟩, ⟨?_, ?_⟩, ?_,
    neck_supersolution_half_period_and_short_modulus_bounds, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro μ Λ U V a Y p hU2 hV2 ha2 hUne hVne heqV heqU heqA
    exact pointwise_area_modulus_and_surface_gravity_divergences
      hU2 hV2 ha2 hUne hVne heqV heqU heqA
  · intro μ Λ U V a Y lam hS
    exact ⟨smoothTwoHorizon_global_area_modulus_spin_conservation hS,
      smoothTwoHorizon_principal_eigenvalue_conformal_floor hS,
      smoothTwoHorizon_strutFree_s2_balance_identity hS⟩
  · intro μ Λ S q k u Y S₀ k₀ p hO hp hq2 hk2 hS₀2 hk₀2 hk₀_x hS₀_y hELk hC
    exact universal_throat_virasoro_slice_decomposition
      hO hp hq2 hk2 hS₀2 hk₀2 hk₀_x hS₀_y hELk hC
  · intro μ Λ a₂ b₂ Ωstrip U₁ V₁ a₁f Y₁ dk du₀ dY₀ ha₂ hO hSub
      hJ0 hJ1 hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ hUV heqV heqU heqY hC1 hAxis hEnd
    exact doubly_extremal_soliton_strip_flux_vanishing ha₂ hO hSub
      hJ0 hJ1 hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ hUV heqV heqU heqY hC1 hAxis hEnd
  · intro μ a₁ b₁ a₂ b₂ a E A C f dT₁ dT₂ dMp dMm hμ h₁ h₂
      hfCont hf2_re hf2_im hA1 hB3 hdMp hdMm hdT₁ hdT₂ hL3 hDir
    exact linearized_typeD_antisymmetric_mode_harmonic_and_vanishing hμ h₁ h₂
      hfCont hf2_re hf2_im hA1 hB3 hdMp hdMm hdT₁ hdT₂ hL3 hDir
  · intro μ Λ U V a Y lam hS
    exact smoothTwoHorizon_cosmological_smarr_and_axis_length_laws hS
  · intro μ Λ xs U V a Y lam η Ωη hS hxs_pos hxs_le hOη hSubη hη_c2 hη_bnd
    exact spatial_lapse_capacitary_flux_and_resistance_bound hS hxs_pos hxs_le
      hOη hSubη hη_c2 hη_bnd
  · intro μ hμ
    exact harmonic_measure_half_strip_barrier_and_ratio hμ
  · exact fourCurrent_12_5_4_1_invariant_and_box_coercivity.1
  · intro n2 L A C beta hn2 hL hA hC hB
    rcases fourCurrent_12_5_4_1_invariant_and_box_coercivity.2 n2 L A C beta hn2 hL hA hC hB with
      ⟨h1, h2, h3, h4, _, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro μ Λ U V a Y lam hS
    rcases smoothTwoHorizon_fourCurrent_12_5_4_1_collar_coercivity hS with
      ⟨δ, hδ_mem, hCollar⟩
    refine ⟨δ, hδ_mem, hCollar, fun hCore => ?_⟩
    refine smoothTwoHorizon_fourCurrent_petrovTypeD
      (lam₁ := 12) (lam₂ := 5) (μc := 4) (νc := 1)
      (by norm_num) (by norm_num) hS fun p hp => ?_
    by_cases hp_core : p ∈ orbitRect δ (Real.pi - δ) δ (Real.pi - δ)
    · exact hCore p hp_core
    · rcases hCollar p ⟨hp, hp_core⟩ with ⟨hn2, _, _, _, _, hK11, hDet⟩
      have hK11_pos : 0 < fourCurrentK11 12 5 4 1
          (wirtingerCosmoWeightSq μ Λ U V a p)
          (coulombShearA μ U V Y lam p)
          (coulombShearC μ U V Y lam p)
          (coulombBoostDrift μ V Y lam p) :=
        lt_of_lt_of_le (by positivity) hK11
      have hDet_lt : Complex.normSq (fourCurrentKappa 12 5 4 1
          (wirtingerAreaGrad μ U V p)
          (coulombShearA μ U V Y lam p)
          (coulombShearC μ U V Y lam p)
          (coulombBoostDrift μ V Y lam p)) <
          4 * fourCurrentK11 12 5 4 1
            (wirtingerCosmoWeightSq μ Λ U V a p)
            (coulombShearA μ U V Y lam p)
            (coulombShearC μ U V Y lam p)
            (coulombBoostDrift μ V Y lam p) *
            fourCurrentK22 12 5 4 1
              (wirtingerCosmoWeightSq μ Λ U V a p)
              (coulombShearA μ U V Y lam p)
              (coulombShearC μ U V Y lam p)
              (coulombBoostDrift μ V Y lam p) := by
        have : 0 < (361803 / 5120) * (wirtingerCosmoWeightSq μ Λ U V a p) ^ 2 := by positivity
        linarith [hDet, this]
      exact ⟨hK11_pos, hDet_lt⟩

/-- Proof of `Claim.horizonIndexWronskianAndVirasoroConstraintPropagation`. -/
public theorem horizonIndexWronskianAndVirasoroConstraintPropagation :
    Claim.horizonIndexWronskianAndVirasoroConstraintPropagation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Λ jy a w F y ha2 hw2 hF1
    exact horizon_second_variation_action_angle_identity Λ jy ha2 hw2 hF1
  · intro Λ T A P J_tw hT hA hP2 hP0 hdP0 hJc hJnn
    exact half_horizon_linear_trial_twelve_pi_ceiling hT hA hP2 hP0 hdP0 hJc hJnn
  · intro μ Λ α ρ k u Y p hρ2 hρnn hC hEk hQ
    exact gamma_hessian_rho_and_gauss_curvature_wronskian_positivity μ Λ α hρ2 hρnn hC hEk hQ
  · intro μ Λ lamV S ρ k u Y p hμ hO hp hρ3 hk2 hu2 hY2 hEk hEu hEY hC
    rcases augmented_fredholm_virasoro_constraint_propagation hμ hO hp hρ3 hk2 hu2 hY2
      hEk hEu hEY hC with ⟨h1, h2⟩
    exact ⟨h1, fun D hDm hint hpt hpos => h2 hDm hint hpt hpos⟩

/-- Proof of `Claim.modulusIndependentSmallSpinNonCollapse`. -/
public theorem modulusIndependentSmallSpinNonCollapse :
    Claim.modulusIndependentSmallSpinNonCollapse := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ Λ C_star J S v p hμ hΛ hC hO hp hv3 hharm hsin hgrad
    rcases reparametrized_nariai_routhian_subsolution_identity hμ hΛ hC J hO hp hv3 hharm
      hsin hgrad with ⟨h1, h2, _⟩
    exact ⟨conformalLaplacian_half_log_gradSq_of_harmonic hμ hO hp hv3 hharm hgrad, h1, h2⟩
  · intro Λ C_star hΛ hC
    rcases horizon_cumulative_flux_density_cancellation_and_log_area_bound hΛ hC with ⟨h1, h2⟩
    exact ⟨fun A_i sin_vi vi_X vi_y ki => h1, fun A_b A_c m_b m_c h_b h_c r_b r_c => h2⟩
  · intro Λ S₀ hΛ
    rcases small_spin_modulus_independent_area_floor_and_slow_rotation_entry (S₀ := S₀) hΛ with
      ⟨hpos, _, hentry⟩
    exact ⟨smallSpinSlowRotationWindow Λ S₀, hpos,
      fun J A_b A_c m_b m_c hAb hAc hmb hmc hJw hlog hAb_hi hAc_hi hsig =>
        hentry hAb hAc hmb hmc hJw hlog hAb_hi hAc_hi hsig⟩

end TruthMines.Results.KerrDeSitterUniqueness
