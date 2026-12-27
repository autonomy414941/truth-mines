module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement
import TruthMines.Results.KerrDeSitterUniqueness.LinearDiracAndAreaUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs of Cosmological (`Λ > 0`) Stationary Axisymmetric Boundary & Horizon Uniqueness and All-Spin `N = 2` Petrov Type-D Rigidity

Proves the two flagship claims of `TruthMines.Results.KerrDeSitterUniqueness.Statement`
in exact 1-to-1 correspondence with `Claim.*`:
- `stationaryAxisymmetricMazurBoundaryUniqueness`
- `allSpinPetrovTypeDRigidity`
-/

namespace TruthMines.Results.KerrDeSitterUniqueness

open Set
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
  refine ⟨?_, ?_, ?_⟩
  · intro M₁ M₂ _ _ _ _ _ _ g₁ D₁ hgm₁ ht₁ c₁ g₂ D₂ hgm₂ ht₂ c₂
      Λ a₁ b₁ a₂ b₂ t₁ φ₁ t₂ φ₂ a₀ a₁w Ω X₁ w₁ Y₁ X₂ w₂ Y₂ hΛ h₁ h₂ hFlux
    exact global_native_de_sitter_mazur_uniqueness hΛ h₁ h₂ hFlux
  · intro Λ l rm rp rc M a p hl hΛ_eq hrm hm_le_p hrp hp_lt_c ha2 h2M h1 hp
    have hmem := kds_mem_exteriorDomain_of_vieta hl hΛ_eq hrm hm_le_p hrp hp_lt_c ha2 h2M h1 hp
    have hΛ_nn : 0 ≤ Λ := by linarith
    have hrc : 0 < rc := lt_trans hrp hp_lt_c
    have hM_nn : 0 ≤ M := by
      have : 0 ≤ 2 * M := by rw [h2M]; positivity
      linarith
    exact ⟨hmem, kds_current_divergence_eq_source hΛ_nn hM_nn hmem,
      kds_lorentzian_signature hΛ_nn hM_nn hmem⟩
  · refine ⟨?_, ?_⟩
    · intro Λ s k u Y hΛ hk hk2 hu hu2
      exact routhian_geodesic_second_deriv hΛ hk hk2 hu hu2
    · intro μ Λ a₁ b₁ a₂ b₂ U₁ V₁ a₁f Y₁ dk du₀ dY₀ Hent hμ
        hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ ha₁f hUV_pos heqV heqU heqY hFp hFlux
      exact horizon_area_density_relative_entropy_uniqueness hμ
        hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ ha₁f hUV_pos heqV heqU heqY hFp hFlux

/-- Proof of `Claim.allSpinPetrovTypeDRigidity`. -/
public theorem allSpinPetrovTypeDRigidity :
    Claim.allSpinPetrovTypeDRigidity := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro μ a₁ b₁ a₂ b₂ normSqV Qr Qi a W tau h₁ h₂ hCont hNonneg hBnd hC2 hS8
    exact half_plane_gradient_free_typeD_uniqueness μ h₁ h₂ hCont hNonneg hBnd hC2 hS8
  · intro μ a₁ b₁ a₂ b₂ U δv a W hμ h₁ h₂ hO hSub hδv ha_cont hW_cont hW_pos hDir hPDE
    exact infinitesimal_non_bifurcation_dirichlet hμ h₁ h₂ hO hSub hδv ha_cont hW_cont hW_pos hDir hPDE
  · intro μ Λ a₁ b₁ a₂ b₂ U a ReE h₁ h₂ hO hSub ha hReE hEqA hNx hNy
    exact weyl_re_gauss_bonnet_mean_value μ Λ h₁ h₂ hO hSub ha hReE hEqA hNx hNy
  · intro μ a₁ b₁ a₂ b₂ U a logAbsE K Qr WL h₁ h₂ hO hSub ha hlogE hQr_c hWL_c hWL_p
      hGauss hBianchi hNxA hNyA hNxE hNyE
    exact petrov_qr_mean_value_and_halfspace_uniqueness μ h₁ h₂ hO hSub ha hlogE hQr_c hWL_c hWL_p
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
      hQr ha hlogE hWL_c hWL_p hEWr_nn hQr_bnd hStatic hGauss hBianchi hNxA hNyA hNxE hNyE
    exact static_cone_free_typeD_on_rect μ h₁ h₂ hO hSub
      hQr ha hlogE hWL_c hWL_p hEWr_nn hQr_bnd hStatic hGauss hBianchi hNxA hNyA hNxE hNyE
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
