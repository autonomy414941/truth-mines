/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.BrinkmannAndAxisymVacuum
import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.ClosedFormPhotonTorus
import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.OpticalGaussianCurvature
import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.VanStockumPhotonBlister

/-!
# Closed-Form 4D Pure-Vacuum Photon Tori, Off-Shell Optical Gaussian Curvature, and Structural No-Go Theorems for `T`-Invariant `C²` Carleman Ergoregion Sweeps

Main entry point for `TruthMines.Results.VacuumPhotonTorusCarlemanObstruction`, exporting the four
public headline theorems in exact 1-to-1 bijection with `Statement.lean` together with private
concrete non-vacuity and hypothesis-instantiation witnesses:

1. `closed_form_vacuum_photon_torus_family`: proves `Claim.closed_form_vacuum_photon_torus_family`
   (infinite family `n ≥ 1` of explicit rational 4D pure-vacuum metrics `photonTorusMetric4 n` on
   `photonTorusDomain4` with `ρ_W ≡ 1`, global temporal coordinate `t`, `2π`-quotient causal
   acyclicity `NoQuotientClosedCausalCurve4`, closed optical geodesic circle
   `|w|^{2 n} = 1 / (n + 1)` enclosing Gauss–Bonnet curvature `2π`, and global future-directed
   zero-energy 4D null geodesic lift `γ_n`).
2. `van_stockum_nonconstant_area_photon_torus`: proves
   `Claim.van_stockum_nonconstant_area_photon_torus` (general pure-vacuum van Stockum family with
   `∇ρ_W = ∂_ρ ≠ 0` and degree-4 cylindrical-harmonic polynomial `vanStockumBlisterPoly2` producing
   a strict interior optical blister around `(1, 0)` with `K_q(1, 0) = 9 / 32 > 0`).
3. `offshell_and_vacuum_optical_gaussian_curvature_identity`: proves
   `Claim.offshell_and_vacuum_optical_gaussian_curvature_identity` (exact off-shell 4D Ricci
   decomposition of zero-energy optical Gaussian curvature `K_q` and its pure-vacuum collapse
   `K_q = (ρ_W² / (X e^{2 κ})) ((|∇X|² + |∇ψ|²) / (4 X²) - |∇ρ_W|² / ρ_W²)`).
4. `no_t_invariant_carleman_sweep_across_vacuum_photon_torus`: proves
   `Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus` (universal contact-extremum
   no-go theorem for arbitrary finite nonempty polygonal V-valley families of `T`-invariant,
   azimuthally periodic `C²` Carleman weights along quotient-periodic zero-energy 4D null
   geodesics, instantiated unconditionally on `photonTorusMetric4 1` inside `{x₂² + x₃² ≤ 3 / 4}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.VacuumPhotonTorusCarlemanObstruction

/-- **Headline Theorem 1 — Infinite Closed-Form Rational 4D Pure-Vacuum Stably Causal, CTC-Free
Photon-Torus Family (`n ≥ 1`, `ρ_W ≡ 1`)**: proves `Claim.closed_form_vacuum_photon_torus_family`. -/
public theorem closed_form_vacuum_photon_torus_family :
    Claim.closed_form_vacuum_photon_torus_family :=
  closed_form_vacuum_photon_torus_family_holds

/-- **Headline Theorem 2 — Non-Constant Weyl Area Element (`∇ρ_W ≠ 0`) van Stockum Pure-Vacuum
Photon-Blister Theorem**: proves `Claim.van_stockum_nonconstant_area_photon_torus`. -/
public theorem van_stockum_nonconstant_area_photon_torus :
    Claim.van_stockum_nonconstant_area_photon_torus :=
  van_stockum_nonconstant_area_photon_torus_holds

/-- **Headline Theorem 3 — Exact Off-Shell 4D Ricci and On-Shell Pure-Vacuum Optical Gaussian
Curvature Formula**: proves `Claim.offshell_and_vacuum_optical_gaussian_curvature_identity`. -/
public theorem offshell_and_vacuum_optical_gaussian_curvature_identity :
    Claim.offshell_and_vacuum_optical_gaussian_curvature_identity :=
  offshell_and_vacuum_optical_gaussian_curvature_identity_holds

/-- **Headline Theorem 4 — Universal Structural No-Go Theorem for Smooth and Polygonal V-Valley
`T`-Invariant `C²` Carleman Ergoregion Sweeps**: proves
`Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus`. -/
public theorem no_t_invariant_carleman_sweep_across_vacuum_photon_torus :
    Claim.no_t_invariant_carleman_sweep_across_vacuum_photon_torus :=
  no_t_invariant_carleman_sweep_across_vacuum_photon_torus_holds

/-! ### Private Non-Vacuity and Hypothesis-Instantiation Witnesses -/

private theorem nonvacuity_photonTorus_one_and_offshell_curvature_witness :
    mkVec4 0 0 0 0 ∈ photonTorusDomain4 ∧
    ((0 : ℝ), (0 : ℝ)) ∈ unitDisk2 ∧
    SatisfiesEinsteinVacuum4 (photonTorusMetric4 1) photonTorusDomain4 ∧
    NoQuotientClosedCausalCurve4 (photonTorusMetric4 1) (2 * Real.pi) photonTorusDomain4 ∧
    (∃ γ₁ : ℝ → Vec4,
      IsZeroEnergyNullGeodesic4 (photonTorusMetric4 1) stationaryVec4 photonTorusDomain4 γ₁ ∧
      ∀ s : ℝ, ((γ₁ s 2) ^ 2 + (γ₁ s 3) ^ 2) = 1 / 2) ∧
    conformalGaussianCurvature2
      (fun p =>
        photonTorusNorm2 1 p *
          Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p))) / (1 : ℝ) ^ 2)
      (0, 0) =
      ((1 : ℝ) ^ 2 /
        (photonTorusNorm2 1 (0, 0) *
          Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 (0, 0)))))) *
        ((gradSq2 (photonTorusNorm2 1) (0, 0) +
            ((photonTorusNorm2 1 (0, 0)) ^ 4 / (1 : ℝ) ^ 2) *
              gradSq2 (fun q => (photonTorusNorm2 1 q + 1) / photonTorusNorm2 1 q) (0, 0)) /
          (4 * (photonTorusNorm2 1 (0, 0)) ^ 2) -
          gradSq2 (fun _ => (1 : ℝ)) (0, 0) / (1 : ℝ) ^ 2 +
          (1 / 2 : ℝ) *
            (ricci4
                (stationaryAxisymMetric4 (photonTorusNorm2 1)
                  (fun p => photonTorusNorm2 1 p + 1)
                  (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                  (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p)))))
                (mkVec4 0 0 0 0) 2 2 +
              ricci4
                (stationaryAxisymMetric4 (photonTorusNorm2 1)
                  (fun p => photonTorusNorm2 1 p + 1)
                  (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                  (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p)))))
                (mkVec4 0 0 0 0) 3 3) +
          (Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 (0, 0)))) /
              photonTorusNorm2 1 (0, 0)) *
            ricci4
              (stationaryAxisymMetric4 (photonTorusNorm2 1)
                (fun p => photonTorusNorm2 1 p + 1)
                (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p)))))
              (mkVec4 0 0 0 0) 0 0 -
          (3 / 2 : ℝ) * Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 (0, 0)))) *
            ((stationaryAxisymMetric4 (photonTorusNorm2 1)
                (fun p => photonTorusNorm2 1 p + 1)
                (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p))))
                (mkVec4 0 0 0 0))⁻¹ 0 0 *
              ricci4
                (stationaryAxisymMetric4 (photonTorusNorm2 1)
                  (fun p => photonTorusNorm2 1 p + 1)
                  (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                  (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p)))))
                (mkVec4 0 0 0 0) 0 0 +
              2 *
                (stationaryAxisymMetric4 (photonTorusNorm2 1)
                  (fun p => photonTorusNorm2 1 p + 1)
                  (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                  (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p))))
                  (mkVec4 0 0 0 0))⁻¹ 0 1 *
                ricci4
                  (stationaryAxisymMetric4 (photonTorusNorm2 1)
                    (fun p => photonTorusNorm2 1 p + 1)
                    (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                    (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p)))))
                  (mkVec4 0 0 0 0) 0 1 +
              (stationaryAxisymMetric4 (photonTorusNorm2 1)
                (fun p => photonTorusNorm2 1 p + 1)
                (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p))))
                (mkVec4 0 0 0 0))⁻¹ 1 1 *
                ricci4
                  (stationaryAxisymMetric4 (photonTorusNorm2 1)
                    (fun p => photonTorusNorm2 1 p + 1)
                    (fun p => ((photonTorusNorm2 1 p + 1) ^ 2 - (1 : ℝ) ^ 2) / photonTorusNorm2 1 p)
                    (fun p => Real.exp (2 * ((1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p)))))
                  (mkVec4 0 0 0 0) 1 1)) := by
  have h0_disk : ((0 : ℝ), (0 : ℝ)) ∈ unitDisk2 := by
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1
    norm_num
  have h0_dom : mkVec4 0 0 0 0 ∈ photonTorusDomain4 := h0_disk
  have hc1 := closed_form_vacuum_photon_torus_family 1 le_rfl
  obtain ⟨hvac, -, -, -, -, hnoctc, -, -, -, ⟨γ₁, hgeo, hrad⟩⟩ := hc1
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) (photonTorusNorm2 1) unitDisk2 :=
    contDiffOn_photonTorusNorm2 le_rfl
  have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => photonTorusNorm2 1 p + 1) unitDisk2 :=
    hX_cd.add contDiffOn_const
  have hκ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => (1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p)) unitDisk2 :=
    contDiffOn_const.mul ((contDiff_holoPowDenomSq2 1).contDiffOn.log fun p hp =>
      (holoPowDenomSq2_and_norm_pos_on_unitDisk2 le_rfl hp).2.1.ne')
  have hlaw := (offshell_and_vacuum_optical_gaussian_curvature_identity
    (photonTorusNorm2 1)
    (fun p => photonTorusNorm2 1 p + 1)
    (fun _ => (1 : ℝ))
    (fun p => (1 / 2 : ℝ) * Real.log (holoPowDenomSq2 1 p))
    unitDisk2
    isOpen_unitDisk2
    hX_cd hh_cd contDiffOn_const hκ_cd
    (fun p hp => ⟨(holoPowDenomSq2_and_norm_pos_on_unitDisk2 le_rfl hp).2.2, zero_lt_one⟩)).1
    (0, 0) h0_disk
  refine ⟨h0_dom, h0_disk, hvac, hnoctc, ⟨γ₁, hgeo, fun s => ?_⟩, hlaw⟩
  have hs := hrad s
  rw [pow_one] at hs
  norm_num at hs ⊢
  exact hs

private theorem nonvacuity_vanStockum_blister_witness :
    ∃ W_star : Set (ℝ × ℝ),
      ((1 : ℝ), (0 : ℝ)) ∈ W_star ∧
      mkVec4 0 0 1 0 ∈ planarCylinder4 W_star ∧
      SatisfiesEinsteinVacuum4 (vanStockumMetric4 vanStockumBlisterPoly2)
        (planarCylinder4 W_star) ∧
      NoQuotientClosedCausalCurve4 (vanStockumMetric4 vanStockumBlisterPoly2)
        (2 * Real.pi) (planarCylinder4 W_star) ∧
      conformalGaussianCurvature2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) (1, 0) =
        (9 / 32 : ℝ) := by
  obtain ⟨hgen, ⟨W_star, r₀, hharm, hr₀_pos, hball, hKq, -⟩⟩ :=
    van_stockum_nonconstant_area_photon_torus
  have hcenter : ((1 : ℝ), (0 : ℝ)) ∈ W_star :=
    hball (1, 0) (by nlinarith [sq_nonneg r₀])
  obtain ⟨hvac, -, -, -, hnoctc⟩ := hgen vanStockumBlisterPoly2 W_star hharm
  exact ⟨W_star, hcenter, hcenter, hvac, hnoctc, hKq⟩

private theorem nonvacuity_v_valley_carleman_obstruction_witness :
    let f : Bool → Vec4 → ℝ := fun b x => if b then x 2 else -(x 2)
    ∃ b_star ∈ (Finset.univ : Finset Bool), ∃ p_star ∈ photonTorusDomain4, ∃ L_star : Vec4,
      (p_star 2) ^ 2 + (p_star 3) ^ 2 = (1 / 2 : ℝ) ∧
      (p_star 2) ^ 2 + (p_star 3) ^ 2 ≤ (3 / 4 : ℝ) ∧
      L_star ≠ 0 ∧
      0 < dirDeriv4 temporalCoord4 p_star L_star ∧
      quadForm4 (photonTorusMetric4 1 p_star) L_star = 0 ∧
      bilinForm4 (photonTorusMetric4 1 p_star) (stationaryVec4 p_star) L_star = 0 ∧
      (∀ b ∈ (Finset.univ : Finset Bool), f b p_star ≤ f b_star p_star) ∧
      dirDeriv4 (f b_star) p_star L_star = 0 ∧
      covHessianQuad4 (photonTorusMetric4 1) (f b_star) p_star L_star ≤ 0 := by
  intro f
  let π₂ : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 4)
  refine no_t_invariant_carleman_sweep_across_vacuum_photon_torus.2
    (Finset.univ : Finset Bool) Finset.univ_nonempty f ?_ ?_ ?_
  · intro b _
    cases b
    · have hfn : f false = fun x : Vec4 => -π₂ x := rfl
      rw [hfn]
      exact (-π₂).contDiff.contDiffOn
    · have hfn : f true = fun x : Vec4 => π₂ x := rfl
      rw [hfn]
      exact π₂.contDiff.contDiffOn
  · intro b _ x _
    cases b
    · have hfn : f false = (-(π₂ : Vec4 →L[ℝ] ℝ) : Vec4 →L[ℝ] ℝ) := rfl
      unfold pderiv4
      rw [hfn, (-(π₂ : Vec4 →L[ℝ] ℝ)).fderiv]
      change -(basisVec4 0 2) = 0
      rw [basisVec4_apply_ite]
      norm_num
    · have hfn : f true = (π₂ : Vec4 →L[ℝ] ℝ) := rfl
      unfold pderiv4
      rw [hfn, π₂.fderiv]
      change basisVec4 0 2 = 0
      rw [basisVec4_apply_ite]
      norm_num
  · intro b _ x _
    have h2 : (azimuthalShift4 (2 * Real.pi) x) 2 = x 2 := by
      simp only [azimuthalShift4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        basisVec4_apply_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    cases b <;> dsimp only [f] <;> rw [h2]

end TruthMines.Results.VacuumPhotonTorusCarlemanObstruction
