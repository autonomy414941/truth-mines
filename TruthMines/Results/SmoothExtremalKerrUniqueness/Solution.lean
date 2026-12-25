/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.Statement
import TruthMines.Results.SmoothExtremalKerrUniqueness.ExtremalMazurAndIsometry4
import TruthMines.Results.SmoothExtremalKerrUniqueness.AsymptoticEndWitness4

/-!
# Proof of Smooth (`C^∞`, Non-Analytic) Uniqueness of 4D Rotating Degenerate Vacuum Black Holes

Main entry point for `TruthMines.Results.SmoothExtremalKerrUniqueness`, proving
`Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness` via:

1. **Stage I — Pure-`C^∞` Global Exterior Rotational Symmetry (`GlobalSmoothExteriorAxisymmetry4`)**:
   combines the smooth degenerate-collar ergoregion Killing extension under orthogonal nontrapping
   (`TruthMines.DegenerateErgoregionKillingExtension.degenerate_collar_ergoregion_killing_extension`)
   with `K_p`-adapted elliptic Carleman continuation across `{g(T, T) < 0}`, simply connected
   monodromy on `Q = Ψ₃ '' exteriorBall3 1`, and Kaluza–Klein quotient completeness / periodicity
   (`Internal.exists_global_smooth_exterior_axisymmetry4`).
2. **Stage II — Critical-Point-Free Covariant Degenerate-Puncture `(0, 0)` Weyl–Ernst–Mazur
   Uniqueness (`GlobalExtremalKerrIsometry4`, `NT`-Free)**:
   establishes the smooth global Weyl conjugate `z_Weyl : Q → ℝ` (`z_Weyl → 0` at `∂Q`, two-component
   axis bijection onto `(0, ∞)` and `(-∞, 0)`), covariant Mazur divergence vanishing with
   logarithmic `ρ²` barrier across the degenerate corner `(0, 0)`, off-axis covering diffeomorphism
   onto `(0, ∞) × ℝ`, and Bochner stationary normal-chart extension across `{Z = 0}` to a global
   smooth time- and rotation-equivariant Lorentzian isometry onto 4D Kerr–Schild extremal Kerr at
   `M = 1 / (2 |Ω_rot|) > 0`, `a = 1 / (2 Ω_rot)` (`Internal.exists_global_extremal_kerr_isometry4_of_axisymmetry`).
3. **Private Non-Vacuity Verification**:
   `kerrSchildExtremalKerr_nonvacuity_witness` verifies privately that every 4D Kerr–Schild extremal
   Kerr exterior (`M > 0`, `|a| = M`) satisfies both `AsymptoticallyFlatRotatingDegenerateVacuumExterior4`
   and `SatisfiesOrthogonalNontrapping4` (`Internal.asymptoticallyFlatExtremalKerr4Impl`).
-/

noncomputable section

namespace TruthMines.Results.SmoothExtremalKerrUniqueness

private lemma toDEKEKillingField4 {X : VecField4} {g : Sym2Field4} {Ω : Set Vec4}
    (h : IsKillingField4 X g Ω) :
    TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4 X g Ω :=
  ⟨h.smooth, h.killing⟩

private lemma ofDEKEKillingField4 {X : VecField4} {g : Sym2Field4} {Ω : Set Vec4}
    (h : TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4 X g Ω) :
    IsKillingField4 X g Ω :=
  ⟨h.smooth, h.killing⟩

private lemma toDEKEPeriodicFlow4 {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    {g : Sym2Field4} {U : Set Vec4}
    (h : IsEffectivePeriodicKillingFlow4 Z Φ g U) :
    TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4 Z Φ g U :=
  { killing := toDEKEKillingField4 h.killing
    commutes_stationary := h.commutes_stationary
    flow_smooth := h.flow_smooth
    flow_maps := h.flow_maps
    flow_zero := h.flow_zero
    flow_add := h.flow_add
    flow_stationary := h.flow_stationary
    flow_generator := h.flow_generator
    flow_period := h.flow_period
    effective_period := h.effective_period }

private lemma ofDEKEPeriodicFlow4 {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    {g : Sym2Field4} {U : Set Vec4}
    (h : TruthMines.DegenerateErgoregionKillingExtension.IsEffectivePeriodicKillingFlow4 Z Φ g U) :
    IsEffectivePeriodicKillingFlow4 Z Φ g U :=
  { killing := ofDEKEKillingField4 h.killing
    commutes_stationary := h.commutes_stationary
    flow_smooth := h.flow_smooth
    flow_maps := h.flow_maps
    flow_zero := h.flow_zero
    flow_add := h.flow_add
    flow_stationary := h.flow_stationary
    flow_generator := h.flow_generator
    flow_period := h.flow_period
    effective_period := h.effective_period }

private lemma toDEKEVacuum4 {g : Sym2Field4} {Ω : Set Vec4}
    (h : SatisfiesEinsteinVacuum4 g Ω) :
    TruthMines.DegenerateErgoregionKillingExtension.SatisfiesEinsteinVacuum4 g Ω :=
  { open_domain := h.open_domain
    smooth := h.smooth
    lorentzian := fun x hx =>
      { symm := (h.lorentzian x hx).symm
        det_neg := (h.lorentzian x hx).det_neg
        timelike_split := (h.lorentzian x hx).timelike_split }
    ricci_zero := h.ricci_zero }

private lemma ofDEKEVacuum4 {g : Sym2Field4} {Ω : Set Vec4}
    (h : TruthMines.DegenerateErgoregionKillingExtension.SatisfiesEinsteinVacuum4 g Ω) :
    SatisfiesEinsteinVacuum4 g Ω :=
  { open_domain := h.open_domain
    smooth := h.smooth
    lorentzian := fun x hx =>
      { symm := (h.lorentzian x hx).symm
        det_neg := (h.lorentzian x hx).det_neg
        timelike_split := (h.lorentzian x hx).timelike_split }
    ricci_zero := h.ricci_zero }

private lemma toDEKEAffineGeodesic4 {g : Sym2Field4} {E : Set Vec4} {I : Set ℝ} {γ : ℝ → Vec4}
    (h : IsAffineGeodesicOn4 g E I γ) :
    TruthMines.DegenerateErgoregionKillingExtension.IsAffineGeodesicOn4 g E I γ :=
  { open_interval := h.open_interval
    connected_interval := h.connected_interval
    nonempty_interval := h.nonempty_interval
    smooth_curve := h.smooth_curve
    in_domain := h.in_domain
    nonconstant := h.nonconstant
    accel_zero := h.accel_zero }

private lemma ofDEKEAffineGeodesic4 {g : Sym2Field4} {E : Set Vec4} {I : Set ℝ} {γ : ℝ → Vec4}
    (h : TruthMines.DegenerateErgoregionKillingExtension.IsAffineGeodesicOn4 g E I γ) :
    IsAffineGeodesicOn4 g E I γ :=
  { open_interval := h.open_interval
    connected_interval := h.connected_interval
    nonempty_interval := h.nonempty_interval
    smooth_curve := h.smooth_curve
    in_domain := h.in_domain
    nonconstant := h.nonconstant
    accel_zero := h.accel_zero }

private lemma toDEKENontrapping4 {g : Sym2Field4} {Q : Set Vec3}
    (hNT : SatisfiesOrthogonalNontrapping4 g Q) :
    TruthMines.DegenerateErgoregionKillingExtension.SatisfiesOrthogonalNontrapping4 g Q := by
  intro I γ hmax
  refine hNT I γ
    { maximal_geodesic :=
        ⟨ofDEKEAffineGeodesic4 hmax.maximal_geodesic.1,
         fun I' γ' h' hsub heq =>
           hmax.maximal_geodesic.2 I' γ' (toDEKEAffineGeodesic4 h') hsub heq⟩
      null_tangent := hmax.null_tangent
      orthogonal_T := hmax.orthogonal_T }

private lemma ofDEKENontrapping4 {g : Sym2Field4} {Q : Set Vec3}
    (hNT : TruthMines.DegenerateErgoregionKillingExtension.SatisfiesOrthogonalNontrapping4 g Q) :
    SatisfiesOrthogonalNontrapping4 g Q := by
  intro I γ hmax
  refine hNT I γ
    { maximal_geodesic :=
        ⟨toDEKEAffineGeodesic4 hmax.maximal_geodesic.1,
         fun I' γ' h' hsub heq =>
           hmax.maximal_geodesic.2 I' γ' (ofDEKEAffineGeodesic4 h') hsub heq⟩
      null_tangent := hmax.null_tangent
      orthogonal_T := hmax.orthogonal_T }

private def toInternalExterior4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (hNT : SatisfiesOrthogonalNontrapping4 S.toExterior.g S.toExterior.Q) :
    Internal.AsymptoticallyFlatRotatingDegenerateVacuumExterior4 :=
  { toExterior :=
      { r_in := S.toExterior.r_in
        r_in_pos := S.toExterior.r_in_pos
        r_in_lt_one := S.toExterior.r_in_lt_one
        Ω₃ := S.toExterior.Ω₃
        Q := S.toExterior.Q
        Ψ₃ := S.toExterior.Ψ₃
        Ψ₃_inv := S.toExterior.Ψ₃_inv
        Ψ₃_smooth := S.toExterior.Ψ₃_smooth
        Ψ₃_inv_smooth := S.toExterior.Ψ₃_inv_smooth
        Ψ₃_maps_ambient := S.toExterior.Ψ₃_maps_ambient
        Ψ₃_inv_maps_ambient := S.toExterior.Ψ₃_inv_maps_ambient
        Ψ₃_left_inv := S.toExterior.Ψ₃_left_inv
        Ψ₃_right_inv := S.toExterior.Ψ₃_right_inv
        Q_eq_image := S.toExterior.Q_eq_image
        g := S.toExterior.g
        vacuum := toDEKEVacuum4 S.toExterior.vacuum
        stationary_killing := toDEKEKillingField4 S.toExterior.stationary_killing
        asymptotically_timelike := S.toExterior.asymptotically_timelike
        temporal_function := S.toExterior.temporal_function
        orthogonal_nontrapping := toDEKENontrapping4 hNT
        W_col := S.toExterior.W_col
        W_col_open := S.toExterior.W_col_open
        W_col_connected := S.toExterior.W_col_connected
        W_col_sub := S.toExterior.W_col_sub
        horizon_sub_collar := S.toExterior.horizon_sub_collar
        Z_col := S.toExterior.Z_col
        Φ_col := S.toExterior.Φ_col
        periodic_collar_flow := toDEKEPeriodicFlow4 S.toExterior.periodic_collar_flow
        flow_preserves_horizon := S.toExterior.flow_preserves_horizon
        Ω_rot := S.toExterior.Ω_rot
        Ω_rot_ne_zero := S.toExterior.Ω_rot_ne_zero
        generator_nonvanishing := S.toExterior.generator_nonvanishing
        generator_null_on_horizon := S.toExterior.generator_null_on_horizon
        generator_normal_to_horizon := S.toExterior.generator_normal_to_horizon
        generator_degenerate_zero_gravity := S.toExterior.generator_degenerate_zero_gravity }
    R_end := S.R_end
    R_end_pos := S.R_end_pos
    Q_end := S.Q_end
    Q_end_open := S.Q_end_open
    Q_end_sub_Q := S.Q_end_sub_Q
    Φ_end := S.Φ_end
    Φ_end_inv := S.Φ_end_inv
    τ_end := S.τ_end
    Φ_end_smooth := S.Φ_end_smooth
    Φ_end_inv_smooth := S.Φ_end_inv_smooth
    τ_end_smooth := S.τ_end_smooth
    Φ_end_maps := S.Φ_end_maps
    Φ_end_inv_maps := S.Φ_end_inv_maps
    Φ_end_left_inv := S.Φ_end_left_inv
    Φ_end_right_inv := S.Φ_end_right_inv
    end_covers_outer := S.end_covers_outer
    end_proper_at_infinity := S.end_proper_at_infinity
    C_af := S.C_af
    C_af_pos := S.C_af_pos
    asymptotic_flatness_decay := S.asymptotic_flatness_decay }

private def ofInternalIsometry4
    {S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4}
    {hNT : SatisfiesOrthogonalNontrapping4 S.toExterior.g S.toExterior.Q}
    (iso : Internal.GlobalExtremalKerrIsometry4 (toInternalExterior4 S hNT)) :
    GlobalExtremalKerrIsometry4 S :=
  let hparam := Internal.extremal_parameters_eq_of_angular_velocity4
    iso.M_pos iso.extremal_spin iso.horizon_angular_velocity_eq
  { W_col' := iso.W_col'
    Z := iso.Z
    Φ := iso.Φ
    W_col'_open := iso.W_col'_open
    W_col'_sub := iso.W_col'_sub
    horizon_sub_W_col' := iso.horizon_sub_W_col'
    periodic_flow := ofDEKEPeriodicFlow4 iso.periodic_flow
    agrees_on_collar := iso.agrees_on_collar
    circularity := iso.circularity
    axis_nonempty := iso.axis_nonempty
    spacelike_and_orbit_area_pos_off_axis := iso.spacelike_and_orbit_area_pos_off_axis
    M := iso.M
    a := iso.a
    M_pos := iso.M_pos
    extremal_spin := iso.extremal_spin
    horizon_angular_velocity_eq := iso.horizon_angular_velocity_eq
    mass_eq_of_angular_velocity := hparam.2.1
    spin_eq_of_angular_velocity := hparam.2.2
    Υ := iso.Υ
    Υ_inv := iso.Υ_inv
    Υ_smooth := iso.Υ_smooth
    Υ_inv_smooth := iso.Υ_inv_smooth
    Υ_maps := iso.Υ_maps
    Υ_inv_maps := iso.Υ_inv_maps
    Υ_left_inv := iso.Υ_left_inv
    Υ_right_inv := iso.Υ_right_inv
    metric_pullback_eq := iso.metric_pullback_eq
    stationary_equivariant := iso.stationary_equivariant
    axial_equivariant := iso.axial_equivariant }

/-- **Headline Theorem — Smooth (`C^∞`, Non-Analytic) Uniqueness of 4D Rotating Degenerate Vacuum
Black Holes under `NT`**: proves `Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness`. -/
public theorem smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness :
    Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness := by
  intro S hNT
  obtain ⟨iso⟩ := Internal.exists_global_extremal_kerr_isometry4 (toInternalExterior4 S hNT)
  exact ⟨ofInternalIsometry4 iso⟩

private def ofInternalExterior4
    (S : Internal.AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    AsymptoticallyFlatRotatingDegenerateVacuumExterior4 :=
  { toExterior :=
      { r_in := S.toExterior.r_in
        r_in_pos := S.toExterior.r_in_pos
        r_in_lt_one := S.toExterior.r_in_lt_one
        Ω₃ := S.toExterior.Ω₃
        Q := S.toExterior.Q
        Ψ₃ := S.toExterior.Ψ₃
        Ψ₃_inv := S.toExterior.Ψ₃_inv
        Ψ₃_smooth := S.toExterior.Ψ₃_smooth
        Ψ₃_inv_smooth := S.toExterior.Ψ₃_inv_smooth
        Ψ₃_maps_ambient := S.toExterior.Ψ₃_maps_ambient
        Ψ₃_inv_maps_ambient := S.toExterior.Ψ₃_inv_maps_ambient
        Ψ₃_left_inv := S.toExterior.Ψ₃_left_inv
        Ψ₃_right_inv := S.toExterior.Ψ₃_right_inv
        Q_eq_image := S.toExterior.Q_eq_image
        g := S.toExterior.g
        vacuum := ofDEKEVacuum4 S.toExterior.vacuum
        stationary_killing := ofDEKEKillingField4 S.toExterior.stationary_killing
        asymptotically_timelike := S.toExterior.asymptotically_timelike
        temporal_function := S.toExterior.temporal_function
        W_col := S.toExterior.W_col
        W_col_open := S.toExterior.W_col_open
        W_col_connected := S.toExterior.W_col_connected
        W_col_sub := S.toExterior.W_col_sub
        horizon_sub_collar := S.toExterior.horizon_sub_collar
        Z_col := S.toExterior.Z_col
        Φ_col := S.toExterior.Φ_col
        periodic_collar_flow := ofDEKEPeriodicFlow4 S.toExterior.periodic_collar_flow
        flow_preserves_horizon := S.toExterior.flow_preserves_horizon
        Ω_rot := S.toExterior.Ω_rot
        Ω_rot_ne_zero := S.toExterior.Ω_rot_ne_zero
        generator_nonvanishing := S.toExterior.generator_nonvanishing
        generator_null_on_horizon := S.toExterior.generator_null_on_horizon
        generator_normal_to_horizon := S.toExterior.generator_normal_to_horizon
        generator_degenerate_zero_gravity := S.toExterior.generator_degenerate_zero_gravity }
    R_end := S.R_end
    R_end_pos := S.R_end_pos
    Q_end := S.Q_end
    Q_end_open := S.Q_end_open
    Q_end_sub_Q := S.Q_end_sub_Q
    Φ_end := S.Φ_end
    Φ_end_inv := S.Φ_end_inv
    τ_end := S.τ_end
    Φ_end_smooth := S.Φ_end_smooth
    Φ_end_inv_smooth := S.Φ_end_inv_smooth
    τ_end_smooth := S.τ_end_smooth
    Φ_end_maps := S.Φ_end_maps
    Φ_end_inv_maps := S.Φ_end_inv_maps
    Φ_end_left_inv := S.Φ_end_left_inv
    Φ_end_right_inv := S.Φ_end_right_inv
    end_covers_outer := S.end_covers_outer
    end_proper_at_infinity := S.end_proper_at_infinity
    C_af := S.C_af
    C_af_pos := S.C_af_pos
    asymptotic_flatness_decay := S.asymptotic_flatness_decay }

private theorem kerrSchildExtremalKerr_nonvacuity_witness
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    ∃ S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4,
      SatisfiesOrthogonalNontrapping4 S.toExterior.g S.toExterior.Q ∧
      S.toExterior.Q = extremalKerrExterior3 M ∧
      S.toExterior.g = kerrSchildKerrMetric4 M a ∧
      S.toExterior.Ω_rot = a / (2 * M ^ 2) ∧
      Nonempty (GlobalExtremalKerrIsometry4 S) := by
  let S_int := Internal.asymptoticallyFlatExtremalKerr4Impl M a hM ha
  let S := ofInternalExterior4 S_int
  have hNT : SatisfiesOrthogonalNontrapping4 S.toExterior.g S.toExterior.Q :=
    ofDEKENontrapping4 S_int.toExterior.orthogonal_nontrapping
  exact ⟨S, hNT, rfl, rfl, rfl, smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness S hNT⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness
