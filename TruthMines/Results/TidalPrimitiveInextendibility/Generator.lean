module

public import TruthMines.Results.TidalPrimitiveInextendibility.Statement
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.TidalShearPropagation
import TruthMines.Results.TidalPrimitiveInextendibility.Volterra
import Mathlib.Tactic.LinearCombination

/-! # Affine curvature primitives along incoming generators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

namespace TruthMines.Results.TidalPrimitiveInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
  {h_S2 : PseudoRiemannianMetric I₂ S2}

private lemma damping_estimate {Ω τ spin A B : ℝ}
    (ht : |Ω * τ| ≤ A) (hw : |Ω * spin| ≤ B) :
    ‖(Ω : ℂ) * ((τ : ℂ) + 2 * Complex.I * (spin : ℂ))‖ ≤ A + 2 * B := by
  rw [show (Ω : ℂ) * ((τ : ℂ) + 2 * Complex.I * (spin : ℂ)) =
    ((Ω * τ : ℝ) : ℂ) + 2 * Complex.I * ((Ω * spin : ℝ) : ℂ) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

lemma divergent_iff_not_memLp {f : ℝ → ℂ} {a : ℝ} (hc : ContinuousOn f (Ico a 0)) :
    (∫⁻ v in Ico a 0, ENNReal.ofReal (Real.rpow ‖f v‖ 2)) = ⊤ ↔
      ¬ MemLp f 2 (volume.restrict (Ico a 0)) := by
  rw [memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Ico)]
  simp only [Integrable, HasFiniteIntegral, ← ofReal_norm,
    Real.norm_of_nonneg (sq_nonneg (‖f _‖))]
  have hm : AEStronglyMeasurable (fun v => ‖f v‖ ^ 2) (volume.restrict (Ico a 0)) :=
    (hc.norm.pow 2).aestronglyMeasurable measurableSet_Ico
  simp [hm]

set_option maxHeartbeats 800000 in
/-- The raw affine curvature primitive detects exactly the trace-free optical
energy along the moving screen, with no redshift or frequency restriction. -/
theorem primitive_iff_shear (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u a : ℝ} {θ : S2} {K : Set Vec2} (hu : u ∈ Ioo H.u_min H.u_f)
    (ha : a ∈ Ioo (-H.δ₀) 0)
    (hK : IsCompact K) (hsub : K ⊆ (H.e_chart i).target)
    (hgen : ∀ v ∈ Ico a 0, H.flow_bv u a v θ ∈ (H.e_chart i).source ∧
      H.e_chart i (H.flow_bv u a v θ) ∈ K) :
    PrimitiveDiverges H i u a θ ↔
      ∫⁻ v in Ico a 0, ENNReal.ofReal (Real.rpow
        ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i)
          (H.Φ u v (H.flow_bv u a v θ))‖ 2) = ⊤ := by
  let η := fun v => H.flow_bv u a v θ
  let σ := fun v => H.Φ u v (η v)
  let Ω := fun v => H.Ω_sq u v (η v)
  let Y := fun v => psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ v)
  let τ := fun v => trChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ v)
  let spin := fun v => omegaSpin4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ v)
  let d := fun v => (Ω v : ℂ) * ((τ v : ℂ) + 2 * Complex.I * (spin v : ℂ))
  let F := fun v => tidalDensity H i u v (η v)
  have hcol : Ico a 0 ⊆ Ioo (-H.δ₀) 0 := fun _ hv => ⟨ha.1.trans_le hv.1, hv.2⟩
  have hsrc : ∀ v ∈ Ico a 0, σ v ∈ (collarChart4 H i).source := fun v hv =>
    collarChart4_mem_source_of_Φ H i hu (hcol hv) (hgen v hv).1
  have hvel : ∀ v ∈ Ico a 0, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ σ v ∧
      curveVelocity (I := I₄) σ v = Ω v • E₄_field H i (σ v) := by
    intro v hv
    simpa only [one_mul, id_eq] using incoming_generator_velocity H i (ϑ_init := θ) hu
      contDiff_id (hasDerivAt_id v) ha (hcol hv) (hgen v hv).1
  have hode : ∀ v ∈ Ico a 0, HasDerivAt Y (F v - d v * Y v) v := by
    intro v hv
    have hq := hsrc v hv
    have htidal : F v = (Ω v : ℂ) * psiAlphaTf4 g H.C_LC H.hreg_LC H.htorsion_LC
        (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ v) :=
      congrArg ((Ω v : ℂ) * ·) (psiAlphaTf4_collar_eq_neg_psi_tf H i hu (hcol hv)
        (hgen v hv).1).symm
    rw [htidal]
    exact hasDerivAt_psiChi4_along_scaled_null g H.C_LC H.hreg_LC H.hcompat_LC H.htorsion_LC
      (collarChart4 H i).open_source (hvel v hv).1 hq (hvel v hv).2
      (smooth_E₄_field H i) (smooth_E₁_field H i) (smooth_E₂_field H i)
      (frame_orthonormal_and_null H i hq).1
      (fun q h => (frame_orthonormal_and_null H i h).2.1)
      (fun q h => (frame_orthonormal_and_null H i h).2.2.1)
      (fun q h => (frame_orthonormal_and_null H i h).2.2.2.1)
      (fun q h => (frame_orthonormal_and_null H i h).2.2.2.2.1)
      (fun q h => (frame_orthonormal_and_null H i h).2.2.2.2.2.1)
      (fun q h => (frame_orthonormal_and_null H i h).2.2.2.2.2.2)
      (fun _ h => along_E₄_field_self_zero H i h)
      (form_E₄_mlieBracket_screen_zero H i hq)
  have hY : ContinuousOn Y (Ico a 0) := fun v hv => (hode v hv).continuousAt.continuousWithinAt
  have hΩ : ContinuousOn Ω (Ico a 0) := by
    have Hc : ContinuousOn (fun v => Ω_chart H i (collarChart4 H i (σ v))) (Ico a 0) :=
      fun v hv => ((contDiffAt_Ω_chart H i ((collarChart4 H i).map_source (hsrc v hv))).continuousAt.comp (f := fun t => collarChart4 H i (σ t))
        ((contMDiffAt_of_mem_maximalAtlas (collarChart4_mem_maximalAtlas H i)
          (hsrc v hv)).comp v (hvel v hv).1).continuousAt).continuousWithinAt
    refine Hc.congr fun v hv => ?_
    dsimp only [Ω_chart, σ, Ω, η]
    rw [collarChart4_apply_Φ H i hu (hcol hv), mkCollarVec4_zero, mkCollarVec4_one,
      angProj4_mkCollarVec4, (H.e_chart i).left_inv (hgen v hv).1]
  have hd : ContinuousOn d (Ico a 0) := by
    have hcs (A B : Fin 2) : ContinuousOn (fun v =>
        chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) A B (σ v)) (Ico a 0) :=
      fun v hv => (((contMDiffOn_chiScreen4_collar H i A B).contMDiffAt
        ((collarChart4 H i).open_source.mem_nhds (hsrc v hv))).comp v
          (hvel v hv).1).continuousAt.continuousWithinAt
    have ht : ContinuousOn τ (Ico a 0) := (hcs 0 0).add (hcs 1 1)
    have hw : ContinuousOn spin (Ico a 0) := fun v hv =>
      (((contMDiffOn_omegaSpin4_collar H i).contMDiffAt
        ((collarChart4 H i).open_source.mem_nhds (hsrc v hv))).comp v
          (hvel v hv).1).continuousAt.continuousWithinAt
    exact (Complex.continuous_ofReal.comp_continuousOn hΩ).mul
      ((Complex.continuous_ofReal.comp_continuousOn ht).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hw)))
  obtain ⟨_, cγ, L, h, _, hγ, hL, _, hi, hm, h1, hreg⟩ :=
    H.hchart_regularity i a u u K ha.1 ha.2 hu.1 le_rfl hu.2 hK hsub
  let B := (Real.sqrt cγ)⁻¹ * (1 + L / cγ)
  let C := 5 * L * B ^ 2 + 2 * (2 * B ^ 2 * (L + 2 * L ^ 2))
  have hle : ∀ v ∈ Ico a 0, ‖d v‖ ≤ C * h v := by
    intro v hv
    let y := H.e_chart i (η v)
    have hy : y ∈ K := (hgen v hv).2
    have hr := hreg v hv u ⟨le_rfl, le_rfl⟩ y hy
    obtain ⟨ht, hw, _⟩ := collar_damping_and_psiChi_bounds H i hu (hcol hv) (hsub hy)
      hγ hL (h1 v hv) hr.2.1 hr.2.2.1 hr.2.2.2.2.2.1
      (fun A D => (hr.2.2.2.2.2.2.2.2 A D).2.2.1)
    have he : (H.e_chart i).symm y = η v := (H.e_chart i).left_inv (hgen v hv).1
    rw [he] at ht hw
    refine (damping_estimate ht hw).trans ?_
    dsimp [C, B]
    exact le_of_eq (by ring)
  have hid : IntegrableOn d (Ico a 0) :=
    (hi.const_mul C).mono' (hd.aestronglyMeasurable measurableSet_Ico)
      ((ae_restrict_mem measurableSet_Ico).mono hle)
  have hmd : IntegrableOn (fun s => |s| * ‖d s‖ ^ 2) (Ico a 0) := by
    apply (hm.const_mul (C ^ 2)).mono'
      ((continuousOn_id.abs.mul (hd.norm.pow 2)).aestronglyMeasurable measurableSet_Ico)
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    change ‖|v| * ‖d v‖ ^ 2‖ ≤ C ^ 2 * (|v| * h v ^ 2)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle v hv) 2)
      (abs_nonneg v)).trans_eq ?_
    ring
  exact (not_congr (optical_primitive_iff hd hid hmd hY
    (fun v hv => hode v (Ioo_subset_Ico_self hv)))).symm.trans
    (divergent_iff_not_memLp hY).symm

end TruthMines.Results.TidalPrimitiveInextendibility
