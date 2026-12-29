/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.KroneckerTorus
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-!
# 5D Gaussian-Null Belt Chart, Zero Surface Gravity, All-Order Jets, and Colling–DL Calibration

Establishes the near-horizon differential-geometric foundation for smooth (`C^∞`)
Diophantine-free 5D Hawking local rigidity at a rotating mean-degenerate (`⟨κ⟩ = 0`) pure-vacuum
horizon collar `FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 0. Internal 3D Section Curvature, Intermediate `T²`-Adapted Collar Structure, and Subcollar Shell Restriction -/

/-- Intrinsic 3D Christoffel symbols `Γ^c_{ab}(z)` of a 3-metric `γ` on `ℝ³`. -/
def christoffel3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Vec3) (c a b : Fin 3) : ℝ :=
  Coordinate.christoffel pderiv3 γ z c a b

/-- Intrinsic 3D Riemann curvature `R^c_{dab}(z)` of a 3-metric `γ` on `ℝ³`. -/
def riemann3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Vec3) (c d a b : Fin 3) : ℝ :=
  Coordinate.riemann pderiv3 (christoffel3 γ) z c d a b

/-- Intrinsic 3D Ricci curvature `Ric^{(γ)}_{ab}(z)` of a 3-metric `γ` on `ℝ³`. -/
def ricci3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Vec3) (a b : Fin 3) : ℝ :=
  Coordinate.ricci (riemann3 γ) z a b

namespace CompactT2HorizonShell3

/-- Induced `3 × 3` chart metric `γ_{ab}(y, θ₁, θ₂)` of `Σ³` at `u = 0` on the open belt
`y ∈ (-1, 1)`. -/
def sectionChartMetric3 (S : CompactT2HorizonShell3) (g : Sym2Field5) (z : Vec3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let q := S.chart (z 0) (z 1) (z 2)
  let V : Fin 3 → Vec5 := fun a =>
    embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) z)
  fun a b => bilinForm5 (g (embed4_5 0 q)) (V a) (V b)

/-- Meridian tangent vector `∂_y chart(y, θ₁, θ₂) ∈ ℝ⁴` on the open belt `y ∈ (-1, 1)`. -/
def chartDy (S : CompactT2HorizonShell3) (y θ₁ θ₂ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    pderiv3 0 (fun z => S.chart (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)

/-- Radial subcollar restriction of a `CompactT2HorizonShell3` from radius `S.r₀` to any
`0 < r₁ ≤ S.r₀`, bridging `S.subcollarSet5 r₁` (`IsAdaptedGaussianNullReslicing5`) directly to
`(S.restrictRadius r₁ hr₁_pos hr₁_le).collarDomain5`. -/
def restrictRadius (S : CompactT2HorizonShell3) (r₁ : ℝ)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ S.r₀) : CompactT2HorizonShell3 where
  U_shell := {X ∈ S.U_shell | |S.r_fn X| < r₁}
  r₀ := r₁
  c_mer := S.c_mer
  r_fn := S.r_fn
  y_fn := S.y_fn
  chart := S.chart
  meridianArc := S.meridianArc
  surfJac := S.surfJac
  isOpen_shell := by
    have heq : {X ∈ S.U_shell | |S.r_fn X| < r₁} =
        S.U_shell ∩ (fun X => |S.r_fn X|) ⁻¹' Iio r₁ := rfl
    rw [heq]
    exact (continuous_abs.comp_continuousOn S.smooth_r.continuousOn).isOpen_inter_preimage
      S.isOpen_shell isOpen_Iio
  hr₀ := hr₁_pos
  hc_mer := S.hc_mer
  smooth_r := S.smooth_r.mono fun _ hX => hX.1
  smooth_y := S.smooth_y.mono fun _ hX => hX.1
  r_bounds := fun _ hX => hX.2
  y_bounds := fun X hX => S.y_bounds X hX.1
  rot_invariant_shell := fun ψ₁ ψ₂ X hX =>
    ⟨S.rot_invariant_shell ψ₁ ψ₂ hX.1, by rw [S.rot_invariant_r ψ₁ ψ₂ X hX.1]; exact hX.2⟩
  rot_invariant_r := fun ψ₁ ψ₂ X hX => S.rot_invariant_r ψ₁ ψ₂ X hX.1
  rot_invariant_y := fun ψ₁ ψ₂ X hX => S.rot_invariant_y ψ₁ ψ₂ X hX.1
  eikonal_unit_grad := fun X hX => S.eikonal_unit_grad X hX.1
  ray_mem := fun q hq hq0 r hr => by
    have hr0 : r ∈ Ioo (-S.r₀) S.r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨S.ray_mem q hq.1 hq0 r hr0, ?_⟩
    rw [S.ray_r_fn q hq.1 hq0 r hr0]
    exact abs_lt.mpr hr
  ray_r_fn := fun q hq hq0 r hr =>
    S.ray_r_fn q hq.1 hq0 r ⟨by linarith [hr.1], by linarith [hr.2]⟩
  ray_y_fn := fun q hq hq0 r hr =>
    S.ray_y_fn q hq.1 hq0 r ⟨by linarith [hr.1], by linarith [hr.2]⟩
  retract_mem := fun X hX => by
    obtain ⟨hm, h0⟩ := S.retract_mem X hX.1
    exact ⟨⟨hm, by rw [h0, abs_zero]; exact hr₁_pos⟩, h0⟩
  retract_ray_eq := fun X hX => S.retract_ray_eq X hX.1
  cont_chart := S.cont_chart
  smooth_chart_belt := S.smooth_chart_belt
  chart_mem_section := fun y hy θ₁ θ₂ => by
    obtain ⟨hm, h0⟩ := S.chart_mem_section y hy θ₁ θ₂
    exact ⟨⟨hm, by rw [h0, abs_zero]; exact hr₁_pos⟩, h0⟩
  chart_y_fn := S.chart_y_fn
  chart_surj_section := fun q hq hq0 => S.chart_surj_section q hq.1 hq0
  chart_equivariant := S.chart_equivariant
  gradY_norm_sq := fun q hq hq0 => S.gradY_norm_sq q hq.1 hq0
  chartDy_eq_gradY := S.chartDy_eq_gradY
  smooth_meridianArc := S.smooth_meridianArc
  meridianArc_eq_chart := S.meridianArc_eq_chart
  meridianArc_even_zero := S.meridianArc_even_zero
  meridianArc_even_pi := S.meridianArc_even_pi
  cont_surfJac := S.cont_surfJac
  surfJac_pos := S.surfJac_pos
  surfJac_belt_eq := S.surfJac_belt_eq
  principal_orbit_exists := by
    obtain ⟨q, hqU, hq0, hp1, hp2⟩ := S.principal_orbit_exists
    exact ⟨q, ⟨hqU, by rw [hq0, abs_zero]; exact hr₁_pos⟩, hq0, hp1, hp2⟩

@[simp] lemma restrictRadius_horizonSet5 (S : CompactT2HorizonShell3) (r₁ : ℝ)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ S.r₀) :
    (S.restrictRadius r₁ hr₁_pos hr₁_le).horizonSet5 = S.horizonSet5 := by
  ext x
  simp only [horizonSet5, restrictRadius, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hxU, _⟩, hx0⟩; exact ⟨hxU, hx0⟩
  · rintro ⟨hxU, hx0⟩; exact ⟨⟨hxU, by rw [hx0, abs_zero]; exact hr₁_pos⟩, hx0⟩

@[simp] lemma restrictRadius_crossSectionSet3 (S : CompactT2HorizonShell3) (r₁ : ℝ)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ S.r₀) :
    (S.restrictRadius r₁ hr₁_pos hr₁_le).crossSectionSet3 = S.crossSectionSet3 := by
  ext q
  simp only [crossSectionSet3, restrictRadius, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hqU, _⟩, hq0⟩; exact ⟨hqU, hq0⟩
  · rintro ⟨hqU, hq0⟩; exact ⟨⟨hqU, by rw [hq0, abs_zero]; exact hr₁_pos⟩, hq0⟩

end CompactT2HorizonShell3

/-- Precisely the adapted horizon data used by the all-order Killing jet
induction. Meridian orthogonality and intrinsic non-Ricci-flatness are
needed only in the separate Colling calibration, not for the induction. -/
structure FiveDimJetHorizonCollarData
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) : Prop where
  vacuum : SatisfiesEinsteinVacuum5 g S.collarDomain5
  nonzero_angular_velocity : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0
  killing_T : IsKillingField5 (stationaryGen5 Ω₁ Ω₂) g S.collarDomain5
  gaussian_null_gauge :
    ∀ x ∈ S.collarDomain5, ∀ V : Vec5, bilinForm5 (g x) (S.radialDir5 x) V = V 0
  horizon_generator_null :
    ∀ x ∈ S.horizonSet5, quadForm5 (g x) (horizonNullGen5 x) = 0
  horizon_null_normal :
    ∀ x ∈ S.horizonSet5, ∀ V : Vec5,
      V 0 = 0 → @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 V) = 0 →
        bilinForm5 (g x) (horizonNullGen5 x) V = 0
  section_spacelike :
    ∀ q ∈ S.crossSectionSet3, ∀ w : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) w = 0 → w ≠ 0 →
        0 < quadForm5 (g (embed4_5 0 q)) (embed4_5 0 w)
  non_expanding :
    ∀ x ∈ S.horizonSet5, ∀ w₁ w₂ : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w₁ = 0 →
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w₂ = 0 →
        pderiv5 0 (fun z => bilinForm5 (g z) (embed4_5 0 w₁) (embed4_5 0 w₂)) x = 0
  section_metric_torus_invariant :
    ∀ q ∈ S.crossSectionSet3, ∀ ψ₁ ψ₂ : ℝ, ∀ w₁ w₂ : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) w₁ = 0 →
      @inner ℝ Vec4 _ (S.gradR4 q) w₂ = 0 →
        bilinForm5 (g (embed4_5 0 (rotT2_4 ψ₁ ψ₂ q)))
          (embed4_5 0 (rotT2_4 ψ₁ ψ₂ w₁)) (embed4_5 0 (rotT2_4 ψ₁ ψ₂ w₂)) =
        bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 w₁) (embed4_5 0 w₂)
  horizon_twist_torus_invariant :
    ∀ q ∈ S.crossSectionSet3, ∀ ψ₁ ψ₂ : ℝ, ∀ w : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) w = 0 →
        S.horizonTwistForm5 g (embed4_5 0 (rotT2_4 ψ₁ ψ₂ q)) (embed4_5 0 (rotT2_4 ψ₁ ψ₂ w)) =
        S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 w)
  zero_mean_surface_gravity :
    S.totalSurfaceGravityIntegral5 g = 0

/-- The original stronger meridian-orthogonal collar data used for
Colling calibration, retaining every previous hypothesis. -/
structure FiveDimDegenerateHorizonCollarData
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) : Prop
    extends FiveDimJetHorizonCollarData S g Ω₁ Ω₂ where
  section_meridian_orth :
    ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
      let x := embed4_5 0 (S.chart y θ₁ θ₂)
      let dy5 := embed4_5 0 (S.chartDy y θ₁ θ₂)
      bilinForm5 (g x) dy5 (torusGen1_5 x) = 0 ∧
      bilinForm5 (g x) dy5 (torusGen2_5 x) = 0
  section_non_ricci_flat :
    ∃ z : Vec3, z 0 ∈ Ioo (-1 : ℝ) 1 ∧
      ∃ a b : Fin 3, ricci3 (S.sectionChartMetric3 g) z a b ≠ 0

instance {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ} :
    Coe (FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂) (FiveDimJetHorizonCollarData S g Ω₁ Ω₂) :=
  ⟨FiveDimDegenerateHorizonCollarData.toFiveDimJetHorizonCollarData⟩

/-! ### 1. Coordinate Helpers, Linear Killing Flow Isometry, and Tubular Eikonal Rays -/

@[simp] lemma mkVec5_apply_zero (a b c d e : ℝ) : mkVec5 a b c d e 0 = a := rfl
@[simp] lemma mkVec5_apply_one (a b c d e : ℝ) : mkVec5 a b c d e 1 = b := rfl
@[simp] lemma mkVec5_apply_two (a b c d e : ℝ) : mkVec5 a b c d e 2 = c := rfl
@[simp] lemma mkVec5_apply_three (a b c d e : ℝ) : mkVec5 a b c d e 3 = d := rfl
@[simp] lemma mkVec5_apply_four (a b c d e : ℝ) : mkVec5 a b c d e 4 = e := rfl

@[simp] lemma mkVec4_apply_zero (a b c d : ℝ) : mkVec4 a b c d 0 = a := rfl
@[simp] lemma mkVec4_apply_one (a b c d : ℝ) : mkVec4 a b c d 1 = b := rfl
@[simp] lemma mkVec4_apply_two (a b c d : ℝ) : mkVec4 a b c d 2 = c := rfl
@[simp] lemma mkVec4_apply_three (a b c d : ℝ) : mkVec4 a b c d 3 = d := rfl

@[simp] lemma mkVec3_apply_zero (a b c : ℝ) : mkVec3 a b c 0 = a := rfl
@[simp] lemma mkVec3_apply_one (a b c : ℝ) : mkVec3 a b c 1 = b := rfl
@[simp] lemma mkVec3_apply_two (a b c : ℝ) : mkVec3 a b c 2 = c := rfl

@[simp] lemma proj4_embed4_5 (u : ℝ) (X : Vec4) : proj4 (embed4_5 u X) = X := by
  ext i; fin_cases i <;> rfl

@[simp] lemma embed4_5_zero (u : ℝ) (X : Vec4) : embed4_5 u X 0 = u := rfl

@[simp] lemma embed4_5_proj4 (x : Vec5) : embed4_5 (x 0) (proj4 x) = x := by
  ext μ; fin_cases μ <;> rfl

lemma vec4_eq_sum_basis (X : Vec4) :
    X = ∑ i : Fin 4, (X i) • basisVec4 i := by
  ext j
  simp [basisVec4, EuclideanSpace.single, Fin.sum_univ_four]
  fin_cases j <;> simp

lemma vec3_eq_sum_basis (z : Vec3) :
    z = ∑ a : Fin 3, (z a) • basisVec3 a := by
  ext b
  simp [basisVec3, EuclideanSpace.single, Fin.sum_univ_three]
  fin_cases b <;> simp

lemma vec5_eq_sum_basis (x : Vec5) :
    x = ∑ μ : Fin 5, (x μ) • basisVec5 μ := by
  simpa [proj5CLM] using vec5_eq_sum_proj_basis x

lemma hasDerivAt_vec4_of_coords {γ : ℝ → Vec4} {v : Vec4} {t : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s => γ s i) (v i) t) :
    HasDerivAt γ v t := by
  have hsum : γ = fun s => ∑ i : Fin 4, (γ s i) • basisVec4 i := by
    ext s j; rw [← vec4_eq_sum_basis (γ s)]
  rw [hsum, vec4_eq_sum_basis v]
  exact HasDerivAt.fun_sum fun i _ => (h i).smul_const (basisVec4 i)

lemma hasDerivAt_vec5_of_coords {γ : ℝ → Vec5} {v : Vec5} {t : ℝ}
    (h : ∀ μ : Fin 5, HasDerivAt (fun s => γ s μ) (v μ) t) :
    HasDerivAt γ v t := by
  have hsum : γ = fun s => ∑ μ : Fin 5, (γ s μ) • basisVec5 μ := by
    ext s ν; rw [← vec5_eq_sum_basis (γ s)]
  rw [hsum, vec5_eq_sum_basis v]
  exact HasDerivAt.fun_sum fun μ _ => (h μ).smul_const (basisVec5 μ)

lemma hasDerivAt_comp_vec4 {f : Vec4 → ℝ} {γ : ℝ → Vec4} {v : Vec4} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) (∑ i : Fin 4, v i * pderiv4 i f (γ t)) t := by
  have hc : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) v) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ
  have hval : fderiv ℝ f (γ t) v = ∑ i : Fin 4, v i * pderiv4 i f (γ t) := by
    conv_lhs => rw [vec4_eq_sum_basis v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rwa [hval] at hc

lemma hasDerivAt_comp_vec5 {f : Vec5 → ℝ} {γ : ℝ → Vec5} {v : Vec5} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) (∑ μ : Fin 5, v μ * pderiv5 μ f (γ t)) t := by
  have hc : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) v) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ
  have hval : fderiv ℝ f (γ t) v = ∑ μ : Fin 5, v μ * pderiv5 μ f (γ t) := by
    conv_lhs => rw [vec5_eq_sum_basis v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rwa [hval] at hc

lemma contDiffOn_pderiv4 {U : Set Vec4} (hU : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 i f) U :=
  ((hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)

lemma contDiffOn_pderiv5 {U : Set Vec5} (hU : IsOpen U) {f : Vec5 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (μ : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv5 μ f) U :=
  ((hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)

lemma contDiffOn_pderiv3 {U : Set Vec3} (hU : IsOpen U) {f : Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 a f) U :=
  ((hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)

lemma rotT2_4_zero (X : Vec4) : rotT2_4 0 0 X = X := by
  ext i; fin_cases i <;> simp [rotT2_4, mkVec4]

lemma rotT2_4_add (α₁ β₁ α₂ β₂ : ℝ) (X : Vec4) :
    rotT2_4 (α₁ + α₂) (β₁ + β₂) X = rotT2_4 α₁ β₁ (rotT2_4 α₂ β₂ X) := by
  ext i; fin_cases i <;> simp [rotT2_4, mkVec4, Real.cos_add, Real.sin_add] <;> ring

lemma rotT2_4_two_pi_left (θ₂ : ℝ) (X : Vec4) :
    rotT2_4 (2 * Real.pi) θ₂ X = rotT2_4 0 θ₂ X := by
  ext i; fin_cases i <;> simp [rotT2_4, mkVec4]

lemma rotT2_4_two_pi_right (θ₁ : ℝ) (X : Vec4) :
    rotT2_4 θ₁ (2 * Real.pi) X = rotT2_4 θ₁ 0 X := by
  ext i; fin_cases i <;> simp [rotT2_4, mkVec4]

lemma rotT2_4_linear_add (θ₁ θ₂ : ℝ) (X Y : Vec4) :
    rotT2_4 θ₁ θ₂ (X + Y) = rotT2_4 θ₁ θ₂ X + rotT2_4 θ₁ θ₂ Y := by
  ext i; fin_cases i <;> simp [rotT2_4, mkVec4] <;> ring

lemma rotT2_4_linear_smul (θ₁ θ₂ c : ℝ) (X : Vec4) :
    rotT2_4 θ₁ θ₂ (c • X) = c • rotT2_4 θ₁ θ₂ X := by
  ext i; fin_cases i <;> simp [rotT2_4, mkVec4] <;> ring

lemma rotT2_4_inner (θ₁ θ₂ : ℝ) (X Y : Vec4) :
    @inner ℝ Vec4 _ (rotT2_4 θ₁ θ₂ X) (rotT2_4 θ₁ θ₂ Y) = @inner ℝ Vec4 _ X Y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    rotT2_4, mkVec4_apply_zero, mkVec4_apply_one, mkVec4_apply_two, mkVec4_apply_three]
  have h1 := Real.cos_sq_add_sin_sq θ₁
  have h2 := Real.cos_sq_add_sin_sq θ₂
  linear_combination (X 0 * Y 0 + X 1 * Y 1) * h1 + (X 2 * Y 2 + X 3 * Y 3) * h2

lemma rotT2_5_zero (x : Vec5) : rotT2_5 0 0 x = x := by
  simp [rotT2_5, rotT2_4_zero]

lemma rotT2_5_add (α₁ β₁ α₂ β₂ : ℝ) (x : Vec5) :
    rotT2_5 (α₁ + α₂) (β₁ + β₂) x = rotT2_5 α₁ β₁ (rotT2_5 α₂ β₂ x) := by
  simp [rotT2_5, rotT2_4_add]

lemma stationaryFlow5_zero (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    stationaryFlow5 Ω₁ Ω₂ 0 x = x := by
  simp [stationaryFlow5, rotT2_4_zero]

lemma stationaryFlow5_add (Ω₁ Ω₂ s₁ s₂ : ℝ) (x : Vec5) :
    stationaryFlow5 Ω₁ Ω₂ (s₁ + s₂) x =
      stationaryFlow5 Ω₁ Ω₂ s₁ (stationaryFlow5 Ω₁ Ω₂ s₂ x) := by
  simp only [stationaryFlow5, proj4_embed4_5, embed4_5_zero]
  rw [show (s₁ + s₂) * Ω₁ = s₁ * Ω₁ + s₂ * Ω₁ by ring,
      show (s₁ + s₂) * Ω₂ = s₁ * Ω₂ + s₂ * Ω₂ by ring,
      rotT2_4_add, add_comm s₁ s₂, ← add_assoc]

lemma stationaryFlow5_comm_rotT2_5 (Ω₁ Ω₂ s ψ₁ ψ₂ : ℝ) (x : Vec5) :
    stationaryFlow5 Ω₁ Ω₂ s (rotT2_5 ψ₁ ψ₂ x) =
      rotT2_5 ψ₁ ψ₂ (stationaryFlow5 Ω₁ Ω₂ s x) := by
  simp only [stationaryFlow5, rotT2_5, proj4_embed4_5, embed4_5_zero,
    ← rotT2_4_add, add_comm]

lemma contDiff_rotT2_4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec4 => rotT2_4 p.1 p.2.1 p.2.2) := by
  let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec4 => fun i : Fin 4 => rotT2_4 p.1 p.2.1 p.2.2 i) := by
    rw [contDiff_pi]
    intro i
    have hX : ∀ j : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec4 => p.2.2 j) :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_snd.comp contDiff_snd)
    fin_cases i
    · exact ((contDiff_cos.comp contDiff_fst).mul (hX 0)).sub
        ((contDiff_sin.comp contDiff_fst).mul (hX 1))
    · exact ((contDiff_sin.comp contDiff_fst).mul (hX 0)).add
        ((contDiff_cos.comp contDiff_fst).mul (hX 1))
    · exact ((contDiff_cos.comp (contDiff_fst.comp contDiff_snd)).mul (hX 2)).sub
        ((contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul (hX 3))
    · exact ((contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul (hX 2)).add
        ((contDiff_cos.comp (contDiff_fst.comp contDiff_snd)).mul (hX 3))
  exact e4.symm.contDiff.comp hpi

lemma contDiff_rotT2_5 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec5 => rotT2_5 p.1 p.2.1 p.2.2) := by
  let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec5 => fun μ : Fin 5 => rotT2_5 p.1 p.2.1 p.2.2 μ) := by
    rw [contDiff_pi]
    intro μ
    have hx : ∀ ν : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec5 => p.2.2 ν) :=
      fun ν => (proj5CLM ν).contDiff.comp (contDiff_snd.comp contDiff_snd)
    fin_cases μ
    · exact hx 0
    · exact ((contDiff_cos.comp contDiff_fst).mul (hx 1)).sub
        ((contDiff_sin.comp contDiff_fst).mul (hx 2))
    · exact ((contDiff_sin.comp contDiff_fst).mul (hx 1)).add
        ((contDiff_cos.comp contDiff_fst).mul (hx 2))
    · exact ((contDiff_cos.comp (contDiff_fst.comp contDiff_snd)).mul (hx 3)).sub
        ((contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul (hx 4))
    · exact ((contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul (hx 3)).add
        ((contDiff_cos.comp (contDiff_fst.comp contDiff_snd)).mul (hx 4))
  exact e5.symm.contDiff.comp hpi

lemma jacobianMat5_comp {U V : Set Vec5} (hU : IsOpen U) (hV : IsOpen V)
    {F₁ F₂ : Vec5 → Vec5}
    (h1 : ContDiffOn ℝ (⊤ : ℕ∞) F₁ U) (hm : MapsTo F₁ U V)
    (h2 : ContDiffOn ℝ (⊤ : ℕ∞) F₂ V) {x : Vec5} (hx : x ∈ U) :
    jacobianMat5 (F₂ ∘ F₁) x = jacobianMat5 F₂ (F₁ x) * jacobianMat5 F₁ x := by
  ext μ ν
  rw [Matrix.mul_apply]
  unfold jacobianMat5 Coordinate.jacobian
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => proj5CLM μ (F₂ y)) V :=
    (proj5CLM μ).contDiff.comp_contDiffOn h2
  have hpc := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
    hU hV h1 hm hφ hx ν
  change Coordinate.partialAlong basisVec5 ν (fun z => proj5CLM μ (F₂ (F₁ z))) x = _
  rw [hpc]
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

lemma pullbackSym2_5_comp {U V : Set Vec5} (hU : IsOpen U) (hV : IsOpen V)
    {F₁ F₂ : Vec5 → Vec5}
    (h1 : ContDiffOn ℝ (⊤ : ℕ∞) F₁ U) (hm : MapsTo F₁ U V)
    (h2 : ContDiffOn ℝ (⊤ : ℕ∞) F₂ V) (g : Sym2Field5) {x : Vec5} (hx : x ∈ U) :
    pullbackSym2_5 (F₂ ∘ F₁) g x = pullbackSym2_5 F₁ (pullbackSym2_5 F₂ g) x := by
  unfold pullbackSym2_5
  rw [jacobianMat5_comp hU hV h1 hm h2 hx, Matrix.transpose_mul]
  simp [Matrix.mul_assoc]

/-- Any `1`-parameter group of `C^∞` transformations `Φ : ℝ → Vec5 → Vec5` preserving an open
domain `U` (`Φ (s + h) = Φ h ∘ Φ s`, `Φ 0 = id`) whose velocity at `h = 0` is a Killing field `X`
(`IsKillingField5 X g U`) preserves `g` by pullback (`pullbackSym2_5 (Φ s) g x = g x`). -/
theorem pullbackSym2_5_eq_of_isKillingField5
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    {X : VecField5} {Φ : ℝ → Vec5 → Vec5}
    (hΦ_sm : ∀ s : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ s) U)
    (hΦ_maps : ∀ s : ℝ, MapsTo (Φ s) U U)
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_add : ∀ s₁ s₂ : ℝ, ∀ x : Vec5, Φ (s₁ + s₂) x = Φ s₁ (Φ s₂ x))
    (hgen : ∀ y ∈ U, ∀ σ : Fin 5, HasDerivAt (fun h => Φ h y σ) (X y σ) 0)
    (hgen_jac : ∀ y ∈ U, ∀ σ α : Fin 5,
      HasDerivAt (fun h => jacobianMat5 (Φ h) y σ α) (pderiv5 α (fun z => X z σ) y) 0)
    (hKill : IsKillingField5 X g U) :
    ∀ s : ℝ, ∀ x ∈ U, pullbackSym2_5 (Φ s) g x = g x := by
  have hJ0 : ∀ y ∈ U, jacobianMat5 (Φ 0) y = 1 := by
    intro y hy
    ext σ α
    have hev : (fun z => proj5CLM σ (Φ 0 z)) =ᶠ[𝓝 y] fun z => proj5CLM σ z := by
      filter_upwards [hOpen.mem_nhds hy] with z hz using congrArg (proj5CLM σ) (hΦ_zero z hz)
    unfold jacobianMat5 Coordinate.jacobian
    rw [Coordinate.partialAlong_congr_nhds basisVec5 hev α]
    unfold Coordinate.partialAlong
    rw [(proj5CLM σ).fderiv]
    simp [proj5CLM, basisVec5, EuclideanSpace.single, Matrix.one_apply]
  have hderiv0 : ∀ y ∈ U, ∀ α β : Fin 5,
      HasDerivAt (fun h => pullbackSym2_5 (Φ h) g y α β) 0 0 := by
    intro y hy α β
    have hpull_eq : ∀ h : ℝ,
        pullbackSym2_5 (Φ h) g y α β =
          ∑ σ : Fin 5, ∑ τ : Fin 5,
            jacobianMat5 (Φ h) y σ α * g (Φ h y) σ τ * jacobianMat5 (Φ h) y τ β := fun h => by
      unfold pullbackSym2_5
      rw [Coordinate.pullback_entry]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
    simp_rw [hpull_eq]
    have hgy_eq : Φ 0 y = y := hΦ_zero y hy
    have hd_g : ∀ σ τ : Fin 5,
        HasDerivAt (fun h => g (Φ h y) σ τ)
          (∑ ρ : Fin 5, X y ρ * pderiv5 ρ (fun z => g z σ τ) y) 0 := by
      intro σ τ
      have hg_diff : DifferentiableAt ℝ (fun z => g z σ τ) (Φ 0 y) := by
        rw [hgy_eq]
        exact ((hg σ τ).contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
      have hc := hasDerivAt_comp_vec5 hg_diff (hasDerivAt_vec5_of_coords (hgen y hy))
      simpa [hgy_eq] using hc
    have hsum_d :
        HasDerivAt
          (fun h => ∑ σ : Fin 5, ∑ τ : Fin 5,
            jacobianMat5 (Φ h) y σ α * g (Φ h y) σ τ * jacobianMat5 (Φ h) y τ β)
          (∑ σ : Fin 5, ∑ τ : Fin 5,
            ((pderiv5 α (fun z => X z σ) y * g y σ τ +
              jacobianMat5 (Φ 0) y σ α * (∑ ρ : Fin 5, X y ρ * pderiv5 ρ (fun z => g z σ τ) y)) *
                jacobianMat5 (Φ 0) y τ β +
              (jacobianMat5 (Φ 0) y σ α * g y σ τ) * pderiv5 β (fun z => X z τ) y)) 0 := by
      refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun τ _ => ?_
      have h1 := (hgen_jac y hy σ α).fun_mul (hd_g σ τ)
      have h2 := h1.fun_mul (hgen_jac y hy τ β)
      simpa [hgy_eq] using h2
    have hval0 :
        (∑ σ : Fin 5, ∑ τ : Fin 5,
          ((pderiv5 α (fun z => X z σ) y * g y σ τ +
            jacobianMat5 (Φ 0) y σ α * (∑ ρ : Fin 5, X y ρ * pderiv5 ρ (fun z => g z σ τ) y)) *
              jacobianMat5 (Φ 0) y τ β +
            (jacobianMat5 (Φ 0) y σ α * g y σ τ) * pderiv5 β (fun z => X z τ) y)) = 0 := by
      rw [hJ0 y hy, ← hKill y hy α β]
      unfold lieDerivMetric5
      simp only [Matrix.one_apply, Fin.sum_univ_five]
      fin_cases α <;> fin_cases β <;> simp <;> ring
    rwa [hval0] at hsum_d
  intro s x hx
  ext μ ν
  let f : ℝ → ℝ := fun t => pullbackSym2_5 (Φ t) g x μ ν
  have hf_d : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    let y := Φ t x
    have hy : y ∈ U := hΦ_maps t hx
    have hd_sh : HasDerivAt (fun h => f (t + h)) 0 0 := by
      have hrew : (fun h => f (t + h)) = fun h =>
          ∑ α : Fin 5, ∑ β : Fin 5,
            jacobianMat5 (Φ t) x α μ * jacobianMat5 (Φ t) x β ν *
              pullbackSym2_5 (Φ h) g y α β := by
        ext h
        dsimp [f, y]
        have hcomp_fn : Φ (t + h) = Φ h ∘ Φ t := by
          ext z; rw [add_comm t h, hΦ_add h t z]; rfl
        rw [hcomp_fn, pullbackSym2_5_comp hOpen hOpen (hΦ_sm t) (hΦ_maps t) (hΦ_sm h) g hx]
        unfold pullbackSym2_5
        rw [Coordinate.pullback_entry]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [hrew]
      have hds : HasDerivAt
          (fun h => ∑ α : Fin 5, ∑ β : Fin 5,
            (jacobianMat5 (Φ t) x α μ * jacobianMat5 (Φ t) x β ν) *
              pullbackSym2_5 (Φ h) g y α β)
          (∑ α : Fin 5, ∑ β : Fin 5,
            (jacobianMat5 (Φ t) x α μ * jacobianMat5 (Φ t) x β ν) * (0 : ℝ)) 0 :=
        HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ =>
          (hderiv0 y hy α β).const_mul _
      simpa [mul_assoc] using hds
    have hsub_d : HasDerivAt (fun u : ℝ => u - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hd_sh' : HasDerivAt (fun h => f (t + h)) 0 (t - t) := by
      simpa using hd_sh
    have hcomp_t := HasDerivAt.comp (h₂ := fun h => f (t + h)) (h := fun u => u - t) t hd_sh' hsub_d
    convert hcomp_t using 1
    · ext u; simp
    · ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hf_d t).differentiableAt)
    (fun t => (hf_d t).deriv) s 0
  dsimp [f] at hconst
  rw [hconst]
  unfold pullbackSym2_5
  rw [hJ0 x hx, hΦ_zero x hx]
  simp

/-- Closed-form Jacobian matrix of `rotT2_5 (c₁ * h) (c₂ * h)` on `ℝ⁵`. -/
lemma jacobianMat5_rotT2_5_eq (c₁ c₂ h : ℝ) (x : Vec5) :
    jacobianMat5 (rotT2_5 (c₁ * h) (c₂ * h)) x =
      !![1, 0, 0, 0, 0;
         0, Real.cos (c₁ * h), -Real.sin (c₁ * h), 0, 0;
         0, Real.sin (c₁ * h), Real.cos (c₁ * h), 0, 0;
         0, 0, 0, Real.cos (c₂ * h), -Real.sin (c₂ * h);
         0, 0, 0, Real.sin (c₂ * h), Real.cos (c₂ * h)] := by
  ext σ α
  change Coordinate.partialAlong basisVec5 α
      (fun z => proj5CLM σ (rotT2_5 (c₁ * h) (c₂ * h) z)) x = _
  unfold Coordinate.partialAlong
  fin_cases σ
  · change (fderiv ℝ (fun z => proj5CLM 0 (rotT2_5 (c₁ * h) (c₂ * h) z)) x) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => proj5CLM 0 (rotT2_5 (c₁ * h) (c₂ * h) z)) = proj5CLM 0 := by
      ext z; rfl
    rw [hfn, (proj5CLM 0).fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]
  · change (fderiv ℝ (fun z => proj5CLM 1 (rotT2_5 (c₁ * h) (c₂ * h) z)) x) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => proj5CLM 1 (rotT2_5 (c₁ * h) (c₂ * h) z)) =
        ⇑(Real.cos (c₁ * h) • proj5CLM 1 - Real.sin (c₁ * h) • proj5CLM 2) := by
      ext z; simp [rotT2_5, rotT2_4, proj4, embed4_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]
  · change (fderiv ℝ (fun z => proj5CLM 2 (rotT2_5 (c₁ * h) (c₂ * h) z)) x) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => proj5CLM 2 (rotT2_5 (c₁ * h) (c₂ * h) z)) =
        ⇑(Real.sin (c₁ * h) • proj5CLM 1 + Real.cos (c₁ * h) • proj5CLM 2) := by
      ext z; simp [rotT2_5, rotT2_4, proj4, embed4_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]
  · change (fderiv ℝ (fun z => proj5CLM 3 (rotT2_5 (c₁ * h) (c₂ * h) z)) x) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => proj5CLM 3 (rotT2_5 (c₁ * h) (c₂ * h) z)) =
        ⇑(Real.cos (c₂ * h) • proj5CLM 3 - Real.sin (c₂ * h) • proj5CLM 4) := by
      ext z; simp [rotT2_5, rotT2_4, proj4, embed4_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]
  · change (fderiv ℝ (fun z => proj5CLM 4 (rotT2_5 (c₁ * h) (c₂ * h) z)) x) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => proj5CLM 4 (rotT2_5 (c₁ * h) (c₂ * h) z)) =
        ⇑(Real.sin (c₂ * h) • proj5CLM 3 + Real.cos (c₂ * h) • proj5CLM 4) := by
      ext z; simp [rotT2_5, rotT2_4, proj4, embed4_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]

lemma jacobianMat5_stationaryFlow5_eq (Ω₁ Ω₂ h : ℝ) (x : Vec5) :
    jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ h) x =
      jacobianMat5 (rotT2_5 (Ω₁ * h) (Ω₂ * h)) x := by
  ext σ α
  have hfn : (fun z : Vec5 => proj5CLM σ (stationaryFlow5 Ω₁ Ω₂ h z)) =
      fun z => proj5CLM σ (rotT2_5 (Ω₁ * h) (Ω₂ * h) z) + (if σ = 0 then h else 0) := by
    ext z
    fin_cases σ <;> simp [stationaryFlow5, rotT2_5, embed4_5, proj5CLM, mul_comm h]
  unfold jacobianMat5 Coordinate.jacobian
  rw [hfn]
  have hd : DifferentiableAt ℝ (fun z => proj5CLM σ (rotT2_5 (Ω₁ * h) (Ω₂ * h) z)) x := by
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (rotT2_5 (Ω₁ * h) (Ω₂ * h)) :=
      contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    exact ((proj5CLM σ).contDiff.comp hsm).contDiffAt.differentiableAt (by simp)
  rw [Coordinate.partialAlong_add basisVec5 hd (differentiableAt_const _) α,
      Coordinate.partialAlong_const, add_zero]

lemma hasDerivAt_stationaryFlow5_zero (Ω₁ Ω₂ : ℝ) (y : Vec5) (σ : Fin 5) :
    HasDerivAt (fun h => stationaryFlow5 Ω₁ Ω₂ h y σ) (stationaryGen5 Ω₁ Ω₂ y σ) 0 := by
  have hcos : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.cos (h * c)) 0 0 := fun c => by
    have h1 := (Real.hasDerivAt_cos (0 * c)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const c)
    convert h1 using 1
    · ext h; rfl
    · simp
  have hsin : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.sin (h * c)) c 0 := fun c => by
    have h1 := (Real.hasDerivAt_sin (0 * c)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const c)
    convert h1 using 1
    · ext h; rfl
    · simp
  fin_cases σ
  · change HasDerivAt (fun h : ℝ => y 0 + h) (1 + Ω₁ * 0 + Ω₂ * 0) 0
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
  · change HasDerivAt (fun h : ℝ => Real.cos (h * Ω₁) * y 1 - Real.sin (h * Ω₁) * y 2)
      (0 + Ω₁ * (-y 2) + Ω₂ * 0) 0
    convert ((hcos Ω₁).mul_const (y 1)).sub ((hsin Ω₁).mul_const (y 2)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.sin (h * Ω₁) * y 1 + Real.cos (h * Ω₁) * y 2)
      (0 + Ω₁ * (y 1) + Ω₂ * 0) 0
    convert ((hsin Ω₁).mul_const (y 1)).add ((hcos Ω₁).mul_const (y 2)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.cos (h * Ω₂) * y 3 - Real.sin (h * Ω₂) * y 4)
      (0 + Ω₁ * 0 + Ω₂ * (-y 4)) 0
    convert ((hcos Ω₂).mul_const (y 3)).sub ((hsin Ω₂).mul_const (y 4)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.sin (h * Ω₂) * y 3 + Real.cos (h * Ω₂) * y 4)
      (0 + Ω₁ * 0 + Ω₂ * (y 3)) 0
    convert ((hsin Ω₂).mul_const (y 3)).add ((hcos Ω₂).mul_const (y 4)) using 1; ring

lemma pderiv5_torusLinComb_eq (c₁ c₂ : ℝ) (y : Vec5) :
    (Matrix.of fun σ α : Fin 5 =>
      pderiv5 α (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) σ) y) =
    !![0, 0, 0, 0, 0;
       0, 0, -c₁, 0, 0;
       0, c₁, 0, 0, 0;
       0, 0, 0, 0, -c₂;
       0, 0, 0, c₂, 0] := by
  ext σ α
  simp only [Matrix.of_apply]
  unfold pderiv5 Coordinate.partialAlong
  fin_cases σ
  · change (fderiv ℝ (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 0) y) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 0) = fun _ => 0 := by
      ext z; simp [torusGen1_5, torusGen2_5]
    rw [hfn]; fin_cases α <;> simp
  · change (fderiv ℝ (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 1) y) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 1) =
        ⇑((-c₁) • proj5CLM 2) := by
      ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]
  · change (fderiv ℝ (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 2) y) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 2) =
        ⇑(c₁ • proj5CLM 1) := by
      ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]
  · change (fderiv ℝ (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 3) y) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 3) =
        ⇑((-c₂) • proj5CLM 4) := by
      ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]
  · change (fderiv ℝ (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 4) y) (basisVec5 α) = _
    have hfn : (fun z : Vec5 => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) 4) =
        ⇑(c₂ • proj5CLM 3) := by
      ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
    rw [hfn, ContinuousLinearMap.fderiv]
    fin_cases α <;> simp [proj5CLM, basisVec5, EuclideanSpace.single]

lemma hasDerivAt_jacobian_rotT2_5_zero (c₁ c₂ : ℝ) (y : Vec5) (σ α : Fin 5) :
    HasDerivAt (fun h => jacobianMat5 (rotT2_5 (c₁ * h) (c₂ * h)) y σ α)
      (pderiv5 α (fun z => (c₁ • torusGen1_5 z + c₂ • torusGen2_5 z) σ) y) 0 := by
  have hcos : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.cos (c * h)) 0 0 := fun c => by
    have h1 := (Real.hasDerivAt_cos (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  have hsin : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.sin (c * h)) c 0 := fun c => by
    have h1 := (Real.hasDerivAt_sin (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  have hrhs := congr_fun (congr_fun (pderiv5_torusLinComb_eq c₁ c₂ y) σ) α
  simp only [Matrix.of_apply] at hrhs
  rw [hrhs]
  simp_rw [jacobianMat5_rotT2_5_eq c₁ c₂ _ y]
  fin_cases σ <;> fin_cases α <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact hasDerivAt_const 0 _
    | exact hcos c₁
    | exact hcos c₂
    | exact hsin c₁
    | exact (hsin c₁).neg
    | exact hsin c₂
    | exact (hsin c₂).neg

lemma pullbackSym2_5_stationaryFlow5_eq (S : CompactT2HorizonShell3) {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (hOpen : IsOpen S.collarDomain5)
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5)
    (hKill : IsKillingField5 (stationaryGen5 Ω₁ Ω₂) g S.collarDomain5) :
    ∀ s : ℝ, ∀ x ∈ S.collarDomain5,
      pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ s) g x = g x := by
  refine pullbackSym2_5_eq_of_isKillingField5 hOpen hg ?_ ?_ ?_ ?_ ?_ ?_ hKill
  · intro s
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow5 Ω₁ Ω₂ s) := by
      have hr : ContDiff ℝ (⊤ : ℕ∞) (rotT2_5 (s * Ω₁) (s * Ω₂)) :=
        contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have hfn : stationaryFlow5 Ω₁ Ω₂ s =
          fun x => rotT2_5 (s * Ω₁) (s * Ω₂) x + s • basisVec5 0 := by
        ext x μ; fin_cases μ <;>
          simp [stationaryFlow5, rotT2_5, embed4_5, basisVec5, EuclideanSpace.single]
      rw [hfn]; exact hr.add contDiff_const
    exact hsm.contDiffOn
  · intro s x hx
    exact S.rot_invariant_shell (s * Ω₁) (s * Ω₂) hx
  · intro x _; exact stationaryFlow5_zero Ω₁ Ω₂ x
  · intro s₁ s₂ x; exact stationaryFlow5_add Ω₁ Ω₂ s₁ s₂ x
  · intro y _ σ; exact hasDerivAt_stationaryFlow5_zero Ω₁ Ω₂ y σ
  · intro y _ σ α
    simp_rw [jacobianMat5_stationaryFlow5_eq Ω₁ Ω₂ _ y]
    have h1 := hasDerivAt_jacobian_rotT2_5_zero Ω₁ Ω₂ y σ α
    have heq : pderiv5 α (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) σ) y =
        pderiv5 α (fun z => stationaryGen5 Ω₁ Ω₂ z σ) y := by
      have hfn : (fun z => stationaryGen5 Ω₁ Ω₂ z σ) =
          fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) σ + basisVec5 0 σ := by
        ext z; simp [stationaryGen5, horizonNullGen5, add_assoc, add_comm]
      rw [hfn]
      unfold pderiv5
      have hd : DifferentiableAt ℝ (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) σ) y := by
        fin_cases σ
        · change DifferentiableAt ℝ (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 0) y
          have h0 : (fun z : Vec5 => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 0) = fun _ => 0 := by
            ext z; simp [torusGen1_5, torusGen2_5]
          rw [h0]; exact differentiableAt_const 0
        · change DifferentiableAt ℝ (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 1) y
          have h0 : (fun z : Vec5 => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 1) =
              ⇑((-Ω₁) • proj5CLM 2) := by
            ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
          rw [h0]; exact ContinuousLinearMap.differentiableAt _
        · change DifferentiableAt ℝ (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 2) y
          have h0 : (fun z : Vec5 => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 2) =
              ⇑(Ω₁ • proj5CLM 1) := by
            ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
          rw [h0]; exact ContinuousLinearMap.differentiableAt _
        · change DifferentiableAt ℝ (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 3) y
          have h0 : (fun z : Vec5 => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 3) =
              ⇑((-Ω₂) • proj5CLM 4) := by
            ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
          rw [h0]; exact ContinuousLinearMap.differentiableAt _
        · change DifferentiableAt ℝ (fun z => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 4) y
          have h0 : (fun z : Vec5 => (Ω₁ • torusGen1_5 z + Ω₂ • torusGen2_5 z) 4) =
              ⇑(Ω₂ • proj5CLM 3) := by
            ext z; simp [torusGen1_5, torusGen2_5, proj5CLM]
          rw [h0]; exact ContinuousLinearMap.differentiableAt _
      rw [Coordinate.partialAlong_add basisVec5 hd (differentiableAt_const _) α, Coordinate.partialAlong_const, add_zero]
    rwa [← heq]

/-- Constancy of the unit normal `∇r_fn` along tubular eikonal normal rays `q + r • ∇r_fn(q)`. -/
theorem CompactT2HorizonShell3.gradR4_ray_eq (S : CompactT2HorizonShell3)
    {q : Vec4} (hq : q ∈ S.U_shell) (hq0 : S.r_fn q = 0)
    {r : ℝ} (hr : r ∈ Ioo (-S.r₀) S.r₀) :
    S.gradR4 (q + r • S.gradR4 q) = S.gradR4 q := by
  let γ : ℝ → Vec4 := fun t => q + t • S.gradR4 q
  have hγ_mem : γ r ∈ S.U_shell := S.ray_mem q hq hq0 r hr
  have hγ_d : HasDerivAt γ (S.gradR4 q) r := by
    refine hasDerivAt_vec4_of_coords fun i => ?_
    simpa [γ, smul_eq_mul] using ((hasDerivAt_id r).mul_const (S.gradR4 q i)).const_add (q i)
  have hr_diff : DifferentiableAt ℝ S.r_fn (γ r) :=
    (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hγ_mem)).differentiableAt (by simp)
  have hc1 := hasDerivAt_comp_vec4 hr_diff hγ_d
  have hev : (fun t => S.r_fn (γ t)) =ᶠ[𝓝 r] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using S.ray_r_fn q hq hq0 t ht
  have hc2 : HasDerivAt (fun t => S.r_fn (γ t)) 1 r :=
    (hasDerivAt_id r).congr_of_eventuallyEq hev
  have hdot : ∑ i : Fin 4, S.gradR4 q i * S.gradR4 (γ r) i = 1 := hc1.unique hc2
  have hn1 : ∑ i : Fin 4, (S.gradR4 q i) ^ 2 = 1 := S.eikonal_unit_grad q hq
  have hn2 : ∑ i : Fin 4, (S.gradR4 (γ r) i) ^ 2 = 1 := S.eikonal_unit_grad (γ r) hγ_mem
  have hsq0 : ∑ i : Fin 4, (S.gradR4 (γ r) i - S.gradR4 q i) ^ 2 = 0 := by
    simp only [Fin.sum_univ_four] at hdot hn1 hn2 ⊢
    linarith
  ext i
  have hle : (S.gradR4 (γ r) i - S.gradR4 q i) ^ 2 ≤
      ∑ j : Fin 4, (S.gradR4 (γ r) j - S.gradR4 q j) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 4 => (S.gradR4 (γ r) j - S.gradR4 q j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hsq0] at hle
  have h0 : S.gradR4 (γ r) i - S.gradR4 q i = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  exact sub_eq_zero.mp h0

/-- Equivariance of `∇r_fn` under `rotT2_4`: `∇r_fn (rotT2_4 ψ₁ ψ₂ X) = rotT2_4 ψ₁ ψ₂ (∇r_fn X)`. -/
theorem CompactT2HorizonShell3.gradR4_rotT2_4 (S : CompactT2HorizonShell3)
    (ψ₁ ψ₂ : ℝ) {X : Vec4} (hX : X ∈ S.U_shell) :
    S.gradR4 (rotT2_4 ψ₁ ψ₂ X) = rotT2_4 ψ₁ ψ₂ (S.gradR4 X) := by
  have hrot_inv : ∀ w : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 ψ₁ ψ₂ X)) (rotT2_4 ψ₁ ψ₂ w) =
      @inner ℝ Vec4 _ (S.gradR4 X) w := by
    intro w
    let γ : ℝ → Vec4 := fun t => X + t • w
    let γR : ℝ → Vec4 := fun t => rotT2_4 ψ₁ ψ₂ (γ t)
    have hγ_d : HasDerivAt γ w 0 := by
      refine hasDerivAt_vec4_of_coords fun i => ?_
      simpa [γ, smul_eq_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (X i)
    have hγR_d : HasDerivAt γR (rotT2_4 ψ₁ ψ₂ w) 0 := by
      have hrew : γR = fun t => rotT2_4 ψ₁ ψ₂ X + t • rotT2_4 ψ₁ ψ₂ w := by
        ext t i
        rw [show γR t = rotT2_4 ψ₁ ψ₂ (X + t • w) from rfl,
            rotT2_4_linear_add, rotT2_4_linear_smul]
      rw [hrew]
      refine hasDerivAt_vec4_of_coords fun i => ?_
      simpa [smul_eq_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (rotT2_4 ψ₁ ψ₂ w i)).const_add (rotT2_4 ψ₁ ψ₂ X i)
    have hd1 : DifferentiableAt ℝ S.r_fn (γ 0) := by
      simpa [γ] using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ S.r_fn (γR 0) := by
      have hm : rotT2_4 ψ₁ ψ₂ X ∈ S.U_shell := S.rot_invariant_shell ψ₁ ψ₂ hX
      simpa [γR, γ] using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hm)).differentiableAt (by simp)
    have hc1 := hasDerivAt_comp_vec4 hd1 hγ_d
    have hc2 := hasDerivAt_comp_vec4 hd2 hγR_d
    have hev : (fun t => S.r_fn (γR t)) =ᶠ[𝓝 (0 : ℝ)] fun t => S.r_fn (γ t) := by
      have hcont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : {t : ℝ | γ t ∈ S.U_shell} ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa [γ] using S.isOpen_shell.mem_nhds hX)
      filter_upwards [hnhds] with t ht using S.rot_invariant_r ψ₁ ψ₂ (γ t) ht
    have heq := (hc2.congr_of_eventuallyEq hev.symm).unique hc1
    simp only [γ, γR, zero_smul, add_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at heq ⊢
    linarith [show (∑ i : Fin 4, rotT2_4 ψ₁ ψ₂ w i * pderiv4 i S.r_fn (rotT2_4 ψ₁ ψ₂ X)) =
        ∑ i : Fin 4, rotT2_4 ψ₁ ψ₂ w i * S.gradR4 (rotT2_4 ψ₁ ψ₂ X) i from rfl,
      show (∑ i : Fin 4, w i * pderiv4 i S.r_fn X) =
        ∑ i : Fin 4, w i * S.gradR4 X i from rfl]
  have hdiff_orth : ∀ v : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 ψ₁ ψ₂ X) - rotT2_4 ψ₁ ψ₂ (S.gradR4 X)) v = 0 := by
    intro v
    let w := rotT2_4 (-ψ₁) (-ψ₂) v
    have hw : rotT2_4 ψ₁ ψ₂ w = v := by
      dsimp [w]; rw [← rotT2_4_add]; simp [rotT2_4_zero]
    rw [← hw, inner_sub_left, hrot_inv w, rotT2_4_inner, sub_self]
  have hself := hdiff_orth (S.gradR4 (rotT2_4 ψ₁ ψ₂ X) - rotT2_4 ψ₁ ψ₂ (S.gradR4 X))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-! ### 2. Positive Volume Density on `Σ³`, 5D Gaussian-Null Belt Chart, and `α|_H ≡ 0` -/

lemma contDiff_proj4 : ContDiff ℝ (⊤ : ℕ∞) proj4 := by
  let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => fun i : Fin 4 => proj4 x i) := by
    rw [contDiff_pi]
    intro i; fin_cases i <;> exact (proj5CLM _).contDiff
  exact e4.symm.contDiff.comp hpi

lemma contDiff_embed4_5 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => embed4_5 p.1 p.2) := by
  let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => fun μ : Fin 5 => embed4_5 p.1 p.2 μ) := by
    rw [contDiff_pi]
    intro μ; fin_cases μ
    · exact contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_snd
  exact e5.symm.contDiff.comp hpi

lemma CompactT2HorizonShell3.isOpen_collarDomain5 (S : CompactT2HorizonShell3) :
    IsOpen S.collarDomain5 :=
  S.isOpen_shell.preimage contDiff_proj4.continuous

lemma CompactT2HorizonShell3.contDiffOn_gradR4 (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.gradR4 S.U_shell := by
  let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞) (fun X : Vec4 => fun i : Fin 4 => S.gradR4 X i) S.U_shell := by
    rw [contDiffOn_pi]
    intro i
    exact contDiffOn_pderiv4 S.isOpen_shell S.smooth_r i
  exact e4.symm.contDiff.comp_contDiffOn hpi

lemma CompactT2HorizonShell3.inner_gradR4_self (S : CompactT2HorizonShell3)
    {X : Vec4} (hX : X ∈ S.U_shell) :
    @inner ℝ Vec4 _ (S.gradR4 X) (S.gradR4 X) = 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  convert S.eikonal_unit_grad X hX using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [CompactT2HorizonShell3.gradR4]; ring

lemma CompactT2HorizonShell3.inner_gradR4_tangentProj4 (S : CompactT2HorizonShell3)
    {X : Vec4} (hX : X ∈ S.U_shell) (w : Vec4) :
    @inner ℝ Vec4 _ (S.gradR4 X) (S.tangentProj4 X w) = 0 := by
  unfold CompactT2HorizonShell3.tangentProj4
  rw [inner_sub_right, inner_smul_right, S.inner_gradR4_self hX, mul_one, sub_self]

lemma bilinForm5_symm {M : Matrix (Fin 5) (Fin 5) ℝ} (hM : M.IsSymm) (u v : Vec5) :
    bilinForm5 M u v = bilinForm5 M v u := by
  unfold bilinForm5
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  have hs : M μ ν = M ν μ := congr_fun (congr_fun hM ν) μ
  rw [hs]; ring

lemma piLp_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n))
    (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

lemma bilinForm5_add_left (M : Matrix (Fin 5) (Fin 5) ℝ) (u₁ u₂ v : Vec5) :
    bilinForm5 M (u₁ + u₂) v = bilinForm5 M u₁ v + bilinForm5 M u₂ v := by
  simp only [bilinForm5, Fin.sum_univ_five, PiLp.add_apply]; ring

lemma bilinForm5_smul_left (M : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ) (u v : Vec5) :
    bilinForm5 M (c • u) v = c * bilinForm5 M u v := by
  simp only [bilinForm5, Fin.sum_univ_five, PiLp.smul_apply, smul_eq_mul]; ring

lemma bilinForm5_linear_sum_left (M : Matrix (Fin 5) (Fin 5) ℝ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (u : ι → Vec5) (v : Vec5) :
    bilinForm5 M (∑ i ∈ s, c i • u i) v = ∑ i ∈ s, c i * bilinForm5 M (u i) v := by
  induction s using Finset.cons_induction with
  | empty => simp [bilinForm5]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, bilinForm5_add_left, bilinForm5_smul_left, ih]

lemma bilinForm5_linear_sum_right (M : Matrix (Fin 5) (Fin 5) ℝ) {ι : Type*} (s : Finset ι)
    (u : Vec5) (c : ι → ℝ) (v : ι → Vec5) :
    bilinForm5 M u (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j * bilinForm5 M u (v j) := by
  have htr : ∀ w : Vec5, bilinForm5 M u w = bilinForm5 M.transpose w u := fun w => by
    unfold bilinForm5
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp [Matrix.transpose_apply]; ring
  rw [htr, bilinForm5_linear_sum_left]
  exact Finset.sum_congr rfl fun j _ => by rw [← htr (v j)]

/-- Positive-definiteness of the `4 × 4` augmented Gram matrix `S.sectionGramMat4 g (embed4_5 0 q)`
at every `q ∈ S.crossSectionSet3`. -/
lemma sectionGramMat4_posDef {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q ∈ S.crossSectionSet3) :
    (S.sectionGramMat4 g (embed4_5 0 q)).PosDef := by
  let x := embed4_5 0 q
  have hx : x ∈ S.collarDomain5 := by simpa [CompactT2HorizonShell3.collarDomain5, x] using hq.1
  have hSymm_g : (g x).IsSymm := (D.vacuum.lorentzian x hx).isSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    change star (S.sectionGramMat4 g x j i) = S.sectionGramMat4 g x i j
    simp only [star_trivial, CompactT2HorizonShell3.sectionGramMat4]
    rw [mul_comm ((S.gradR4 (proj4 x)).ofLp j), bilinForm5_symm hSymm_g]
  · intro c hc
    let w : Vec4 := ∑ i : Fin 4, c i • basisVec4 i
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hc
      ext i
      have hi := congr_arg (fun v : Vec4 => v i) hw0
      rw [piLp_sum_apply] at hi
      fin_cases i <;>
        simpa [basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hi
    have hproj_sum : S.tangentProj4 q w = ∑ i : Fin 4, c i • S.tangentProj4 q (basisVec4 i) := by
      ext k
      rw [piLp_sum_apply]
      unfold CompactT2HorizonShell3.tangentProj4
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w, inner_sum, inner_smul_right]
      rw [piLp_sum_apply]
      simp [Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_assoc]
    have hembed_sum :
        embed4_5 0 (S.tangentProj4 q w) =
          ∑ i : Fin 4, c i • embed4_5 0 (S.tangentProj4 q (basisVec4 i)) := by
      ext μ
      rw [piLp_sum_apply, hproj_sum]
      fin_cases μ
      · simp [embed4_5]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
    have hdot_eq :
        star c ⬝ᵥ (S.sectionGramMat4 g x).mulVec c =
          (@inner ℝ Vec4 _ (S.gradR4 q) w) ^ 2 +
            quadForm5 (g x) (embed4_5 0 (S.tangentProj4 q w)) := by
      have hν_dot : @inner ℝ Vec4 _ (S.gradR4 q) w = ∑ i : Fin 4, c i * S.gradR4 q i := by
        simp only [w, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp [PiLp.inner_apply, basisVec4, EuclideanSpace.single]
      have hquad_eq :
          quadForm5 (g x) (embed4_5 0 (S.tangentProj4 q w)) =
            ∑ i : Fin 4, ∑ j : Fin 4, c i * c j *
              bilinForm5 (g x)
                (embed4_5 0 (S.tangentProj4 q (basisVec4 i)))
                (embed4_5 0 (S.tangentProj4 q (basisVec4 j))) := by
        unfold quadForm5
        rw [hembed_sum, bilinForm5_linear_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bilinForm5_linear_sum_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hν_dot, hquad_eq]
      simp only [dotProduct, Matrix.mulVec, star_trivial,
        CompactT2HorizonShell3.sectionGramMat4, proj4_embed4_5, x]
      simp [Fin.sum_univ_four]
      ring
    rw [hdot_eq]
    by_cases htan0 : S.tangentProj4 q w = 0
    · have hν_ne : @inner ℝ Vec4 _ (S.gradR4 q) w ≠ 0 := by
        intro h0
        apply hw_ne
        have : S.tangentProj4 q w = w := by
          simp [CompactT2HorizonShell3.tangentProj4, h0]
        rwa [← this]
      have hq0 : quadForm5 (g x) (embed4_5 0 (S.tangentProj4 q w)) = 0 := by
        rw [htan0]
        unfold quadForm5 bilinForm5
        simp [Fin.sum_univ_five, embed4_5]
      rw [hq0, add_zero]
      exact sq_pos_of_ne_zero hν_ne
    · have hpos := D.section_spacelike q hq (S.tangentProj4 q w)
        (S.inner_gradR4_tangentProj4 hq.1 w) htan0
      linarith [sq_nonneg (@inner ℝ Vec4 _ (S.gradR4 q) w)]

lemma sectionVolDensity4_pos {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q ∈ S.crossSectionSet3) :
    0 < S.sectionVolDensity4 g (embed4_5 0 q) :=
  Real.sqrt_pos.mpr (sectionGramMat4_posDef D hq).det_pos

lemma contDiffOn_sectionGramMat4_entry (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5)
    (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.sectionGramMat4 g x i j) S.collarDomain5 := by
  have hp4 : ContDiffOn ℝ (⊤ : ℕ∞) proj4 S.collarDomain5 := contDiff_proj4.contDiffOn
  have hm4 : MapsTo proj4 S.collarDomain5 S.U_shell := fun _ hx => hx
  have hν : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.gradR4 (proj4 x)) S.collarDomain5 :=
    S.contDiffOn_gradR4.comp hp4 hm4
  have hν_c : ∀ k : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.gradR4 (proj4 x) k) S.collarDomain5 :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hν
  have hP4 : ∀ k : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => S.tangentProj4 (proj4 x) (basisVec4 k)) S.collarDomain5 := by
    intro k
    have hfn : (fun x => S.tangentProj4 (proj4 x) (basisVec4 k)) =
        fun x => basisVec4 k - (S.gradR4 (proj4 x) k) • S.gradR4 (proj4 x) := by
      ext x m
      simp [CompactT2HorizonShell3.tangentProj4, PiLp.inner_apply, basisVec4, EuclideanSpace.single]
    rw [hfn]
    exact contDiffOn_const.sub ((hν_c k).smul hν)
  have hP5 : ∀ k : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => embed4_5 0 (S.tangentProj4 (proj4 x) (basisVec4 k))) S.collarDomain5 :=
    fun k => contDiff_embed4_5.comp_contDiffOn (contDiffOn_const.prodMk (hP4 k))
  have hP_c : ∀ (k : Fin 4) (μ : Fin 5),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => embed4_5 0 (S.tangentProj4 (proj4 x) (basisVec4 k)) μ) S.collarDomain5 :=
    fun k μ => (proj5CLM μ).contDiff.comp_contDiffOn (hP5 k)
  unfold CompactT2HorizonShell3.sectionGramMat4 bilinForm5
  exact ((hν_c i).mul (hν_c j)).add
    (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hg μ ν).mul (hP_c i μ)).mul (hP_c j ν)))

lemma continuousOn_sectionVolDensity4 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5) :
    ContinuousOn (S.sectionVolDensity4 g) S.collarDomain5 := by
  have hdet : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (S.sectionGramMat4 g x).det) S.collarDomain5 :=
    Coordinate.smooth_det (fun i j => contDiffOn_sectionGramMat4_entry S hg i j)
  exact Real.continuous_sqrt.comp_continuousOn hdet.continuousOn

/-- Open Gaussian-null belt coordinate box
`collarBeltBox5 S = {w = (u, r, y, θ₁, θ₂) ∈ ℝ⁵ | |r| < S.r₀ ∧ y ∈ (-1, 1)}`. -/
def collarBeltBox5 (S : CompactT2HorizonShell3) : Set Vec5 :=
  {w : Vec5 | w 1 ∈ Ioo (-S.r₀) S.r₀ ∧ w 2 ∈ Ioo (-1 : ℝ) 1}

/-- 5D Gaussian-null belt chart `(u, r, y, θ₁, θ₂) ↦ (u, chart(y, θ₁, θ₂) + r • ∇r(chart(y, θ₁, θ₂)))`. -/
def collarBeltChart5 (S : CompactT2HorizonShell3) (w : Vec5) : Vec5 :=
  let q := S.chart (w 2) (w 3) (w 4)
  embed4_5 (w 0) (q + (w 1) • S.gradR4 q)

/-- Stationary helix shift `(s, 0, 0, s Ω₁, s Ω₂)` in belt coordinates. -/
def helixShift5 (Ω₁ Ω₂ s : ℝ) : Vec5 :=
  mkVec5 s 0 0 (s * Ω₁) (s * Ω₂)

/-- First `2π` angular period shift `(0, 0, 0, 2π, 0)` in belt coordinates. -/
def periodShift1_5 : Vec5 :=
  mkVec5 0 0 0 (2 * Real.pi) 0

/-- Second `2π` angular period shift `(0, 0, 0, 0, 2π)` in belt coordinates. -/
def periodShift2_5 : Vec5 :=
  mkVec5 0 0 0 0 (2 * Real.pi)

/-- Pullback metric `G = (collarBeltChart5 S)^* g` on `collarBeltBox5 S`. -/
def collarBeltMetric5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : Sym2Field5 :=
  pullbackSym2_5 (collarBeltChart5 S) g

/-- `α`-th column vector `(∂_α F(w)) ∈ ℝ⁵` of `jacobianMat5 F w`. -/
def colJ5 (F : Vec5 → Vec5) (w : Vec5) (α : Fin 5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun σ => jacobianMat5 F w σ α

lemma pullbackSym2_5_eq_bilinForm5_colJ5 (F : Vec5 → Vec5) (g : Sym2Field5) (w : Vec5)
    (α β : Fin 5) :
    pullbackSym2_5 F g w α β = bilinForm5 (g (F w)) (colJ5 F w α) (colJ5 F w β) := by
  unfold pullbackSym2_5 bilinForm5 colJ5
  rw [Coordinate.pullback_entry]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => rfl

lemma isOpen_collarBeltBox5 (S : CompactT2HorizonShell3) :
    IsOpen (collarBeltBox5 S) :=
  (isOpen_Ioo.preimage (proj5CLM 1).continuous).inter
    (isOpen_Ioo.preimage (proj5CLM 2).continuous)

lemma contDiffOn_collarBeltChart5 (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (collarBeltChart5 S) (collarBeltBox5 S) := by
  let p3 : Vec5 → Vec3 := fun w => mkVec3 (w 2) (w 3) (w 4)
  have hp3 : ContDiff ℝ (⊤ : ℕ∞) p3 := by
    let e3 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec5 => fun a : Fin 3 => p3 w a) := by
      rw [contDiff_pi]
      intro a; fin_cases a
      · exact (proj5CLM 2).contDiff
      · exact (proj5CLM 3).contDiff
      · exact (proj5CLM 4).contDiff
    exact e3.symm.contDiff.comp hpi
  have hm3 : MapsTo p3 (collarBeltBox5 S) {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1} :=
    fun _ hw => hw.2
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec5 => S.chart (w 2) (w 3) (w 4)) (collarBeltBox5 S) :=
    S.smooth_chart_belt.comp hp3.contDiffOn hm3
  have hmq : MapsTo (fun w : Vec5 => S.chart (w 2) (w 3) (w 4)) (collarBeltBox5 S) S.U_shell :=
    fun w hw => (S.chart_mem_section (w 2) ⟨hw.2.1.le, hw.2.2.le⟩ (w 3) (w 4)).1
  have hν : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec5 => S.gradR4 (S.chart (w 2) (w 3) (w 4))) (collarBeltBox5 S) :=
    S.contDiffOn_gradR4.comp hq hmq
  have hray : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec5 => S.chart (w 2) (w 3) (w 4) + (w 1) • S.gradR4 (S.chart (w 2) (w 3) (w 4)))
      (collarBeltBox5 S) :=
    hq.add ((proj5CLM 1).contDiff.contDiffOn.smul hν)
  exact contDiff_embed4_5.comp_contDiffOn
    ((proj5CLM 0).contDiff.contDiffOn.prodMk hray)

lemma mapsTo_collarBeltChart5 (S : CompactT2HorizonShell3) :
    MapsTo (collarBeltChart5 S) (collarBeltBox5 S) S.collarDomain5 := by
  intro w hw
  have hsec := S.chart_mem_section (w 2) ⟨hw.2.1.le, hw.2.2.le⟩ (w 3) (w 4)
  change proj4 (collarBeltChart5 S w) ∈ S.U_shell
  unfold collarBeltChart5
  rw [proj4_embed4_5]
  exact S.ray_mem _ hsec.1 hsec.2 (w 1) hw.1

lemma collarBeltChart5_mem_horizonSet5 (S : CompactT2HorizonShell3)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) :
    collarBeltChart5 S z ∈ S.horizonSet5 := by
  have hsec := S.chart_mem_section (z 2) ⟨hz.2.1.le, hz.2.2.le⟩ (z 3) (z 4)
  simp [collarBeltChart5, hz1, CompactT2HorizonShell3.horizonSet5, hsec.1, hsec.2]

lemma collarBeltChart5_helixShift5 (S : CompactT2HorizonShell3) (Ω₁ Ω₂ s : ℝ)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltChart5 S (w + helixShift5 Ω₁ Ω₂ s) =
      stationaryFlow5 Ω₁ Ω₂ s (collarBeltChart5 S w) := by
  have hsec := S.chart_mem_section (w 2) ⟨hw.2.1.le, hw.2.2.le⟩ (w 3) (w 4)
  unfold collarBeltChart5 stationaryFlow5 helixShift5
  simp only [PiLp.add_apply, mkVec5_apply_zero, mkVec5_apply_one, mkVec5_apply_two,
    mkVec5_apply_three, mkVec5_apply_four, add_zero, proj4_embed4_5, embed4_5_zero]
  rw [← S.chart_equivariant (w 2) (w 3) (w 4) (s * Ω₁) (s * Ω₂),
      S.gradR4_rotT2_4 (s * Ω₁) (s * Ω₂) hsec.1,
      rotT2_4_linear_add, rotT2_4_linear_smul]

lemma collarBeltChart5_periodShift1 (S : CompactT2HorizonShell3) (w : Vec5) :
    collarBeltChart5 S (w + periodShift1_5) = collarBeltChart5 S w := by
  unfold collarBeltChart5 periodShift1_5
  simp only [PiLp.add_apply, mkVec5_apply_zero, mkVec5_apply_one, mkVec5_apply_two,
    mkVec5_apply_three, mkVec5_apply_four, add_zero]
  have hch : S.chart (w 2) (w 3 + 2 * Real.pi) (w 4) = S.chart (w 2) (w 3) (w 4) := by
    rw [← add_zero (w 4), ← S.chart_equivariant (w 2) (w 3) (w 4) (2 * Real.pi) 0,
        rotT2_4_two_pi_left, rotT2_4_zero, add_zero]
  rw [hch]

lemma collarBeltChart5_periodShift2 (S : CompactT2HorizonShell3) (w : Vec5) :
    collarBeltChart5 S (w + periodShift2_5) = collarBeltChart5 S w := by
  unfold collarBeltChart5 periodShift2_5
  simp only [PiLp.add_apply, mkVec5_apply_zero, mkVec5_apply_one, mkVec5_apply_two,
    mkVec5_apply_three, mkVec5_apply_four, add_zero]
  have hch : S.chart (w 2) (w 3) (w 4 + 2 * Real.pi) = S.chart (w 2) (w 3) (w 4) := by
    rw [← add_zero (w 3), ← S.chart_equivariant (w 2) (w 3) (w 4) 0 (2 * Real.pi),
        rotT2_4_two_pi_right, rotT2_4_zero]
    simp
  rw [hch]

/-- Density of the open belt chart image inside any subcollar `{x ∈ Ω | |r_fn(proj4 x)| < r₁}`
(`0 < r₁ ≤ S.r₀`). -/
theorem subcollar_subset_closure_collarBeltChart5 (S : CompactT2HorizonShell3)
    {r₁ : ℝ} (hr₁_le : r₁ ≤ S.r₀) :
    {x ∈ S.collarDomain5 | |S.r_fn (proj4 x)| < r₁} ⊆
      closure ((collarBeltChart5 S) '' {w ∈ collarBeltBox5 S | |w 1| < r₁}) := by
  intro x ⟨hx_dom, hxr⟩
  let X := proj4 x
  have hX : X ∈ S.U_shell := hx_dom
  let r := S.r_fn X
  have hr_abs : |r| < r₁ := hxr
  have hr_r0 : r ∈ Ioo (-S.r₀) S.r₀ := abs_lt.mp (lt_of_lt_of_le hr_abs hr₁_le)
  let q := X - r • S.gradR4 X
  have hq_ret := S.retract_mem X hX
  have hray_eq : q + r • S.gradR4 q = X := S.retract_ray_eq X hX
  obtain ⟨y, hy_Icc, θ₁, _, θ₂, _, hch_q⟩ := S.chart_surj_section q hq_ret.1 hq_ret.2
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Approximate y ∈ [-1, 1] by y' = (1 - δ) * y ∈ (-1, 1):
  let Φ_y : ℝ → Vec5 := fun y' =>
    embed4_5 (x 0) (S.chart y' θ₁ θ₂ + r • S.gradR4 (S.chart y' θ₁ θ₂))
  have hΦ_y_at : Φ_y y = x := by
    dsimp [Φ_y]; rw [hch_q, hray_eq, embed4_5_proj4]
  have hcont_at : ContinuousWithinAt Φ_y (Icc (-1 : ℝ) 1) y := by
    have hc_ch : ContinuousOn (fun y' : ℝ => S.chart y' θ₁ θ₂) (Icc (-1 : ℝ) 1) :=
      (S.cont_chart.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
    have hm_ch : MapsTo (fun y' : ℝ => S.chart y' θ₁ θ₂) (Icc (-1 : ℝ) 1) S.U_shell :=
      fun y' hy' => (S.chart_mem_section y' hy' θ₁ θ₂).1
    have hc_ν : ContinuousOn (fun y' : ℝ => S.gradR4 (S.chart y' θ₁ θ₂)) (Icc (-1 : ℝ) 1) :=
      S.contDiffOn_gradR4.continuousOn.comp hc_ch hm_ch
    have hc_ray : ContinuousOn
        (fun y' : ℝ => S.chart y' θ₁ θ₂ + r • S.gradR4 (S.chart y' θ₁ θ₂)) (Icc (-1 : ℝ) 1) :=
      hc_ch.add (hc_ν.const_smul r)
    have hc_Φ : ContinuousOn Φ_y (Icc (-1 : ℝ) 1) :=
      contDiff_embed4_5.continuous.comp_continuousOn (continuousOn_const.prodMk hc_ray)
    exact hc_Φ.continuousWithinAt hy_Icc
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ₀, hδ0_pos, hδ0⟩ := hcont_at ε hε
  let t : ℝ := min (1 / 2) (δ₀ / 3)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y' : ℝ := (1 - t) * y
  have hy'_Ioo : y' ∈ Ioo (-1 : ℝ) 1 := by
    have habs : |y| ≤ 1 := abs_le.mpr hy_Icc
    have habs' : |y'| < 1 := by
      dsimp [y']
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
      calc
        (1 - t) * |y| ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left habs (by linarith)
        _ < 1 := by linarith
    exact abs_lt.mp habs'
  have hy'_dist : dist y' y < δ₀ := by
    rw [Real.dist_eq]
    have h1 : y' - y = -t * y := by dsimp [y']; ring
    have habs : |y| ≤ 1 := abs_le.mpr hy_Icc
    have ht_le : t ≤ δ₀ / 3 := min_le_right _ _
    rw [h1, abs_mul, abs_neg, abs_of_pos ht_pos]
    calc
      t * |y| ≤ t * 1 := mul_le_mul_of_nonneg_left habs ht_pos.le
      _ ≤ δ₀ / 3 := by linarith
      _ < δ₀ := by linarith
  let w : Vec5 := mkVec5 (x 0) r y' θ₁ θ₂
  have hw_mem : w ∈ {w ∈ collarBeltBox5 S | |w 1| < r₁} :=
    ⟨⟨hr_r0, hy'_Ioo⟩, hr_abs⟩
  refine ⟨collarBeltChart5 S w, ⟨w, hw_mem, rfl⟩, ?_⟩
  have hFw : collarBeltChart5 S w = Φ_y y' := rfl
  rw [hFw, ← hΦ_y_at, dist_comm]
  exact hδ0 ⟨hy'_Ioo.1.le, hy'_Ioo.2.le⟩ hy'_dist

lemma hasDerivAt_along_basis5 {U : Set Vec5} (hOpen : IsOpen U) {f : Vec5 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {w : Vec5} (hw : w ∈ U) (α : Fin 5) :
    HasDerivAt (fun t : ℝ => f (w + t • basisVec5 α)) (pderiv5 α f w) 0 := by
  have hd : DifferentiableAt ℝ f (w + (0 : ℝ) • basisVec5 α) := by
    simpa using (hf.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
  have hγ : HasDerivAt (fun t : ℝ => w + t • basisVec5 α) (basisVec5 α) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec5 α)
    rw [one_smul] at h1
    simpa using h1.const_add w
  have hc := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  convert hc using 1
  · ext t; rfl
  · simp [pderiv5, Coordinate.partialAlong]

lemma colJ5_collarBeltChart5_zero (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    colJ5 (collarBeltChart5 S) w 0 = basisVec5 0 := by
  ext σ
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => proj5CLM σ (collarBeltChart5 S u)) (collarBeltBox5 S) :=
    (proj5CLM σ).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)
  have hd1 := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S) hsm hw 0
  have hfn : (fun t : ℝ => proj5CLM σ (collarBeltChart5 S (w + t • basisVec5 0))) =
      fun t => proj5CLM σ (collarBeltChart5 S w) + t * basisVec5 0 σ := by
    ext t
    fin_cases σ <;> simp [collarBeltChart5, embed4_5, proj5CLM, basisVec5, EuclideanSpace.single]
  have hd2 : HasDerivAt (fun t : ℝ => proj5CLM σ (collarBeltChart5 S w) + t * basisVec5 0 σ)
      (basisVec5 0 σ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec5 0 σ)).const_add
      (proj5CLM σ (collarBeltChart5 S w))
  rw [hfn] at hd1
  exact hd1.unique hd2

lemma colJ5_collarBeltChart5_one (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    colJ5 (collarBeltChart5 S) w 1 = S.radialDir5 (collarBeltChart5 S w) := by
  have hsec := S.chart_mem_section (w 2) ⟨hw.2.1.le, hw.2.2.le⟩ (w 3) (w 4)
  have hray_ν : S.gradR4 (proj4 (collarBeltChart5 S w)) = S.gradR4 (S.chart (w 2) (w 3) (w 4)) := by
    simpa [collarBeltChart5] using S.gradR4_ray_eq hsec.1 hsec.2 hw.1
  ext σ
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => proj5CLM σ (collarBeltChart5 S u)) (collarBeltBox5 S) :=
    (proj5CLM σ).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)
  have hd1 := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S) hsm hw 1
  let ν0 := embed4_5 0 (S.gradR4 (S.chart (w 2) (w 3) (w 4)))
  have hfn : (fun t : ℝ => proj5CLM σ (collarBeltChart5 S (w + t • basisVec5 1))) =
      fun t => proj5CLM σ (collarBeltChart5 S w) + t * ν0 σ := by
    ext t
    fin_cases σ <;>
      simp [collarBeltChart5, embed4_5, proj5CLM, basisVec5, EuclideanSpace.single, ν0] <;> ring
  have hd2 : HasDerivAt (fun t : ℝ => proj5CLM σ (collarBeltChart5 S w) + t * ν0 σ) (ν0 σ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ν0 σ)).const_add
      (proj5CLM σ (collarBeltChart5 S w))
  rw [hfn] at hd1
  have hval := hd1.unique hd2
  change jacobianMat5 (collarBeltChart5 S) w σ 1 = _
  have hval' : jacobianMat5 (collarBeltChart5 S) w σ 1 = ν0 σ := hval
  rw [hval']
  simp [CompactT2HorizonShell3.radialDir5, hray_ν, ν0]

lemma colJ5_collarBeltChart5_spatial_zero_coord (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) (a : Fin 3) :
    colJ5 (collarBeltChart5 S) w (spatialIdx5 a) 0 = 0 := by
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => proj5CLM 0 (collarBeltChart5 S u)) (collarBeltBox5 S) :=
    (proj5CLM 0).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)
  have hd1 := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S) hsm hw (spatialIdx5 a)
  have hfn : (fun t : ℝ => proj5CLM 0 (collarBeltChart5 S (w + t • basisVec5 (spatialIdx5 a)))) =
      fun _ => w 0 := by
    ext t
    fin_cases a <;>
      simp [collarBeltChart5, spatialIdx5, embed4_5, proj5CLM, basisVec5, EuclideanSpace.single]
  rw [hfn] at hd1
  exact hd1.unique (hasDerivAt_const 0 (w 0))

lemma colJ5_collarBeltChart5_horizon_spatial (S : CompactT2HorizonShell3)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) (a : Fin 3) :
    colJ5 (collarBeltChart5 S) z (spatialIdx5 a) =
      embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) i) (mkVec3 (z 2) (z 3) (z 4))) := by
  let z3 := mkVec3 (z 2) (z 3) (z 4)
  have hz3 : z3 ∈ {u : Vec3 | u 0 ∈ Ioo (-1 : ℝ) 1} := hz.2
  have hOpen3 : IsOpen {u : Vec3 | u 0 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hrow : ∀ idx4 : Fin 4,
      colJ5 (collarBeltChart5 S) z (spatialIdx5 a) ⟨idx4.1 + 1, by omega⟩ =
        pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) idx4) z3 := by
    intro idx4
    let σ : Fin 5 := ⟨idx4.1 + 1, by omega⟩
    have hsm5 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => proj5CLM σ (collarBeltChart5 S u)) (collarBeltBox5 S) :=
      (proj5CLM σ).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)
    have hd1 := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S) hsm5 hz (spatialIdx5 a)
    have hfn :
        (fun t : ℝ => proj5CLM σ (collarBeltChart5 S (z + t • basisVec5 (spatialIdx5 a)))) =
          fun t => S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
            ((z3 + t • basisVec3 a) 2) idx4 := by
      ext t
      fin_cases idx4 <;> fin_cases a <;>
        simp [collarBeltChart5, hz1, spatialIdx5, z3, σ, mkVec3, embed4_5, proj5CLM,
          basisVec5, basisVec3, EuclideanSpace.single]
    have hsm3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => S.chart (u 0) (u 1) (u 2) idx4) {u : Vec3 | u 0 ∈ Ioo (-1 : ℝ) 1} :=
      (EuclideanSpace.proj (𝕜 := ℝ) idx4).contDiff.comp_contDiffOn S.smooth_chart_belt
    have hd3_diff : DifferentiableAt ℝ (fun u : Vec3 => S.chart (u 0) (u 1) (u 2) idx4)
        (z3 + (0 : ℝ) • basisVec3 a) := by
      simpa using (hsm3.contDiffAt (hOpen3.mem_nhds hz3)).differentiableAt (by simp)
    have hγ3 : HasDerivAt (fun t : ℝ => z3 + t • basisVec3 a) (basisVec3 a) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 a)
      rw [one_smul] at h1
      simpa using h1.const_add z3
    have hc3 := hd3_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ3
    have hd2 : HasDerivAt
        (fun t : ℝ => S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
          ((z3 + t • basisVec3 a) 2) idx4)
        (pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) idx4) z3) 0 := by
      convert hc3 using 1
      · ext t; rfl
      · simp [pderiv3, Coordinate.partialAlong]
    rw [hfn] at hd1
    exact hd1.unique hd2
  ext σ
  fin_cases σ
  · simpa using colJ5_collarBeltChart5_spatial_zero_coord S hz a
  · exact hrow 0
  · exact hrow 1
  · exact hrow 2
  · exact hrow 3

lemma chart_pderiv3_one_two_eq_torusGen (S : CompactT2HorizonShell3)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (θ₁ θ₂ u : ℝ) :
    embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 1 (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y θ₁ θ₂)) =
        torusGen1_5 (embed4_5 u (S.chart y θ₁ θ₂)) ∧
    embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 2 (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y θ₁ θ₂)) =
        torusGen2_5 (embed4_5 u (S.chart y θ₁ θ₂)) := by
  let z3 := mkVec3 y θ₁ θ₂
  have hz3 : z3 ∈ {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1} := hy
  have hOpen3 : IsOpen {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hd_ch : ∀ (a : Fin 3) (i : Fin 4),
      HasDerivAt (fun t : ℝ => S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) i)
        (pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) z3) 0 := by
    intro a i
    have hsm3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec3 => S.chart (w 0) (w 1) (w 2) i) {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1} :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn S.smooth_chart_belt
    have hd_diff : DifferentiableAt ℝ (fun w : Vec3 => S.chart (w 0) (w 1) (w 2) i)
        (z3 + (0 : ℝ) • basisVec3 a) := by
      simpa using (hsm3.contDiffAt (hOpen3.mem_nhds hz3)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => z3 + t • basisVec3 a) (basisVec3 a) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 a)
      rw [one_smul] at h1
      simpa using h1.const_add z3
    have hc := hd_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    convert hc using 1
    · ext t; rfl
    · simp [pderiv3, Coordinate.partialAlong]
  have hcos0 : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hsin0 : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  let q := S.chart y θ₁ θ₂
  constructor
  · ext σ
    fin_cases σ
    · simp [embed4_5, torusGen1_5]
    · have hd := hd_ch 1 0
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 1) 0) ((z3 + t • basisVec3 1) 1)
          ((z3 + t • basisVec3 1) 2) 0) =
          fun t => Real.cos t * q 0 - Real.sin t * q 1 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 0) (S.chart_equivariant y θ₁ θ₂ t 0)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      have hd2 : HasDerivAt (fun t => Real.cos t * q 0 - Real.sin t * q 1) (-q 1) 0 := by
        convert (hcos0.mul_const (q 0)).sub (hsin0.mul_const (q 1)) using 1; ring
      simpa [embed4_5, torusGen1_5, q, z3] using hd.unique hd2
    · have hd := hd_ch 1 1
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 1) 0) ((z3 + t • basisVec3 1) 1)
          ((z3 + t • basisVec3 1) 2) 1) =
          fun t => Real.sin t * q 0 + Real.cos t * q 1 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 1) (S.chart_equivariant y θ₁ θ₂ t 0)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      have hd2 : HasDerivAt (fun t => Real.sin t * q 0 + Real.cos t * q 1) (q 0) 0 := by
        convert (hsin0.mul_const (q 0)).add (hcos0.mul_const (q 1)) using 1; ring
      simpa [embed4_5, torusGen1_5, q, z3] using hd.unique hd2
    · have hd := hd_ch 1 2
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 1) 0) ((z3 + t • basisVec3 1) 1)
          ((z3 + t • basisVec3 1) 2) 2) = fun _ => q 2 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 2) (S.chart_equivariant y θ₁ θ₂ t 0)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      simpa [embed4_5, torusGen1_5, q, z3] using hd.unique (hasDerivAt_const 0 (q 2))
    · have hd := hd_ch 1 3
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 1) 0) ((z3 + t • basisVec3 1) 1)
          ((z3 + t • basisVec3 1) 2) 3) = fun _ => q 3 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 3) (S.chart_equivariant y θ₁ θ₂ t 0)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      simpa [embed4_5, torusGen1_5, q, z3] using hd.unique (hasDerivAt_const 0 (q 3))
  · ext σ
    fin_cases σ
    · simp [embed4_5, torusGen2_5]
    · have hd := hd_ch 2 0
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 2) 0) ((z3 + t • basisVec3 2) 1)
          ((z3 + t • basisVec3 2) 2) 0) = fun _ => q 0 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 0) (S.chart_equivariant y θ₁ θ₂ 0 t)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      simpa [embed4_5, torusGen2_5, q, z3] using hd.unique (hasDerivAt_const 0 (q 0))
    · have hd := hd_ch 2 1
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 2) 0) ((z3 + t • basisVec3 2) 1)
          ((z3 + t • basisVec3 2) 2) 1) = fun _ => q 1 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 1) (S.chart_equivariant y θ₁ θ₂ 0 t)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      simpa [embed4_5, torusGen2_5, q, z3] using hd.unique (hasDerivAt_const 0 (q 1))
    · have hd := hd_ch 2 2
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 2) 0) ((z3 + t • basisVec3 2) 1)
          ((z3 + t • basisVec3 2) 2) 2) =
          fun t => Real.cos t * q 2 - Real.sin t * q 3 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 2) (S.chart_equivariant y θ₁ θ₂ 0 t)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      have hd2 : HasDerivAt (fun t => Real.cos t * q 2 - Real.sin t * q 3) (-q 3) 0 := by
        convert (hcos0.mul_const (q 2)).sub (hsin0.mul_const (q 3)) using 1; ring
      simpa [embed4_5, torusGen2_5, q, z3] using hd.unique hd2
    · have hd := hd_ch 2 3
      have hfn : (fun t : ℝ => S.chart ((z3 + t • basisVec3 2) 0) ((z3 + t • basisVec3 2) 1)
          ((z3 + t • basisVec3 2) 2) 3) =
          fun t => Real.sin t * q 2 + Real.cos t * q 3 := by
        ext t
        have heq := congr_arg (fun v : Vec4 => v 3) (S.chart_equivariant y θ₁ θ₂ 0 t)
        simpa [z3, q, mkVec3, basisVec3, EuclideanSpace.single, rotT2_4] using heq.symm
      rw [hfn] at hd
      have hd2 : HasDerivAt (fun t => Real.sin t * q 2 + Real.cos t * q 3) (q 2) 0 := by
        convert (hsin0.mul_const (q 2)).add (hcos0.mul_const (q 3)) using 1; ring
      simpa [embed4_5, torusGen2_5, q, z3] using hd.unique hd2

lemma chart_pderiv3_orth_gradR4 (S : CompactT2HorizonShell3)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (θ₁ θ₂ : ℝ) (a : Fin 3) :
    @inner ℝ Vec4 _ (S.gradR4 (S.chart y θ₁ θ₂))
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y θ₁ θ₂)) = 0 := by
  let z3 := mkVec3 y θ₁ θ₂
  let q := S.chart y θ₁ θ₂
  have hq : q ∈ S.U_shell := (S.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ θ₁ θ₂).1
  have hOpen3 : IsOpen {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  let γ : ℝ → Vec4 := fun t =>
    S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1) ((z3 + t • basisVec3 a) 2)
  have hγ0 : γ 0 = q := by simp [γ, z3, q]
  let da : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) z3
  have hγ_d : HasDerivAt γ da 0 := by
    refine hasDerivAt_vec4_of_coords fun i => ?_
    have hsm3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec3 => S.chart (w 0) (w 1) (w 2) i) {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1} :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn S.smooth_chart_belt
    have hd_diff : DifferentiableAt ℝ (fun w : Vec3 => S.chart (w 0) (w 1) (w 2) i)
        (z3 + (0 : ℝ) • basisVec3 a) := by
      simpa using (hsm3.contDiffAt (hOpen3.mem_nhds hy)).differentiableAt (by simp)
    have hγ3 : HasDerivAt (fun t : ℝ => z3 + t • basisVec3 a) (basisVec3 a) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 a)
      rw [one_smul] at h1
      simpa using h1.const_add z3
    have hc3 := hd_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ3
    convert hc3 using 1
    · ext t; rfl
    · simp [da, pderiv3, Coordinate.partialAlong]
  have hr_diff : DifferentiableAt ℝ S.r_fn (γ 0) := by
    rw [hγ0]
    exact (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hc1 := hasDerivAt_comp_vec4 hr_diff hγ_d
  have hev : (fun t => S.r_fn (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    have hcont3 : Continuous fun t : ℝ => z3 + t • basisVec3 a :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : {t : ℝ | z3 + t • basisVec3 a ∈ {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1}} ∈ 𝓝 (0 : ℝ) :=
      hcont3.continuousAt.preimage_mem_nhds (by simpa using hOpen3.mem_nhds hy)
    filter_upwards [hnhds] with t ht
    exact (S.chart_mem_section _ ⟨ht.1.le, ht.2.le⟩ _ _).2
  have heq := hc1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  rw [hγ0] at heq
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← heq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [CompactT2HorizonShell3.gradR4, da, q, z3, mul_comm]

/-- `5 × 5` block-diagonal matrix `diag(1, 1, E)` for `3 × 3` spatial Gram block `E`. -/
def blockDiag11Mat5 (E : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 5) ℝ := fun α β =>
  match α, β with
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨_ + 2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨_ + 2, _⟩ => 0
  | ⟨_ + 2, _⟩, ⟨0, _⟩ => 0
  | ⟨_ + 2, _⟩, ⟨1, _⟩ => 0
  | ⟨a + 2, ha⟩, ⟨b + 2, hb⟩ => E ⟨a, by omega⟩ ⟨b, by omega⟩

lemma blockDiag11Mat5_det (E : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockDiag11Mat5 E).det = E.det := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five, blockDiag11Mat5, Fin.isValue]
  rw [Matrix.det_succ_column_zero (A := (blockDiag11Mat5 E).submatrix (Fin.succAbove 0) Fin.succ),
      Matrix.det_succ_column_zero (A := (blockDiag11Mat5 E).submatrix (Fin.succAbove 1) Fin.succ),
      Matrix.det_succ_column_zero (A := (blockDiag11Mat5 E).submatrix (Fin.succAbove 2) Fin.succ),
      Matrix.det_succ_column_zero (A := (blockDiag11Mat5 E).submatrix (Fin.succAbove 3) Fin.succ),
      Matrix.det_succ_column_zero (A := (blockDiag11Mat5 E).submatrix (Fin.succAbove 4) Fin.succ)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, blockDiag11Mat5,
    Fin.succAbove, Fin.lt_def, Fin.isValue]
  norm_num

/-- Nonvanishing of `det (jacobianMat5 (collarBeltChart5 S) z)` at every horizon belt point `z 1 = 0`. -/
theorem jacobianMat5_collarBeltChart5_det_ne_zero (S : CompactT2HorizonShell3)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) :
    (jacobianMat5 (collarBeltChart5 S) z).det ≠ 0 := by
  let J := jacobianMat5 (collarBeltChart5 S) z
  let y := z 2
  let θ₁ := z 3
  let θ₂ := z 4
  have hy : y ∈ Ioo (-1 : ℝ) 1 := hz.2
  have hsec := S.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ θ₁ θ₂
  let d : Fin 3 → Vec4 := fun a =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y θ₁ θ₂)
  let EMat : Matrix (Fin 3) (Fin 3) ℝ := fun a b =>
    @inner ℝ Vec4 _ (![d 0, d 1, d 2] a) (![d 0, d 1, d 2] b)
  have hEdet : EMat.det = (S.surfJac y) ^ 2 := S.surfJac_belt_eq y hy θ₁ θ₂
  have hc0 := colJ5_collarBeltChart5_zero S hz
  have hc1 := colJ5_collarBeltChart5_one S hz
  have hca : ∀ a : Fin 3, colJ5 (collarBeltChart5 S) z (spatialIdx5 a) = embed4_5 0 (d a) :=
    fun a => colJ5_collarBeltChart5_horizon_spatial S hz hz1 a
  have hJtJ : J.transpose * J = blockDiag11Mat5 EMat := by
    have hcol_dot : ∀ α β : Fin 5,
        (J.transpose * J) α β =
          @inner ℝ Vec5 _ (colJ5 (collarBeltChart5 S) z α) (colJ5 (collarBeltChart5 S) z β) := by
      intro α β
      simp [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, colJ5, J, mul_comm]
    have hν : S.radialDir5 (collarBeltChart5 S z) = embed4_5 0 (S.gradR4 (S.chart y θ₁ θ₂)) := by
      simp [CompactT2HorizonShell3.radialDir5, collarBeltChart5, hz1, y, θ₁, θ₂]
    have hinner_embed : ∀ u v : Vec4,
        @inner ℝ Vec5 _ (embed4_5 0 u) (embed4_5 0 v) = @inner ℝ Vec4 _ u v := by
      intro u v
      simp [PiLp.inner_apply, Fin.sum_univ_five, Fin.sum_univ_four, embed4_5]
    have hcol_val : ∀ α : Fin 5,
        colJ5 (collarBeltChart5 S) z α =
          match α with
          | ⟨0, _⟩ => basisVec5 0
          | ⟨1, _⟩ => embed4_5 0 (S.gradR4 (S.chart y θ₁ θ₂))
          | ⟨j + 2, hj⟩ => embed4_5 0 (d ⟨j, by omega⟩) := by
      intro α
      fin_cases α
      · exact hc0
      · exact hc1.trans hν
      · exact hca 0
      · exact hca 1
      · exact hca 2
    ext α β
    rw [hcol_dot, hcol_val α, hcol_val β]
    fin_cases α <;> fin_cases β
    · simp [blockDiag11Mat5, basisVec5, EuclideanSpace.single]
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · rw [hinner_embed]; exact S.inner_gradR4_self hsec.1
    · rw [hinner_embed]; exact chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ 0
    · rw [hinner_embed]; exact chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ 1
    · rw [hinner_embed]; exact chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ 2
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · rw [hinner_embed, real_inner_comm]; exact chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ 0
    · rw [hinner_embed]; rfl
    · rw [hinner_embed]; rfl
    · rw [hinner_embed]; rfl
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · rw [hinner_embed, real_inner_comm]; exact chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ 1
    · rw [hinner_embed]; rfl
    · rw [hinner_embed]; rfl
    · rw [hinner_embed]; rfl
    · simp [blockDiag11Mat5, PiLp.inner_apply, basisVec5, EuclideanSpace.single, embed4_5]
    · rw [hinner_embed, real_inner_comm]; exact chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ 2
    · rw [hinner_embed]; rfl
    · rw [hinner_embed]; rfl
    · rw [hinner_embed]; rfl
  have hdet_JtJ : (J.transpose * J).det = EMat.det := by
    rw [hJtJ, blockDiag11Mat5_det]
  have hpos : 0 < (S.surfJac y) ^ 2 := sq_pos_of_pos (S.surfJac_pos y ⟨hy.1.le, hy.2.le⟩)
  intro hJ0
  have hd : (J.transpose * J).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hJ0, zero_mul]
  rw [hdet_JtJ, hEdet] at hd
  linarith

/-! ### 3. Pullback Belt Metric `collarBeltMetric5`, `ricci5 = 0`, and Constant Zero Surface Gravity -/

lemma pderiv5_comp_translate {U : Set Vec5} (hOpen : IsOpen U) {f : Vec5 → ℝ} (v : Vec5)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {w : Vec5} (hw : w + v ∈ U) (α : Fin 5) :
    pderiv5 α (fun u => f (u + v)) w = pderiv5 α f (w + v) := by
  have hd : DifferentiableAt ℝ f (w + v) :=
    (hf.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
  have htr : HasFDerivAt (fun u : Vec5 => u + v) (ContinuousLinearMap.id ℝ Vec5) w :=
    (hasFDerivAt_id w).add_const v
  unfold pderiv5 Coordinate.partialAlong
  change (fderiv ℝ (f ∘ fun u : Vec5 => u + v) w) (basisVec5 α) = _
  rw [(hd.hasFDerivAt.comp w htr).fderiv]
  rfl

lemma jacobianMat5_comp_translate {U : Set Vec5} (hOpen : IsOpen U) {F : Vec5 → Vec5} (v : Vec5)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) {w : Vec5} (hw : w + v ∈ U) :
    jacobianMat5 (fun u => F (u + v)) w = jacobianMat5 F (w + v) := by
  ext σ α
  exact pderiv5_comp_translate hOpen v ((proj5CLM σ).contDiff.comp_contDiffOn hF) hw α

lemma collarBeltBox5_add_shift {S : CompactT2HorizonShell3} {w v : Vec5}
    (hv1 : v 1 = 0) (hv2 : v 2 = 0) :
    w + v ∈ collarBeltBox5 S ↔ w ∈ collarBeltBox5 S := by
  simp [collarBeltBox5, hv1, hv2]

lemma contDiffOn_collarBeltMetric5 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5)
    (α β : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w => collarBeltMetric5 S g w α β) (collarBeltBox5 S) := by
  have hJ : ∀ μ γ : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat5 (collarBeltChart5 S) w μ γ) (collarBeltBox5 S) :=
    fun μ γ => Coordinate.smooth_jacobian_entry basisVec5 proj5CLM (isOpen_collarBeltBox5 S)
      (contDiffOn_collarBeltChart5 S) μ γ
  have hgF : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g (collarBeltChart5 S w) μ ν) (collarBeltBox5 S) :=
    fun μ ν => (hg μ ν).comp (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)
  have hfn : (fun w => collarBeltMetric5 S g w α β) =
      fun w => ∑ μ : Fin 5, ∑ ν : Fin 5,
        g (collarBeltChart5 S w) μ ν *
          jacobianMat5 (collarBeltChart5 S) w μ α *
          jacobianMat5 (collarBeltChart5 S) w ν β := by
    ext w
    exact Coordinate.pullback_entry (g (collarBeltChart5 S w))
      (jacobianMat5 (collarBeltChart5 S) w) α β
  rw [hfn]
  exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    (((hgF μ ν).mul (hJ μ α)).mul (hJ ν β))

lemma collarBeltMetric5_isSymm (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hSymm : ∀ x ∈ S.collarDomain5, (g x).IsSymm)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    (collarBeltMetric5 S g w).IsSymm := by
  ext α β
  change collarBeltMetric5 S g w β α = collarBeltMetric5 S g w α β
  unfold collarBeltMetric5
  rw [pullbackSym2_5_eq_bilinForm5_colJ5, pullbackSym2_5_eq_bilinForm5_colJ5]
  exact bilinForm5_symm (hSymm _ (mapsTo_collarBeltChart5 S hw)) _ _

lemma collarBeltMetric5_periodShift1 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g (w + periodShift1_5) = collarBeltMetric5 S g w := by
  have hw' : w + periodShift1_5 ∈ collarBeltBox5 S :=
    (collarBeltBox5_add_shift (by simp [periodShift1_5]) (by simp [periodShift1_5])).mpr hw
  have hJ : jacobianMat5 (collarBeltChart5 S) (w + periodShift1_5) =
      jacobianMat5 (collarBeltChart5 S) w := by
    rw [← jacobianMat5_comp_translate (isOpen_collarBeltBox5 S) periodShift1_5
      (contDiffOn_collarBeltChart5 S) hw']
    have hfn : (fun u => collarBeltChart5 S (u + periodShift1_5)) = collarBeltChart5 S :=
      funext (collarBeltChart5_periodShift1 S)
    rw [hfn]
  unfold collarBeltMetric5 pullbackSym2_5
  rw [collarBeltChart5_periodShift1 S w, hJ]

lemma collarBeltMetric5_periodShift2 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g (w + periodShift2_5) = collarBeltMetric5 S g w := by
  have hw' : w + periodShift2_5 ∈ collarBeltBox5 S :=
    (collarBeltBox5_add_shift (by simp [periodShift2_5]) (by simp [periodShift2_5])).mpr hw
  have hJ : jacobianMat5 (collarBeltChart5 S) (w + periodShift2_5) =
      jacobianMat5 (collarBeltChart5 S) w := by
    rw [← jacobianMat5_comp_translate (isOpen_collarBeltBox5 S) periodShift2_5
      (contDiffOn_collarBeltChart5 S) hw']
    have hfn : (fun u => collarBeltChart5 S (u + periodShift2_5)) = collarBeltChart5 S :=
      funext (collarBeltChart5_periodShift2 S)
    rw [hfn]
  unfold collarBeltMetric5 pullbackSym2_5
  rw [collarBeltChart5_periodShift2 S w, hJ]

lemma collarBeltMetric5_helixShift5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (s : ℝ)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g (w + helixShift5 Ω₁ Ω₂ s) = collarBeltMetric5 S g w := by
  have hOpenDom : IsOpen S.collarDomain5 :=
    S.isOpen_shell.preimage contDiff_proj4.continuous
  have hw' : w + helixShift5 Ω₁ Ω₂ s ∈ collarBeltBox5 S :=
    (collarBeltBox5_add_shift (by simp [helixShift5]) (by simp [helixShift5])).mpr hw
  have hΦs_sm : ContDiffOn ℝ (⊤ : ℕ∞) (stationaryFlow5 Ω₁ Ω₂ s) S.collarDomain5 := by
    have hr : ContDiff ℝ (⊤ : ℕ∞) (rotT2_5 (s * Ω₁) (s * Ω₂)) :=
      contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hfn : stationaryFlow5 Ω₁ Ω₂ s =
        fun x => rotT2_5 (s * Ω₁) (s * Ω₂) x + s • basisVec5 0 := by
      ext x μ; fin_cases μ <;>
        simp [stationaryFlow5, rotT2_5, embed4_5, basisVec5, EuclideanSpace.single]
    rw [hfn]; exact (hr.add contDiff_const).contDiffOn
  have hev : (fun u => collarBeltChart5 S (u + helixShift5 Ω₁ Ω₂ s)) =ᶠ[𝓝 w]
      fun u => stationaryFlow5 Ω₁ Ω₂ s (collarBeltChart5 S u) := by
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu
    exact collarBeltChart5_helixShift5 S Ω₁ Ω₂ s hu
  have hJ : jacobianMat5 (collarBeltChart5 S) (w + helixShift5 Ω₁ Ω₂ s) =
      jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s) (collarBeltChart5 S w) *
        jacobianMat5 (collarBeltChart5 S) w := by
    rw [← jacobianMat5_comp_translate (isOpen_collarBeltBox5 S) (helixShift5 Ω₁ Ω₂ s)
      (contDiffOn_collarBeltChart5 S) hw']
    have hcongr : jacobianMat5 (fun u => collarBeltChart5 S (u + helixShift5 Ω₁ Ω₂ s)) w =
        jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s ∘ collarBeltChart5 S) w := by
      ext σ α
      exact Coordinate.partialAlong_congr_nhds basisVec5 (hev.fun_comp (proj5CLM σ)) α
    rw [hcongr]
    exact jacobianMat5_comp (isOpen_collarBeltBox5 S) hOpenDom
      (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S) hΦs_sm hw
  have hpb_s : pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ s) g (collarBeltChart5 S w) =
      g (collarBeltChart5 S w) :=
    pullbackSym2_5_stationaryFlow5_eq S hOpenDom D.vacuum.smooth D.killing_T s
      (collarBeltChart5 S w) (mapsTo_collarBeltChart5 S hw)
  unfold collarBeltMetric5 pullbackSym2_5
  rw [collarBeltChart5_helixShift5 S Ω₁ Ω₂ s hw, hJ, Matrix.transpose_mul]
  calc
    (jacobianMat5 (collarBeltChart5 S) w).transpose *
        (jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s) (collarBeltChart5 S w)).transpose *
        g (stationaryFlow5 Ω₁ Ω₂ s (collarBeltChart5 S w)) *
        (jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s) (collarBeltChart5 S w) *
          jacobianMat5 (collarBeltChart5 S) w)
      = (jacobianMat5 (collarBeltChart5 S) w).transpose *
          pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ s) g (collarBeltChart5 S w) *
          jacobianMat5 (collarBeltChart5 S) w := by
        unfold pullbackSym2_5; simp only [Matrix.mul_assoc]
    _ = (jacobianMat5 (collarBeltChart5 S) w).transpose *
          g (collarBeltChart5 S w) *
          jacobianMat5 (collarBeltChart5 S) w := by rw [hpb_s]

lemma collarBeltMetric5_one_entries {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g w 1 0 = 1 ∧
    collarBeltMetric5 S g w 0 1 = 1 ∧
    collarBeltMetric5 S g w 1 1 = 0 ∧
    (∀ a : Fin 3, collarBeltMetric5 S g w 1 (spatialIdx5 a) = 0) ∧
    (∀ a : Fin 3, collarBeltMetric5 S g w (spatialIdx5 a) 1 = 0) := by
  have hx : collarBeltChart5 S w ∈ S.collarDomain5 := mapsTo_collarBeltChart5 S hw
  have hSymm : (collarBeltMetric5 S g w).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx' => (D.vacuum.lorentzian x hx').isSymm) hw
  have h10 : collarBeltMetric5 S g w 1 0 = 1 := by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_one S hw,
        colJ5_collarBeltChart5_zero S hw, D.gaussian_null_gauge _ hx]
    simp [basisVec5, EuclideanSpace.single]
  have h01 : collarBeltMetric5 S g w 0 1 = 1 := by
    have hs : collarBeltMetric5 S g w 0 1 = collarBeltMetric5 S g w 1 0 :=
      congr_fun (congr_fun hSymm 1) 0
    exact hs.trans h10
  have h11 : collarBeltMetric5 S g w 1 1 = 0 := by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_one S hw,
        D.gaussian_null_gauge _ hx]
    simp [CompactT2HorizonShell3.radialDir5, embed4_5]
  have h1a : ∀ a : Fin 3, collarBeltMetric5 S g w 1 (spatialIdx5 a) = 0 := fun a => by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_one S hw,
        D.gaussian_null_gauge _ hx]
    exact colJ5_collarBeltChart5_spatial_zero_coord S hw a
  have ha1 : ∀ a : Fin 3, collarBeltMetric5 S g w (spatialIdx5 a) 1 = 0 := fun a => by
    have hs : collarBeltMetric5 S g w (spatialIdx5 a) 1 = collarBeltMetric5 S g w 1 (spatialIdx5 a) :=
      congr_fun (congr_fun hSymm 1) (spatialIdx5 a)
    exact hs.trans (h1a a)
  exact ⟨h10, h01, h11, h1a, ha1⟩

lemma collarBeltMetric5_eq_gncBlockMat5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g w =
      gncBlockMat5 (collarBeltMetric5 S g w 0 0)
        (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a))
        (fun a b => collarBeltMetric5 S g w (spatialIdx5 a) (spatialIdx5 b)) := by
  obtain ⟨h10, h01, h11, h1a, ha1⟩ := collarBeltMetric5_one_entries D hw
  have hSymm : (collarBeltMetric5 S g w).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx' => (D.vacuum.lorentzian x hx').isSymm) hw
  ext α β
  fin_cases α <;> fin_cases β
  · rfl
  · exact h01
  · rfl
  · rfl
  · rfl
  · exact h10
  · exact h11
  · exact h1a 0
  · exact h1a 1
  · exact h1a 2
  · exact congr_fun (congr_fun hSymm 0) 2
  · exact ha1 0
  · rfl
  · rfl
  · rfl
  · exact congr_fun (congr_fun hSymm 0) 3
  · exact ha1 1
  · rfl
  · rfl
  · rfl
  · exact congr_fun (congr_fun hSymm 0) 4
  · exact ha1 2
  · rfl
  · rfl
  · rfl

/-- Nonsingular Gaussian-null belt subcollar `collarBeltRegSet5 S g ⊆ collarBeltBox5 S` on which
`det (collarBeltMetric5 S g w) ≠ 0`. -/
def collarBeltRegSet5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : Set Vec5 :=
  {w ∈ collarBeltBox5 S | (collarBeltMetric5 S g w).det ≠ 0}

lemma isOpen_collarBeltRegSet5 (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5) :
    IsOpen (collarBeltRegSet5 S g) := by
  have hdet_cont : ContinuousOn (fun w => (collarBeltMetric5 S g w).det) (collarBeltBox5 S) :=
    (Coordinate.smooth_det (fun α β => contDiffOn_collarBeltMetric5 S hg α β)).continuousOn
  exact hdet_cont.isOpen_inter_preimage (isOpen_collarBeltBox5 S) isOpen_compl_singleton

lemma horizon_mem_collarBeltRegSet5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) :
    z ∈ collarBeltRegSet5 S g := by
  refine ⟨hz, ?_⟩
  have hdetJ : (jacobianMat5 (collarBeltChart5 S) z).det ≠ 0 :=
    jacobianMat5_collarBeltChart5_det_ne_zero S hz hz1
  have hx : collarBeltChart5 S z ∈ S.collarDomain5 := mapsTo_collarBeltChart5 S hz
  have hdet_g : (g (collarBeltChart5 S z)).det ≠ 0 :=
    ne_of_lt (D.vacuum.lorentzian _ hx).det_neg
  unfold collarBeltMetric5 pullbackSym2_5
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hdetJ hdet_g) hdetJ

lemma collarBeltRegSet5_helixShift5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (s : ℝ)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) :
    w + helixShift5 Ω₁ Ω₂ s ∈ collarBeltRegSet5 S g := by
  refine ⟨(collarBeltBox5_add_shift (by simp [helixShift5]) (by simp [helixShift5])).mpr hw.1, ?_⟩
  rw [collarBeltMetric5_helixShift5 D s hw.1]
  exact hw.2

lemma collarBeltRegSet5_periodShift1 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) :
    w + periodShift1_5 ∈ collarBeltRegSet5 S g := by
  refine ⟨(collarBeltBox5_add_shift (by simp [periodShift1_5]) (by simp [periodShift1_5])).mpr hw.1, ?_⟩
  rw [collarBeltMetric5_periodShift1 S g hw.1]
  exact hw.2

lemma collarBeltRegSet5_periodShift2 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) :
    w + periodShift2_5 ∈ collarBeltRegSet5 S g := by
  refine ⟨(collarBeltBox5_add_shift (by simp [periodShift2_5]) (by simp [periodShift2_5])).mpr hw.1, ?_⟩
  rw [collarBeltMetric5_periodShift2 S g hw.1]
  exact hw.2

/-- Exact vacuum Einstein equations `ricci5 (collarBeltMetric5 S g) w b a = 0` on `collarBeltRegSet5 S g`. -/
theorem ricci5_collarBeltMetric5_eq_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) (b a : Fin 5) :
    ricci5 (collarBeltMetric5 S g) w b a = 0 := by
  have hOpenDom : IsOpen S.collarDomain5 :=
    S.isOpen_shell.preimage contDiff_proj4.continuous
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) :=
    isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hsub : collarBeltRegSet5 S g ⊆ collarBeltBox5 S := fun _ h => h.1
  have hpb := Coordinate.ricci_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis
    hOpenReg hOpenDom
    ((contDiffOn_collarBeltChart5 S).mono hsub)
    ((mapsTo_collarBeltChart5 S).mono_left hsub)
    D.vacuum.smooth
    (fun y hy => (D.vacuum.lorentzian y hy).isSymm)
    (fun α β => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth α β).mono hsub)
    (fun _ _ => rfl)
    (fun _ hz => hz.2)
    (fun y hy => ne_of_lt (D.vacuum.lorentzian y hy).det_neg)
    hw b a
  change Coordinate.ricci
      (Coordinate.riemann (Coordinate.partialAlong basisVec5)
        (Coordinate.christoffel (Coordinate.partialAlong basisVec5) (collarBeltMetric5 S g))) w b a = 0
  rw [hpb]
  have hx : collarBeltChart5 S w ∈ S.collarDomain5 := mapsTo_collarBeltChart5 S hw.1
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ => ?_
  have hr0 : ricci5 g (collarBeltChart5 S w) q i = 0 := D.vacuum.ricci_zero _ hx q i
  change ricci5 g (collarBeltChart5 S w) q i * _ * _ = 0
  rw [hr0]; ring

lemma collarBeltMetric5_inv_eq {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) :
    (collarBeltMetric5 S g w)⁻¹ =
      gncBlockInvMat5 (collarBeltMetric5 S g w 0 0)
        (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a))
        (fun a b => collarBeltMetric5 S g w (spatialIdx5 a) (spatialIdx5 b))⁻¹ := by
  let γ3 : Matrix (Fin 3) (Fin 3) ℝ :=
    fun a b => collarBeltMetric5 S g w (spatialIdx5 a) (spatialIdx5 b)
  have hG_eq := collarBeltMetric5_eq_gncBlockMat5 D hw.1
  have hSymm_G : (collarBeltMetric5 S g w).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw.1
  have hSymm_γ : γ3.IsSymm := by
    ext a b
    exact congr_fun (congr_fun hSymm_G (spatialIdx5 a)) (spatialIdx5 b)
  have hdet_γ : γ3.det ≠ 0 := by
    intro h0
    apply hw.2
    have hdet_eq : (collarBeltMetric5 S g w).det =
        (gncBlockMat5 (collarBeltMetric5 S g w 0 0)
          (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a)) γ3).det :=
      congr_arg Matrix.det hG_eq
    have hdet_gnc := gncBlockMat5_det (collarBeltMetric5 S g w 0 0)
      (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a)) γ3
    rw [hdet_eq, hdet_gnc, h0, neg_zero]
  conv_lhs => rw [hG_eq]
  exact gncBlockMat5_inv_eq _ _ γ3 hSymm_γ hdet_γ

lemma ambient_horizon_row_eq_radialDir5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x ∈ S.horizonSet5) (ν : Fin 5) :
    g x 0 ν = S.radialDir5 x ν := by
  have hSymm : (g x).IsSymm := (D.vacuum.lorentzian x hx.1).isSymm
  have hL0K : bilinForm5 (g x) (horizonNullGen5 x) (S.radialDir5 x) = 1 := by
    rw [bilinForm5_symm hSymm, D.gaussian_null_gauge x hx.1 (horizonNullGen5 x)]
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single]
  have hrow : ∀ i : Fin 4, g x 0 ⟨i.1 + 1, by omega⟩ = S.gradR4 (proj4 x) i := by
    intro i
    let W := embed4_5 0 (S.tangentProj4 (proj4 x) (basisVec4 i))
    have hW0 : W 0 = 0 := by simp [W, embed4_5]
    have hWorth : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 W) = 0 := by
      simpa [W, proj4_embed4_5] using S.inner_gradR4_tangentProj4 hx.1 (basisVec4 i)
    have h0 := D.horizon_null_normal x hx W hW0 hWorth
    have hWeq : W = basisVec5 ⟨i.1 + 1, by omega⟩ + (- S.gradR4 (proj4 x) i) • S.radialDir5 x := by
      ext σ
      fin_cases σ <;> fin_cases i <;>
        simp [W, CompactT2HorizonShell3.tangentProj4, CompactT2HorizonShell3.radialDir5,
          PiLp.inner_apply, basisVec4, basisVec5, embed4_5, EuclideanSpace.single] <;> ring
    have hexp : bilinForm5 (g x) (horizonNullGen5 x) W =
        g x 0 ⟨i.1 + 1, by omega⟩ - S.gradR4 (proj4 x) i := by
      rw [hWeq]
      have hb : ∀ u v : Vec5, bilinForm5 (g x) u v = bilinForm5 (g x) v u :=
        fun u v => bilinForm5_symm hSymm u v
      rw [hb, bilinForm5_add_left, bilinForm5_smul_left,
          hb (basisVec5 ⟨i.1 + 1, by omega⟩) (horizonNullGen5 x),
          hb (S.radialDir5 x) (horizonNullGen5 x), hL0K]
      fin_cases i <;>
        simp [bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single] <;>
        ring
    linarith
  fin_cases ν
  · have h := D.horizon_generator_null x hx
    have h00 : g x 0 0 = 0 := by
      simpa [quadForm5, bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single,
        Fin.sum_univ_five] using h
    simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using h00
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 0
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 1
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 2
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 3

lemma radialDir5_dot_colJ5_spatial_eq_zero (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) (a : Fin 3) :
    ∑ ν : Fin 5, S.radialDir5 (collarBeltChart5 S w) ν *
      jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) = 0 := by
  have hOpenBox := isOpen_collarBeltBox5 S
  let γ4 : ℝ → Vec4 := fun t => proj4 (collarBeltChart5 S (w + t • basisVec5 (spatialIdx5 a)))
  have hγ4_0 : γ4 0 = proj4 (collarBeltChart5 S w) := by simp [γ4]
  have hγ4_mem : γ4 0 ∈ S.U_shell := by
    rw [hγ4_0]; exact mapsTo_collarBeltChart5 S hw
  have hγ4_d : HasDerivAt γ4 (proj4 (colJ5 (collarBeltChart5 S) w (spatialIdx5 a))) 0 := by
    refine hasDerivAt_vec4_of_coords fun i => ?_
    let σ : Fin 5 := ⟨i.1 + 1, by omega⟩
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => proj5CLM σ (collarBeltChart5 S u)) (collarBeltBox5 S) :=
      (proj5CLM σ).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)
    have hd := hasDerivAt_along_basis5 hOpenBox hsm hw (spatialIdx5 a)
    fin_cases i <;>
      simpa [γ4, σ, proj4, mkVec4, colJ5, proj5CLM, jacobianMat5, Coordinate.jacobian, pderiv5]
        using hd
  have hr_diff : DifferentiableAt ℝ S.r_fn (γ4 0) :=
    (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hγ4_mem)).differentiableAt (by simp)
  have hc1 := hasDerivAt_comp_vec4 hr_diff hγ4_d
  have hev : (fun t => S.r_fn (γ4 t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => w 1 := by
    have hcont : Continuous fun t : ℝ => w + t • basisVec5 (spatialIdx5 a) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : {t : ℝ | w + t • basisVec5 (spatialIdx5 a) ∈ collarBeltBox5 S} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hOpenBox.mem_nhds hw)
    filter_upwards [hnhds] with t ht
    let wt := w + t • basisVec5 (spatialIdx5 a)
    have hsec := S.chart_mem_section (wt 2) ⟨ht.2.1.le, ht.2.2.le⟩ (wt 3) (wt 4)
    have hwt1 : wt 1 = w 1 := by
      fin_cases a <;> simp [wt, spatialIdx5, basisVec5, EuclideanSpace.single]
    change S.r_fn (proj4 (collarBeltChart5 S wt)) = w 1
    unfold collarBeltChart5 CompactT2HorizonShell3.gradR4
    rw [proj4_embed4_5, S.ray_r_fn _ hsec.1 hsec.2 (wt 1) ht.1, hwt1]
  have heq := hc1.unique ((hasDerivAt_const (0 : ℝ) (w 1)).congr_of_eventuallyEq hev)
  rw [hγ4_0] at heq
  simp only [Fin.sum_univ_five, CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4,
    proj4, mkVec4, embed4_5, mkVec5, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, zero_add]
  simp only [Fin.sum_univ_four, proj4, mkVec4, colJ5, WithLp.equiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at heq
  linarith

lemma collarBeltMetric5_zero_zero_eq {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g w 0 0 = g (collarBeltChart5 S w) 0 0 := by
  unfold collarBeltMetric5
  rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_zero S hw]
  simp [bilinForm5, basisVec5, EuclideanSpace.single]

lemma collarBeltMetric5_horizon_zero_entries {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) :
    collarBeltMetric5 S g z 0 0 = 0 ∧
    (∀ a : Fin 3, collarBeltMetric5 S g z 0 (spatialIdx5 a) = 0) ∧
    (∀ a : Fin 3, collarBeltMetric5 S g z (spatialIdx5 a) 0 = 0) := by
  have hx : collarBeltChart5 S z ∈ S.horizonSet5 := collarBeltChart5_mem_horizonSet5 S hz hz1
  have hSymm : (collarBeltMetric5 S g z).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx' => (D.vacuum.lorentzian x hx').isSymm) hz
  have h00 : collarBeltMetric5 S g z 0 0 = 0 := by
    rw [collarBeltMetric5_zero_zero_eq hz, ambient_horizon_row_eq_radialDir5 D hx 0]
    simp [CompactT2HorizonShell3.radialDir5, embed4_5]
  have h0a : ∀ a : Fin 3, collarBeltMetric5 S g z 0 (spatialIdx5 a) = 0 := fun a => by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_zero S hz]
    have hproj_z : proj4 (collarBeltChart5 S z) = S.chart (z 2) (z 3) (z 4) := by
      simp [collarBeltChart5, hz1, proj4_embed4_5]
    have horth : @inner ℝ Vec4 _ (S.gradR4 (proj4 (collarBeltChart5 S z)))
        (proj4 (colJ5 (collarBeltChart5 S) z (spatialIdx5 a))) = 0 := by
      rw [hproj_z, colJ5_collarBeltChart5_horizon_spatial S hz hz1 a, proj4_embed4_5]
      exact chart_pderiv3_orth_gradR4 S hz.2 (z 3) (z 4) a
    simpa [horizonNullGen5] using D.horizon_null_normal _ hx
      (colJ5 (collarBeltChart5 S) z (spatialIdx5 a))
      (colJ5_collarBeltChart5_spatial_zero_coord S hz a) horth
  have ha0 : ∀ a : Fin 3, collarBeltMetric5 S g z (spatialIdx5 a) 0 = 0 := fun a => by
    have hs : collarBeltMetric5 S g z (spatialIdx5 a) 0 = collarBeltMetric5 S g z 0 (spatialIdx5 a) :=
      congr_fun (congr_fun hSymm 0) (spatialIdx5 a)
    exact hs.trans (h0a a)
  exact ⟨h00, h0a, ha0⟩

lemma pderiv3_chart_rotT2_4 (S : CompactT2HorizonShell3)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (θ₁ θ₂ ψ₁ ψ₂ : ℝ) (a : Fin 3) :
    rotT2_4 ψ₁ ψ₂ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y θ₁ θ₂)) =
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y (θ₁ + ψ₁) (θ₂ + ψ₂)) := by
  have hOpen3 : IsOpen {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hd_at : ∀ (z3 : Vec3), z3 0 ∈ Ioo (-1 : ℝ) 1 → ∀ i : Fin 4,
      HasDerivAt (fun t : ℝ => S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) i)
        (pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) z3) 0 := by
    intro z3 hz3 i
    have hsm3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec3 => S.chart (w 0) (w 1) (w 2) i) {w : Vec3 | w 0 ∈ Ioo (-1 : ℝ) 1} :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn S.smooth_chart_belt
    have hdiff : DifferentiableAt ℝ (fun w : Vec3 => S.chart (w 0) (w 1) (w 2) i)
        (z3 + (0 : ℝ) • basisVec3 a) := by
      simpa using (hsm3.contDiffAt (hOpen3.mem_nhds hz3)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => z3 + t • basisVec3 a) (basisVec3 a) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 a)
      rw [one_smul] at h1
      simpa using h1.const_add z3
    have hc := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    convert hc using 1
    · ext t; rfl
    · simp [pderiv3, Coordinate.partialAlong]
  let z3 := mkVec3 y θ₁ θ₂
  let z3' := mkVec3 y (θ₁ + ψ₁) (θ₂ + ψ₂)
  have hshift : ∀ t : ℝ,
      S.chart ((z3' + t • basisVec3 a) 0) ((z3' + t • basisVec3 a) 1) ((z3' + t • basisVec3 a) 2) =
        rotT2_4 ψ₁ ψ₂ (S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
          ((z3 + t • basisVec3 a) 2)) := by
    intro t
    rw [S.chart_equivariant]
    congr 1 <;> fin_cases a <;>
      simp [z3, z3', mkVec3, basisVec3, EuclideanSpace.single] <;> ring
  have hd0 := hd_at z3 hy
  have hd1 := hd_at z3' hy
  ext i
  fin_cases i
  · have hfn : (fun t : ℝ => S.chart ((z3' + t • basisVec3 a) 0) ((z3' + t • basisVec3 a) 1)
        ((z3' + t • basisVec3 a) 2) 0) =
      fun t : ℝ => Real.cos ψ₁ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 0 -
        Real.sin ψ₁ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 1 := by
      ext t; simpa [rotT2_4] using congr_arg (fun v : Vec4 => v 0) (hshift t)
    have hr := ((hd0 0).const_mul (Real.cos ψ₁)).sub ((hd0 1).const_mul (Real.sin ψ₁))
    have hl := hd1 0
    rw [hfn] at hl
    simpa [rotT2_4, z3, z3'] using (hl.unique hr).symm
  · have hfn : (fun t : ℝ => S.chart ((z3' + t • basisVec3 a) 0) ((z3' + t • basisVec3 a) 1)
        ((z3' + t • basisVec3 a) 2) 1) =
      fun t : ℝ => Real.sin ψ₁ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 0 +
        Real.cos ψ₁ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 1 := by
      ext t; simpa [rotT2_4] using congr_arg (fun v : Vec4 => v 1) (hshift t)
    have hr := ((hd0 0).const_mul (Real.sin ψ₁)).add ((hd0 1).const_mul (Real.cos ψ₁))
    have hl := hd1 1
    rw [hfn] at hl
    simpa [rotT2_4, z3, z3'] using (hl.unique hr).symm
  · have hfn : (fun t : ℝ => S.chart ((z3' + t • basisVec3 a) 0) ((z3' + t • basisVec3 a) 1)
        ((z3' + t • basisVec3 a) 2) 2) =
      fun t : ℝ => Real.cos ψ₂ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 2 -
        Real.sin ψ₂ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 3 := by
      ext t; simpa [rotT2_4] using congr_arg (fun v : Vec4 => v 2) (hshift t)
    have hr := ((hd0 2).const_mul (Real.cos ψ₂)).sub ((hd0 3).const_mul (Real.sin ψ₂))
    have hl := hd1 2
    rw [hfn] at hl
    simpa [rotT2_4, z3, z3'] using (hl.unique hr).symm
  · have hfn : (fun t : ℝ => S.chart ((z3' + t • basisVec3 a) 0) ((z3' + t • basisVec3 a) 1)
        ((z3' + t • basisVec3 a) 2) 3) =
      fun t : ℝ => Real.sin ψ₂ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 2 +
        Real.cos ψ₂ * S.chart ((z3 + t • basisVec3 a) 0) ((z3 + t • basisVec3 a) 1)
        ((z3 + t • basisVec3 a) 2) 3 := by
      ext t; simpa [rotT2_4] using congr_arg (fun v : Vec4 => v 3) (hshift t)
    have hr := ((hd0 2).const_mul (Real.sin ψ₂)).add ((hd0 3).const_mul (Real.cos ψ₂))
    have hl := hd1 3
    rw [hfn] at hl
    simpa [rotT2_4, z3, z3'] using (hl.unique hr).symm

/-- On the horizon belt `{z ∈ collarBeltBox5 S | z 1 = 0}`, the `3 × 3` spatial block
`collarBeltMetric5 S g z (spatialIdx5 a) (spatialIdx5 b)` depends ONLY on `y = z 2`. -/
lemma collarBeltMetric5_horizon_spatial_eq_y {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) (a b : Fin 3) :
    collarBeltMetric5 S g z (spatialIdx5 a) (spatialIdx5 b) =
      S.sectionChartMetric3 g (mkVec3 (z 2) 0 0) a b := by
  let y := z 2
  have hy : y ∈ Ioo (-1 : ℝ) 1 := hz.2
  let θ₁' := z 3 + -(z 0) * Ω₁
  let θ₂' := z 4 + -(z 0) * Ω₂
  have hshift := (collarBeltMetric5_helixShift5 D (-(z 0)) hz).symm
  have hz_sh : z + helixShift5 Ω₁ Ω₂ (-(z 0)) = mkVec5 0 0 y θ₁' θ₂' := by
    ext μ; fin_cases μ <;> simp [helixShift5, mkVec5, hz1, y, θ₁', θ₂']
  have hz0_mem : mkVec5 0 0 y θ₁' θ₂' ∈ collarBeltBox5 S := by
    rw [← hz_sh]
    exact (collarBeltBox5_add_shift (by simp [helixShift5]) (by simp [helixShift5])).mpr hz
  have hz0_1 : (mkVec5 0 0 y θ₁' θ₂') 1 = 0 := by simp [mkVec5]
  rw [hshift, hz_sh]
  unfold collarBeltMetric5
  rw [pullbackSym2_5_eq_bilinForm5_colJ5,
      colJ5_collarBeltChart5_horizon_spatial S hz0_mem hz0_1 a,
      colJ5_collarBeltChart5_horizon_spatial S hz0_mem hz0_1 b]
  have hΦ0 : collarBeltChart5 S (mkVec5 0 0 y θ₁' θ₂') = embed4_5 0 (S.chart y θ₁' θ₂') := by
    simp [collarBeltChart5]
  rw [hΦ0]
  have hsec0 : S.chart y 0 0 ∈ S.crossSectionSet3 :=
    S.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ 0 0
  have hinv := D.section_metric_torus_invariant (S.chart y 0 0) hsec0 θ₁' θ₂'
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y 0 0))
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 b (fun w => S.chart (w 0) (w 1) (w 2) i) (mkVec3 y 0 0))
    (chart_pderiv3_orth_gradR4 S hy 0 0 a)
    (chart_pderiv3_orth_gradR4 S hy 0 0 b)
  rw [S.chart_equivariant y 0 0 θ₁' θ₂', zero_add, zero_add,
      pderiv3_chart_rotT2_4 S hy 0 0 θ₁' θ₂' a,
      pderiv3_chart_rotT2_4 S hy 0 0 θ₁' θ₂' b, zero_add, zero_add] at hinv
  simpa [CompactT2HorizonShell3.sectionChartMetric3, mkVec3, y, θ₁', θ₂'] using hinv

lemma pderiv5_one_collarBeltMetric5_zero_zero (S : CompactT2HorizonShell3) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w =
      -2 * S.horizonSurfaceGravity5 g (collarBeltChart5 S w) := by
  have hOpenDom : IsOpen S.collarDomain5 :=
    S.isOpen_shell.preimage contDiff_proj4.continuous
  have hev : (fun u => collarBeltMetric5 S g u 0 0) =ᶠ[𝓝 w]
      fun u => g (collarBeltChart5 S u) 0 0 := by
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu
    exact collarBeltMetric5_zero_zero_eq hu
  have hcongr : pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w =
      pderiv5 1 (fun u => g (collarBeltChart5 S u) 0 0) w :=
    Coordinate.partialAlong_congr_nhds basisVec5 hev 1
  rw [hcongr]
  have hchain := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
    (isOpen_collarBeltBox5 S) hOpenDom (contDiffOn_collarBeltChart5 S)
    (mapsTo_collarBeltChart5 S) (hg 0 0) hw 1
  change Coordinate.partialAlong basisVec5 1 (fun u => g (collarBeltChart5 S u) 0 0) w = _
  rw [hchain]
  have hc1 : ∀ μ : Fin 5,
      Coordinate.jacobian basisVec5 proj5CLM (collarBeltChart5 S) w μ 1 =
        S.radialDir5 (collarBeltChart5 S w) μ := fun μ =>
    congr_arg (fun v : Vec5 => v μ) (colJ5_collarBeltChart5_one S hw)
  unfold CompactT2HorizonShell3.horizonSurfaceGravity5 pderiv5
  have hsum : ∑ m : Fin 5, Coordinate.jacobian basisVec5 proj5CLM (collarBeltChart5 S) w m 1 *
      Coordinate.partialAlong basisVec5 m (fun z => g z 0 0) (collarBeltChart5 S w) =
    ∑ μ : Fin 5, S.radialDir5 (collarBeltChart5 S w) μ *
      Coordinate.partialAlong basisVec5 μ (fun z => g z 0 0) (collarBeltChart5 S w) :=
    Finset.sum_congr rfl fun μ _ => by rw [hc1 μ]
  rw [hsum]; ring

/-- 1D meridian profile `-β(∂_a chart(y, 0, 0))` of `∂_r G_{0, a+2}|_{r=0}` on the horizon belt. -/
def beltTwist1Jet (S : CompactT2HorizonShell3) (g : Sym2Field5) (y : ℝ) (a : Fin 3) : ℝ :=
  - S.horizonTwistForm5 g (embed4_5 0 (S.chart y 0 0))
      (embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) i) (mkVec3 y 0 0)))

/-- On the horizon belt `{z ∈ collarBeltBox5 S | z 1 = 0}`, the radial 1-jet
`pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) z` depends ONLY on `y = z 2`. -/
lemma pderiv5_one_collarBeltMetric5_zero_spatial_eq_y
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) (a : Fin 3) :
    pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) z =
      beltTwist1Jet S g (z 2) a := by
  have hOpenDom : IsOpen S.collarDomain5 :=
    S.isOpen_shell.preimage contDiff_proj4.continuous
  have hOpenBox : IsOpen (collarBeltBox5 S) := isOpen_collarBeltBox5 S
  let y := z 2
  have hy : y ∈ Ioo (-1 : ℝ) 1 := hz.2
  let θ₁' := z 3 + -(z 0) * Ω₁
  let θ₂' := z 4 + -(z 0) * Ω₂
  let v := helixShift5 Ω₁ Ω₂ (-(z 0))
  have hzv_eq : z + v = mkVec5 0 0 y θ₁' θ₂' := by
    ext μ; fin_cases μ <;> simp [v, helixShift5, mkVec5, hz1, y, θ₁', θ₂']
  have hzv_mem : z + v ∈ collarBeltBox5 S :=
    (collarBeltBox5_add_shift (by simp [v, helixShift5]) (by simp [v, helixShift5])).mpr hz
  have htr : pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) z =
      pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) (z + v) := by
    rw [← pderiv5_comp_translate hOpenBox v
      (contDiffOn_collarBeltMetric5 S D.vacuum.smooth 0 (spatialIdx5 a)) hzv_mem 1]
    refine Coordinate.partialAlong_congr_nhds basisVec5 ?_ 1
    filter_upwards [hOpenBox.mem_nhds hz] with u hu
    exact (congr_fun (congr_fun (collarBeltMetric5_helixShift5 D (-(z 0)) hu) 0) (spatialIdx5 a)).symm
  rw [htr, hzv_eq]
  let z₀ := mkVec5 0 0 y θ₁' θ₂'
  have hz0_mem : z₀ ∈ collarBeltBox5 S := by dsimp [z₀]; rwa [← hzv_eq]
  have hz0_1 : z₀ 1 = 0 := by simp [z₀, mkVec5]
  have hx0 : collarBeltChart5 S z₀ ∈ S.horizonSet5 :=
    collarBeltChart5_mem_horizonSet5 S hz0_mem hz0_1
  let ν0 : Vec5 → Vec5 := fun w => embed4_5 0 (S.gradR4 (S.chart (w 2) (w 3) (w 4)))
  have hν0_eq : ∀ w ∈ collarBeltBox5 S, ν0 w = S.radialDir5 (collarBeltChart5 S w) := by
    intro w hw
    have hsec := S.chart_mem_section (w 2) ⟨hw.2.1.le, hw.2.2.le⟩ (w 3) (w 4)
    have hray_ν : S.gradR4 (proj4 (collarBeltChart5 S w)) = S.gradR4 (S.chart (w 2) (w 3) (w 4)) := by
      simpa [collarBeltChart5] using S.gradR4_ray_eq hsec.1 hsec.2 hw.1
    simp [ν0, CompactT2HorizonShell3.radialDir5, hray_ν]
  have hev_sum : (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) =ᶠ[𝓝 z₀]
      fun w => ∑ ν : Fin 5, (g (collarBeltChart5 S w) 0 ν - ν0 w ν) *
        jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) := by
    filter_upwards [hOpenBox.mem_nhds hz0_mem] with w hw
    have h1 : collarBeltMetric5 S g w 0 (spatialIdx5 a) =
        ∑ ν : Fin 5, g (collarBeltChart5 S w) 0 ν *
          jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) := by
      unfold collarBeltMetric5
      rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_zero S hw]
      unfold bilinForm5 colJ5
      simp [basisVec5, EuclideanSpace.single, Fin.sum_univ_five]
    have h2 : ∑ ν : Fin 5, ν0 w ν *
        jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) = 0 := by
      rw [hν0_eq w hw]
      exact radialDir5_dot_colJ5_spatial_eq_zero S hw a
    calc
      collarBeltMetric5 S g w 0 (spatialIdx5 a)
        = (∑ ν : Fin 5, g (collarBeltChart5 S w) 0 ν *
            jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a)) -
          (∑ ν : Fin 5, ν0 w ν *
            jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a)) := by rw [h1, h2, sub_zero]
      _ = ∑ ν : Fin 5, (g (collarBeltChart5 S w) 0 ν - ν0 w ν) *
            jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ν _ => by ring
  have hJ_sm : ∀ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a))
        (collarBeltBox5 S) :=
    fun ν => Coordinate.smooth_jacobian_entry basisVec5 proj5CLM hOpenBox (contDiffOn_collarBeltChart5 S) ν _
  have hg_sm : ∀ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g (collarBeltChart5 S w) 0 ν) (collarBeltBox5 S) :=
    fun ν => (D.vacuum.smooth 0 ν).comp (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)
  have hν0_sm : ∀ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ν0 w ν) (collarBeltBox5 S) := by
    intro ν
    have hν0_vec : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => S.radialDir5 (collarBeltChart5 S w)) (collarBeltBox5 S) := by
      unfold CompactT2HorizonShell3.radialDir5
      exact contDiff_embed4_5.comp_contDiffOn (contDiffOn_const.prodMk
        (S.contDiffOn_gradR4.comp (contDiff_proj4.contDiffOn.comp (contDiffOn_collarBeltChart5 S)
          (Set.mapsTo_univ _ _)) (fun w hw => mapsTo_collarBeltChart5 S hw)))
    exact ((proj5CLM ν).contDiff.comp_contDiffOn hν0_vec).congr fun w hw =>
      congr_arg (fun v : Vec5 => v ν) (hν0_eq w hw)
  have hν0_pderiv1 : ∀ ν : Fin 5, pderiv5 1 (fun w => ν0 w ν) z₀ = 0 := by
    intro ν
    have hd1 := hasDerivAt_along_basis5 hOpenBox (hν0_sm ν) hz0_mem 1
    have hfn : (fun t : ℝ => ν0 (z₀ + t • basisVec5 1) ν) = fun _ => ν0 z₀ ν := by
      ext t
      simp [ν0, basisVec5, EuclideanSpace.single]
    rw [hfn] at hd1
    exact hd1.unique (hasDerivAt_const 0 (ν0 z₀ ν))
  have hdiff_sub : ∀ ν : Fin 5,
      DifferentiableAt ℝ (fun w => g (collarBeltChart5 S w) 0 ν - ν0 w ν) z₀ := fun ν =>
    (((hg_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp)).sub
      (((hν0_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp))
  have hdiff_prod : ∀ ν ∈ (Finset.univ : Finset (Fin 5)),
      DifferentiableAt ℝ (fun w => (g (collarBeltChart5 S w) 0 ν - ν0 w ν) *
        jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a)) z₀ := fun ν _ =>
    (hdiff_sub ν).mul
      (((hJ_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp))
  have hd_sum : pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) z₀ =
      ∑ ν : Fin 5, pderiv5 1 (fun w => g (collarBeltChart5 S w) 0 ν) z₀ *
        jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) := by
    unfold pderiv5
    rw [Coordinate.partialAlong_congr_nhds basisVec5 hev_sum 1,
        Coordinate.partialAlong_sum basisVec5 Finset.univ hdiff_prod 1]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hmul := Coordinate.partialAlong_mul basisVec5 (hdiff_sub ν)
      (((hJ_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp)) 1
    have hsub := Coordinate.partialAlong_sub basisVec5
      (((hg_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp))
      (((hν0_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp)) 1
    have hzero_at : g (collarBeltChart5 S z₀) 0 ν - ν0 z₀ ν = 0 := by
      rw [hν0_eq z₀ hz0_mem, ambient_horizon_row_eq_radialDir5 D hx0 ν, sub_self]
    have hp1 : Coordinate.partialAlong basisVec5 1 (fun w => ν0 w ν) z₀ = 0 := hν0_pderiv1 ν
    rw [hmul, hzero_at, zero_mul, add_zero, hsub, hp1, sub_zero]
  rw [hd_sum]
  let V₀ : Vec5 := embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) i) (mkVec3 y θ₁' θ₂'))
  have hJ_V0 : ∀ ν : Fin 5,
      jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) = V₀ ν := fun ν =>
    congr_arg (fun v : Vec5 => v ν) (colJ5_collarBeltChart5_horizon_spatial S hz0_mem hz0_1 a)
  have hc1 : ∀ μ : Fin 5,
      Coordinate.jacobian basisVec5 proj5CLM (collarBeltChart5 S) z₀ μ 1 =
        S.radialDir5 (collarBeltChart5 S z₀) μ := fun μ =>
    congr_arg (fun v : Vec5 => v μ) (colJ5_collarBeltChart5_one S hz0_mem)
  have htwist_eq :
      ∑ ν : Fin 5, pderiv5 1 (fun w => g (collarBeltChart5 S w) 0 ν) z₀ *
        jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) =
      - S.horizonTwistForm5 g (collarBeltChart5 S z₀) V₀ := by
    have lhs_eq :
        ∑ ν : Fin 5, pderiv5 1 (fun w => g (collarBeltChart5 S w) 0 ν) z₀ *
          jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) =
        ∑ μ : Fin 5, S.radialDir5 (collarBeltChart5 S z₀) μ *
          ∑ ν : Fin 5, pderiv5 μ (fun x => g x 0 ν) (collarBeltChart5 S z₀) * V₀ ν := by
      trans (∑ ν : Fin 5, (∑ μ : Fin 5, S.radialDir5 (collarBeltChart5 S z₀) μ *
          pderiv5 μ (fun x => g x 0 ν) (collarBeltChart5 S z₀)) * V₀ ν)
      · refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hJ_V0 ν]
        have hch := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
          hOpenBox hOpenDom (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)
          (D.vacuum.smooth 0 ν) hz0_mem 1
        change Coordinate.partialAlong basisVec5 1 _ z₀ * V₀ ν = _
        rw [hch]
        congr 1
        exact Finset.sum_congr rfl fun μ _ => by rw [hc1 μ]; rfl
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [lhs_eq]
    unfold CompactT2HorizonShell3.horizonTwistForm5
    rw [neg_neg]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    have hbf : (fun x : Vec5 => bilinForm5 (g x) (horizonNullGen5 x) V₀) =
        fun x => ∑ ν : Fin 5, g x 0 ν * V₀ ν := by
      ext x; simp [bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single, Fin.sum_univ_five]
    rw [hbf]
    have hdiff_x : ∀ ν ∈ (Finset.univ : Finset (Fin 5)),
        DifferentiableAt ℝ (fun x => g x 0 ν * V₀ ν) (collarBeltChart5 S z₀) := fun ν _ =>
      (((D.vacuum.smooth 0 ν).contDiffAt
        (hOpenDom.mem_nhds (mapsTo_collarBeltChart5 S hz0_mem))).differentiableAt
        (by simp)).mul_const (V₀ ν)
    unfold pderiv5
    rw [Coordinate.partialAlong_sum basisVec5 Finset.univ hdiff_x μ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hm := Coordinate.partialAlong_mul basisVec5
      (((D.vacuum.smooth 0 ν).contDiffAt
        (hOpenDom.mem_nhds (mapsTo_collarBeltChart5 S hz0_mem))).differentiableAt (by simp))
      (differentiableAt_const (V₀ ν)) μ
    rw [hm, Coordinate.partialAlong_const, mul_zero, add_zero]
  rw [htwist_eq]
  have hΦ0 : collarBeltChart5 S z₀ = embed4_5 0 (S.chart y θ₁' θ₂') := by
    simp [collarBeltChart5, z₀]
  rw [hΦ0]
  have hsec0 : S.chart y 0 0 ∈ S.crossSectionSet3 :=
    S.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ 0 0
  have hinv := D.horizon_twist_torus_invariant (S.chart y 0 0) hsec0 θ₁' θ₂'
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) i) (mkVec3 y 0 0))
    (chart_pderiv3_orth_gradR4 S hy 0 0 a)
  rw [S.chart_equivariant y 0 0 θ₁' θ₂', zero_add, zero_add,
      pderiv3_chart_rotT2_4 S hy 0 0 θ₁' θ₂' a, zero_add, zero_add] at hinv
  simpa [beltTwist1Jet, V₀, y] using congr_arg Neg.neg hinv

lemma pderiv5_eq_zero_of_horizon_const {U : Set Vec5} (hOpen : IsOpen U) {f : Vec5 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {c : ℝ}
    (hconst : ∀ w ∈ U, w 1 = 0 → f w = c)
    {z : Vec5} (hz : z ∈ U) (hz1 : z 1 = 0) {τ : Fin 5} (hτ : τ ≠ 1) :
    pderiv5 τ f z = 0 := by
  have hd := hasDerivAt_along_basis5 hOpen hf hz τ
  have hev : (fun t : ℝ => f (z + t • basisVec5 τ)) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
    have hcont : Continuous fun t : ℝ => z + t • basisVec5 τ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : {t : ℝ | z + t • basisVec5 τ ∈ U} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hOpen.mem_nhds hz)
    filter_upwards [hnhds] with t ht
    apply hconst _ ht
    have hb1 : basisVec5 τ 1 = 0 := by
      fin_cases τ <;> first | exact False.elim (hτ rfl) | simp [basisVec5, EuclideanSpace.single]
    simp [hz1, hb1]
  exact hd.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hev)

lemma pderiv5_eq_zero_of_horizon_fn_y {U : Set Vec5} (hOpen : IsOpen U) {f : Vec5 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {φ : ℝ → ℝ}
    (hfn : ∀ w ∈ U, w 1 = 0 → f w = φ (w 2))
    {z : Vec5} (hz : z ∈ U) (hz1 : z 1 = 0) {τ : Fin 5} (hτ1 : τ ≠ 1) (hτ2 : τ ≠ 2) :
    pderiv5 τ f z = 0 := by
  have hd := hasDerivAt_along_basis5 hOpen hf hz τ
  have hev : (fun t : ℝ => f (z + t • basisVec5 τ)) =ᶠ[𝓝 (0 : ℝ)] fun _ => φ (z 2) := by
    have hcont : Continuous fun t : ℝ => z + t • basisVec5 τ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : {t : ℝ | z + t • basisVec5 τ ∈ U} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hOpen.mem_nhds hz)
    filter_upwards [hnhds] with t ht
    have hb1 : basisVec5 τ 1 = 0 := by
      fin_cases τ <;> first | exact False.elim (hτ1 rfl) | simp [basisVec5, EuclideanSpace.single]
    have hb2 : basisVec5 τ 2 = 0 := by
      fin_cases τ <;> first | exact False.elim (hτ2 rfl) | simp [basisVec5, EuclideanSpace.single]
    rw [hfn _ ht (by simp [hz1, hb1])]
    simp [hb2]
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (φ (z 2))).congr_of_eventuallyEq hev)

lemma pderiv5_collarBeltMetric5_one_eq_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) (μ α : Fin 5) :
    pderiv5 μ (fun u => collarBeltMetric5 S g u 1 α) w = 0 ∧
    pderiv5 μ (fun u => collarBeltMetric5 S g u α 1) w = 0 := by
  have hc1 : ∃ c : ℝ, ∀ u ∈ collarBeltBox5 S, collarBeltMetric5 S g u 1 α = c := by
    fin_cases α
    · exact ⟨1, fun u hu => (collarBeltMetric5_one_entries D hu).1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.1 0⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.1 1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.1 2⟩
  have hc2 : ∃ c : ℝ, ∀ u ∈ collarBeltBox5 S, collarBeltMetric5 S g u α 1 = c := by
    fin_cases α
    · exact ⟨1, fun u hu => (collarBeltMetric5_one_entries D hu).2.1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.2 0⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.2 1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.2 2⟩
  obtain ⟨c₁, hc₁⟩ := hc1
  obtain ⟨c₂, hc₂⟩ := hc2
  constructor
  · have hev : (fun u => collarBeltMetric5 S g u 1 α) =ᶠ[𝓝 w] fun _ => c₁ := by
      filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu using hc₁ u hu
    rw [show pderiv5 μ (fun u => collarBeltMetric5 S g u 1 α) w =
        pderiv5 μ (fun _ => c₁) w from Coordinate.partialAlong_congr_nhds basisVec5 hev μ]
    exact Coordinate.partialAlong_const basisVec5 μ c₁ w
  · have hev : (fun u => collarBeltMetric5 S g u α 1) =ᶠ[𝓝 w] fun _ => c₂ := by
      filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu using hc₂ u hu
    rw [show pderiv5 μ (fun u => collarBeltMetric5 S g u α 1) w =
        pderiv5 μ (fun _ => c₂) w from Coordinate.partialAlong_congr_nhds basisVec5 hev μ]
    exact Coordinate.partialAlong_const basisVec5 μ c₂ w

lemma christoffel5_collarBeltMetric5_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) (μ ν : Fin 5) :
    christoffel5 (collarBeltMetric5 S g) w 0 μ ν =
      -(1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u μ ν) w := by
  have hinv := collarBeltMetric5_inv_eq D hw
  unfold christoffel5 Coordinate.christoffel
  rw [hinv, Fin.sum_univ_five]
  simp only [gncBlockInvMat5, Fin.isValue, zero_mul, one_mul, zero_add, add_zero]
  change (1 / 2 : ℝ) * (pderiv5 μ (fun u => collarBeltMetric5 S g u ν 1) w +
      pderiv5 ν (fun u => collarBeltMetric5 S g u μ 1) w -
      pderiv5 1 (fun u => collarBeltMetric5 S g u μ ν) w) = _
  rw [(pderiv5_collarBeltMetric5_one_eq_zero D hw.1 μ ν).2,
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 ν μ).2]
  ring

lemma christoffel5_collarBeltMetric5_one_one {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) (σ : Fin 5) :
    christoffel5 (collarBeltMetric5 S g) w σ 1 1 = 0 := by
  unfold christoffel5 Coordinate.christoffel
  suffices h0 : ∑ k : Fin 5, (collarBeltMetric5 S g w)⁻¹ σ k *
      (pderiv5 1 (fun u => collarBeltMetric5 S g u 1 k) w +
        pderiv5 1 (fun u => collarBeltMetric5 S g u 1 k) w -
        pderiv5 k (fun u => collarBeltMetric5 S g u 1 1) w) = 0 by
    change (1 / 2 : ℝ) * _ = 0; rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(pderiv5_collarBeltMetric5_one_eq_zero D hw.1 1 k).1,
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 k 1).1]
  ring

lemma pderiv5_tangential_collarBeltMetric5_zero_row_col
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0)
    {τ : Fin 5} (hτ : τ ≠ 1) (ν : Fin 5) :
    pderiv5 τ (fun u => collarBeltMetric5 S g u 0 ν) z = 0 ∧
    pderiv5 τ (fun u => collarBeltMetric5 S g u ν 0) z = 0 := by
  have hOpen : IsOpen (collarBeltBox5 S) := isOpen_collarBeltBox5 S
  have hsm := contDiffOn_collarBeltMetric5 S D.vacuum.smooth
  fin_cases ν
  · have h := pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).1) hz hz1 hτ
    exact ⟨h, h⟩
  · exact ⟨(pderiv5_collarBeltMetric5_one_eq_zero D hz τ 0).2,
           (pderiv5_collarBeltMetric5_one_eq_zero D hz τ 0).1⟩
  · exact ⟨pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 2)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.1 0) hz hz1 hτ,
      pderiv5_eq_zero_of_horizon_const hOpen (hsm 2 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.2 0) hz hz1 hτ⟩
  · exact ⟨pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 3)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.1 1) hz hz1 hτ,
      pderiv5_eq_zero_of_horizon_const hOpen (hsm 3 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.2 1) hz hz1 hτ⟩
  · exact ⟨pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 4)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.1 2) hz hz1 hτ,
      pderiv5_eq_zero_of_horizon_const hOpen (hsm 4 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.2 2) hz hz1 hτ⟩

lemma pderiv5_zero_collarBeltMetric5_horizon
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) (μ ν : Fin 5) :
    pderiv5 0 (fun u => collarBeltMetric5 S g u μ ν) z = 0 := by
  have hOpen : IsOpen (collarBeltBox5 S) := isOpen_collarBeltBox5 S
  have hsm := contDiffOn_collarBeltMetric5 S D.vacuum.smooth
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  fin_cases μ
  · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 ν).1
  · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 ν).1
  · fin_cases ν
    · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 2).2
    · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 2).2
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 2 2)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 0 0)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 0 0) hz hz1 h01 h02
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 2 3)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 0 1)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 0 1) hz hz1 h01 h02
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 2 4)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 0 2)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 0 2) hz hz1 h01 h02
  · fin_cases ν
    · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 3).2
    · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 3).2
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 3 2)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 1 0)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 1 0) hz hz1 h01 h02
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 3 3)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 1 1)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 1 1) hz hz1 h01 h02
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 3 4)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 1 2)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 1 2) hz hz1 h01 h02
  · fin_cases ν
    · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 4).2
    · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 4).2
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 4 2)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 2 0)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 2 0) hz hz1 h01 h02
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 4 3)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 2 1)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 2 1) hz hz1 h01 h02
    · exact pderiv5_eq_zero_of_horizon_fn_y hOpen (hsm 4 4)
        (φ := fun y => S.sectionChartMetric3 g (mkVec3 y 0 0) 2 2)
        (fun w hw hw1 => collarBeltMetric5_horizon_spatial_eq_y D hw hw1 2 2) hz hz1 h01 h02

lemma collarBeltMetric5_inv_horizon_entries
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) :
    (collarBeltMetric5 S g z)⁻¹ 1 0 = 1 ∧
    (collarBeltMetric5 S g z)⁻¹ 1 1 = 0 ∧
    (∀ a : Fin 3, (collarBeltMetric5 S g z)⁻¹ 1 (spatialIdx5 a) = 0) ∧
    (∀ a : Fin 3, (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 a) 1 = 0) ∧
    (∀ a : Fin 3, (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 a) 0 = 0) := by
  have hinv := collarBeltMetric5_inv_eq D hz
  obtain ⟨h00, h0a, _⟩ := collarBeltMetric5_horizon_zero_entries D hz.1 hz1
  have hb0 : (fun a : Fin 3 => collarBeltMetric5 S g z 0 (spatialIdx5 a)) = fun _ => 0 :=
    funext h0a
  rw [hinv, h00, hb0]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [gncBlockInvMat5]
  · intro a; fin_cases a <;> simp [gncBlockInvMat5, spatialIdx5]
  · intro a; fin_cases a <;> simp [gncBlockInvMat5, spatialIdx5]
  · intro a; fin_cases a <;> simp [gncBlockInvMat5, spatialIdx5]

lemma christoffel5_collarBeltMetric5_horizon_eval
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) :
    christoffel5 (collarBeltMetric5 S g) z 1 0 0 = 0 ∧
    christoffel5 (collarBeltMetric5 S g) z 1 1 0 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z ∧
    (∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 0 = 0) ∧
    (∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 1 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z) ∧
    (∀ a b : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) (spatialIdx5 b) = 0) ∧
    (∀ b : Fin 3, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) 0 0 = 0) ∧
    (∀ b a : Fin 3, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) (spatialIdx5 a) 0 = 0) ∧
    (∑ σ : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ 0) = 0 := by
  obtain ⟨hi10, hi11, hi1a, hia1, hia0⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  have hrow1 : ∀ μ ν : Fin 5,
      christoffel5 (collarBeltMetric5 S g) z 1 μ ν =
        (1 / 2 : ℝ) * (pderiv5 μ (fun u => collarBeltMetric5 S g u ν 0) z +
          pderiv5 ν (fun u => collarBeltMetric5 S g u μ 0) z -
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ ν) z) := by
    intro μ ν
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five]
    have h2 : (collarBeltMetric5 S g z)⁻¹ 1 2 = 0 := hi1a 0
    have h3 : (collarBeltMetric5 S g z)⁻¹ 1 3 = 0 := hi1a 1
    have h4 : (collarBeltMetric5 S g z)⁻¹ 1 4 = 0 := hi1a 2
    rw [hi10, hi11, h2, h3, h4]
    ring
  have h01_ne : (0 : Fin 5) ≠ 1 := by decide
  have hsp_ne : ∀ a : Fin 3, spatialIdx5 a ≠ 1 := fun a => by fin_cases a <;> decide
  have hc100 : christoffel5 (collarBeltMetric5 S g) z 1 0 0 = 0 := by
    rw [hrow1 0 0, pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 0 0]; ring
  have hc110 : christoffel5 (collarBeltMetric5 S g) z 1 1 0 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z := by
    rw [hrow1 1 0]; ring
  have hc1a0 : ∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 0 = 0 :=
    fun a => by
      rw [hrow1 (spatialIdx5 a) 0,
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (hsp_ne a) 0).1]
      ring
  have hc1a1 : ∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 1 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z :=
    fun a => by
      rw [hrow1 (spatialIdx5 a) 1,
          (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 (spatialIdx5 a) 0).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 (spatialIdx5 a) 1]
      ring
  have hc1ab : ∀ a b : Fin 3,
      christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) (spatialIdx5 b) = 0 :=
    fun a b => by
      rw [hrow1 (spatialIdx5 a) (spatialIdx5 b),
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (hsp_ne a) (spatialIdx5 b)).2,
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (hsp_ne b) (spatialIdx5 a)).2,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 (spatialIdx5 a) (spatialIdx5 b)]
      ring
  have hcba_gen : ∀ (b : Fin 3) {μ : Fin 5}, μ ≠ 1 →
      christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) μ 0 = 0 := by
    intro b μ hμ
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five, hia0 b, hia1 b]
    have hp2 : pderiv5 2 (fun u => collarBeltMetric5 S g u μ 0) z = 0 :=
      (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (by decide) μ).2
    have hp3 : pderiv5 3 (fun u => collarBeltMetric5 S g u μ 0) z = 0 :=
      (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (by decide) μ).2
    have hp4 : pderiv5 4 (fun u => collarBeltMetric5 S g u μ 0) z = 0 :=
      (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (by decide) μ).2
    have h2 : pderiv5 μ (fun u => collarBeltMetric5 S g u 0 2) z +
        pderiv5 0 (fun u => collarBeltMetric5 S g u μ 2) z -
        pderiv5 2 (fun u => collarBeltMetric5 S g u μ 0) z = 0 := by
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hμ 2).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 μ 2, hp2]
      ring
    have h3 : pderiv5 μ (fun u => collarBeltMetric5 S g u 0 3) z +
        pderiv5 0 (fun u => collarBeltMetric5 S g u μ 3) z -
        pderiv5 3 (fun u => collarBeltMetric5 S g u μ 0) z = 0 := by
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hμ 3).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 μ 3, hp3]
      ring
    have h4 : pderiv5 μ (fun u => collarBeltMetric5 S g u 0 4) z +
        pderiv5 0 (fun u => collarBeltMetric5 S g u μ 4) z -
        pderiv5 4 (fun u => collarBeltMetric5 S g u μ 0) z = 0 := by
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hμ 4).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 μ 4, hp4]
      ring
    change (1 / 2 : ℝ) * (0 * _ + 0 * _ +
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 b) 2 *
        (pderiv5 μ (fun u => collarBeltMetric5 S g u 0 2) z +
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ 2) z -
          pderiv5 2 (fun u => collarBeltMetric5 S g u μ 0) z) +
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 b) 3 *
        (pderiv5 μ (fun u => collarBeltMetric5 S g u 0 3) z +
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ 3) z -
          pderiv5 3 (fun u => collarBeltMetric5 S g u μ 0) z) +
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 b) 4 *
        (pderiv5 μ (fun u => collarBeltMetric5 S g u 0 4) z +
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ 4) z -
          pderiv5 4 (fun u => collarBeltMetric5 S g u μ 0) z)) = 0
    rw [h2, h3, h4]; ring
  have hcb00 : ∀ b : Fin 3, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) 0 0 = 0 :=
    fun b => hcba_gen b h01_ne
  have hcbA0 : ∀ b a : Fin 3,
      christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) (spatialIdx5 a) 0 = 0 :=
    fun b a => hcba_gen b (hsp_ne a)
  have htr : ∑ σ : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ 0 = 0 := by
    rw [Fin.sum_univ_five, christoffel5_collarBeltMetric5_zero D hz 0 0, hc110]
    have h2 : christoffel5 (collarBeltMetric5 S g) z 2 2 0 = 0 := hcbA0 0 0
    have h3 : christoffel5 (collarBeltMetric5 S g) z 3 3 0 = 0 := hcbA0 1 1
    have h4 : christoffel5 (collarBeltMetric5 S g) z 4 4 0 = 0 := hcbA0 2 2
    rw [h2, h3, h4]; ring
  exact ⟨hc100, hc110, hc1a0, hc1a1, hc1ab, hcb00, hcbA0, htr⟩

lemma pderiv5_add {f₁ f₂ : Vec5 → ℝ} {z : Vec5}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (α : Fin 5) :
    pderiv5 α (fun w => f₁ w + f₂ w) z = pderiv5 α f₁ z + pderiv5 α f₂ z :=
  Coordinate.partialAlong_add basisVec5 h₁ h₂ α

lemma pderiv5_sub {f₁ f₂ : Vec5 → ℝ} {z : Vec5}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (α : Fin 5) :
    pderiv5 α (fun w => f₁ w - f₂ w) z = pderiv5 α f₁ z - pderiv5 α f₂ z :=
  Coordinate.partialAlong_sub basisVec5 h₁ h₂ α

lemma pderiv5_mul {f₁ f₂ : Vec5 → ℝ} {z : Vec5}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (α : Fin 5) :
    pderiv5 α (fun w => f₁ w * f₂ w) z = pderiv5 α f₁ z * f₂ z + f₁ z * pderiv5 α f₂ z :=
  Coordinate.partialAlong_mul basisVec5 h₁ h₂ α

lemma pderiv5_const (α : Fin 5) (c : ℝ) (z : Vec5) :
    pderiv5 α (fun _ => c) z = 0 :=
  Coordinate.partialAlong_const basisVec5 α c z

lemma pderiv5_const_mul (c : ℝ) {f : Vec5 → ℝ} {z : Vec5}
    (hf : DifferentiableAt ℝ f z) (α : Fin 5) :
    pderiv5 α (fun w => c * f w) z = c * pderiv5 α f z := by
  rw [pderiv5_mul (differentiableAt_const c) hf α, pderiv5_const, zero_mul, zero_add]

lemma pderiv5_sum {ι : Type*} (s : Finset ι) {f : ι → Vec5 → ℝ} {z : Vec5}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) z) (α : Fin 5) :
    pderiv5 α (fun w => ∑ k ∈ s, f k w) z = ∑ k ∈ s, pderiv5 α (f k) z :=
  Coordinate.partialAlong_sum basisVec5 s hf α

lemma pderiv5_congr_nhds {f₁ f₂ : Vec5 → ℝ} {z : Vec5}
    (hev : f₁ =ᶠ[𝓝 z] f₂) (α : Fin 5) :
    pderiv5 α f₁ z = pderiv5 α f₂ z :=
  Coordinate.partialAlong_congr_nhds basisVec5 hev α

lemma pderiv5_mul_eq_zero_of_both_zero {f₁ f₂ : Vec5 → ℝ} {z : Vec5}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z)
    (hz₁ : f₁ z = 0) (hz₂ : f₂ z = 0) (α : Fin 5) :
    pderiv5 α (fun w => f₁ w * f₂ w) z = 0 := by
  rw [pderiv5_mul h₁ h₂ α, hz₁, hz₂]; ring

lemma continuousOn_intervalIntegral_of_continuousOn {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b)
    {F : X × ℝ → ℝ} (hF : ContinuousOn F (K ×ˢ Icc a b)) :
    ContinuousOn (fun q => ∫ t in a..b, F (q, t)) K := by
  have hunif := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (b - a + 1)) (div_pos hε hden)
  refine ⟨δ, hδ_pos, fun q' hq' hdist => ?_⟩
  have hcq : ContinuousOn (fun t => F (q, t)) (Icc a b) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hq, ht⟩)
  have hcq' : ContinuousOn (fun t => F (q', t)) (Icc a b) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hq', ht⟩)
  have hiq : IntervalIntegrable (fun t => F (q, t)) MeasureTheory.volume a b :=
    hcq.intervalIntegrable_of_Icc hab
  have hiq' : IntervalIntegrable (fun t => F (q', t)) MeasureTheory.volume a b :=
    hcq'.intervalIntegrable_of_Icc hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hiq' hiq]
  have hbd : ∀ t ∈ Set.uIoc a b, ‖F (q', t) - F (q, t)‖ ≤ ε / (b - a + 1) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht_Icc : t ∈ Icc a b := ⟨le_of_lt ht.1, ht.2⟩
    have hd_pair : dist (q', t) (q, t) < δ := by simpa [Prod.dist_eq] using hdist
    have hlt_pt : dist (F (q', t)) (F (q, t)) < ε / (b - a + 1) :=
      hδ (q', t) ⟨hq', ht_Icc⟩ (q, t) ⟨hq, ht_Icc⟩ hd_pair
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact le_of_lt hlt_pt
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm_le
  have hlt1 : ε / (b - a + 1) * (b - a) < ε / (b - a + 1) * (b - a + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)
  have heq1 : ε / (b - a + 1) * (b - a + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  linarith

lemma triple_intervalIntegral_pos_of_continuousOn
    {W : ℝ × ℝ × ℝ → ℝ}
    (hW_cont : ContinuousOn W
      (Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))))
    (hW_pos : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
      0 < W p) :
    0 < ∫ y in (-1 : ℝ)..1,
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂) := by
  let Kbox : Set (ℝ × ℝ × ℝ) :=
    Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  have hK_comp : IsCompact Kbox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : Kbox.Nonempty :=
    ⟨(0, 0, 0), ⟨by norm_num, ⟨⟨le_refl 0, by positivity⟩, ⟨le_refl 0, by positivity⟩⟩⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hW_cont
  let mW := W p₀
  have hmW_pos : 0 < mW := hW_pos p₀ hp₀_mem
  have hpi2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hinner2_cont : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ θ₁ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ContinuousOn (fun θ₂ => W (y, θ₁, θ₂)) (Icc (0 : ℝ) (2 * Real.pi)) := fun y hy θ₁ hθ₁ =>
    hW_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun θ₂ hθ₂ => ⟨hy, ⟨hθ₁, hθ₂⟩⟩)
  have hinner2_ge : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ θ₁ ∈ Icc (0 : ℝ) (2 * Real.pi),
      2 * Real.pi * mW ≤ ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂) := by
    intro y hy θ₁ hθ₁
    have hmono := intervalIntegral.integral_mono_on hpi2
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((hinner2_cont y hy θ₁ hθ₁).intervalIntegrable_of_Icc hpi2)
      (fun θ₂ hθ₂ => hp₀_min ⟨hy, ⟨hθ₁, hθ₂⟩⟩)
    simpa [smul_eq_mul] using hmono
  have hint1_cont : ContinuousOn
      (fun q : ℝ × ℝ => ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (q.1, q.2, θ₂))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hW_uncurry : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => W (x.1.1, x.1.2, x.2))
        ((Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      hW_cont.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
        (fun x hx => ⟨hx.1.1, ⟨hx.1.2, hx.2⟩⟩)
    exact continuousOn_intervalIntegral_of_continuousOn
      (isCompact_Icc.prod isCompact_Icc) hpi2 hW_uncurry
  have hint2_ge : ∀ y ∈ Icc (-1 : ℝ) 1,
      (2 * Real.pi) * (2 * Real.pi * mW) ≤
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂) := by
    intro y hy
    have hc_y : ContinuousOn
        (fun θ₁ => ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂))
        (Icc (0 : ℝ) (2 * Real.pi)) :=
      hint1_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ₁ hθ₁ => ⟨hy, hθ₁⟩)
    have hmono := intervalIntegral.integral_mono_on hpi2
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hc_y.intervalIntegrable_of_Icc hpi2)
      (fun θ₁ hθ₁ => hinner2_ge y hy θ₁ hθ₁)
    simpa [smul_eq_mul] using hmono
  have hint2_cont : ContinuousOn
      (fun y : ℝ => ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂))
      (Icc (-1 : ℝ) 1) :=
    continuousOn_intervalIntegral_of_continuousOn isCompact_Icc hpi2 hint1_cont
  have hle1 : (-1 : ℝ) ≤ 1 := by norm_num
  have hmono := intervalIntegral.integral_mono_on hle1
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hint2_cont.intervalIntegrable_of_Icc hle1)
    (fun y hy => hint2_ge y hy)
  have hpos_lb : 0 < ((1 : ℝ) - (-1)) * ((2 * Real.pi) * (2 * Real.pi * mW)) := by positivity
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact lt_of_lt_of_le hpos_lb hmono

lemma ricci5_collarBeltMetric5_horizon_zero_spatial
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (a : Fin 3) :
    ricci5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a) =
      (1 / 2 : ℝ) *
        pderiv5 (spatialIdx5 a) (fun w => pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w) z := by
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) :=
    isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hsub : collarBeltRegSet5 S g ⊆ collarBeltBox5 S := fun _ h => h.1
  have hG_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => collarBeltMetric5 S g w μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).mono hsub
  have hdG_sm : ∀ α μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderiv5 α (fun u => collarBeltMetric5 S g u μ ν) w)
        (collarBeltRegSet5 S g) :=
    fun α μ ν => ((hG_sm μ ν).fderiv_of_isOpen hOpenReg (by simp)).clm_apply contDiffOn_const
  have hinv_sm : ∀ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (collarBeltMetric5 S g w)⁻¹ μ ν) (collarBeltRegSet5 S g) :=
    fun μ ν => Coordinate.smooth_inv hG_sm (fun _ hw => hw.2) μ ν
  have hΓ_sm : ∀ σ μ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel5 (collarBeltMetric5 S g) w σ μ ν)
        (collarBeltRegSet5 S g) :=
    fun σ μ ν => Coordinate.smooth_christoffel basisVec5 hOpenReg hG_sm (fun _ hw => hw.2) σ μ ν
  have hA_ne1 : spatialIdx5 a ≠ 1 := by fin_cases a <;> decide
  have h0_ne1 : (0 : Fin 5) ≠ 1 := by decide
  have h0_ne2 : (0 : Fin 5) ≠ 2 := by decide
  obtain ⟨hc100, hc110, hc1a0, hc1a1, hc1ab, hcb00, hcbA0, htr⟩ :=
    christoffel5_collarBeltMetric5_horizon_eval D hz hz1
  -- 1. Tangential derivative of trace `∑ σ, ∂_A Γ^σ_{σ 0} = 0`:
  have hd_tr : ∑ σ : Fin 5,
      pderiv5 (spatialIdx5 a) (fun w => christoffel5 (collarBeltMetric5 S g) w σ σ 0) z = 0 := by
    have hd_each : ∀ σ ∈ (Finset.univ : Finset (Fin 5)),
        DifferentiableAt ℝ (fun w => christoffel5 (collarBeltMetric5 S g) w σ σ 0) z := fun σ _ =>
      ((hΓ_sm σ σ 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    rw [← pderiv5_sum Finset.univ hd_each (spatialIdx5 a)]
    exact pderiv5_eq_zero_of_horizon_const hOpenReg
      (ContDiffOn.sum fun σ _ => hΓ_sm σ σ 0)
      (fun w hw hw1 => (christoffel5_collarBeltMetric5_horizon_eval D hw hw1).2.2.2.2.2.2.2)
      hz hz1 hA_ne1
  -- 2. Tangential terms in `∑ σ, ∂_σ Γ^σ_{A 0}` vanish (`σ = 0` and `σ ∈ {2, 3, 4}`):
  have hd_0 : pderiv5 0
      (fun w => christoffel5 (collarBeltMetric5 S g) w 0 (spatialIdx5 a) 0) z = 0 := by
    refine pderiv5_eq_zero_of_horizon_fn_y hOpenReg (hΓ_sm 0 (spatialIdx5 a) 0)
      (φ := fun y => -(1 / 2 : ℝ) * beltTwist1Jet S g y a) ?_ hz hz1 h0_ne1 h0_ne2
    intro w hw hw1
    rw [christoffel5_collarBeltMetric5_zero D hw (spatialIdx5 a) 0]
    have hSymm_eq : pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w =
        pderiv5 1 (fun u => collarBeltMetric5 S g u 0 (spatialIdx5 a)) w := by
      refine pderiv5_congr_nhds ?_ 1
      filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw.1] with u hu
      exact congr_fun (congr_fun (collarBeltMetric5_isSymm S
        (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hu) 0) (spatialIdx5 a)
    rw [hSymm_eq, pderiv5_one_collarBeltMetric5_zero_spatial_eq_y D hw.1 hw1 a]
  have hd_B : ∀ b : Fin 3,
      pderiv5 (spatialIdx5 b)
        (fun w => christoffel5 (collarBeltMetric5 S g) w (spatialIdx5 b) (spatialIdx5 a) 0) z = 0 :=
    fun b => pderiv5_eq_zero_of_horizon_const hOpenReg (hΓ_sm (spatialIdx5 b) (spatialIdx5 a) 0)
      (fun w hw hw1 => (christoffel5_collarBeltMetric5_horizon_eval D hw hw1).2.2.2.2.2.2.1 b a)
      hz hz1 (by fin_cases b <;> decide)
  -- 3. Transverse derivative `∂_1 Γ^1_{A 0}(z)`:
  have hd_1 : pderiv5 1
      (fun w => christoffel5 (collarBeltMetric5 S g) w 1 (spatialIdx5 a) 0) z =
      (1 / 2 : ℝ) *
        pderiv5 (spatialIdx5 a) (fun w => pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w) z +
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
        pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
    let W : Fin 3 → Vec5 → ℝ := fun c w =>
      pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 (spatialIdx5 c)) w +
      pderiv5 0 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) (spatialIdx5 c)) w -
      pderiv5 (spatialIdx5 c) (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w
    have hW_zero : ∀ c : Fin 3, W c z = 0 := fun c => by
      dsimp [W]
      have hc_ne1 : spatialIdx5 c ≠ 1 := by fin_cases c <;> decide
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hA_ne1 (spatialIdx5 c)).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 (spatialIdx5 a) (spatialIdx5 c),
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hc_ne1 (spatialIdx5 a)).2]
      ring
    have hev_Γ1 : (fun w => christoffel5 (collarBeltMetric5 S g) w 1 (spatialIdx5 a) 0) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w -
          (1 / 2 : ℝ) * ((collarBeltMetric5 S g w)⁻¹ 1 1 *
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) +
          (1 / 2 : ℝ) * ∑ c : Fin 3, (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w := by
      filter_upwards [hOpenReg.mem_nhds hz] with w hw
      have hinv_w := collarBeltMetric5_inv_eq D hw
      have hi10_w : (collarBeltMetric5 S g w)⁻¹ 1 0 = 1 := by rw [hinv_w]; rfl
      have hp_01 : pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 (spatialIdx5 a) 0).2
      have hp_A1 : pderiv5 0 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 1) w = 0 :=
        (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 0 (spatialIdx5 a)).2
      unfold christoffel5 Coordinate.christoffel
      rw [Fin.sum_univ_five, Fin.sum_univ_three, hi10_w]
      change (1 / 2 : ℝ) * (1 * _ + (collarBeltMetric5 S g w)⁻¹ 1 1 *
          (pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 1) w +
            pderiv5 0 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 1) w -
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) +
        (collarBeltMetric5 S g w)⁻¹ 1 2 * _ +
        (collarBeltMetric5 S g w)⁻¹ 1 3 * _ +
        (collarBeltMetric5 S g w)⁻¹ 1 4 * _) = _
      rw [hp_01, hp_A1]
      dsimp [W, spatialIdx5]
      ring
    have hd_inv11 : pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1) z =
        - pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z := by
      have hev_i11 : (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1) =ᶠ[𝓝 z]
          fun w => - collarBeltMetric5 S g w 0 0 -
            ∑ c : Fin 3, collarBeltMetric5 S g w 0 (spatialIdx5 c) *
              (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 c) 1 := by
        filter_upwards [hOpenReg.mem_nhds hz] with w hw
        have hinv_w := collarBeltMetric5_inv_eq D hw
        rw [hinv_w]
        simp only [Fin.sum_univ_three, gncBlockInvMat5, spatialIdx5, Fin.isValue]
        ring
      have hdiff_c : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
          DifferentiableAt ℝ (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 c) *
            (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 c) 1) z :=
        fun c _ =>
          (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)).mul
          (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
      have hsum_zero : pderiv5 1
          (fun w => ∑ c : Fin 3, collarBeltMetric5 S g w 0 (spatialIdx5 c) *
            (collarBeltMetric5 S g w)⁻¹ (spatialIdx5 c) 1) z = 0 := by
        rw [pderiv5_sum Finset.univ hdiff_c 1]
        refine Finset.sum_eq_zero fun c _ => ?_
        exact pderiv5_mul_eq_zero_of_both_zero
          (((hG_sm 0 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
          (((hinv_sm (spatialIdx5 c) 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
          ((collarBeltMetric5_horizon_zero_entries D hz.1 hz1).2.1 c)
          ((collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.2.1 c) 1
      have hd_negG : pderiv5 1 (fun w => - collarBeltMetric5 S g w 0 0) z =
          - pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0) z := by
        have hsub0 : (fun w => - collarBeltMetric5 S g w 0 0) =
            fun w => 0 - collarBeltMetric5 S g w 0 0 := by ext w; ring
        rw [hsub0, pderiv5_sub (differentiableAt_const 0)
          (((hG_sm 0 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 1,
          pderiv5_const, zero_sub]
      rw [pderiv5_congr_nhds hev_i11 1,
          pderiv5_sub
            ((((hG_sm 0 0).neg).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
            (DifferentiableAt.fun_sum hdiff_c) 1,
          hd_negG, hsum_zero, sub_zero]
    have hW_diff : ∀ c : Fin 3, DifferentiableAt ℝ (W c) z := fun c =>
      ((((hdG_sm (spatialIdx5 a) 0 (spatialIdx5 c)).add
        (hdG_sm 0 (spatialIdx5 a) (spatialIdx5 c))).sub
        (hdG_sm (spatialIdx5 c) (spatialIdx5 a) 0)).contDiffAt
        (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hpiece3_diff : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun w => (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w) z :=
      fun c _ =>
        (((hinv_sm 1 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt
          (by simp)).mul (hW_diff c)
    have hpiece3_zero :
        pderiv5 1 (fun w => ∑ c : Fin 3, (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w) z = 0 := by
      rw [pderiv5_sum Finset.univ hpiece3_diff 1]
      refine Finset.sum_eq_zero fun c _ => ?_
      exact pderiv5_mul_eq_zero_of_both_zero
        (((hinv_sm 1 (spatialIdx5 c)).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (hW_diff c)
        ((collarBeltMetric5_inv_horizon_entries D hz hz1).2.2.1 c)
        (hW_zero c) 1
    have hpiece2_eq :
        pderiv5 1 (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1 *
          pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) z =
          - pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
      rw [pderiv5_mul
        (((hinv_sm 1 1).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp))
        (((hdG_sm 1 (spatialIdx5 a) 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)) 1,
        hd_inv11, (collarBeltMetric5_inv_horizon_entries D hz hz1).2.1, zero_mul, add_zero]
    have hcomm : pderiv5 1 (fun w => pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w) z =
        pderiv5 (spatialIdx5 a) (fun w => pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) w) z :=
      Coordinate.partial_comm basisVec5 hOpenReg (hG_sm 0 0) hz 1 (spatialIdx5 a)
    have hf1_d : DifferentiableAt ℝ
        (fun w => pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w) z :=
      ((hdG_sm (spatialIdx5 a) 0 0).contDiffAt (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hf2_d : DifferentiableAt ℝ (fun w => (collarBeltMetric5 S g w)⁻¹ 1 1 *
        pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w) z :=
      (((hinv_sm 1 1).mul (hdG_sm 1 (spatialIdx5 a) 0)).contDiffAt
        (hOpenReg.mem_nhds hz)).differentiableAt (by simp)
    have hf3_d : DifferentiableAt ℝ
        (fun w => ∑ c : Fin 3, (collarBeltMetric5 S g w)⁻¹ 1 (spatialIdx5 c) * W c w) z :=
      DifferentiableAt.fun_sum hpiece3_diff
    have hd_sub12 : DifferentiableAt ℝ
        (fun w => (1 / 2 : ℝ) * pderiv5 (spatialIdx5 a) (fun u => collarBeltMetric5 S g u 0 0) w -
          (1 / 2 : ℝ) * ((collarBeltMetric5 S g w)⁻¹ 1 1 *
            pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) w)) z :=
      (hf1_d.const_mul (1 / 2 : ℝ)).sub (hf2_d.const_mul (1 / 2 : ℝ))
    rw [pderiv5_congr_nhds hev_Γ1 1,
        pderiv5_add hd_sub12 (hf3_d.const_mul (1 / 2 : ℝ)) 1,
        pderiv5_sub (hf1_d.const_mul (1 / 2 : ℝ)) (hf2_d.const_mul (1 / 2 : ℝ)) 1,
        pderiv5_const_mul (1 / 2 : ℝ) hf1_d 1,
        pderiv5_const_mul (1 / 2 : ℝ) hf2_d 1,
        pderiv5_const_mul (1 / 2 : ℝ) hf3_d 1,
        hcomm, hpiece2_eq, hpiece3_zero]
    ring
  -- 4. Quadratic Christoffel contractions:
  have hkA0 : ∀ k : Fin 5, k ≠ 0 →
      christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 = 0 := by
    intro k hk
    fin_cases k
    · exact False.elim (hk rfl)
    · exact hc1a0 a
    · exact hcbA0 0 a
    · exact hcbA0 1 a
    · exact hcbA0 2 a
  have hq1 : ∑ σ : Fin 5, ∑ k : Fin 5,
      christoffel5 (collarBeltMetric5 S g) z σ σ k *
        christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 = 0 := by
    trans (∑ σ : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ 0 *
        christoffel5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a) 0)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fin.sum_univ_five, hkA0 1 (by decide), hkA0 2 (by decide),
          hkA0 3 (by decide), hkA0 4 (by decide)]
      ring
    · rw [← Finset.sum_mul, htr, zero_mul]
  have hq2 : ∑ σ : Fin 5, ∑ k : Fin 5,
      christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k σ 0 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
        pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
    rw [Fin.sum_univ_five]
    have hcb200 : christoffel5 (collarBeltMetric5 S g) z 2 0 0 = 0 := hcb00 0
    have hcb300 : christoffel5 (collarBeltMetric5 S g) z 3 0 0 = 0 := hcb00 1
    have hcb400 : christoffel5 (collarBeltMetric5 S g) z 4 0 0 = 0 := hcb00 2
    have hs0 : ∑ k : Fin 5,
        christoffel5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k 0 0 =
        (1 / 4 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
          pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
      rw [Fin.sum_univ_five, hc100, hcb200, hcb300, hcb400,
          christoffel5_collarBeltMetric5_zero D hz (spatialIdx5 a) 0,
          christoffel5_collarBeltMetric5_zero D hz 0 0]
      ring
    have hc1a2 : christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 2 = 0 := hc1ab a 0
    have hc1a3 : christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 3 = 0 := hc1ab a 1
    have hc1a4 : christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 4 = 0 := hc1ab a 2
    have hs1 : ∑ k : Fin 5,
        christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k 1 0 =
        (1 / 4 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z *
          pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z := by
      rw [Fin.sum_univ_five, christoffel5_collarBeltMetric5_zero D hz 1 0,
          (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 1 0).1,
          hc110, hc1a1 a, hc1a2, hc1a3, hc1a4]
      ring
    have hsB : ∀ b : Fin 3,
        ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 b) 0 = 0 := fun b => by
      have h2b0 : christoffel5 (collarBeltMetric5 S g) z 2 (spatialIdx5 b) 0 = 0 := hcbA0 0 b
      have h3b0 : christoffel5 (collarBeltMetric5 S g) z 3 (spatialIdx5 b) 0 = 0 := hcbA0 1 b
      have h4b0 : christoffel5 (collarBeltMetric5 S g) z 4 (spatialIdx5 b) 0 = 0 := hcbA0 2 b
      rw [Fin.sum_univ_five, hc1a0 b, h2b0, h3b0, h4b0, hcbA0 b a]
      ring
    have hs2 : ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z 2 (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k 2 0 = 0 := hsB 0
    have hs3 : ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z 3 (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k 3 0 = 0 := hsB 1
    have hs4 : ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z 4 (spatialIdx5 a) k *
        christoffel5 (collarBeltMetric5 S g) z k 4 0 = 0 := hsB 2
    rw [hs0, hs1, hs2, hs3, hs4]; ring
  -- 5. Assemble `ricci5 (collarBeltMetric5 S g) z 0 (spatialIdx5 a)`:
  unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann
  change ∑ σ : Fin 5, (pderiv5 σ (fun w => christoffel5 (collarBeltMetric5 S g) w σ (spatialIdx5 a) 0) z -
      pderiv5 (spatialIdx5 a) (fun w => christoffel5 (collarBeltMetric5 S g) w σ σ 0) z +
      ∑ k : Fin 5, (christoffel5 (collarBeltMetric5 S g) z σ σ k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 -
        christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k σ 0)) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hq_split : ∑ σ : Fin 5, ∑ k : Fin 5,
      (christoffel5 (collarBeltMetric5 S g) z σ σ k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0 -
        christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k σ 0) =
      (∑ σ : Fin 5, ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ k *
          christoffel5 (collarBeltMetric5 S g) z k (spatialIdx5 a) 0) -
      (∑ σ : Fin 5, ∑ k : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ (spatialIdx5 a) k *
          christoffel5 (collarBeltMetric5 S g) z k σ 0) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hq_split, hd_tr, hq1, hq2]
  have hd_sum : ∑ σ : Fin 5,
      pderiv5 σ (fun w => christoffel5 (collarBeltMetric5 S g) w σ (spatialIdx5 a) 0) z =
      pderiv5 1 (fun w => christoffel5 (collarBeltMetric5 S g) w 1 (spatialIdx5 a) 0) z := by
    have hd2 : pderiv5 2 (fun w => christoffel5 (collarBeltMetric5 S g) w 2 (spatialIdx5 a) 0) z = 0 :=
      hd_B 0
    have hd3 : pderiv5 3 (fun w => christoffel5 (collarBeltMetric5 S g) w 3 (spatialIdx5 a) 0) z = 0 :=
      hd_B 1
    have hd4 : pderiv5 4 (fun w => christoffel5 (collarBeltMetric5 S g) w 4 (spatialIdx5 a) 0) z = 0 :=
      hd_B 2
    rw [Fin.sum_univ_five, hd_0, hd2, hd3, hd4]; ring
  rw [hd_sum, hd_1]; ring

/-- **Zero Horizon Surface Gravity (`α|_H ≡ 0`)**:
Without assuming `C^ω` analyticity or any Diophantine condition on `(Ω₁, Ω₂)`, the 5D vacuum
horizon constraint `Ric_{0, A}|_{r=0} = -∂_A α = 0` (`A ∈ {2, 3, 4}`), stationary helix invariance,
and zero mean surface gravity `S.totalSurfaceGravityIntegral5 g = 0` force
`S.horizonSurfaceGravity5 g x = 0` identically on `S.horizonSet5`. -/
theorem horizonSurfaceGravity5_eq_zero
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) :
    ∀ x ∈ S.horizonSet5, S.horizonSurfaceGravity5 g x = 0 := by
  let G := collarBeltMetric5 S g
  let h100 : Vec5 → ℝ := fun w => pderiv5 1 (fun u => G u 0 0) w
  have hOpenBox : IsOpen (collarBeltBox5 S) := isOpen_collarBeltBox5 S
  have hOpenDom : IsOpen S.collarDomain5 :=
    S.isOpen_shell.preimage contDiff_proj4.continuous
  have hh100_sm : ContDiffOn ℝ (⊤ : ℕ∞) h100 (collarBeltBox5 S) :=
    (((contDiffOn_collarBeltMetric5 S D.vacuum.smooth 0 0).fderiv_of_isOpen hOpenBox
      (by simp)).clm_apply contDiffOn_const)
  have hh100_spatial_deriv : ∀ z ∈ collarBeltBox5 S, z 1 = 0 → ∀ a : Fin 3,
      pderiv5 (spatialIdx5 a) h100 z = 0 := by
    intro z hz hz1 a
    have hz_reg : z ∈ collarBeltRegSet5 S g := horizon_mem_collarBeltRegSet5 D hz hz1
    have hric0 := ricci5_collarBeltMetric5_eq_zero D hz_reg 0 (spatialIdx5 a)
    rw [ricci5_collarBeltMetric5_horizon_zero_spatial D hz_reg hz1 a] at hric0
    dsimp [h100, G]; linarith
  have hh100_shift : ∀ w ∈ collarBeltBox5 S, ∀ s : ℝ,
      h100 (w + helixShift5 Ω₁ Ω₂ s) = h100 w := by
    intro w hw s
    have hws : w + helixShift5 Ω₁ Ω₂ s ∈ collarBeltBox5 S :=
      (collarBeltBox5_add_shift (by simp [helixShift5]) (by simp [helixShift5])).mpr hw
    dsimp [h100]
    rw [← pderiv5_comp_translate hOpenBox (helixShift5 Ω₁ Ω₂ s)
      (contDiffOn_collarBeltMetric5 S D.vacuum.smooth 0 0) hws 1]
    refine Coordinate.partialAlong_congr_nhds basisVec5 ?_ 1
    filter_upwards [hOpenBox.mem_nhds hw] with u hu
    exact congr_fun (congr_fun (collarBeltMetric5_helixShift5 D s hu) 0) 0
  -- Constancy along any coordinate axis inside `{z ∈ collarBeltBox5 S | z 1 = 0}`:
  have haxis_const : ∀ (z : Vec5) (α : Fin 5) (t : ℝ),
      (∀ τ ∈ Icc (min (0 : ℝ) t) (max (0 : ℝ) t),
        z + τ • basisVec5 α ∈ collarBeltBox5 S ∧
        (z + τ • basisVec5 α) 1 = 0 ∧
        pderiv5 α h100 (z + τ • basisVec5 α) = 0) →
      h100 (z + t • basisVec5 α) = h100 z := by
    intro z α t hseg
    let φ : ℝ → ℝ := fun τ => h100 (z + τ • basisVec5 α)
    have hderiv0 : ∀ τ ∈ Icc (min (0 : ℝ) t) (max (0 : ℝ) t), HasDerivAt φ 0 τ := by
      intro τ hτ
      obtain ⟨hmem, _, hp0⟩ := hseg τ hτ
      have hd_f : DifferentiableAt ℝ h100 (z + τ • basisVec5 α) :=
        (hh100_sm.contDiffAt (hOpenBox.mem_nhds hmem)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun s : ℝ => z + s • basisVec5 α) (basisVec5 α) τ := by
        have h1 := (hasDerivAt_id τ).smul_const (basisVec5 α)
        rw [one_smul] at h1
        simpa using h1.const_add z
      have hc := hd_f.hasFDerivAt.comp_hasDerivAt τ hγ
      convert hc using 1
      · rfl
      · exact hp0.symm
    rcases lt_trichotomy 0 t with hlt | rfl | hgt
    · have hm : min (0 : ℝ) t = 0 ∧ max (0 : ℝ) t = t := ⟨min_eq_left hlt.le, max_eq_right hlt.le⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hlt
        (fun τ hτ => (hderiv0 τ (by rwa [hm.1, hm.2])).continuousAt.continuousWithinAt)
        (fun τ hτ => hderiv0 τ ⟨by rw [hm.1]; exact hτ.1.le, by rw [hm.2]; exact hτ.2.le⟩)
      have h0 : φ t - φ 0 = 0 := by
        have hne : t - 0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
        exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      have hφ0 : φ 0 = h100 z := by simp [φ]
      linarith
    · simp
    · have hm : min (0 : ℝ) t = t ∧ max (0 : ℝ) t = 0 := ⟨min_eq_right hgt.le, max_eq_left hgt.le⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hgt
        (fun τ hτ => (hderiv0 τ (by rwa [hm.1, hm.2])).continuousAt.continuousWithinAt)
        (fun τ hτ => hderiv0 τ ⟨by rw [hm.1]; exact hτ.1.le, by rw [hm.2]; exact hτ.2.le⟩)
      have h0 : φ 0 - φ t = 0 := by
        have hne : (0 : ℝ) - t ≠ 0 := sub_ne_zero.mpr hgt.ne'
        exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      have hφ0 : φ 0 = h100 z := by simp [φ]
      linarith
  have hr0_bounds : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩
  have hh100_belt_const : ∀ z ∈ collarBeltBox5 S, z 1 = 0 → h100 z = h100 (mkVec5 0 0 0 0 0) := by
    intro z hz hz1
    let y := z 2
    have hy : y ∈ Ioo (-1 : ℝ) 1 := hz.2
    let θ₁' := z 3 + -(z 0) * Ω₁
    let θ₂' := z 4 + -(z 0) * Ω₂
    have h1 : h100 z = h100 (mkVec5 0 0 y θ₁' θ₂') := by
      rw [← hh100_shift z hz (-(z 0))]
      congr 1; ext μ; fin_cases μ <;> simp [helixShift5, mkVec5, hz1, y, θ₁', θ₂']
    have h2 : h100 (mkVec5 0 0 y θ₁' θ₂') = h100 (mkVec5 0 0 y θ₁' 0) := by
      have heq : mkVec5 0 0 y θ₁' θ₂' = mkVec5 0 0 y θ₁' 0 + θ₂' • basisVec5 4 := by
        ext μ; fin_cases μ <;> simp [mkVec5, basisVec5, EuclideanSpace.single]
      rw [heq]
      refine haxis_const (mkVec5 0 0 y θ₁' 0) 4 θ₂' fun τ _ => ?_
      have hm : mkVec5 0 0 y θ₁' 0 + τ • basisVec5 4 ∈ collarBeltBox5 S :=
        ⟨by simpa [mkVec5, basisVec5, EuclideanSpace.single] using hr0_bounds,
         by simpa [mkVec5, basisVec5, EuclideanSpace.single] using hy⟩
      have h_1 : (mkVec5 0 0 y θ₁' 0 + τ • basisVec5 4) 1 = 0 := by
        simp [mkVec5, basisVec5, EuclideanSpace.single]
      exact ⟨hm, h_1, hh100_spatial_deriv _ hm h_1 2⟩
    have h3 : h100 (mkVec5 0 0 y θ₁' 0) = h100 (mkVec5 0 0 y 0 0) := by
      have heq : mkVec5 0 0 y θ₁' 0 = mkVec5 0 0 y 0 0 + θ₁' • basisVec5 3 := by
        ext μ; fin_cases μ <;> simp [mkVec5, basisVec5, EuclideanSpace.single]
      rw [heq]
      refine haxis_const (mkVec5 0 0 y 0 0) 3 θ₁' fun τ _ => ?_
      have hm : mkVec5 0 0 y 0 0 + τ • basisVec5 3 ∈ collarBeltBox5 S :=
        ⟨by simpa [mkVec5, basisVec5, EuclideanSpace.single] using hr0_bounds,
         by simpa [mkVec5, basisVec5, EuclideanSpace.single] using hy⟩
      have h_1 : (mkVec5 0 0 y 0 0 + τ • basisVec5 3) 1 = 0 := by
        simp [mkVec5, basisVec5, EuclideanSpace.single]
      exact ⟨hm, h_1, hh100_spatial_deriv _ hm h_1 1⟩
    have h4 : h100 (mkVec5 0 0 y 0 0) = h100 (mkVec5 0 0 0 0 0) := by
      have heq : mkVec5 0 0 y 0 0 = mkVec5 0 0 0 0 0 + y • basisVec5 2 := by
        ext μ; fin_cases μ <;> simp [mkVec5, basisVec5, EuclideanSpace.single]
      rw [heq]
      refine haxis_const (mkVec5 0 0 0 0 0) 2 y fun τ hτ => ?_
      have hτ_Ioo : τ ∈ Ioo (-1 : ℝ) 1 := by
        constructor
        · calc
            -1 < min 0 y := lt_min (by norm_num) hy.1
            _ ≤ τ := hτ.1
        · calc
            τ ≤ max 0 y := hτ.2
            _ < 1 := max_lt (by norm_num) hy.2
      have hm : mkVec5 0 0 0 0 0 + τ • basisVec5 2 ∈ collarBeltBox5 S :=
        ⟨by simpa [mkVec5, basisVec5, EuclideanSpace.single] using hr0_bounds,
         by simpa [mkVec5, basisVec5, EuclideanSpace.single] using hτ_Ioo⟩
      have h_1 : (mkVec5 0 0 0 0 0 + τ • basisVec5 2) 1 = 0 := by
        simp [mkVec5, basisVec5, EuclideanSpace.single]
      exact ⟨hm, h_1, hh100_spatial_deriv _ hm h_1 0⟩
    exact h1.trans (h2.trans (h3.trans h4))
  let κ₀ : ℝ := -(1 / 2 : ℝ) * h100 (mkVec5 0 0 0 0 0)
  have hα_belt : ∀ z ∈ collarBeltBox5 S, z 1 = 0 →
      S.horizonSurfaceGravity5 g (collarBeltChart5 S z) = κ₀ := by
    intro z hz hz1
    have hp := pderiv5_one_collarBeltMetric5_zero_zero S D.vacuum.smooth hz
    have hc := hh100_belt_const z hz hz1
    dsimp [κ₀, h100, G] at hc ⊢
    linarith
  have hα_cont : ContinuousOn (S.horizonSurfaceGravity5 g) S.collarDomain5 := by
    unfold CompactT2HorizonShell3.horizonSurfaceGravity5
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun μ _ => ?_)
    have hr_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.radialDir5 x μ) S.collarDomain5 := by
      unfold CompactT2HorizonShell3.radialDir5
      exact (proj5CLM μ).contDiff.comp_contDiffOn
        (contDiff_embed4_5.comp_contDiffOn
          (contDiffOn_const.prodMk (S.contDiffOn_gradR4.comp contDiff_proj4.contDiffOn (fun _ hx => hx))))
    have hg_d : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pderiv5 μ (fun z => g z 0 0) x) S.collarDomain5 :=
      ((D.vacuum.smooth 0 0).fderiv_of_isOpen hOpenDom (by simp)).clm_apply contDiffOn_const
    exact hr_c.continuousOn.mul hg_d.continuousOn
  have hα_horizon_const : ∀ x ∈ S.horizonSet5, S.horizonSurfaceGravity5 g x = κ₀ := by
    intro x ⟨hx_shell, hxr0⟩
    obtain ⟨y, hy_Icc, θ₁, _, θ₂, _, hch_q⟩ := S.chart_surj_section (proj4 x) hx_shell hxr0
    let γ_t : ℝ → Vec5 := fun t => embed4_5 (x 0) (S.chart ((1 - t) * y) θ₁ θ₂)
    have hγ0 : γ_t 0 = x := by
      dsimp [γ_t]; rw [sub_zero, one_mul, hch_q, embed4_5_proj4]
    have hγ_cont : Continuous γ_t :=
      contDiff_embed4_5.continuous.comp
        (continuous_const.prodMk
          (S.cont_chart.comp
            (((continuous_const.sub continuous_id).mul continuous_const).prodMk
              (continuous_const.prodMk continuous_const))))
    have hlim : Tendsto (S.horizonSurfaceGravity5 g ∘ γ_t) (𝓝[>] (0 : ℝ)) (𝓝 (S.horizonSurfaceGravity5 g x)) := by
      have hx_dom : x ∈ S.collarDomain5 := hx_shell
      have hcAt : ContinuousAt (S.horizonSurfaceGravity5 g) (γ_t 0) := by
        rw [hγ0]; exact hα_cont.continuousAt (hOpenDom.mem_nhds hx_dom)
      simpa [hγ0] using (hcAt.comp hγ_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hev_κ : (S.horizonSurfaceGravity5 g ∘ γ_t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => κ₀ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have hy_t : (1 - t) * y ∈ Ioo (-1 : ℝ) 1 := by
        have habs : |y| ≤ 1 := abs_le.mpr hy_Icc
        refine abs_lt.mp ?_
        rw [abs_mul, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
        calc
          (1 - t) * |y| ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left habs (by linarith [ht.2])
          _ < 1 := by linarith [ht.1]
      let z_t := mkVec5 (x 0) 0 ((1 - t) * y) θ₁ θ₂
      have hz_t : z_t ∈ collarBeltBox5 S :=
        ⟨by simpa [z_t] using hr0_bounds, hy_t⟩
      have hΦ_t : collarBeltChart5 S z_t = γ_t t := by
        simp [collarBeltChart5, z_t, γ_t]
      rw [Function.comp_apply, ← hΦ_t]
      exact hα_belt z_t hz_t (by simp [z_t])
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev_κ.symm)
  -- Use `S.totalSurfaceGravityIntegral5 g = 0` and strict positivity of the volume integrand:
  let W : ℝ × ℝ × ℝ → ℝ := fun p =>
    S.sectionVolDensity4 g (embed4_5 0 (S.chart p.1 p.2.1 p.2.2)) * S.surfJac p.1
  let Kbox : Set (ℝ × ℝ × ℝ) :=
    Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  have hW_cont : ContinuousOn W Kbox := by
    have hch_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => embed4_5 0 (S.chart p.1 p.2.1 p.2.2)) Kbox :=
      (contDiff_embed4_5.continuous.comp (continuous_const.prodMk S.cont_chart)).continuousOn
    have hm_c : MapsTo (fun p : ℝ × ℝ × ℝ => embed4_5 0 (S.chart p.1 p.2.1 p.2.2))
        Kbox S.collarDomain5 := fun p hp => by
      change proj4 (embed4_5 0 (S.chart p.1 p.2.1 p.2.2)) ∈ S.U_shell
      simpa using (S.chart_mem_section p.1 hp.1 p.2.1 p.2.2).1
    exact ((continuousOn_sectionVolDensity4 S D.vacuum.smooth).comp hch_c hm_c).mul
      (S.cont_surfJac.comp continuous_fst).continuousOn
  have hW_pos : ∀ p ∈ Kbox, 0 < W p := fun p hp =>
    mul_pos (sectionVolDensity4_pos D (S.chart_mem_section p.1 hp.1 p.2.1 p.2.2))
      (S.surfJac_pos p.1 hp.1)
  have hvol_pos : 0 < ∫ y in (-1 : ℝ)..1,
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂) :=
    triple_intervalIntegral_pos_of_continuousOn hW_cont hW_pos
  have htot_eq : S.totalSurfaceGravityIntegral5 g =
      κ₀ * ∫ y in (-1 : ℝ)..1,
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂) := by
    unfold CompactT2HorizonShell3.totalSurfaceGravityIntegral5
    have h1 : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
          S.horizonSurfaceGravity5 g (embed4_5 0 (S.chart y θ₁ θ₂)) *
            S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂)) * S.surfJac y) =
        κ₀ * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have h2 : ∀ θ₁ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          (∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
            S.horizonSurfaceGravity5 g (embed4_5 0 (S.chart y θ₁ θ₂)) *
              S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂)) * S.surfJac y) =
          κ₀ * ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), W (y, θ₁, θ₂) := by
        intro θ₁ _
        have h3 : ∀ θ₂ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            S.horizonSurfaceGravity5 g (embed4_5 0 (S.chart y θ₁ θ₂)) *
              S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂)) * S.surfJac y =
            κ₀ * W (y, θ₁, θ₂) := by
          intro θ₂ _
          have hx_sec : embed4_5 0 (S.chart y θ₁ θ₂) ∈ S.horizonSet5 := by
            simpa [CompactT2HorizonShell3.horizonSet5] using S.chart_mem_section y hy θ₁ θ₂
          rw [hα_horizon_const _ hx_sec]; dsimp [W]; ring
        rw [intervalIntegral.integral_congr h3, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul]
  have hκ0 : κ₀ = 0 := by
    have hz := D.zero_mean_surface_gravity
    rw [htot_eq] at hz
    exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hvol_pos)
  intro x hx
  rw [hα_horizon_const x hx, hκ0]

lemma pderiv5_one_collarBeltMetric5_zero_zero_eq_zero
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) :
    pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z = 0 := by
  rw [pderiv5_one_collarBeltMetric5_zero_zero S D.vacuum.smooth hz,
      horizonSurfaceGravity5_eq_zero D _ (collarBeltChart5_mem_horizonSet5 S hz hz1),
      mul_zero]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
