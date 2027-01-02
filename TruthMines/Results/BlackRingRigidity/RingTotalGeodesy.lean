/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingOpticalComparison
public import TruthMines.Results.BlackRingRigidity.RingComparisonSign
public import TruthMines.Results.BlackRingRigidity.RingFixedToroidalFlux
public import TruthMines.Results.MyersPerryRigidity.RegularPrincipal
public import TruthMines.Results.MyersPerryRigidity.TimeInvariance
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Total geodesy of the balanced black-ring null cylinder and uniform
strict level geometry across the entire axis-free exterior `(1, ν⁻¹)`. -/

@[expose] public noncomputable section
open Set Matrix Filter Topology
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity
  (coords coords_basis partial_coords christoffel_coords ricci_coords translate TimeInvariant)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov)

namespace TruthMines.Results.BlackRingRigidity
open RingModel RingComparison Toroidal

theorem StationaryVacuum.toIK {ν : ℝ} {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) :
    SatisfiesEinsteinVacuum5 (g ∘ coords) (coords ⁻¹' U) where
  isOpen_domain := h.domain.preimage coords.continuous
  smooth i j := (h.smooth i j).comp coords.contDiff.contDiffOn (fun _ hx => hx)
  ricci_zero x hx i j := (ricci_coords g x i j).trans (h.vacuum _ hx i j)
  lorentzian := by
    intro x hx
    change coords x ∈ U at hx
    refine ⟨h.symmetric _ hx, h.determinant _ hx, ?_, ?_⟩
    · by_contra hn
      push Not at hn
      apply (h.determinant _ hx).not_ge
      apply Matrix.PosSemidef.det_nonneg
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · unfold Matrix.IsHermitian
        simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact h.symmetric _ hx
      · intro y
        have hy : 0 ≤ form (g (coords x)) y y := hn (coords.symm y)
        simpa [form, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm,
          mul_assoc] using hy
    · refine ⟨fun i => basisVec5 i.succ, ?_⟩
      intro c hc
      apply h.spatial _ hx (coords (∑ i : Fin 4, c i • basisVec5 i.succ))
      · simp [map_sum, coords_basis, TruthMines.Results.MyersPerryRigidity.e]
      · obtain ⟨i, hi⟩ := hc
        intro he
        apply hi
        simpa [map_sum, coords_basis, e, TruthMines.Results.MyersPerryRigidity.e,
          Pi.single_apply] using congrFun he i.succ

theorem StationaryVacuum.patch {ν : ℝ} {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {V : Set Vec5} (ho : IsOpen V) (hi : V ⊆ coords ⁻¹' U) :
    Patch (g ∘ coords) V :=
  ⟨ho, fun i j => ((h.smooth i j).comp coords.contDiff.contDiffOn (fun _ hx => hx)).mono hi,
    fun _ hx => h.symmetric _ (hi hx), fun _ hx => (h.determinant _ (hi hx)).ne⟩

theorem StationaryVacuum.timeInvariant {ν : ℝ} {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {V : Set Vec5} (hi : V ⊆ coords ⁻¹' U) :
    TimeInvariant V (g ∘ coords) := by
  intro x hx t
  simp only [Function.comp_apply, RingOptics.coords_translate, h.stationary t _ (hi hx)]

theorem hess_level_eq (ν : ℝ) (g : MetricField) (x : Vec5) (i j : I) :
    Hess (g ∘ coords) (RingOptics.level ν) x i j =
      scalarHessian g (rho ν) (coords x) i j := by
  have h1 (k : I) : pderiv5 k (RingOptics.level ν) = D k (rho ν) ∘ coords :=
    funext (partial_coords k (rho ν))
  have h2 : pderiv5 i (D j (rho ν) ∘ coords) x = D i (D j (rho ν)) (coords x) :=
    partial_coords i (D j (rho ν)) x
  have hΓ (k : I) :
      Coordinate.christoffel TruthMines.Results.MyersPerryRigidity.D g (coords x) k i j =
        Coordinate.christoffel D g (coords x) k i j := rfl
  simp only [Hess, scalarHessian, christoffel_coords, h1, h2, hΓ, Function.comp_apply]

theorem coords_symm_shift (t : ℝ) (x : E) :
    coords.symm (shift t x) = translate t (coords.symm x) := by
  apply coords.injective
  rw [coords.apply_symm_apply, RingOptics.coords_translate, coords.apply_symm_apply]

theorem invariant_horizontal {ν : ℝ} (hν : 0 < ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {y : Vec5} (hy : y ∈ RingOptics.region ν U) (t : ℝ) :
    RingOptics.horizontal ν (g ∘ coords) (translate t y) =
      RingOptics.horizontal ν (g ∘ coords) y := by
  unfold RingOptics.horizontal RingOptics.flux nativeScalarFlux5 nativeMetricDensity5
  simp only [RingOptics.invariant_metric h hy t, RingOptics.invariant_dr hν h hy t,
    RingOptics.invariant_norm hν h hy t, RingOptics.invariant_ray hν hy.2 t]

theorem expansion_zero {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) (hi : HorizonInput ν g) :
    ∀ y : Vec5, RingOptics.level ν y = 1 → RingOptics.expansion ν (g ∘ coords) y = 0 := by
  let W : Set E := U ∩ levelDomain ν
  let F : E → E := fun x => RingOptics.horizontal ν (g ∘ coords) (coords.symm x)
  have hW : IsOpen W := h.domain.inter (levelDomain_open ν)
  have hmem (x : E) (hx : x ∈ W) : coords.symm x ∈ RingOptics.region ν U := by
    refine ⟨?_, ?_⟩
    · change coords (coords.symm x) ∈ U
      rw [coords.apply_symm_apply]
      exact hx.1
    · change coords (coords.symm x) ∈ levelDomain ν
      rw [coords.apply_symm_apply]
      exact hx.2
  have hCover : ∀ x, rho ν x = 1 → x ∈ W := fun x hx =>
    ⟨h.covers x hx.ge, (levelDomain_iff hν x).mpr (by
      rw [hx]
      exact ⟨zero_lt_one, by simpa using hν1⟩)⟩
  have hU : ∀ t, MapsTo (shift t) W W := by
    intro t x hx
    refine ⟨h.invariant t hx.1, (levelDomain_iff hν _).mpr ?_⟩
    rw [rho_shift]
    exact (levelDomain_iff hν x).mp hx.2
  have hstat : ∀ t x, x ∈ W → F (shift t x) = F x := by
    intro t x hx
    dsimp only [F]
    rw [coords_symm_shift, invariant_horizontal hν h (hmem x hx) t]
  have hSmooth : ∀ i, ContDiffOn ℝ ∞ (fun x => F x i) W := fun i =>
    (RingOptics.cd_horizontal hν h i).comp coords.symm.contDiff.contDiffOn (fun x hx => hmem x hx)
  have hTan : ∀ x ∈ W, ∑ i : I, D i (rho ν) x * F x i = 0 := by
    intro x hx
    have ht := RingOptics.horizontal_tangent hν (m := g ∘ coords) (hmem x hx).2
    rw [RingOptics.cov_level, coords.apply_symm_apply] at ht
    exact ht
  have hdiv_eq (z : Vec5) (hz : RingOptics.level ν z = 1) :
      (∑ i : I, D i (fun w => F w i) (coords z)) =
        nativeMetricDensity5 (g ∘ coords) z * RingOptics.expansion ν (g ∘ coords) z := by
    have hcomp (i : I) : (fun w => F w i) ∘ coords =
        fun q => RingOptics.horizontal ν (g ∘ coords) q i := by
      funext q
      simp [F]
    have hp (i : I) : D i (fun w => F w i) (coords z) =
        pderiv5 i (fun q => RingOptics.horizontal ν (g ∘ coords) q i) z := by
      change TruthMines.Results.MyersPerryRigidity.D i (fun w => F w i) (coords z) = _
      rw [← partial_coords i (fun w => F w i) z, hcomp i]
    simp_rw [hp]
    exact RingOptics.horizontal_div hν hν1 h hz
  have hNonneg : ∀ x, rho ν x = 1 → 0 ≤ ∑ i : I, D i (fun w => F w i) x := by
    intro x hx
    let z := coords.symm x
    have hz : RingOptics.level ν z = 1 := by
      change rho ν (coords (coords.symm x)) = 1
      rwa [coords.apply_symm_apply]
    have hzx : coords z = x := coords.apply_symm_apply x
    rw [← hzx, hdiv_eq z hz]
    have hden := nativeMetricDensity_pos5
      ((RingOptics.region_patch h).hd z (RingOptics.covers hν hν1 h hz))
    have hexp := RingOptics.nonneg hν hν1 h
      (fun q hq => RingOptics.speed_pos hν h hi hq) hz
    exact mul_nonneg hden.le hexp
  have hzero := horizon_divergence_zero hν hν1 hW hCover hU hstat hSmooth hTan hNonneg
  intro y hy
  have he := (hdiv_eq y hy).symm.trans (hzero (coords y) hy)
  have hden := nativeMetricDensity_pos5
    ((RingOptics.region_patch h).hd y (RingOptics.covers hν hν1 h hy))
  exact (mul_eq_zero.mp he).resolve_left hden.ne'

theorem screenSquare_zero {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) (hi : HorizonInput ν g) {y : Vec5}
    (hy : RingOptics.level ν y = 1) :
    RingOptics.screenSquare ν (g ∘ coords) y = 0 := by
  have hz := expansion_zero hν hν1 h hi
  have hc := RingOptics.critical hν hν1 h hy (fun z hzl => by rw [hz y hy, hz z hzl])
  rw [hz y hy, mul_zero] at hc
  exact hc.symm

theorem horizon_flat {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) (hi : HorizonInput ν g) :
    HorizonFlat ν g := by
  intro x X hx hX
  let y := coords.symm x
  have hy : RingOptics.level ν y = 1 := by
    change rho ν (coords (coords.symm x)) = 1
    rwa [coords.apply_symm_apply]
  have hcov : cov (RingOptics.level ν) y ⬝ᵥ X = 0 := by
    rw [RingOptics.cov_level, coords.apply_symm_apply]
    exact hX
  have hob := (RingOptics.optical_bound hν hν1 h hy).2
    (screenSquare_zero hν hν1 h hi hy) X hcov
  have hmat : of (Hess (g ∘ coords) (RingOptics.level ν) y) = scalarHessian g (rho ν) x := by
    ext i j
    simpa only [of_apply, coords.apply_symm_apply, y] using hess_level_eq ν g y i j
  rwa [hmat] at hob

/-- Generalized strict regular-level condition for an arbitrary smooth defining scalar `R`. -/
def strictScalarLevel (m : Sym2Field5) (R : Scalar) (x : Vec5) : Prop :=
  0 < pair m R R x ∧
  ∀ v : Vec5, v ≠ 0 → quadForm5 (m x) v = 0 →
    bilinForm5 (m x) v (basisVec5 0) = 0 → fderiv ℝ R x v = 0 →
    (∑ i : I, ∑ j : I, v i * v j * Hess m R x i j) < 0

theorem spacelike_of_timelike {ν : ℝ} {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {x X : E} (hx : x ∈ U)
    (hg : g x 0 0 < 0) (hX : X ≠ 0) (ht : form (g x) X (e 0) = 0) :
    0 < form (g x) X X := by
  by_cases hz : X 0 = 0
  · exact h.spatial _ hx X hz hX
  have he : 0 ≤ form (g x) (X - X 0 • e 0) (X - X 0 • e 0) := by
    by_cases hv : X - X 0 • e 0 = 0
    · rw [hv]
      simp [form]
    exact (h.spatial x hx _ (by simp [e]) hv).le
  have hsub : form (g x) (X - X 0 • e 0) (X - X 0 • e 0) =
      form (g x) X X - 2 * X 0 * form (g x) X (e 0) + (X 0) ^ 2 * form (g x) (e 0) (e 0) := by
    have hsym (i j : I) : g x j i = g x i j := congrFun (congrFun (h.symmetric x hx) i) j
    unfold form
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five, hsym]
    ring
  have he0 : form (g x) (e 0) (e 0) = g x 0 0 := by
    simp [form, e, Pi.single_apply]
  rw [hsub, ht, he0, mul_zero, sub_zero] at he
  linarith only [he, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) hg]

theorem strictScalarLevel_of_timelike {ν : ℝ} (hν : 0 < ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {y : Vec5}
    (hr : 1 ≤ RingOptics.level ν y) (hb : RingOptics.level ν y < ν⁻¹)
    (hg : g (coords y) 0 0 < 0) :
    strictScalarLevel (g ∘ coords) (RingOptics.level ν) y := by
  have hu : coords y ∈ U := h.covers (coords y) hr
  have hv : validLevel ν (rho ν (coords y)) :=
    (validLevel_iff hν).mpr ⟨zero_lt_one.trans_le hr, hb⟩
  have hdom : y ∈ RingOptics.domain ν := (levelDomain_iff hν (coords y)).mpr hv
  have hp := RingOptics.region_patch h
  have hyreg : y ∈ RingOptics.region ν U := ⟨hu, hdom⟩
  have hform_eq (u w : Vec5) :
      bilinForm5 ((g ∘ coords) y) u w = form (g (coords y)) (coords u) (coords w) := rfl
  constructor
  · rw [← square_vector hp hyreg (RingOptics.level ν)]
    change 0 < form (g (coords y)) (coords (vector (g ∘ coords) (RingOptics.level ν) y))
      (coords (vector (g ∘ coords) (RingOptics.level ν) y))
    apply spacelike_of_timelike h hu hg
    · intro hz
      have hv0 : vector (g ∘ coords) (RingOptics.level ν) y = 0 :=
        coords.injective (hz.trans (map_zero coords).symm)
      have hrec := recover hp hyreg (RingOptics.level ν) (RingOptics.ray ν y)
      rw [RingOptics.ray_level hν hdom, hv0] at hrec
      simp [bilinForm5] at hrec
    · have hrec := recover hp hyreg (RingOptics.level ν) (basisVec5 0)
      have hb0 : coords (basisVec5 0) = e 0 := by
        ext i
        simpa [e, TruthMines.Results.MyersPerryRigidity.e] using congrFun (coords_basis 0) i
      rw [← hb0, ← hform_eq, hrec]
      change pderiv5 0 (rho ν ∘ coords) y = 0
      rw [partial_coords 0 (rho ν) y]
      exact rhoCov_time_zero hν hdom.1
  · intro v hne hq ht _
    have hb0 : coords (basisVec5 0) = e 0 := by
      ext i
      simpa [e, TruthMines.Results.MyersPerryRigidity.e] using congrFun (coords_basis 0) i
    have ht' : form (g (coords y)) (coords v) (e 0) = 0 := by
      rw [← hb0, ← hform_eq]
      exact ht
    have hne' : coords v ≠ 0 := fun hc => hne (coords.injective (hc.trans (map_zero coords).symm))
    have hpos := spacelike_of_timelike h hu hg hne' ht'
    exact (hpos.ne' hq).elim

theorem scalarHessian_shift {ν : ℝ} (hν : 0 < ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {x : E} (hx : x ∈ U) (hr : x ∈ ringRegular) (s : ℝ) :
    scalarHessian g (rho ν) (shift s x) = scalarHessian g (rho ν) x := by
  have h1 (k : I) : D k (rho ν) (shift s x) = D k (rho ν) x :=
    congrFun (rhoCov_shift hν hr s) k
  have h2 (i j : I) : D i (D j (rho ν)) (shift s x) = D i (D j (rho ν)) x :=
    shift_D ringRegular_open (rhoCov_smooth hν j) (level_shift_mem s)
      (fun z hz => congrFun (rhoCov_shift hν hz s) j) hr i
  have hg (k a b : I) : D k (fun z => g z a b) (shift s x) = D k (fun z => g z a b) x :=
    shift_D h.domain (h.smooth a b) (h.invariant s)
      (fun z hz => congrFun (congrFun (h.stationary s z hz) a) b) hx k
  have hΓ (k i j : I) :
      Coordinate.christoffel D g (shift s x) k i j = Coordinate.christoffel D g x k i j := by
    simp only [Coordinate.christoffel, h.stationary s x hx, hg]
  ext i j
  simp only [scalarHessian, h1, h2, hΓ]

theorem horizon_rotation_point {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) {g : MetricField}
    (hi : HorizonInput ν g) :
    ∃ p : Vec5, RingOptics.level ν p = 1 ∧ 0 < (g ∘ coords) p 0 0 := by
  let p3 : V3 := WithLp.toLp 2 ![Toroidal.radius (ν * 1), 0, 0]
  let p2 : V2 := WithLp.toLp 2 ![1, 0]
  have hrpos : 0 < Toroidal.radius (ν * 1) :=
    Toroidal.radius_pos (by positivity) (by simpa using hν1)
  have hp3 : p3 ∈ Metric.sphere (0 : V3) (Toroidal.radius (ν * 1)) := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) hrpos.le, norm_sq3]
    change (Toroidal.radius (ν * 1)) ^ 2 + 0 ^ 2 + 0 ^ 2 = (Toroidal.radius (ν * 1)) ^ 2
    ring
  have hp2 : p2 ∈ Metric.sphere (0 : V2) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq2]
    change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2
    ring
  let x := Toroidal.embed (ν * 1) (p3, p2)
  have hx : x ∈ {z : E | z 0 = 0 ∧ rho ν z = 1} := by
    rw [← Toroidal.section_image hν zero_lt_one (by simpa using hν1)]
    exact ⟨(p3, p2), ⟨hp3, hp2⟩, rfl⟩
  refine ⟨coords.symm x, ?_, ?_⟩
  · change rho ν (coords (coords.symm x)) = 1
    rw [coords.apply_symm_apply]
    exact hx.2
  · change 0 < g (coords (coords.symm x)) 0 0
    rw [coords.apply_symm_apply]
    exact hi.stationary_pos x hx.2

/-- Uniform perturbation tolerance supplying positive horizon input, horizon
total geodesy, an explicit horizon point inside the ergoregion, and strict
regular-level geometry across the entire axis-free exterior `(1, ν⁻¹)`. -/
theorem toroidal_uniform_geometry {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 80 ∧ ∀ g U, StationaryVacuum ν g U →
      Close ν g (reference ν) ε →
        HorizonInput ν g ∧
        HorizonFlat ν g ∧
        (∃ p : Vec5, RingOptics.level ν p = 1 ∧ 0 < (g ∘ coords) p 0 0) ∧
        (∀ y : Vec5, 1 < RingOptics.level ν y → RingOptics.level ν y < ν⁻¹ →
          strictScalarLevel (g ∘ coords) (RingOptics.level ν) y) := by
  obtain ⟨ε₁, hε₁, hHI⟩ := exists_horizonInput hν hν1
  obtain ⟨ε₂, hε₂, hRN⟩ := exists_regularNorm hν hν1
  obtain ⟨ε₃, hε₃, hCS⟩ := compact_sign hν hν1
  let ε := min (min ε₁ ε₂) (min ε₃ (min (outerTimeMargin ν / 2) (1 / 80)))
  have hε : 0 < ε := by
    have hm := half_pos (outerTimeMargin_pos hν hν1)
    unfold ε
    positivity
  have h80 : ε ≤ 1 / 80 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε, h80, fun g U h hc => ?_⟩
  have hi : HorizonInput ν g :=
    hHI g U h (close_mono ((min_le_left _ _).trans (min_le_left _ _)) hc)
  have hf : HorizonFlat ν g := horizon_flat hν hν1 h hi
  refine ⟨hi, hf, horizon_rotation_point hν hν1 hi, fun y hy1 hyb => ?_⟩
  rcases lt_or_ge (g (coords y) 0 0) 0 with htime | htime
  · exact strictScalarLevel_of_timelike hν h hy1.le hyb htime
  · have hnot_outer : rho ν (coords y) < outerCut ν := by
      by_contra hout
      have hlt := actual_outer_time hν hν1 hc
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (le_of_not_gt hout)
      exact not_lt_of_ge htime hlt
    have hrn := hRN g U h (close_mono ((min_le_left _ _).trans (min_le_right _ _)) hc)
      (coords y) hy1 hnot_outer.le
    constructor
    · change 0 < RingOptics.normSq ν (g ∘ coords) y
      rwa [RingOptics.normSq_coord]
    · intro v hv hq ht hlev
      let x := coords y
      have hu : x ∈ U := h.covers x hy1.le
      have hreg : x ∈ ringRegular := (rho_pos_iff hν x).mp (zero_lt_one.trans hy1)
      let V := coords v
      have hVne : V ≠ 0 := fun h0 => hv (coords.injective (h0.trans (map_zero coords).symm))
      let s := ‖V‖⁻¹
      let X := s • V
      have hXnorm : ‖X‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold s; positivity)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hVne)
      let x₀ := shift (-x 0) x
      have hx₀_mem : (x₀, X) ∈ shell ν (outerCut ν) := by
        refine ⟨⟨by simp [x₀, shift, e], ?_, ?_⟩, ?_⟩
        · rw [rho_shift]; exact hy1.le
        · rw [rho_shift]; exact hnot_outer.le
        · simp [Metric.mem_closedBall, dist_zero_right, hXnorm]
      have hx₀_rho : 1 < rho ν x₀ := by rwa [rho_shift]
      have hgx₀ : g x₀ = g x := h.stationary (-x 0) x hu
      have hlevV : levelPair ν x V = 0 := by
        rw [evaluate] at hlev
        have hp (i : I) : pderiv5 i (RingOptics.level ν) y = rhoCov ν x i :=
          partial_coords i (rho ν) y
        have hvV (i : I) : v i = V i := rfl
        simpa only [levelPair, hp, hvV, mul_comm] using hlev
      have hlevX : levelPair ν x₀ X = 0 := by
        unfold levelPair
        rw [rhoCov_shift hν hreg (-x 0)]
        simp only [X, Pi.smul_apply, smul_eq_mul]
        have he : (∑ i, rhoCov ν x i * (s * V i)) = s * levelPair ν x V := by
          unfold levelPair
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [he, hlevV, mul_zero]
      have hqX : form (g x₀) X X = 0 := by
        rw [hgx₀]
        have hqV : form (g x) V V = 0 := hq
        unfold form at hqV ⊢
        simp only [X, Pi.smul_apply, smul_eq_mul]
        have he : (∑ i, ∑ j, g x i j * (s * V i) * (s * V j)) =
            s ^ 2 * ∑ i, ∑ j, g x i j * V i * V j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [he, hqV, mul_zero]
      have heX : form (g x₀) (e 0) X = 0 := by
        rw [hgx₀]
        have hb0 : coords (basisVec5 0) = e 0 := by
          ext i
          simpa [e, TruthMines.Results.MyersPerryRigidity.e] using congrFun (coords_basis 0) i
        have htV : form (g x) V (e 0) = 0 := by
          rw [← hb0]
          exact ht
        have hsym (i j : I) : g x j i = g x i j := congrFun (congrFun (h.symmetric x hu) i) j
        unfold form at htV ⊢
        simp only [X, Pi.smul_apply, smul_eq_mul]
        have he : (∑ i, ∑ j, g x i j * e 0 i * (s * V j)) =
            s * ∑ j, ∑ i, g x j i * V j * e 0 i := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsym i j]
          ring
        rw [he, htV, mul_zero]
      have htx₀ : 0 ≤ g x₀ 0 0 := by rwa [hgx₀]
      have hsign := hCS g U h (close_mono ((min_le_right _ _).trans (min_le_left _ _)) hc)
        hf x₀ X hx₀_mem hx₀_rho hXnorm hlevX hqX heX htx₀
      rw [scalarHessian_shift hν h hu hreg (-x 0)] at hsign
      have hH : (∑ i : I, ∑ j : I, v i * v j * Hess (g ∘ coords) (RingOptics.level ν) y i j) =
          form (scalarHessian g (rho ν) x) V V := by
        have hvV (i : I) : v i = V i := rfl
        simp only [hess_level_eq, form, hvV, x]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hscale : form (scalarHessian g (rho ν) x) X X =
          s ^ 2 * form (scalarHessian g (rho ν) x) V V := by
        unfold form
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [X, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hscale] at hsign
      rw [hH]
      exact neg_of_mul_neg_right hsign (sq_nonneg s)

end TruthMines.Results.BlackRingRigidity
