module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.ExteriorBasicsPre
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Circularity
public import TruthMines.Core.AlgebraicTopology.CoveringClassification.SubgroupCovering
public import TruthMines.Core.AlgebraicTopology.SeifertVanKampen.SphereSimplyConnected
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Cover of the Domain of Outer Communications and Global Hyperbolicity

Constructs the smooth universal covering spacetime `UnivCov S` of `S.exterior` modeled on
`OrbitSpace.Model5 = EuclideanSpace ℝ (Fin 5)` and proves:
1. `endDomain R` (`0 ≤ R`), `S.endRegion`, and `extEndSet S ⊆ S.exterior` are simply connected.
2. `S.exterior` is path-connected, locally path-connected, and semilocally simply connected,
   with every point joined from and to `S.endRegion` by piecewise smooth future-timelike curves
   contained inside `S.exterior`.
3. `UnivCov S := UniversalCover S.exterior (baseExtPt S)` carries a Hausdorff `C^∞` manifold
   structure modeled on `OrbitSpace.Model5`, smooth covering projection `covProjM S : UnivCov S → S.M`
   with local smooth inverses, pulled-back vacuum Lorentzian metric `gCov S`, time orientation
   `timeOrientCov S`, lifted stationary flow `stationFlowCov S`, and disjoint `stationFlowCov`-invariant
   asymptotic end sheets `endSheet S q` diffeomorphic to `endDomain S.R_end`.
4. `(UnivCov S, gCov S, timeOrientCov S)` is globally hyperbolic (`StronglyCausal` and compact
   causal diamonds) and vacuum (`(gCov S).IsVacuum`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Function Metric Set Topology
open scoped Classical ContDiff Manifold ENNReal

open TruthMines.Core.AlgebraicTopology.CoveringClassification
open TruthMines.Core.AlgebraicTopology.SeifertVanKampen
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 1: Simple Connectedness of `endDomain R` and `S.endRegion` -/

/-- Canonical continuous linear equivalence `Coord5 ≃L[ℝ] OrbitSpace.Model5`. -/
def coord5ToEuc5 : Coord5 ≃L[ℝ] OrbitSpace.Model5 :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm

/-- Spatial slice vector `(x₁, x₂, x₃, x₄) ∈ Vec4` of `x : Coord5`. -/
def spatialVec4 (x : Coord5) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x 1, x 2, x 3, x 4]

theorem continuous_spatialVec4 : Continuous spatialVec4 := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i <;> exact continuous_apply _

theorem norm_spatialVec4 (x : Coord5) : ‖spatialVec4 x‖ = spatialRadius x := by
  have hsq : ‖spatialVec4 x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [spatialVec4, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold spatialRadius
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem continuous_spatialRadius : Continuous spatialRadius := by
  have h : spatialRadius = fun x => ‖spatialVec4 x‖ := funext fun x => (norm_spatialVec4 x).symm
  rw [h]
  exact continuous_norm.comp continuous_spatialVec4

theorem isOpen_endDomain (R : ℝ) : IsOpen (endDomain R) :=
  isOpen_lt continuous_const continuous_spatialRadius

/-- Polar homeomorphism `endDomain R ≃ₜ (ℝ × Set.Ioi R) × S3` for `0 ≤ R`. -/
def endDomainHomeo (R : ℝ) (hR : 0 ≤ R) : endDomain R ≃ₜ (ℝ × Set.Ioi R) × S3 where
  toFun x :=
    let r := spatialRadius x.1
    have hr : 0 < r := lt_of_le_of_lt hR x.2
    ((x.1 0, ⟨r, x.2⟩),
     ⟨r⁻¹ • spatialVec4 x.1, by
       rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
         norm_spatialVec4, inv_mul_cancel₀ hr.ne']⟩)
  invFun p :=
    let t := p.1.1
    let r := p.1.2.1
    let u_sph := p.2.1
    ⟨![t, r * u_sph 0, r * u_sph 1, r * u_sph 2, r * u_sph 3], by
      have hr : R < r := p.1.2.2
      have hr0 : 0 < r := lt_of_le_of_lt hR hr
      have hu : ‖u_sph‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
      have husq : u_sph 0 ^ 2 + u_sph 1 ^ 2 + u_sph 2 ^ 2 + u_sph 3 ^ 2 = 1 := by
        have h1 := EuclideanSpace.norm_sq_eq u_sph
        rw [hu, one_pow] at h1
        simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
      change R < spatialRadius ![t, r * u_sph 0, r * u_sph 1, r * u_sph 2, r * u_sph 3]
      unfold spatialRadius
      simp only [Matrix.cons_val_one, Matrix.cons_val]
      have hrad : (r * u_sph 0) ^ 2 + (r * u_sph 1) ^ 2 + (r * u_sph 2) ^ 2 + (r * u_sph 3) ^ 2 = r ^ 2 := by
        calc (r * u_sph 0) ^ 2 + (r * u_sph 1) ^ 2 + (r * u_sph 2) ^ 2 + (r * u_sph 3) ^ 2
            = r ^ 2 * (u_sph 0 ^ 2 + u_sph 1 ^ 2 + u_sph 2 ^ 2 + u_sph 3 ^ 2) := by ring
          _ = r ^ 2 := by rw [husq, mul_one]
      rw [hrad, Real.sqrt_sq hr0.le]
      exact hr⟩
  left_inv x := by
    have hr : 0 < spatialRadius x.1 := lt_of_le_of_lt hR x.2
    apply Subtype.ext
    ext i
    fin_cases i <;>
      simp [spatialVec4, mul_inv_cancel_left₀ hr.ne']
  right_inv p := by
    rcases p with ⟨⟨t, ⟨r, hr⟩⟩, ⟨u_sph, hu⟩⟩
    have hr0 : 0 < r := lt_of_le_of_lt hR hr
    have hu1 : ‖u_sph‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have husq : u_sph 0 ^ 2 + u_sph 1 ^ 2 + u_sph 2 ^ 2 + u_sph 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq u_sph
      rw [hu1, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    have hrad : spatialRadius ![t, r * u_sph 0, r * u_sph 1, r * u_sph 2, r * u_sph 3] = r := by
      unfold spatialRadius
      simp only [Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (r * u_sph 0) ^ 2 + (r * u_sph 1) ^ 2 + (r * u_sph 2) ^ 2 + (r * u_sph 3) ^ 2 = r ^ 2 := by
        calc (r * u_sph 0) ^ 2 + (r * u_sph 1) ^ 2 + (r * u_sph 2) ^ 2 + (r * u_sph 3) ^ 2
            = r ^ 2 * (u_sph 0 ^ 2 + u_sph 1 ^ 2 + u_sph 2 ^ 2 + u_sph 3 ^ 2) := by ring
          _ = r ^ 2 := by rw [husq, mul_one]
      rw [h1, Real.sqrt_sq hr0.le]
    refine Prod.ext (Prod.ext rfl (Subtype.ext hrad)) (Subtype.ext ?_)
    ext j
    change (spatialRadius ![t, r * u_sph 0, r * u_sph 1, r * u_sph 2, r * u_sph 3])⁻¹ *
      (spatialVec4 ![t, r * u_sph 0, r * u_sph 1, r * u_sph 2, r * u_sph 3] j) = u_sph j
    rw [hrad]
    fin_cases j <;> simp [spatialVec4, inv_mul_cancel_left₀ hr0.ne']
  continuous_toFun := by
    have hr_cont : Continuous (fun x : endDomain R => spatialRadius x.1) :=
      continuous_spatialRadius.comp continuous_subtype_val
    have hr_ne : ∀ x : endDomain R, spatialRadius x.1 ≠ 0 :=
      fun x => (lt_of_le_of_lt hR x.2).ne'
    refine Continuous.prodMk
      (((continuous_apply 0).comp continuous_subtype_val).prodMk (hr_cont.subtype_mk _))
      (Continuous.subtype_mk ((hr_cont.inv₀ hr_ne).smul
        (continuous_spatialVec4.comp continuous_subtype_val)) _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have ht : Continuous (fun p : (ℝ × Set.Ioi R) × S3 => p.1.1) :=
      continuous_fst.comp continuous_fst
    have hr : Continuous (fun p : (ℝ × Set.Ioi R) × S3 => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hu : ∀ j : Fin 4, Continuous (fun p : (ℝ × Set.Ioi R) × S3 => p.2.1 j) :=
      fun j => (EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i
    · exact ht
    · exact hr.mul (hu 0)
    · exact hr.mul (hu 1)
    · exact hr.mul (hu 2)
    · exact hr.mul (hu 3)

/-- `endDomain R` (`0 ≤ R`) is simply connected (`≃ₜ ℝ × (R, ∞) × S³ ≃ₕ S³`). -/
theorem endDomain_simplyConnected (R : ℝ) (hR : 0 ≤ R) :
    SimplyConnectedSpace (endDomain R) := by
  have : SimplyConnectedSpace S3 := simplyConnectedSpace_unitSphere_euclidean 1
  let r₀ : Set.Ioi R := ⟨R + 1, by change R < R + 1; linarith⟩
  let heqS3 : ContinuousMap.HomotopyEquiv ((ℝ × Set.Ioi R) × S3) S3 :=
    { toFun := ⟨Prod.snd, continuous_snd⟩
      invFun := ⟨fun u_sph => ((0, r₀), u_sph), continuous_const.prodMk continuous_id⟩
      left_inv := ⟨{
        toFun := fun sp =>
          ((((sp.1 : ℝ) * sp.2.1.1,
            ⟨(sp.1 : ℝ) * sp.2.1.2.1 + (1 - (sp.1 : ℝ)) * (R + 1), by
              have hs0 : 0 ≤ (sp.1 : ℝ) := sp.1.2.1
              have hs1 : (sp.1 : ℝ) ≤ 1 := sp.1.2.2
              have hr : R < sp.2.1.2.1 := sp.2.1.2.2
              change R < (sp.1 : ℝ) * sp.2.1.2.1 + (1 - (sp.1 : ℝ)) * (R + 1)
              rcases eq_or_lt_of_le hs0 with h0 | h0
              · rw [← h0]; linarith
              · nlinarith⟩),
           sp.2.2))
        continuous_toFun := by
          have hs : Continuous (fun sp : unitInterval × ((ℝ × Set.Ioi R) × S3) => (sp.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have ht : Continuous (fun sp : unitInterval × ((ℝ × Set.Ioi R) × S3) => sp.2.1.1) :=
            continuous_fst.comp (continuous_fst.comp continuous_snd)
          have hr : Continuous (fun sp : unitInterval × ((ℝ × Set.Ioi R) × S3) => sp.2.1.2.1) :=
            continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
          have hu : Continuous (fun sp : unitInterval × ((ℝ × Set.Ioi R) × S3) => sp.2.2) :=
            continuous_snd.comp continuous_snd
          exact ((hs.mul ht).prodMk
            (((hs.mul hr).add ((continuous_const.sub hs).mul continuous_const)).subtype_mk _)).prodMk hu
        map_zero_left := fun p => by
          rcases p with ⟨⟨t, ⟨r, hr⟩⟩, u_sph⟩
          simp [r₀]
        map_one_left := fun p => by
          rcases p with ⟨⟨t, ⟨r, hr⟩⟩, u_sph⟩
          simp }⟩
      right_inv := ContinuousMap.Homotopic.refl _ }
  have : SimplyConnectedSpace ((ℝ × Set.Ioi R) × S3) := heqS3.simplyConnectedSpace
  exact (endDomainHomeo R hR).toHomotopyEquiv.simplyConnectedSpace

/-- Homeomorphism `endDomain S.R_end ≃ₜ S.endRegion` induced by `S.endChart`. -/
def endRegionHomeo (S : SmoothVacuumBlackHoleExterior) :
    endDomain S.R_end ≃ₜ S.endRegion where
  toFun x := ⟨S.endChart x.1, x.1, x.2, rfl⟩
  invFun p := ⟨S.endChartInv p.1, by
    rcases p.2 with ⟨x, hx, hxp⟩
    rw [← hxp, S.endChart_left_inv x hx]
    exact hx⟩
  left_inv x := Subtype.ext (S.endChart_left_inv x.1 x.2)
  right_inv p := Subtype.ext (S.endChart_right_inv p.1 p.2)
  continuous_toFun :=
    (S.endChart_smooth.continuousOn.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  continuous_invFun :=
    (S.endChartInv_smooth.continuousOn.comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _

theorem endRegion_simplyConnected (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace S.endRegion := by
  have : SimplyConnectedSpace (endDomain S.R_end) :=
    endDomain_simplyConnected S.R_end S.R_end_pos.le
  exact (endRegionHomeo S).symm.toHomotopyEquiv.simplyConnectedSpace

/-- Reference coordinate in `endDomain S.R_end`. -/
def baseEndCoord (S : SmoothVacuumBlackHoleExterior) : Coord5 :=
  ![0, S.R_end + 1, 0, 0, 0]

theorem baseEndCoord_mem (S : SmoothVacuumBlackHoleExterior) :
    baseEndCoord S ∈ endDomain S.R_end := by
  change S.R_end < spatialRadius (baseEndCoord S)
  unfold spatialRadius baseEndCoord
  simp only [Matrix.cons_val_one, Matrix.cons_val]
  have hpos : 0 < S.R_end + 1 := by linarith [S.R_end_pos]
  have hsq : (S.R_end + 1) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = (S.R_end + 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hpos.le]
  linarith

/-- Distinguished basepoint in `S.exterior` lying inside `S.endRegion`. -/
def baseExtPt (S : SmoothVacuumBlackHoleExterior) : S.exterior :=
  ⟨S.endChart (baseEndCoord S),
   endRegion_subset_exterior S ⟨baseEndCoord S, baseEndCoord_mem S, rfl⟩⟩

/-- The open subset of `S.exterior` corresponding to `S.endRegion`. -/
abbrev extEndSet (S : SmoothVacuumBlackHoleExterior) : Set S.exterior :=
  {x : S.exterior | x.1 ∈ S.endRegion}

theorem baseExtPt_mem_extEndSet (S : SmoothVacuumBlackHoleExterior) :
    baseExtPt S ∈ extEndSet S :=
  ⟨baseEndCoord S, baseEndCoord_mem S, rfl⟩

theorem isOpen_extEndSet (S : SmoothVacuumBlackHoleExterior) :
    IsOpen (extEndSet S) :=
  S.endChart_open.preimage continuous_subtype_val

/-- Homeomorphism `extEndSet S ≃ₜ S.endRegion`. -/
def extEndSetHomeo (S : SmoothVacuumBlackHoleExterior) :
    extEndSet S ≃ₜ S.endRegion where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, endRegion_subset_exterior S y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem extEndSet_simplyConnected (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace (extEndSet S) := by
  have := endRegion_simplyConnected S
  exact (extEndSetHomeo S).toHomotopyEquiv.simplyConnectedSpace

theorem isElementaryOpen_extEndSet (S : SmoothVacuumBlackHoleExterior) :
    IsElementaryOpen (extEndSet S) := by
  have : SimplyConnectedSpace (extEndSet S) := extEndSet_simplyConnected S
  refine ⟨isOpen_extEndSet S, ?_, fun {y z} γ₁ γ₂ h₁ h₂ => ?_⟩
  · refine ⟨baseExtPt S, baseExtPt_mem_extEndSet S, fun x hx => ?_⟩
    obtain ⟨p⟩ := PathConnectedSpace.joined (⟨baseExtPt S, baseExtPt_mem_extEndSet S⟩ : extEndSet S)
      ⟨x, hx⟩
    exact ⟨p.map continuous_subtype_val, fun t => (p t).2⟩
  · have hy : y ∈ extEndSet S := h₁ ⟨0, γ₁.source⟩
    have hz : z ∈ extEndSet S := h₁ ⟨1, γ₁.target⟩
    let p₁ : Path (⟨y, hy⟩ : extEndSet S) ⟨z, hz⟩ :=
      { toFun := fun t => ⟨γ₁ t, h₁ ⟨t, rfl⟩⟩
        continuous_toFun := γ₁.continuous.subtype_mk _
        source' := Subtype.ext γ₁.source
        target' := Subtype.ext γ₁.target }
    let p₂ : Path (⟨y, hy⟩ : extEndSet S) ⟨z, hz⟩ :=
      { toFun := fun t => ⟨γ₂ t, h₂ ⟨t, rfl⟩⟩
        continuous_toFun := γ₂.continuous.subtype_mk _
        source' := Subtype.ext γ₂.source
        target' := Subtype.ext γ₂.target }
    have hhom := SimplyConnectedSpace.paths_homotopic p₁ p₂
    exact hhom.map ⟨Subtype.val, continuous_subtype_val⟩

/-! ## Section 2: Path-Connectedness and Local Topology of `S.exterior` -/

/-- Witnessed finite chain of future-timelike smooth curve pieces whose images lie in `U`. -/
inductive TimelikeChainWithin {M : Type*} [TopologicalSpace M] [ChartedSpace Coord5 M]
    [IsManifold 𝓘(ℝ, Coord5) ∞ M] {g : LorentzianMetric 𝓘(ℝ, Coord5) M}
    (T : TimeOrientation g) (U : Set M) : M → M → Type _
  | single {p q : M} (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p q)
      (tl : c.IsFutureTimelike T)
      (inside : MapsTo c.curve (Icc c.start c.finish) U) : TimelikeChainWithin T U p q
  | snoc {p q r : M} (prev : TimelikeChainWithin T U p q)
      (c : SmoothCurvePiece 𝓘(ℝ, Coord5) q r)
      (tl : c.IsFutureTimelike T)
      (inside : MapsTo c.curve (Icc c.start c.finish) U) : TimelikeChainWithin T U p r

/-- Any chronological relation `T.Chronological p q` between `p, q ∈ S.exterior` has all
intermediate curve points inside `S.exterior`, hence lifts to `TimelikeChainWithin S.exterior`. -/
theorem exists_timelikeChainWithin_exterior (S : SmoothVacuumBlackHoleExterior)
    {p q : S.M} (hp : p ∈ S.exterior) (hq : q ∈ S.exterior)
    (h : S.timeOrient.Chronological p q) :
    Nonempty (TimelikeChainWithin S.timeOrient S.exterior p q) := by
  -- Prove for general `p, q` assuming `p ∈ I⁺(endRegion)` and `q ∈ I⁻(endRegion)`
  have hgen : ∀ {x y : S.M}, S.timeOrient.Chronological x y →
      x ∈ S.timeOrient.chronologicalFuture S.endRegion →
      y ∈ S.timeOrient.chronologicalPast S.endRegion →
      Nonempty (TimelikeChainWithin S.timeOrient S.exterior x y) := by
    intro x y hxy
    induction hxy with
    | single hpiece =>
      intro hxF hyP
      rcases hpiece with ⟨c, htl⟩
      rcases hxF with ⟨a₀, ha₀, ha₀x⟩
      rcases hyP with ⟨b₀, hb₀, hyb₀⟩
      refine ⟨TimelikeChainWithin.single c htl fun t ht => ?_⟩
      have hbtw := c.causal_between htl.isFutureCausal ht
      exact ⟨⟨b₀, hb₀, hbtw.2.trans_chronological hyb₀⟩,
             ⟨a₀, ha₀, ha₀x.trans_causal hbtw.1⟩⟩
    | tail hxy hyz ih =>
      intro hxF hzP
      rcases hzP with ⟨b₀, hb₀, hzb₀⟩
      have hyP : _ ∈ S.timeOrient.chronologicalPast S.endRegion :=
        ⟨b₀, hb₀, hyz.chronological.trans hzb₀⟩
      obtain ⟨P⟩ := ih hxF hyP
      rcases hyz with ⟨c, htl⟩
      refine ⟨TimelikeChainWithin.snoc P c htl fun t ht => ?_⟩
      rcases hxF with ⟨a₀, ha₀, ha₀x⟩
      have hbtw := c.causal_between htl.isFutureCausal ht
      exact ⟨⟨b₀, hb₀, hbtw.2.trans_chronological hzb₀⟩,
             ⟨a₀, ha₀, (ha₀x.trans hxy).trans_causal hbtw.1⟩⟩
  exact hgen h hp.2 hq.1

/-- Convert a `SmoothCurvePiece` staying inside `S.exterior` into a continuous `Path` in `S.exterior`. -/
def pathOfExteriorPiece (S : SmoothVacuumBlackHoleExterior) {p q : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p q)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (hp : p ∈ S.exterior) (hq : q ∈ S.exterior) :
    Path (⟨p, hp⟩ : S.exterior) ⟨q, hq⟩ where
  toFun s :=
    let t := (1 - (s : ℝ)) * c.start + (s : ℝ) * c.finish
    have ht : t ∈ Icc c.start c.finish :=
      ⟨by nlinarith [s.2.1, s.2.2, c.ordered.le],
       by nlinarith [s.2.1, s.2.2, c.ordered.le]⟩
    ⟨c.curve t, hsub ht⟩
  continuous_toFun := by
    let lin : unitInterval → Icc c.start c.finish := fun s =>
      ⟨(1 - (s : ℝ)) * c.start + (s : ℝ) * c.finish,
       ⟨by nlinarith [s.2.1, s.2.2, c.ordered.le],
        by nlinarith [s.2.1, s.2.2, c.ordered.le]⟩⟩
    have hlin : Continuous lin :=
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _
    have hc_on : ContinuousOn c.curve (Icc c.start c.finish) :=
      fun t ht => (c.smooth t ht).continuousAt.continuousWithinAt
    exact ((hc_on.comp_continuous (continuous_subtype_val.comp hlin)
      fun s => (lin s).2)).subtype_mk _
  source' := Subtype.ext (by simp [c.start_eq])
  target' := Subtype.ext (by simp [c.finish_eq])

theorem timelikeChainWithin_joined (S : SmoothVacuumBlackHoleExterior) {p q : S.M}
    (P : TimelikeChainWithin S.timeOrient S.exterior p q) :
    ∃ (hp : p ∈ S.exterior) (hq : q ∈ S.exterior), Joined (⟨p, hp⟩ : S.exterior) ⟨q, hq⟩ := by
  induction P with
  | single c _ hsub =>
    have hp : _ ∈ S.exterior := c.start_eq ▸ hsub ⟨le_rfl, c.ordered.le⟩
    have hq : _ ∈ S.exterior := c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩
    exact ⟨hp, hq, ⟨pathOfExteriorPiece S c hsub hp hq⟩⟩
  | snoc prev c _ hsub ih =>
    obtain ⟨hp, hq, hJ⟩ := ih
    have hr : _ ∈ S.exterior := c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩
    exact ⟨hp, hr, hJ.trans ⟨pathOfExteriorPiece S c hsub hq hr⟩⟩

instance instPathConnectedSpaceExterior (S : SmoothVacuumBlackHoleExterior) :
    PathConnectedSpace S.exterior := by
  have : SimplyConnectedSpace (extEndSet S) := extEndSet_simplyConnected S
  refine ⟨⟨baseExtPt S⟩, fun x y => ?_⟩
  have hjoin0 : ∀ z : S.exterior, Joined (baseExtPt S) z := by
    intro z
    rcases z.2.2 with ⟨a, ha, haz⟩
    have ha_ext : a ∈ S.exterior := endRegion_subset_exterior S ha
    obtain ⟨P⟩ := exists_timelikeChainWithin_exterior S ha_ext z.2 haz
    obtain ⟨_, _, hJaz⟩ := timelikeChainWithin_joined S P
    obtain ⟨p0⟩ := PathConnectedSpace.joined
      (⟨baseExtPt S, baseExtPt_mem_extEndSet S⟩ : extEndSet S) ⟨⟨a, ha_ext⟩, ha⟩
    have hJ0a : Joined (baseExtPt S) ⟨a, ha_ext⟩ := ⟨p0.map continuous_subtype_val⟩
    exact hJ0a.trans hJaz
  exact (hjoin0 x).symm.trans (hjoin0 y)

/-- Open Euclidean ball neighborhood in `S.exterior` around `x` inside an open set `W ⊆ S.exterior`,
together with its explicit homeomorphism onto `Metric.ball z₀ r ⊆ OrbitSpace.Model5`. -/
theorem exists_chartBall_in_exterior (S : SmoothVacuumBlackHoleExterior)
    (x : S.exterior) {W : Set S.exterior} (hWo : IsOpen W) (hxW : x ∈ W) :
    let c := chartAt Coord5 x.1
    let z₀ := coord5ToEuc5 (c x.1)
    ∃ r > 0,
      let B := Metric.ball z₀ r
      let U : Set S.exterior := {y : S.exterior | y.1 ∈ c.source ∧ coord5ToEuc5 (c y.1) ∈ B}
      (∀ z ∈ B, c.symm (coord5ToEuc5.symm z) ∈ S.exterior ∧ coord5ToEuc5.symm z ∈ c.target) ∧
      U ⊆ W ∧
      IsElementaryOpen U ∧
      x ∈ U := by
  intro c z₀
  obtain ⟨WM, hWM_open, rfl⟩ := isOpen_induced_iff.mp hWo
  have hxc : x.1 ∈ c.source := mem_chart_source Coord5 x.1
  have hxWM : x.1 ∈ WM := hxW
  let Tgt : Set OrbitSpace.Model5 :=
    coord5ToEuc5.symm ⁻¹' (c.target ∩ c.symm ⁻¹' (S.exterior ∩ WM))
  have hTgt_open : IsOpen Tgt :=
    (c.continuousOn_invFun.isOpen_inter_preimage c.open_target
      ((isOpen_exterior S).inter hWM_open)).preimage coord5ToEuc5.symm.continuous
  have hz₀_mem : z₀ ∈ Tgt := by
    change coord5ToEuc5.symm (coord5ToEuc5 (c x.1)) ∈ c.target ∩ c.symm ⁻¹' (S.exterior ∩ WM)
    rw [coord5ToEuc5.symm_apply_apply]
    refine ⟨c.map_source hxc, ?_⟩
    show c.symm (c x.1) ∈ S.exterior ∩ WM
    rw [c.left_inv hxc]; exact ⟨x.2, hxWM⟩
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp hTgt_open z₀ hz₀_mem
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzt := hBr hz
    exact ⟨hzt.2.1, hzt.1⟩
  · intro y hy
    have hyt := hBr hy.2
    have hyeq : c.symm (coord5ToEuc5.symm (coord5ToEuc5 (c y.1))) = y.1 := by
      rw [coord5ToEuc5.symm_apply_apply]; exact c.left_inv hy.1
    change y.1 ∈ WM
    rw [← hyeq]
    exact hyt.2.2
  · let B := Metric.ball z₀ r
    let U : Set S.exterior := {y : S.exterior | y.1 ∈ c.source ∧ coord5ToEuc5 (c y.1) ∈ B}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {p : S.M | p ∈ c.source ∧ coord5ToEuc5 (c p) ∈ B} :=
        c.continuousOn.isOpen_inter_preimage c.open_source
          (Metric.isOpen_ball.preimage coord5ToEuc5.continuous)
      exact h1.preimage continuous_subtype_val
    let eUB : U ≃ₜ B :=
      { toFun := fun y => ⟨coord5ToEuc5 (c y.1.1), y.2.2⟩
        invFun := fun z =>
          ⟨⟨c.symm (coord5ToEuc5.symm z.1), (hBr z.2).2.1⟩,
           c.map_target (hBr z.2).1,
           by rw [c.right_inv (hBr z.2).1, coord5ToEuc5.apply_symm_apply]; exact z.2⟩
        left_inv := fun y => by
          apply Subtype.ext; apply Subtype.ext
          change c.symm (coord5ToEuc5.symm (coord5ToEuc5 (c y.1.1))) = y.1.1
          rw [coord5ToEuc5.symm_apply_apply]
          exact c.left_inv y.2.1
        right_inv := fun z => by
          apply Subtype.ext
          change coord5ToEuc5 (c (c.symm (coord5ToEuc5.symm z.1))) = z.1
          rw [c.right_inv (hBr z.2).1, coord5ToEuc5.apply_symm_apply]
        continuous_toFun :=
          (coord5ToEuc5.continuous.comp
            (c.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
              fun y => y.2.1)).subtype_mk _
        continuous_invFun :=
          ((c.continuousOn_invFun.comp_continuous
            (coord5ToEuc5.symm.continuous.comp continuous_subtype_val)
            fun z => (hBr z.2).1).subtype_mk _).subtype_mk _ }
    have hB_contr : ContractibleSpace B :=
      (convex_ball z₀ r).contractibleSpace (Metric.nonempty_ball.mpr hr)
    have : SimplyConnectedSpace B := SimplyConnectedSpace.ofContractible B
    have : SimplyConnectedSpace U := eUB.toHomotopyEquiv.simplyConnectedSpace
    refine ⟨hU_open, ?_, fun {y₁ y₂} γ₁ γ₂ h₁ h₂ => ?_⟩
    · refine ⟨x, ⟨hxc, Metric.mem_ball_self hr⟩, fun y hy => ?_⟩
      obtain ⟨p⟩ := PathConnectedSpace.joined (⟨x, ⟨hxc, Metric.mem_ball_self hr⟩⟩ : U) ⟨y, hy⟩
      exact ⟨p.map continuous_subtype_val, fun t => (p t).2⟩
    · have hy₁ : y₁ ∈ U := h₁ ⟨0, γ₁.source⟩
      have hy₂ : y₂ ∈ U := h₁ ⟨1, γ₁.target⟩
      let p₁ : Path (⟨y₁, hy₁⟩ : U) ⟨y₂, hy₂⟩ :=
        { toFun := fun t => ⟨γ₁ t, h₁ ⟨t, rfl⟩⟩
          continuous_toFun := γ₁.continuous.subtype_mk _
          source' := Subtype.ext γ₁.source
          target' := Subtype.ext γ₁.target }
      let p₂ : Path (⟨y₁, hy₁⟩ : U) ⟨y₂, hy₂⟩ :=
        { toFun := fun t => ⟨γ₂ t, h₂ ⟨t, rfl⟩⟩
          continuous_toFun := γ₂.continuous.subtype_mk _
          source' := Subtype.ext γ₂.source
          target' := Subtype.ext γ₂.target }
      exact (SimplyConnectedSpace.paths_homotopic p₁ p₂).map ⟨Subtype.val, continuous_subtype_val⟩
  · exact ⟨hxc, Metric.mem_ball_self hr⟩

instance instLocallyPathConnectedSpaceExterior (S : SmoothVacuumBlackHoleExterior) :
    LocallyPathConnectedSpace S.exterior := by
  refine ⟨fun x => ⟨fun A => ⟨fun hA => ?_, fun ⟨U, ⟨hUn, _⟩, hUA⟩ => Filter.mem_of_superset hUn hUA⟩⟩⟩
  obtain ⟨W, ⟨hxW, hWo⟩, hWA⟩ := (nhds_basis_opens x).mem_iff.mp hA
  obtain ⟨r, _, _, hUW, hUel, hxU⟩ := exists_chartBall_in_exterior S x hWo hxW
  exact ⟨_, ⟨hUel.1.mem_nhds hxU, hUel.2.1⟩, hUW.trans hWA⟩

instance instSemilocallySimplyConnectedSpaceExterior (S : SmoothVacuumBlackHoleExterior) :
    SemilocallySimplyConnectedSpace S.exterior where
  semilocally_simply_connected x := by
    obtain ⟨r, _, _, _, hUel, hxU⟩ := exists_chartBall_in_exterior S x isOpen_univ (mem_univ x)
    refine ⟨_, hUel.1.mem_nhds hxU, fun γ hγ => ?_⟩
    exact hUel.2.2 γ (Path.refl x) hγ (by rintro _ ⟨t, rfl⟩; exact hxU)

/-! ## Section 3: Smooth Manifold Structure on `UnivCov S` -/

/-- The universal covering space of `S.exterior` based at `baseExtPt S`. -/
abbrev UnivCov (S : SmoothVacuumBlackHoleExterior) : Type :=
  UniversalCover S.exterior (baseExtPt S)

/-- Distinguished basepoint in `UnivCov S`. -/
abbrev covBase (S : SmoothVacuumBlackHoleExterior) : UnivCov S :=
  SubgroupCover.basepoint S.exterior (baseExtPt S) ⊥

/-- Covering projection `UnivCov S → S.exterior`. -/
abbrev covProj (S : SmoothVacuumBlackHoleExterior) : UnivCov S → S.exterior :=
  SubgroupCover.proj S.exterior (baseExtPt S) ⊥

/-- Ambient spacetime projection `UnivCov S → S.M`. -/
abbrev covProjM (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) : S.M :=
  (covProj S q).1

theorem covProjM_mem_exterior (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    covProjM S q ∈ S.exterior :=
  (covProj S q).2

theorem continuous_covProj (S : SmoothVacuumBlackHoleExterior) :
    Continuous (covProj S) :=
  SubgroupCover.continuous_proj (X := S.exterior) (x₀ := baseExtPt S) (H := ⊥)

theorem continuous_covProjM (S : SmoothVacuumBlackHoleExterior) :
    Continuous (covProjM S) :=
  continuous_subtype_val.comp (continuous_covProj S)

theorem isCoveringMap_covProj (S : SmoothVacuumBlackHoleExterior) :
    IsCoveringMap (covProj S) :=
  SubgroupCover.isCoveringMap_proj (X := S.exterior) (x₀ := baseExtPt S) (H := ⊥)

/-- Continuous local section `U → UnivCov S` onto `SubgroupCover.basicOpen U q` for any
elementary open `U ⊆ S.exterior` with `covProj S q ∈ U`. -/
def sectionBasicOpen (S : SmoothVacuumBlackHoleExterior)
    {U : Set S.exterior} (hU : IsElementaryOpen U)
    {q : UnivCov S} (hq : covProj S q ∈ U) (y : U) : UnivCov S :=
  (SubgroupCover.exists_mem_basicOpen_proj_eq hU hq y.2).choose

theorem sectionBasicOpen_mem (S : SmoothVacuumBlackHoleExterior)
    {U : Set S.exterior} (hU : IsElementaryOpen U)
    {q : UnivCov S} (hq : covProj S q ∈ U) (y : U) :
    sectionBasicOpen S hU hq y ∈ SubgroupCover.basicOpen U q :=
  (SubgroupCover.exists_mem_basicOpen_proj_eq hU hq y.2).choose_spec.1.1

theorem covProj_sectionBasicOpen (S : SmoothVacuumBlackHoleExterior)
    {U : Set S.exterior} (hU : IsElementaryOpen U)
    {q : UnivCov S} (hq : covProj S q ∈ U) (y : U) :
    covProj S (sectionBasicOpen S hU hq y) = y.1 :=
  (SubgroupCover.exists_mem_basicOpen_proj_eq hU hq y.2).choose_spec.1.2

theorem sectionBasicOpen_covProj (S : SmoothVacuumBlackHoleExterior)
    {U : Set S.exterior} (hU : IsElementaryOpen U)
    {q w : UnivCov S} (hq : covProj S q ∈ U) (hw : w ∈ SubgroupCover.basicOpen U q) :
    sectionBasicOpen S hU hq ⟨covProj S w, SubgroupCover.proj_mem_of_mem_basicOpen hw⟩ = w :=
  ((SubgroupCover.exists_mem_basicOpen_proj_eq hU hq
    (SubgroupCover.proj_mem_of_mem_basicOpen hw)).choose_spec.2 w ⟨hw, rfl⟩).symm

theorem continuous_sectionBasicOpen (S : SmoothVacuumBlackHoleExterior)
    {U : Set S.exterior} (hU : IsElementaryOpen U)
    {q : UnivCov S} (hq : covProj S q ∈ U) :
    Continuous (sectionBasicOpen S hU hq) := by
  let f := sectionBasicOpen S hU hq
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt,
    ((SubgroupCover.isTopologicalBasis_basisSets
      (X := S.exterior) (x₀ := baseExtPt S) (H := ⊥)).nhds_hasBasis).tendsto_right_iff]
  rintro _ ⟨⟨W, q₁, hWel, -, rfl⟩, hfW⟩
  have hyW : y.1 ∈ U ∩ W := ⟨y.2, covProj_sectionBasicOpen S hU hq y ▸
    SubgroupCover.proj_mem_of_mem_basicOpen hfW⟩
  obtain ⟨V, ⟨hVopen, hyV, hVpc⟩, hVsub⟩ :=
    (isOpen_isPathConnected_basis y.1).mem_iff.mp ((hU.1.inter hWel.1).mem_nhds hyW)
  have hVel : IsElementaryOpen V :=
    hU.mono_open_pathConnected (hVsub.trans Set.inter_subset_left) hVopen hVpc
  refine Filter.mem_of_superset ((hVopen.preimage continuous_subtype_val).mem_nhds hyV) ?_
  intro z hzV
  obtain ⟨q', ⟨hq'V, hq'proj⟩, -⟩ :=
    SubgroupCover.exists_mem_basicOpen_proj_eq hVel (covProj_sectionBasicOpen S hU hq y ▸ hyV) hzV
  have hq'U : q' ∈ SubgroupCover.basicOpen U q := by
    rw [← SubgroupCover.basicOpen_eq_of_mem (sectionBasicOpen_mem S hU hq y)]
    exact SubgroupCover.basicOpen_mono (hVsub.trans Set.inter_subset_left) (f y) hq'V
  have hq'eq : f z = q' :=
    ((SubgroupCover.exists_mem_basicOpen_proj_eq hU hq z.2).choose_spec.2 q' ⟨hq'U, hq'proj⟩).symm
  change f z ∈ SubgroupCover.basicOpen W q₁
  rw [hq'eq, ← SubgroupCover.basicOpen_eq_of_mem hfW]
  exact SubgroupCover.basicOpen_mono (hVsub.trans Set.inter_subset_right) (f y) hq'V

instance instT2SpaceUnivCov (S : SmoothVacuumBlackHoleExterior) :
    T2Space (UnivCov S) := by
  refine ⟨fun q₁ q₂ hne => ?_⟩
  by_cases hp : covProj S q₁ = covProj S q₂
  · obtain ⟨r, _, _, _, hUel, hxU⟩ :=
      exists_chartBall_in_exterior S (covProj S q₁) isOpen_univ (mem_univ _)
    refine ⟨SubgroupCover.basicOpen _ q₁, SubgroupCover.basicOpen _ q₂,
      SubgroupCover.isOpen_basicOpen hUel hxU,
      SubgroupCover.isOpen_basicOpen hUel (hp ▸ hxU),
      SubgroupCover.mem_basicOpen_self hxU,
      SubgroupCover.mem_basicOpen_self (hp ▸ hxU),
      Set.disjoint_left.mpr fun w hw₁ hw₂ => hne ?_⟩
    have hEq : SubgroupCover.basicOpen _ q₁ = SubgroupCover.basicOpen _ q₂ :=
      (SubgroupCover.basicOpen_eq_of_mem hw₁).symm.trans (SubgroupCover.basicOpen_eq_of_mem hw₂)
    exact SubgroupCover.eq_of_mem_basicOpen_of_proj_eq hUel
      (SubgroupCover.mem_basicOpen_self hxU)
      (hEq ▸ SubgroupCover.mem_basicOpen_self (hp ▸ hxU)) hp
  · obtain ⟨O₁, O₂, hO₁, hO₂, hm₁, hm₂, hdisj⟩ := t2_separation hp
    exact ⟨covProj S ⁻¹' O₁, covProj S ⁻¹' O₂,
      hO₁.preimage (continuous_covProj S), hO₂.preimage (continuous_covProj S),
      hm₁, hm₂, hdisj.preimage (covProj S)⟩

/-- Chosen positive Euclidean ball radius at `x : S.exterior` for `chartAt Coord5 x.1`. -/
def extBallRadius (S : SmoothVacuumBlackHoleExterior) (x : S.exterior) : ℝ :=
  (exists_chartBall_in_exterior S x isOpen_univ (mem_univ x)).choose

theorem extBallRadius_pos (S : SmoothVacuumBlackHoleExterior) (x : S.exterior) :
    0 < extBallRadius S x :=
  (exists_chartBall_in_exterior S x isOpen_univ (mem_univ x)).choose_spec.1

/-- Chosen Euclidean target ball in `OrbitSpace.Model5` at `x : S.exterior`. -/
def extBallTarget (S : SmoothVacuumBlackHoleExterior) (x : S.exterior) :
    Set OrbitSpace.Model5 :=
  Metric.ball (coord5ToEuc5 (chartAt Coord5 x.1 x.1)) (extBallRadius S x)

/-- Chosen elementary open chart neighborhood around `x : S.exterior`. -/
def extBallSet (S : SmoothVacuumBlackHoleExterior) (x : S.exterior) : Set S.exterior :=
  {y : S.exterior | y.1 ∈ (chartAt Coord5 x.1).source ∧
    coord5ToEuc5 (chartAt Coord5 x.1 y.1) ∈ extBallTarget S x}

theorem extBall_target_maps (S : SmoothVacuumBlackHoleExterior) (x : S.exterior)
    {z : OrbitSpace.Model5} (hz : z ∈ extBallTarget S x) :
    (chartAt Coord5 x.1).symm (coord5ToEuc5.symm z) ∈ S.exterior ∧
      coord5ToEuc5.symm z ∈ (chartAt Coord5 x.1).target :=
  (exists_chartBall_in_exterior S x isOpen_univ (mem_univ x)).choose_spec.2.1 z hz

theorem isElementaryOpen_extBallSet (S : SmoothVacuumBlackHoleExterior) (x : S.exterior) :
    IsElementaryOpen (extBallSet S x) :=
  (exists_chartBall_in_exterior S x isOpen_univ (mem_univ x)).choose_spec.2.2.2.1

theorem self_mem_extBallSet (S : SmoothVacuumBlackHoleExterior) (x : S.exterior) :
    x ∈ extBallSet S x :=
  (exists_chartBall_in_exterior S x isOpen_univ (mem_univ x)).choose_spec.2.2.2.2

/-- Inverse map on `extBallTarget S (covProj S q)` into `extBallSet S (covProj S q)`. -/
def extBallInv (S : SmoothVacuumBlackHoleExterior) (x : S.exterior)
    (z : extBallTarget S x) : extBallSet S x :=
  have hm := extBall_target_maps S x z.2
  ⟨⟨(chartAt Coord5 x.1).symm (coord5ToEuc5.symm z.1), hm.1⟩,
   (chartAt Coord5 x.1).map_target hm.2,
   by rw [(chartAt Coord5 x.1).right_inv hm.2, coord5ToEuc5.apply_symm_apply]; exact z.2⟩

theorem continuous_extBallInv (S : SmoothVacuumBlackHoleExterior) (x : S.exterior) :
    Continuous (extBallInv S x) :=
  (((chartAt Coord5 x.1).continuousOn_invFun.comp_continuous
    (coord5ToEuc5.symm.continuous.comp continuous_subtype_val)
    fun z => (extBall_target_maps S x z.2).2).subtype_mk _).subtype_mk _

/-- Smooth chart on `UnivCov S` centered at `q : UnivCov S`, mapping
`SubgroupCover.basicOpen (extBallSet S (covProj S q)) q` onto `extBallTarget S (covProj S q)`. -/
def covChart (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    OpenPartialHomeomorph (UnivCov S) OrbitSpace.Model5 where
  toFun w := coord5ToEuc5 (chartAt Coord5 (covProj S q).1 (covProjM S w))
  invFun z :=
    if hz : z ∈ extBallTarget S (covProj S q) then
      sectionBasicOpen S (isElementaryOpen_extBallSet S (covProj S q))
        (self_mem_extBallSet S (covProj S q)) (extBallInv S (covProj S q) ⟨z, hz⟩)
    else q
  source := SubgroupCover.basicOpen (extBallSet S (covProj S q)) q
  target := extBallTarget S (covProj S q)
  map_source' _ hw := (SubgroupCover.proj_mem_of_mem_basicOpen hw).2
  map_target' z hz := by
    simp only [hz, ↓reduceDIte]
    exact sectionBasicOpen_mem S _ _ _
  left_inv' w hw := by
    have hwU : covProj S w ∈ extBallSet S (covProj S q) :=
      SubgroupCover.proj_mem_of_mem_basicOpen hw
    simp only [hwU.2, ↓reduceDIte]
    have hinv_eq : extBallInv S (covProj S q)
        ⟨coord5ToEuc5 (chartAt Coord5 (covProj S q).1 (covProjM S w)), hwU.2⟩ =
        ⟨covProj S w, hwU⟩ := by
      apply Subtype.ext; apply Subtype.ext
      change (chartAt Coord5 (covProj S q).1).symm
        (coord5ToEuc5.symm (coord5ToEuc5 (chartAt Coord5 (covProj S q).1 (covProj S w).1))) =
        (covProj S w).1
      rw [coord5ToEuc5.symm_apply_apply]
      exact (chartAt Coord5 (covProj S q).1).left_inv hwU.1
    rw [hinv_eq]
    exact sectionBasicOpen_covProj S _ _ hw
  right_inv' z hz := by
    simp only [hz, ↓reduceDIte]
    have hm := extBall_target_maps S (covProj S q) hz
    have hp := congrArg Subtype.val (covProj_sectionBasicOpen S
      (isElementaryOpen_extBallSet S (covProj S q))
      (self_mem_extBallSet S (covProj S q)) (extBallInv S (covProj S q) ⟨z, hz⟩))
    change coord5ToEuc5 (chartAt Coord5 (covProj S q).1
      (covProj S (sectionBasicOpen S _ _ (extBallInv S (covProj S q) ⟨z, hz⟩))).1) = z
    rw [hp]
    change coord5ToEuc5 (chartAt Coord5 (covProj S q).1
      ((chartAt Coord5 (covProj S q).1).symm (coord5ToEuc5.symm z))) = z
    rw [(chartAt Coord5 (covProj S q).1).right_inv hm.2, coord5ToEuc5.apply_symm_apply]
  open_source := SubgroupCover.isOpen_basicOpen
    (isElementaryOpen_extBallSet S (covProj S q)) (self_mem_extBallSet S (covProj S q))
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    refine coord5ToEuc5.continuous.comp_continuousOn ?_
    exact (chartAt Coord5 (covProj S q).1).continuousOn.comp (continuous_covProjM S).continuousOn
      fun w hw => (SubgroupCover.proj_mem_of_mem_basicOpen hw).1
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hgB_cont : Continuous
        (sectionBasicOpen S (isElementaryOpen_extBallSet S (covProj S q))
          (self_mem_extBallSet S (covProj S q)) ∘ extBallInv S (covProj S q)) :=
      (continuous_sectionBasicOpen S _ _).comp (continuous_extBallInv S (covProj S q))
    convert hgB_cont using 1
    funext ⟨w, hw⟩
    simp [hw]

instance instChartedSpaceUnivCov (S : SmoothVacuumBlackHoleExterior) :
    ChartedSpace OrbitSpace.Model5 (UnivCov S) where
  atlas := Set.range (covChart S)
  chartAt := covChart S
  mem_chart_source q :=
    SubgroupCover.mem_basicOpen_self (self_mem_extBallSet S (covProj S q))
  chart_mem_atlas q := ⟨q, rfl⟩

theorem chartAt_univCov_eq (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    chartAt OrbitSpace.Model5 q = covChart S q := rfl

instance instIsManifoldUnivCov (S : SmoothVacuumBlackHoleExterior) :
    IsManifold 𝓘(ℝ, OrbitSpace.Model5) ∞ (UnivCov S) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, OrbitSpace.Model5) ∞ (UnivCov S) ?_
  intro e₁ e₂ he₁ he₂
  rcases he₁ with ⟨q₁, rfl⟩
  rcases he₂ with ⟨q₂, rfl⟩
  let c₁ := chartAt Coord5 (covProj S q₁).1
  let c₂ := chartAt Coord5 (covProj S q₂).1
  have hcompat : (c₁.symm.trans c₂) ∈ contDiffGroupoid ∞ 𝓘(ℝ, Coord5) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, Coord5))
      (chart_mem_atlas Coord5 (covProj S q₁).1)
      (chart_mem_atlas Coord5 (covProj S q₂).1)
  have hdiff : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hcompat.1
  let F : OrbitSpace.Model5 → OrbitSpace.Model5 :=
    coord5ToEuc5 ∘ (c₁.symm.trans c₂) ∘ coord5ToEuc5.symm
  have hsrc_sub : ((covChart S q₁).symm.trans (covChart S q₂)).source ⊆
      coord5ToEuc5.symm ⁻¹' (c₁.symm.trans c₂).source := by
    intro z hz
    have hz1 : z ∈ extBallTarget S (covProj S q₁) := hz.1
    have hm1 := extBall_target_maps S (covProj S q₁) hz1
    have hw2 : (covChart S q₁).symm z ∈ SubgroupCover.basicOpen (extBallSet S (covProj S q₂)) q₂ := hz.2
    have hproj1 : covProjM S ((covChart S q₁).symm z) = c₁.symm (coord5ToEuc5.symm z) := by
      change (covProj S (if hz' : z ∈ extBallTarget S (covProj S q₁) then _ else q₁)).1 = _
      simp only [hz1, ↓reduceDIte]
      exact congrArg Subtype.val (covProj_sectionBasicOpen S _ _ _)
    have hw2U := SubgroupCover.proj_mem_of_mem_basicOpen hw2
    refine ⟨hm1.2, ?_⟩
    show c₁.symm (coord5ToEuc5.symm z) ∈ c₂.source
    rw [← hproj1]
    exact hw2U.1
  have hEqOn : EqOn ((covChart S q₁).symm.trans (covChart S q₂)) F
      ((covChart S q₁).symm.trans (covChart S q₂)).source := by
    intro z hz
    have hz1 : z ∈ extBallTarget S (covProj S q₁) := hz.1
    have hproj1 : covProjM S ((covChart S q₁).symm z) = c₁.symm (coord5ToEuc5.symm z) := by
      change (covProj S (if hz' : z ∈ extBallTarget S (covProj S q₁) then _ else q₁)).1 = _
      simp only [hz1, ↓reduceDIte]
      exact congrArg Subtype.val (covProj_sectionBasicOpen S _ _ _)
    change coord5ToEuc5 (c₂ (covProjM S ((covChart S q₁).symm z))) =
      coord5ToEuc5 (c₂ (c₁.symm (coord5ToEuc5.symm z)))
    rw [hproj1]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  exact ((coord5ToEuc5.contDiff.comp_contDiffOn
    (hdiff.comp coord5ToEuc5.symm.contDiff.contDiffOn fun x hx => hx)).mono hsrc_sub).congr hEqOn

theorem covProjM_contMDiff (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) ∞ (covProjM S) := by
  intro q
  rw [contMDiffAt_iff]
  refine ⟨(continuous_covProjM S).continuousAt, ?_⟩
  have heq : (extChartAt 𝓘(ℝ, Coord5) (covProjM S q) ∘ covProjM S ∘
      (extChartAt 𝓘(ℝ, OrbitSpace.Model5) q).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, OrbitSpace.Model5) q q)]
      (coord5ToEuc5.symm : OrbitSpace.Model5 → Coord5) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, OrbitSpace.Model5)) q).mem_nhds
      (mem_extChartAt_target q)] with z hz
    have hzB : z ∈ extBallTarget S (covProj S q) := by
      simpa [extChartAt_target, chartAt_univCov_eq, covChart] using hz
    have hm := extBall_target_maps S (covProj S q) hzB
    have hproj1 : covProjM S ((covChart S q).symm z) =
        (chartAt Coord5 (covProj S q).1).symm (coord5ToEuc5.symm z) := by
      change (covProj S (if hz' : z ∈ extBallTarget S (covProj S q) then _ else q)).1 = _
      simp only [hzB, ↓reduceDIte]
      exact congrArg Subtype.val (covProj_sectionBasicOpen S _ _ _)
    change chartAt Coord5 (covProj S q).1 (covProjM S ((covChart S q).symm z)) =
      coord5ToEuc5.symm z
    rw [hproj1, (chartAt Coord5 (covProj S q).1).right_inv hm.2]
  have hval0 : (extChartAt 𝓘(ℝ, Coord5) (covProjM S q) ∘ covProjM S ∘
      (extChartAt 𝓘(ℝ, OrbitSpace.Model5) q).symm)
      (extChartAt 𝓘(ℝ, OrbitSpace.Model5) q q) =
      coord5ToEuc5.symm (extChartAt 𝓘(ℝ, OrbitSpace.Model5) q q) := heq.self_of_nhds
  exact (coord5ToEuc5.symm.contDiff.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) hval0

/-- Local smooth inverse `S.M → UnivCov S` of `covProjM S` centered at `q₀ : UnivCov S`. -/
def covLocalLift (S : SmoothVacuumBlackHoleExterior) (q₀ : UnivCov S) (p : S.M) : UnivCov S :=
  if p ∈ (chartAt Coord5 (covProjM S q₀)).source ∧
      coord5ToEuc5 (chartAt Coord5 (covProjM S q₀) p) ∈ extBallTarget S (covProj S q₀) then
    (covChart S q₀).symm (coord5ToEuc5 (chartAt Coord5 (covProjM S q₀) p))
  else q₀

theorem covLocalLift_eq_of_mem (S : SmoothVacuumBlackHoleExterior) (q₀ : UnivCov S) {p : S.M}
    (hp : p ∈ (chartAt Coord5 (covProjM S q₀)).source ∧
      coord5ToEuc5 (chartAt Coord5 (covProjM S q₀) p) ∈ extBallTarget S (covProj S q₀)) :
    covLocalLift S q₀ p = (covChart S q₀).symm (coord5ToEuc5 (chartAt Coord5 (covProjM S q₀) p)) := by
  simp only [covLocalLift, hp, and_self, ↓reduceIte]

theorem covLocalLift_self (S : SmoothVacuumBlackHoleExterior) (q₀ : UnivCov S) :
    covLocalLift S q₀ (covProjM S q₀) = q₀ := by
  have hxU := self_mem_extBallSet S (covProj S q₀)
  rw [covLocalLift_eq_of_mem S q₀ ⟨hxU.1, hxU.2⟩]
  exact (covChart S q₀).left_inv (mem_chart_source OrbitSpace.Model5 q₀)

theorem covLocalLift_comp_covProjM_eventuallyEq (S : SmoothVacuumBlackHoleExterior)
    (q₀ : UnivCov S) :
    covLocalLift S q₀ ∘ covProjM S =ᶠ[𝓝 q₀] id := by
  filter_upwards [(covChart S q₀).open_source.mem_nhds
    (mem_chart_source OrbitSpace.Model5 q₀)] with w hw
  have hwU := SubgroupCover.proj_mem_of_mem_basicOpen hw
  change covLocalLift S q₀ (covProjM S w) = w
  rw [covLocalLift_eq_of_mem S q₀ ⟨hwU.1, hwU.2⟩]
  exact (covChart S q₀).left_inv hw

theorem covProjM_comp_covLocalLift_eventuallyEq (S : SmoothVacuumBlackHoleExterior)
    (q₀ : UnivCov S) :
    covProjM S ∘ covLocalLift S q₀ =ᶠ[𝓝 (covProjM S q₀)] id := by
  let c := chartAt Coord5 (covProjM S q₀)
  let O : Set S.M := {p : S.M | p ∈ c.source ∧ coord5ToEuc5 (c p) ∈ extBallTarget S (covProj S q₀)}
  have hOo : IsOpen O :=
    c.continuousOn.isOpen_inter_preimage c.open_source
      (Metric.isOpen_ball.preimage coord5ToEuc5.continuous)
  have hpO : covProjM S q₀ ∈ O := self_mem_extBallSet S (covProj S q₀)
  filter_upwards [hOo.mem_nhds hpO] with p hp
  change covProjM S (covLocalLift S q₀ p) = p
  rw [covLocalLift_eq_of_mem S q₀ hp]
  have hproj1 : covProjM S ((covChart S q₀).symm (coord5ToEuc5 (c p))) =
      c.symm (coord5ToEuc5.symm (coord5ToEuc5 (c p))) := by
    change (covProj S (if hz' : coord5ToEuc5 (c p) ∈ extBallTarget S (covProj S q₀) then _ else q₀)).1 = _
    simp only [hp.2, ↓reduceDIte]
    exact congrArg Subtype.val (covProj_sectionBasicOpen S _ _ _)
  rw [hproj1, coord5ToEuc5.symm_apply_apply, c.left_inv hp.1]

theorem covLocalLift_contMDiffAt (S : SmoothVacuumBlackHoleExterior) (q₀ : UnivCov S) :
    ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞ (covLocalLift S q₀) (covProjM S q₀) := by
  let c := chartAt Coord5 (covProjM S q₀)
  let O : Set S.M := {p : S.M | p ∈ c.source ∧ coord5ToEuc5 (c p) ∈ extBallTarget S (covProj S q₀)}
  have hOo : IsOpen O :=
    c.continuousOn.isOpen_inter_preimage c.open_source
      (Metric.isOpen_ball.preimage coord5ToEuc5.continuous)
  have hpO : covProjM S q₀ ∈ O := self_mem_extBallSet S (covProj S q₀)
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hcontOn : ContinuousOn (covLocalLift S q₀) O := by
      have heq : EqOn (covLocalLift S q₀)
          ((covChart S q₀).symm ∘ coord5ToEuc5 ∘ c) O := fun p hp => covLocalLift_eq_of_mem S q₀ hp
      refine ContinuousOn.congr ?_ heq
      exact (covChart S q₀).continuousOn_invFun.comp
        (coord5ToEuc5.continuous.comp_continuousOn (c.continuousOn.mono fun _ h => h.1))
        fun _ h => h.2
    exact hcontOn.continuousAt (hOo.mem_nhds hpO)
  · have heq : (extChartAt 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀ (covProjM S q₀)) ∘
        covLocalLift S q₀ ∘ (extChartAt 𝓘(ℝ, Coord5) (covProjM S q₀)).symm) =ᶠ[𝓝
        (extChartAt 𝓘(ℝ, Coord5) (covProjM S q₀) (covProjM S q₀))]
        (coord5ToEuc5 : Coord5 → OrbitSpace.Model5) := by
      have hpre : ∀ᶠ y : Coord5 in 𝓝 (c (covProjM S q₀)),
          y ∈ c.target ∧ coord5ToEuc5 y ∈ extBallTarget S (covProj S q₀) :=
        Filter.inter_mem
          (c.open_target.mem_nhds (c.map_source hpO.1))
          (coord5ToEuc5.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hpO.2))
      filter_upwards [hpre] with y hy
      rw [covLocalLift_self]
      have hcy : c.symm y ∈ O :=
        ⟨c.map_target hy.1, by rw [c.right_inv hy.1]; exact hy.2⟩
      change covChart S q₀ (covLocalLift S q₀ (c.symm y)) = coord5ToEuc5 y
      rw [covLocalLift_eq_of_mem S q₀ hcy, c.right_inv hy.1]
      exact (covChart S q₀).right_inv hy.2
    have hval0 := heq.self_of_nhds
    exact (coord5ToEuc5.contDiff.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) hval0

theorem mfderiv_covProjM_comp_covLocalLift (S : SmoothVacuumBlackHoleExterior) (q₀ : UnivCov S) :
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q₀).comp
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q₀)) =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (covProjM S q₀)) := by
  have hev := covProjM_comp_covLocalLift_eventuallyEq S q₀
  have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (covProjM S ∘ covLocalLift S q₀) (covProjM S q₀) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id (covProjM S q₀) := hev.mfderiv_eq
  have hlift0 : covLocalLift S q₀ (covProjM S q₀) = q₀ := covLocalLift_self S q₀
  have hcomp := mfderiv_comp (covProjM S q₀)
    (hlift0.symm ▸ ((covProjM_contMDiff S).mdifferentiable (by simp) q₀))
    ((covLocalLift_contMDiffAt S q₀).mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_id] at h1
  apply ContinuousLinearMap.ext; intro v
  have hv : ((mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S)
      (covLocalLift S q₀ (covProjM S q₀))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q₀) v)) : Coord5) =
      (v : Coord5) := congrArg (fun L => (L v : Coord5)) h1
  have hpt : ∀ {q₁ q₂ : UnivCov S} (_ : q₁ = q₂) (u : OrbitSpace.Model5),
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q₁ u : Coord5) =
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q₂ u : Coord5) := by
    rintro _ _ rfl _; rfl
  change (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q₀
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q₀) v) : Coord5) =
    (v : Coord5)
  exact (hpt hlift0
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q₀) v)).symm.trans hv

theorem mfderiv_covLocalLift_comp_covProjM (S : SmoothVacuumBlackHoleExterior) (q₀ : UnivCov S) :
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q₀)).comp
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q₀) =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₀) := by
  have hev := covLocalLift_comp_covProjM_eventuallyEq S q₀
  have h1 : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5)
      (covLocalLift S q₀ ∘ covProjM S) q₀ =
      mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) id q₀ := hev.mfderiv_eq
  have hcomp := mfderiv_comp q₀
    ((covLocalLift_contMDiffAt S q₀).mdifferentiableAt (by simp))
    ((covProjM_contMDiff S).mdifferentiable (by simp) q₀)
  rw [hcomp, mfderiv_id] at h1
  apply ContinuousLinearMap.ext; intro v
  have hv := congrArg (fun L => L v) h1
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hv

/-- Tangent space continuous linear equivalence `T_q (UnivCov S) ≃L[ℝ] T_{covProjM S q} S.M`. -/
abbrev covTangentEquiv (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q ≃L[ℝ] TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) where
  toFun := mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q
  invFun := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q) (covProjM S q)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by
    have h := congrArg (fun L => (L v : OrbitSpace.Model5)) (mfderiv_covLocalLift_comp_covProjM S q)
    exact h
  right_inv v := by
    have h := congrArg (fun L => (L v : Coord5)) (mfderiv_covProjM_comp_covLocalLift S q)
    exact h
  continuous_toFun := (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q).continuous
  continuous_invFun :=
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q) (covProjM S q)).continuous

/-! ## Section 4: Pulled-Back Lorentzian Metric, Vacuum, Lifted Flow, and End Sheets -/

/-- For every `q ∈ (covChart S q₀).source`, `covLocalLift S q₀` is locally inverse to `covProjM S`
at `q`, so `(covTangentEquiv S q).symm` agrees with `mfderiv (covLocalLift S q₀) (covProjM S q)`. -/
theorem covTangentEquiv_symm_eq_mfderiv_localLift (S : SmoothVacuumBlackHoleExterior)
    {q₀ q : UnivCov S} (hq : q ∈ (covChart S q₀).source) :
    ((covTangentEquiv S q).symm :
      TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) →L[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q) =
      (by
        have heq : covLocalLift S q₀ (covProjM S q) = q := by
          have hwU := SubgroupCover.proj_mem_of_mem_basicOpen hq
          rw [covLocalLift_eq_of_mem S q₀ ⟨hwU.1, hwU.2⟩]
          exact (covChart S q₀).left_inv hq
        exact heq ▸ mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q)) := by
  let c := chartAt Coord5 (covProjM S q₀)
  let O : Set S.M := {p : S.M | p ∈ c.source ∧ coord5ToEuc5 (c p) ∈ extBallTarget S (covProj S q₀)}
  have hOo : IsOpen O :=
    c.continuousOn.isOpen_inter_preimage c.open_source
      (Metric.isOpen_ball.preimage coord5ToEuc5.continuous)
  have hqU := SubgroupCover.proj_mem_of_mem_basicOpen hq
  have hpO : covProjM S q ∈ O := ⟨hqU.1, hqU.2⟩
  have hlift_q : covLocalLift S q₀ (covProjM S q) = q := by
    rw [covLocalLift_eq_of_mem S q₀ hpO]
    exact (covChart S q₀).left_inv hq
  have hlift_diff : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5)
      (covLocalLift S q₀) (covProjM S q) := by
    have hcm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞ (covLocalLift S q₀) O := by
      have heqOn : EqOn (covLocalLift S q₀) ((covChart S q₀).symm ∘ coord5ToEuc5 ∘ c) O :=
        fun p hp => covLocalLift_eq_of_mem S q₀ hp
      refine ContMDiffOn.congr ?_ heqOn
      have hc_on : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (c : S.M → Coord5) O :=
        fun p hp => (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (covProjM S q₀)) hp.1).contMDiffWithinAt
      have heuc_on : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞ coord5ToEuc5 :=
        coord5ToEuc5.contDiff.contMDiff
      have hsymm_on : ContMDiffOn 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) ∞
          (covChart S q₀).symm (extBallTarget S (covProj S q₀)) :=
        fun z hz => (contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas q₀) hz).contMDiffWithinAt
      exact hsymm_on.comp (heuc_on.comp_contMDiffOn hc_on) fun p hp => hp.2
    exact (hcm.contMDiffAt (hOo.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hev : covLocalLift S q₀ ∘ covProjM S =ᶠ[𝓝 q] id :=
    Filter.mem_of_superset ((covChart S q₀).open_source.mem_nhds hq) fun w hw => by
      have hwU := SubgroupCover.proj_mem_of_mem_basicOpen hw
      change covLocalLift S q₀ (covProjM S w) = w
      rw [covLocalLift_eq_of_mem S q₀ ⟨hwU.1, hwU.2⟩]
      exact (covChart S q₀).left_inv hw
  have h1 : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5)
      (covLocalLift S q₀ ∘ covProjM S) q =
      mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) id q := hev.mfderiv_eq
  rw [mfderiv_comp q hlift_diff ((covProjM_contMDiff S).mdifferentiable (by simp) q),
      mfderiv_id] at h1
  apply ContinuousLinearMap.ext; intro v
  obtain ⟨u, rfl⟩ := (covTangentEquiv S q).surjective v
  have hsymm_u : ((covTangentEquiv S q).symm ((covTangentEquiv S q) u) : OrbitSpace.Model5) =
      (u : OrbitSpace.Model5) :=
    congrArg (fun w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q => (w : OrbitSpace.Model5))
      ((covTangentEquiv S q).symm_apply_apply u)
  have hu := congrArg (fun L => L u) h1
  have hu' : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q)
      (covTangentEquiv S q u) : OrbitSpace.Model5) = (u : OrbitSpace.Model5) := hu
  have hcast_L : ∀ {q₁ q₂ : UnivCov S} (h : q₁ = q₂)
      (L : TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) →L[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₁),
      ((h ▸ L : TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) →L[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₂)
        (covTangentEquiv S q u) : OrbitSpace.Model5) =
      (L (covTangentEquiv S q u) : OrbitSpace.Model5) := by
    rintro _ _ rfl _; rfl
  exact hsymm_u.trans (hu'.symm.trans (hcast_L hlift_q _).symm)

/-- Pulled-back smooth Lorentzian metric on `UnivCov S`. -/
def gCov (S : SmoothVacuumBlackHoleExterior) :
    LorentzianMetric 𝓘(ℝ, OrbitSpace.Model5) (UnivCov S) where
  form q := (S.g.form (covProjM S q)).bilinearComp
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q)
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q)
  smooth_form := by
    intro p
    rw [Bundle.contMDiffAt_section]
    let t := trivializationAt OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5)) p
    let u := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (covProjM S p)
    let C : UnivCov S → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ := fun q =>
      ContinuousLinearMap.inCoordinates Coord5 (TangentSpace 𝓘(ℝ, Coord5))
        (Coord5 →L[ℝ] ℝ) (fun r : S.M => TangentSpace 𝓘(ℝ, Coord5) r →L[ℝ] ℝ)
        (covProjM S p) (covProjM S q) (covProjM S p) (covProjM S q) (S.g.form (covProjM S q))
    let L : UnivCov S → OrbitSpace.Model5 →L[ℝ] Coord5 :=
      inTangentCoordinates 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) id (covProjM S)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S)) p
    have hC : ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ) ∞ C p :=
      (((contMDiffAt_hom_bundle _).mp (S.g.smooth_form (covProjM S p))).2).comp p
        (covProjM_contMDiff S).contMDiffAt
    have hL : ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] Coord5) ∞ L p :=
      (covProjM_contMDiff S).contMDiffAt.mfderiv_const (m := ∞) (by simp)
    let flip₁ : (OrbitSpace.Model5 →L[ℝ] Coord5 →L[ℝ] ℝ) →L[ℝ]
        (Coord5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.flipₗᵢ ℝ OrbitSpace.Model5 Coord5 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    let flip₂ : (OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) →L[ℝ]
        (OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.flipₗᵢ ℝ OrbitSpace.Model5 OrbitSpace.Model5 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have hflip₁ : ∀ x, ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] Coord5 →L[ℝ] ℝ)
        𝓘(ℝ, Coord5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) ∞ flip₁ x := fun _ =>
      (show ContDiff ℝ ∞ (fun y => flip₁ y) by fun_prop).contDiffAt.contMDiffAt
    have hflip₂ : ∀ x, ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ)
        𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) ∞ flip₂ x := fun _ =>
      (show ContDiff ℝ ∞ (fun y => flip₂ y) by fun_prop).contDiffAt.contMDiffAt
    have hbc : ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5)
        𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) ∞
        (fun q => (C q).bilinearComp (L q) (L q)) p :=
      (hflip₂ _).comp p (((hflip₁ _).comp p (hC.clm_comp hL)).clm_comp hL)
    refine hbc.congr_of_eventuallyEq ?_
    filter_upwards [t.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5)) p),
      (covProjM_contMDiff S).continuous.continuousAt.eventually
        (u.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) (covProjM S p)))] with q hq hu
    ext a b
    change (ContinuousLinearMap.inCoordinates OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5))
      (OrbitSpace.Model5 →L[ℝ] ℝ) (fun r : UnivCov S => TangentSpace 𝓘(ℝ, OrbitSpace.Model5) r →L[ℝ] ℝ)
      p q p q ((S.g.form (covProjM S q)).bilinearComp
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q))) a b = _
    rw [inCoordinates_apply_eq₂ hq hq (show q ∈ (trivializationAt ℝ (fun _ : UnivCov S => ℝ) p).baseSet from trivial)]
    simp only [C, ContinuousLinearMap.bilinearComp_apply]
    rw [inCoordinates_apply_eq₂ hu hu
      (show covProjM S q ∈ (trivializationAt ℝ (fun _ : S.M => ℝ) (covProjM S p)).baseSet from trivial)]
    let eJ := t.continuousLinearEquivAt ℝ q hq
    let eI := u.continuousLinearEquivAt ℝ (covProjM S q) hu
    have hl : ∀ v : OrbitSpace.Model5, L q v =
        eI (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q (eJ.symm v)) := fun v => by
      unfold L inTangentCoordinates
      change (ContinuousLinearMap.inCoordinates OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5))
        Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p q (covProjM S p) (covProjM S q)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q)) v = _
      rw [ContinuousLinearMap.inCoordinates_eq hq hu]; rfl
    rw [hl a, hl b]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    have tj : ∀ v : OrbitSpace.Model5, t.symm q v = eJ.symm v := fun v => by
      rw [← Trivialization.symmL_apply (R := ℝ) t hq,
        ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t hq]; rfl
    have ti : ∀ v : Coord5, u.symm (covProjM S q) v = eI.symm v := fun v => by
      rw [← Trivialization.symmL_apply (R := ℝ) u hu,
        ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) u hu]; rfl
    rw [tj, tj, ti, ti, eI.symm_apply_apply, eI.symm_apply_apply]
  symmetric q u v := S.g.symmetric (covProjM S q) _ _
  nondegenerate q u v h := by
    apply (covTangentEquiv S q).injective
    apply S.g.eq_of_form_eq
    intro w
    obtain ⟨z, rfl⟩ := (covTangentEquiv S q).surjective w
    exact congrArg (fun K : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q →L[ℝ] ℝ => K z) h
  index_one q := by
    obtain ⟨t, ht, hpos⟩ := S.g.index_one (covProjM S q)
    let tC := (covTangentEquiv S q).symm t
    have hpush : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q tC = t :=
      (covTangentEquiv S q).apply_symm_apply t
    refine ⟨tC, ?_, fun u hu hunz => ?_⟩
    · change S.g.form (covProjM S q) (mfderiv _ _ (covProjM S) q tC)
        (mfderiv _ _ (covProjM S) q tC) = -1
      rw [hpush]; exact ht
    · change 0 < S.g.form (covProjM S q) (mfderiv _ _ (covProjM S) q u)
        (mfderiv _ _ (covProjM S) q u)
      apply hpos
      · change S.g.form (covProjM S q) (mfderiv _ _ (covProjM S) q tC)
          (mfderiv _ _ (covProjM S) q u) = 0 at hu
        rwa [hpush] at hu
      · intro h0
        exact hunz ((covTangentEquiv S q).injective (h0.trans (map_zero _).symm))

theorem covProjM_metric_isometry (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (u v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q) :
    (gCov S).form q u v =
      S.g.form (covProjM S q)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q u)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q v) := rfl

theorem mfderiv_covProjM_isInvertible (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q).IsInvertible :=
  (gCov S).toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
    S.g.toPseudoRiemannianMetric (covProjM S)
    (by simp [OrbitSpace.Model5, Coord5])
    (covProjM_metric_isometry S) q

/-- Pull back a vector field from `S.M` to `UnivCov S` along `covProjM S`. -/
def pullFieldCov (S : SmoothVacuumBlackHoleExterior)
    (W : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M) :
    PseudoRiemannianMetric.TangentField 𝓘(ℝ, OrbitSpace.Model5) (UnivCov S) :=
  VectorField.mpullback 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) W

theorem mfderiv_covProjM_pullFieldCov (S : SmoothVacuumBlackHoleExterior)
    (W : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M) (q : UnivCov S) :
    mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q (pullFieldCov S W q) =
      W (covProjM S q) :=
  (mfderiv_covProjM_isInvertible S q).self_apply_inverse (W (covProjM S q))

theorem pullFieldCov_eq_covTangentEquiv_symm (S : SmoothVacuumBlackHoleExterior)
    (W : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M) (q : UnivCov S) :
    pullFieldCov S W q = (covTangentEquiv S q).symm (W (covProjM S q)) := by
  apply (covTangentEquiv S q).injective
  rw [(covTangentEquiv S q).apply_symm_apply]
  exact mfderiv_covProjM_pullFieldCov S W q

theorem pullFieldCov_contMDiffAt (S : SmoothVacuumBlackHoleExterior)
    {W : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M} {q₀ : UnivCov S}
    (hW : ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞ (T% W) (covProjM S q₀)) :
    ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5) (𝓘(ℝ, OrbitSpace.Model5)).tangent ∞
      (T% (pullFieldCov S W)) q₀ := by
  have hev : (T% (pullFieldCov S W)) =ᶠ[𝓝 q₀]
      tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) ∘
        (T% W) ∘ covProjM S := by
    filter_upwards [(covChart S q₀).open_source.mem_nhds
      (mem_chart_source OrbitSpace.Model5 q₀)] with q hq
    have hlift_q : covLocalLift S q₀ (covProjM S q) = q := by
      have hwU := SubgroupCover.proj_mem_of_mem_basicOpen hq
      rw [covLocalLift_eq_of_mem S q₀ ⟨hwU.1, hwU.2⟩]
      exact (covChart S q₀).left_inv hq
    have hcast_L : ∀ {q₁ q₂ : UnivCov S} (h : q₁ = q₂)
        (L : TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) →L[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₁),
        ((h ▸ L : TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) →L[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₂)
          (W (covProjM S q)) : OrbitSpace.Model5) =
        (L (W (covProjM S q)) : OrbitSpace.Model5) := by
      rintro _ _ rfl _; rfl
    have hvec : (pullFieldCov S W q : OrbitSpace.Model5) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q)
          (W (covProjM S q)) : OrbitSpace.Model5) := by
      rw [pullFieldCov_eq_covTangentEquiv_symm]
      have hsymm := covTangentEquiv_symm_eq_mfderiv_localLift S hq
      have happ := congrArg (fun L => (L (W (covProjM S q)) : OrbitSpace.Model5)) hsymm
      dsimp only at happ
      exact happ.trans (hcast_L hlift_q _)
    exact TotalSpace.ext hlift_q.symm (heq_of_eq hvec)
  have htm : ContMDiffAt (𝓘(ℝ, Coord5)).tangent (𝓘(ℝ, OrbitSpace.Model5)).tangent ∞
      (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀))
      (T% W (covProjM S q₀)) :=
    (covLocalLift_contMDiffAt S q₀).contMDiffAt_tangentMap (by simp)
  exact ((htm.comp q₀ (hW.comp q₀ ((covProjM_contMDiff S) q₀))).congr_of_eventuallyEq hev)

/-- Pulled-back global time orientation on `UnivCov S`. -/
def timeOrientCov (S : SmoothVacuumBlackHoleExterior) : TimeOrientation (gCov S) where
  field q := pullFieldCov S S.timeOrient.field q
  continuous := by
    rw [continuous_iff_continuousAt]
    intro q₀
    have hev : (fun q => TotalSpace.mk' OrbitSpace.Model5 q (pullFieldCov S S.timeOrient.field q)) =ᶠ[𝓝 q₀]
        tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) ∘
          (fun p => TotalSpace.mk' Coord5 p (S.timeOrient.field p)) ∘ covProjM S := by
      filter_upwards [(covChart S q₀).open_source.mem_nhds
        (mem_chart_source OrbitSpace.Model5 q₀)] with q hq
      have hlift_q : covLocalLift S q₀ (covProjM S q) = q := by
        have hwU := SubgroupCover.proj_mem_of_mem_basicOpen hq
        rw [covLocalLift_eq_of_mem S q₀ ⟨hwU.1, hwU.2⟩]
        exact (covChart S q₀).left_inv hq
      have hcast_L : ∀ {q₁ q₂ : UnivCov S} (h : q₁ = q₂)
          (L : TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) →L[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₁),
          ((h ▸ L : TangentSpace 𝓘(ℝ, Coord5) (covProjM S q) →L[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q₂)
            (S.timeOrient.field (covProjM S q)) : OrbitSpace.Model5) =
          (L (S.timeOrient.field (covProjM S q)) : OrbitSpace.Model5) := by
        rintro _ _ rfl _; rfl
      have hvec : (pullFieldCov S S.timeOrient.field q : OrbitSpace.Model5) =
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀) (covProjM S q)
            (S.timeOrient.field (covProjM S q)) : OrbitSpace.Model5) := by
        rw [pullFieldCov_eq_covTangentEquiv_symm]
        have hsymm := covTangentEquiv_symm_eq_mfderiv_localLift S hq
        have happ := congrArg (fun L => (L (S.timeOrient.field (covProjM S q)) : OrbitSpace.Model5)) hsymm
        dsimp only at happ
        exact happ.trans (hcast_L hlift_q _)
      exact TotalSpace.ext hlift_q.symm (heq_of_eq hvec)
    have htm : ContinuousAt
        (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (covLocalLift S q₀))
        (TotalSpace.mk' Coord5 (covProjM S q₀) (S.timeOrient.field (covProjM S q₀))) :=
      (covLocalLift_contMDiffAt S q₀).continuousAt_tangentMap (by simp)
    have hsec : Continuous ((fun p => TotalSpace.mk' Coord5 p (S.timeOrient.field p)) ∘ covProjM S) :=
      S.timeOrient.continuous.comp (continuous_covProjM S)
    exact (ContinuousAt.comp (f := (fun p => TotalSpace.mk' Coord5 p (S.timeOrient.field p)) ∘ covProjM S)
      htm hsec.continuousAt).congr_of_eventuallyEq hev
  timelike q := by
    change S.g.form (covProjM S q)
      (mfderiv _ _ (covProjM S) q (pullFieldCov S S.timeOrient.field q))
      (mfderiv _ _ (covProjM S) q (pullFieldCov S S.timeOrient.field q)) < 0
    rw [mfderiv_covProjM_pullFieldCov]
    exact S.timeOrient.timelike (covProjM S q)

/-- Chosen Levi-Civita connection on `(UnivCov S, gCov S)`. -/
def DCov (S : SmoothVacuumBlackHoleExterior) :
    CovariantDerivative 𝓘(ℝ, OrbitSpace.Model5) OrbitSpace.Model5
      (TangentSpace 𝓘(ℝ, OrbitSpace.Model5) : UnivCov S → Type _) :=
  Classical.choose (AtlasConnection.existsCompatibleTorsionFree (gCov S).toPseudoRiemannianMetric)

theorem DCov_compatible (S : SmoothVacuumBlackHoleExterior) :
    (gCov S).toPseudoRiemannianMetric.Compatible (DCov S) :=
  (Classical.choose_spec
    (AtlasConnection.existsCompatibleTorsionFree (gCov S).toPseudoRiemannianMetric)).1

theorem DCov_torsion (S : SmoothVacuumBlackHoleExterior) :
    (DCov S).torsion = 0 :=
  (Classical.choose_spec
    (AtlasConnection.existsCompatibleTorsionFree (gCov S).toPseudoRiemannianMetric)).2

theorem DCov_smooth (S : SmoothVacuumBlackHoleExterior) :
    ∀ U : Set (UnivCov S), IsOpen U →
      ContMDiffCovariantDerivativeOn OrbitSpace.Model5 ∞ (DCov S).toFun U :=
  (gCov S).toPseudoRiemannianMetric.compatible_torsionFree_smooth (DCov S)
    (DCov_compatible S) (DCov_torsion S)

theorem DCov_intertwine (S : SmoothVacuumBlackHoleExterior)
    (D_M : CovariantDerivative 𝓘(ℝ, Coord5) Coord5 (TangentSpace 𝓘(ℝ, Coord5) : S.M → Type _))
    (hcM : S.g.toPseudoRiemannianMetric.Compatible D_M) (htM : D_M.torsion = 0)
    (W : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) S.M) {q : UnivCov S}
    (hW : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent (T% W) (covProjM S q))
    (v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q) :
    mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q
        (DCov S (pullFieldCov S W) q v) =
      D_M W (covProjM S q) (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q v) :=
  (gCov S).toPseudoRiemannianMetric.covariantDerivative_mpullback_of_metric_isometry
    S.g.toPseudoRiemannianMetric (covProjM S)
    (by simp [OrbitSpace.Model5, Coord5])
    (covProjM_metric_isometry S) (covProjM_contMDiff S)
    (DCov S) D_M (DCov_compatible S) (DCov_torsion S) hcM htM q W hW v

theorem DCov_curvature_intertwine (S : SmoothVacuumBlackHoleExterior)
    (D_M : CovariantDerivative 𝓘(ℝ, Coord5) Coord5 (TangentSpace 𝓘(ℝ, Coord5) : S.M → Type _))
    (hcM : S.g.toPseudoRiemannianMetric.Compatible D_M) (htM : D_M.torsion = 0)
    (hsM : ∀ U : Set S.M, IsOpen U → ContMDiffCovariantDerivativeOn Coord5 ∞ D_M.toFun U)
    (p : UnivCov S) (u v w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) :
    mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) p
        (curvatureTensor (DCov S) (DCov_smooth S) (DCov_torsion S) p u v w) =
      curvatureTensor D_M hsM htM (covProjM S p)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) p u)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) p v)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) p w) := by
  let I₅ := 𝓘(ℝ, OrbitSpace.Model5)
  let IC₅ := 𝓘(ℝ, Coord5)
  let X := FiberBundle.extend Coord5 (mfderiv I₅ IC₅ (covProjM S) p u)
  let Y := FiberBundle.extend Coord5 (mfderiv I₅ IC₅ (covProjM S) p v)
  let Z := FiberBundle.extend Coord5 (mfderiv I₅ IC₅ (covProjM S) p w)
  obtain ⟨sX, hsX, hsmX⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) IC₅ Coord5 (mfderiv I₅ IC₅ (covProjM S) p u)
  obtain ⟨sY, hsY, hsmY⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) IC₅ Coord5 (mfderiv I₅ IC₅ (covProjM S) p v)
  obtain ⟨sZ, hsZ, hsmZ⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) IC₅ Coord5 (mfderiv I₅ IC₅ (covProjM S) p w)
  let V : Set S.M := interior sX ∩ interior sY ∩ interior sZ
  have hVo : IsOpen V := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
  have hpV : covProjM S p ∈ V :=
    ⟨⟨mem_interior_iff_mem_nhds.mpr hsX, mem_interior_iff_mem_nhds.mpr hsY⟩,
     mem_interior_iff_mem_nhds.mpr hsZ⟩
  have hX : ContMDiffOn IC₅ IC₅.tangent ∞ (T% X) V := hsmX.mono fun _ h => interior_subset h.1.1
  have hY : ContMDiffOn IC₅ IC₅.tangent ∞ (T% Y) V := hsmY.mono fun _ h => interior_subset h.1.2
  have hZ : ContMDiffOn IC₅ IC₅.tangent ∞ (T% Z) V := hsmZ.mono fun _ h => interior_subset h.2
  let U : Set (UnivCov S) := covProjM S ⁻¹' V
  have hUo : IsOpen U := hVo.preimage (continuous_covProjM S)
  have hpU : p ∈ U := hpV
  let X5 := pullFieldCov S X
  let Y5 := pullFieldCov S Y
  let Z5 := pullFieldCov S Z
  have hX5 : ContMDiffOn I₅ I₅.tangent ∞ (T% X5) U :=
    fun q hq => (pullFieldCov_contMDiffAt S (hX.contMDiffAt (hVo.mem_nhds hq))).contMDiffWithinAt
  have hY5 : ContMDiffOn I₅ I₅.tangent ∞ (T% Y5) U :=
    fun q hq => (pullFieldCov_contMDiffAt S (hY.contMDiffAt (hVo.mem_nhds hq))).contMDiffWithinAt
  have hZ5 : ContMDiffOn I₅ I₅.tangent ∞ (T% Z5) U :=
    fun q hq => (pullFieldCov_contMDiffAt S (hZ.contMDiffAt (hVo.mem_nhds hq))).contMDiffWithinAt
  have hX5p : X5 p = u := by
    apply (mfderiv_covProjM_isInvertible S p).injective
    rw [mfderiv_covProjM_pullFieldCov]; exact FiberBundle.extend_apply_self Coord5 _
  have hY5p : Y5 p = v := by
    apply (mfderiv_covProjM_isInvertible S p).injective
    rw [mfderiv_covProjM_pullFieldCov]; exact FiberBundle.extend_apply_self Coord5 _
  have hZ5p : Z5 p = w := by
    apply (mfderiv_covProjM_isInvertible S p).injective
    rw [mfderiv_covProjM_pullFieldCov]; exact FiberBundle.extend_apply_self Coord5 _
  rw [← hX5p, ← hY5p, ← hZ5p,
      curvatureTensor_apply (DCov S) (DCov_smooth S) (DCov_torsion S) hUo hpU X5 Y5 Z5 hX5 hY5 hZ5]
  have hXp : X (covProjM S p) = mfderiv I₅ IC₅ (covProjM S) p u := FiberBundle.extend_apply_self Coord5 _
  have hYp : Y (covProjM S p) = mfderiv I₅ IC₅ (covProjM S) p v := FiberBundle.extend_apply_self Coord5 _
  have hZp : Z (covProjM S p) = mfderiv I₅ IC₅ (covProjM S) p w := FiberBundle.extend_apply_self Coord5 _
  rw [hX5p, hY5p, hZ5p, ← hXp, ← hYp, ← hZp,
      curvatureTensor_apply D_M hsM htM hVo hpV X Y Z hX hY hZ]
  have halong : ∀ (A : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V →
      ∀ᶠ q in 𝓝 p, along (DCov S) (pullFieldCov S A) Z5 q = pullFieldCov S (along D_M A Z) q := by
    intro A _
    filter_upwards [hUo.mem_nhds hpU] with q hq
    apply (mfderiv_covProjM_isInvertible S q).injective
    rw [mfderiv_covProjM_pullFieldCov]
    change mfderiv I₅ IC₅ (covProjM S) q (DCov S Z5 q (pullFieldCov S A q)) =
      D_M Z (covProjM S q) (A (covProjM S q))
    rw [DCov_intertwine S D_M hcM htM Z ((hZ.contMDiffAt (hVo.mem_nhds hq)).mdifferentiableAt (by simp)),
        mfderiv_covProjM_pullFieldCov]
  have hmd_alongM : ∀ (A : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V →
      MDifferentiableAt IC₅ IC₅.tangent (T% (along D_M A Z)) (covProjM S p) := fun A hA =>
    (covAction_mdifferentiable D_M hVo (hsM V hVo) hpV Z hZ).clm_bundle_apply
      ((hA.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))
  have hmd_along5 : ∀ (A : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V →
      MDifferentiableAt I₅ I₅.tangent (T% (along (DCov S) (pullFieldCov S A) Z5)) p := fun A hA =>
    (covAction_mdifferentiable (DCov S) hUo (DCov_smooth S U hUo) hpU Z5 hZ5).clm_bundle_apply
      (((show ContMDiffOn I₅ I₅.tangent ∞ (T% (pullFieldCov S A)) U from
        fun q hq => (pullFieldCov_contMDiffAt S (hA.contMDiffAt (hVo.mem_nhds hq))).contMDiffWithinAt).contMDiffAt
        (hUo.mem_nhds hpU)).mdifferentiableAt (by simp))
  have hterm : ∀ (A B : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V → ContMDiffOn IC₅ IC₅.tangent ∞ (T% B) V →
      mfderiv I₅ IC₅ (covProjM S) p (DCov S (along (DCov S) (pullFieldCov S A) Z5) p (pullFieldCov S B p)) =
        D_M (along D_M A Z) (covProjM S p) (B (covProjM S p)) := by
    intro A B hA _
    have hmd_pb : MDifferentiableAt I₅ I₅.tangent (T% (pullFieldCov S (along D_M A Z))) p :=
      (hmd_alongM A hA).mpullback_vectorField (covProjM_contMDiff S p)
        (mfderiv_covProjM_isInvertible S p) (by simp)
    have heq_D : DCov S (along (DCov S) (pullFieldCov S A) Z5) p =
        DCov S (pullFieldCov S (along D_M A Z)) p :=
      (DCov S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hmd_along5 A hA) hmd_pb Filter.univ_mem (halong A hA)
    rw [heq_D, DCov_intertwine S D_M hcM htM (along D_M A Z) (hmd_alongM A hA),
        mfderiv_covProjM_pullFieldCov]
  have hbr : mfderiv I₅ IC₅ (covProjM S) p (DCov S Z5 p (VectorField.mlieBracket I₅ X5 Y5 p)) =
      D_M Z (covProjM S p) (VectorField.mlieBracket IC₅ X Y (covProjM S p)) := by
    rw [DCov_intertwine S D_M hcM htM Z ((hZ.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))]
    congr 1
    have : IsManifold I₅ (minSmoothness ℝ 2) (UnivCov S) := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₅ 2 (UnivCov S))
    have : IsManifold IC₅ (minSmoothness ℝ 2) S.M := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold IC₅ 2 S.M)
    have hpb_br : pullFieldCov S (VectorField.mlieBracket IC₅ X Y) p =
        VectorField.mlieBracket I₅ X5 Y5 p :=
      VectorField.mpullback_mlieBracket (I := I₅) (I' := IC₅)
        ((hX.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))
        ((hY.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))
        (covProjM_contMDiff S p) (by simp)
    rw [← hpb_br, mfderiv_covProjM_pullFieldCov]
  dsimp only [curvature, along, Pi.sub_apply]
  rw [map_sub, map_sub, hterm Y X hY hX, hterm X Y hX hY, hbr]

/-- Vacuum Ricci flatness of `(UnivCov S, gCov S)`. -/
theorem DCov_ricci_zero (S : SmoothVacuumBlackHoleExterior) (p : UnivCov S)
    (u v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) :
    ricciTensor (DCov S) (DCov_smooth S) (DCov_torsion S) p u v = 0 := by
  obtain ⟨D_M, hcM, htM, hsM, hVacM⟩ := S.vacuum
  let e := covTangentEquiv S p
  let opC : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p :=
    (((curvatureTensor (DCov S) (DCov_smooth S) (DCov_torsion S) p).flip v).flip u).toLinearMap
  let opM : TangentSpace 𝓘(ℝ, Coord5) (covProjM S p) →ₗ[ℝ] TangentSpace 𝓘(ℝ, Coord5) (covProjM S p) :=
    (((curvatureTensor D_M hsM htM (covProjM S p)).flip (e v)).flip (e u)).toLinearMap
  have hconj : e.toLinearEquiv.conj opC = opM := by
    apply LinearMap.ext; intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply]
    change e (curvatureTensor (DCov S) (DCov_smooth S) (DCov_torsion S) p (e.symm (e w)) v u) =
      curvatureTensor D_M hsM htM (covProjM S p) (e w) (e v) (e u)
    rw [e.symm_apply_apply]
    exact DCov_curvature_intertwine S D_M hcM htM hsM p w v u
  change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) opC = 0
  rw [← LinearMap.trace_conj' opC e.toLinearEquiv, hconj]
  change ricciTensor D_M hsM htM (covProjM S p) (e u) (e v) = 0
  rw [hVacM (covProjM S p)]; rfl

theorem gCov_isVacuum (S : SmoothVacuumBlackHoleExterior) : (gCov S).IsVacuum :=
  ⟨DCov S, DCov_compatible S, DCov_torsion S, DCov_smooth S, fun p => by
    ext u v; exact DCov_ricci_zero S p u v⟩

/-! ## Section 5: Lifted Stationary Flow, End Sheets, Curve Lifting, and Global Hyperbolicity -/

/-- Stationary flow orbit path `τ ∈ [0, 1] ↦ stationFlow (τ * s) x` inside `S.exterior`. -/
def stationOrbitPath (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (x : S.exterior) :
    Path x ⟨S.stationFlow s x.1, stationFlow_mem_exterior S s x.2⟩ where
  toFun τ := ⟨S.stationFlow ((τ : ℝ) * s) x.1, stationFlow_mem_exterior S ((τ : ℝ) * s) x.2⟩
  continuous_toFun :=
    (S.station_smooth.continuous.comp
      ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (by simp [S.station_zero])
  target' := Subtype.ext (by simp)

/-- Lifted stationary isometry flow `ℝ → UnivCov S → UnivCov S`. -/
def stationFlowCov (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (q : UnivCov S) : UnivCov S :=
  Quotient.liftOn q
    (fun p => SubgroupCover.mk ⟨S.stationFlow s p.1.1, stationFlow_mem_exterior S s p.1.2⟩
      (p.2.trans (Path.Homotopic.Quotient.mk (stationOrbitPath S s p.1))))
    (by
      rintro ⟨x, γ₁⟩ ⟨y, γ₂⟩ hrel
      obtain ⟨hxy, hmem⟩ := hrel
      dsimp only at hxy hmem
      subst hxy
      exact SubgroupCover.mk_trans_eq_of_mk_eq
        (SubgroupCover.mk_eq_mk_same_iff.mpr (by
          simpa [Path.Homotopic.Quotient.cast_rfl_rfl] using hmem))
        (Path.Homotopic.Quotient.mk (stationOrbitPath S s x)))

@[simp]
theorem stationFlowCov_mk (S : SmoothVacuumBlackHoleExterior) (s : ℝ)
    (x : S.exterior) (γ : Path.Homotopic.Quotient (baseExtPt S) x) :
    stationFlowCov S s (SubgroupCover.mk x γ) =
      SubgroupCover.mk ⟨S.stationFlow s x.1, stationFlow_mem_exterior S s x.2⟩
        (γ.trans (Path.Homotopic.Quotient.mk (stationOrbitPath S s x))) := rfl

theorem covProj_stationFlowCov (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (q : UnivCov S) :
    covProj S (stationFlowCov S s q) =
      ⟨S.stationFlow s (covProjM S q), stationFlow_mem_exterior S s (covProjM_mem_exterior S q)⟩ := by
  refine SubgroupCover.ind
    (motive := fun q => covProj S (stationFlowCov S s q) =
      ⟨S.stationFlow s (covProjM S q), stationFlow_mem_exterior S s (covProjM_mem_exterior S q)⟩)
    (fun _ _ => rfl) q

theorem covProjM_stationFlowCov (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (q : UnivCov S) :
    covProjM S (stationFlowCov S s q) = S.stationFlow s (covProjM S q) :=
  congrArg Subtype.val (covProj_stationFlowCov S s q)

private theorem subgroupCover_mk_eq_of_path_homotopic
    (S : SmoothVacuumBlackHoleExterior) {x y₁ y₂ : S.exterior}
    (hy : y₁ = y₂) (γ : Path.Homotopic.Quotient (baseExtPt S) x)
    (α : Path x y₁) (β : Path x y₂)
    (h : Path.Homotopic (α.cast rfl hy.symm) β) :
    (SubgroupCover.mk y₁ (γ.trans (Path.Homotopic.Quotient.mk α)) : UnivCov S) =
      SubgroupCover.mk y₂ (γ.trans (Path.Homotopic.Quotient.mk β)) := by
  subst hy
  have hcast : α.cast rfl rfl = α := by ext; rfl
  rw [hcast, ← Path.Homotopic.Quotient.eq] at h
  rw [h]

theorem stationFlowCov_zero (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    stationFlowCov S 0 q = q := by
  refine SubgroupCover.ind (motive := fun q => stationFlowCov S 0 q = q) (fun x γ => ?_) q
  rw [stationFlowCov_mk]
  have hx0 : (⟨S.stationFlow 0 x.1, stationFlow_mem_exterior S 0 x.2⟩ : S.exterior) = x :=
    Subtype.ext (S.station_zero x.1)
  have horb0 : (stationOrbitPath S 0 x).cast rfl hx0.symm = Path.refl x := by
    ext τ; simp [stationOrbitPath, S.station_zero]
  rw [subgroupCover_mk_eq_of_path_homotopic S hx0 γ (stationOrbitPath S 0 x) (Path.refl x)
        (horb0 ▸ Path.Homotopic.refl _),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

theorem stationFlowCov_add (S : SmoothVacuumBlackHoleExterior) (s t : ℝ) (q : UnivCov S) :
    stationFlowCov S (s + t) q = stationFlowCov S s (stationFlowCov S t q) := by
  refine SubgroupCover.ind
    (motive := fun q => stationFlowCov S (s + t) q = stationFlowCov S s (stationFlowCov S t q))
    (fun x γ => ?_) q
  rw [stationFlowCov_mk, stationFlowCov_mk, stationFlowCov_mk]
  let xt : S.exterior := ⟨S.stationFlow t x.1, stationFlow_mem_exterior S t x.2⟩
  let xst₁ : S.exterior := ⟨S.stationFlow (s + t) x.1, stationFlow_mem_exterior S (s + t) x.2⟩
  let xst₂ : S.exterior := ⟨S.stationFlow s xt.1, stationFlow_mem_exterior S s xt.2⟩
  have hx : xst₁ = xst₂ := Subtype.ext (S.station_add s t x.1)
  -- Homotopy in `ℝ` between `τ ↦ τ * (s + t)` and `(τ ↦ τ * t).trans (τ ↦ t + τ * s)`
  let line : C(ℝ, S.exterior) :=
    ⟨fun u => ⟨S.stationFlow u x.1, stationFlow_mem_exterior S u x.2⟩,
     (S.station_smooth.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let p₁ : Path (0 : ℝ) (s + t) :=
    { toFun := fun τ => (τ : ℝ) * (s + t)
      continuous_toFun := continuous_subtype_val.mul continuous_const
      source' := by simp
      target' := by simp }
  let p₂a : Path (0 : ℝ) t :=
    { toFun := fun τ => (τ : ℝ) * t
      continuous_toFun := continuous_subtype_val.mul continuous_const
      source' := by simp
      target' := by simp }
  let p₂b : Path t (s + t) :=
    { toFun := fun τ => t + (τ : ℝ) * s
      continuous_toFun := continuous_const.add (continuous_subtype_val.mul continuous_const)
      source' := by simp
      target' := by simp; ring }
  have hhomR : Path.Homotopic p₁ (p₂a.trans p₂b) :=
    ⟨{ toFun := fun z => (1 - (z.1 : ℝ)) * p₁ z.2 + (z.1 : ℝ) * (p₂a.trans p₂b) z.2
       continuous_toFun :=
         ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           (p₁.continuous.comp continuous_snd)).add
         ((continuous_subtype_val.comp continuous_fst).mul
           ((p₂a.trans p₂b).continuous.comp continuous_snd))
       map_zero_left := fun τ => by simp
       map_one_left := fun τ => by simp
       prop' := fun σ τ hτ => by
         rcases hτ with rfl | rfl
         · simp [p₁.source, (p₂a.trans p₂b).source]
         · simp [p₁.target, (p₂a.trans p₂b).target]; ring }⟩
  have hhomE := hhomR.map line
  have hp₁_eq : (stationOrbitPath S (s + t) x).cast rfl hx.symm =
      (p₁.map line.continuous).cast (Subtype.ext (S.station_zero x.1)).symm hx.symm := by
    ext τ; rfl
  have hp₂_eq : ((p₂a.trans p₂b).map line.continuous).cast
      (Subtype.ext (S.station_zero x.1)).symm hx.symm =
      (stationOrbitPath S t x).trans (stationOrbitPath S s xt) := by
    ext τ
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp [line, p₂a, p₂b, stationOrbitPath, xt, ← S.station_add, add_comm]
  have hhom_orb : Path.Homotopic ((stationOrbitPath S (s + t) x).cast rfl hx.symm)
      ((stationOrbitPath S t x).trans (stationOrbitPath S s xt)) := by
    rw [hp₁_eq, ← hp₂_eq]
    obtain ⟨H⟩ := hhomE
    exact ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun τ => (H.map_zero_left τ).trans rfl
      map_one_left := fun τ => (H.map_one_left τ).trans rfl
      prop' := fun σ τ hτ => H.prop' σ τ hτ }⟩
  rw [subgroupCover_mk_eq_of_path_homotopic S hx γ (stationOrbitPath S (s + t) x)
        ((stationOrbitPath S t x).trans (stationOrbitPath S s xt)) hhom_orb,
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc]

theorem stationFlowCov_neg_cancel (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (q : UnivCov S) :
    stationFlowCov S (-s) (stationFlowCov S s q) = q := by
  rw [← stationFlowCov_add, neg_add_cancel, stationFlowCov_zero]

/-- Rectangle homotopy in `S.exterior`: for any path `δ : Path x y` in `S.exterior` and `s : ℝ`,
`δ.trans (stationOrbitPath S s y)` is homotopic to `(stationOrbitPath S s x).trans (ψ_s ∘ δ)`. -/
theorem stationOrbitPath_comm_homotopic (S : SmoothVacuumBlackHoleExterior) (s : ℝ)
    {x y : S.exterior} (δ : Path x y) :
    let ψs : C(S.exterior, S.exterior) :=
      ⟨fun z => ⟨S.stationFlow s z.1, stationFlow_mem_exterior S s z.2⟩,
       ((stationFlow_contMDiff S s).continuous.comp continuous_subtype_val).subtype_mk _⟩
    Path.Homotopic (δ.trans (stationOrbitPath S s y))
      ((stationOrbitPath S s x).trans (δ.map ψs.continuous)) := by
  intro ψs
  let R : C(unitInterval × unitInterval, S.exterior) :=
    ⟨fun z => ⟨S.stationFlow ((z.1 : ℝ) * s) (δ z.2).1,
      stationFlow_mem_exterior S ((z.1 : ℝ) * s) (δ z.2).2⟩,
     (S.station_smooth.continuous.comp
       (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
         (continuous_subtype_val.comp (δ.continuous.comp continuous_snd)))).subtype_mk _⟩
  let e₁a : Path ((0 : unitInterval), (0 : unitInterval)) ((0 : unitInterval), (1 : unitInterval)) :=
    { toFun := fun t => (0, t)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl
      target' := rfl }
  let e₁b : Path ((0 : unitInterval), (1 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) :=
    { toFun := fun t => (t, 1)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let e₂a : Path ((0 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (0 : unitInterval)) :=
    { toFun := fun t => (t, 0)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let e₂b : Path ((1 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) :=
    { toFun := fun t => (1, t)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl
      target' := rfl }
  let sqHomFun (z : unitInterval × unitInterval) : unitInterval × unitInterval :=
    (⟨(1 - (z.1 : ℝ)) * ((e₁a.trans e₁b) z.2).1 + (z.1 : ℝ) * ((e₂a.trans e₂b) z.2).1,
      by nlinarith [z.1.2.1, z.1.2.2, ((e₁a.trans e₁b) z.2).1.2.1, ((e₂a.trans e₂b) z.2).1.2.1],
      by nlinarith [z.1.2.1, z.1.2.2, ((e₁a.trans e₁b) z.2).1.2.2, ((e₂a.trans e₂b) z.2).1.2.2]⟩,
     ⟨(1 - (z.1 : ℝ)) * ((e₁a.trans e₁b) z.2).2 + (z.1 : ℝ) * ((e₂a.trans e₂b) z.2).2,
      by nlinarith [z.1.2.1, z.1.2.2, ((e₁a.trans e₁b) z.2).2.2.1, ((e₂a.trans e₂b) z.2).2.2.1],
      by nlinarith [z.1.2.1, z.1.2.2, ((e₁a.trans e₁b) z.2).2.2.2, ((e₂a.trans e₂b) z.2).2.2.2]⟩)
  have hsqHom_cont : Continuous sqHomFun := by
    have hc1 : Continuous (e₁a.trans e₁b) := (e₁a.trans e₁b).continuous
    have hc2 : Continuous (e₂a.trans e₂b) := (e₂a.trans e₂b).continuous
    have hs : Continuous (fun z : unitInterval × unitInterval => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h1x : Continuous (fun z : unitInterval × unitInterval => (((e₁a.trans e₁b) z.2).1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (hc1.comp continuous_snd))
    have h2x : Continuous (fun z : unitInterval × unitInterval => (((e₂a.trans e₂b) z.2).1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (hc2.comp continuous_snd))
    have h1y : Continuous (fun z : unitInterval × unitInterval => (((e₁a.trans e₁b) z.2).2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (hc1.comp continuous_snd))
    have h2y : Continuous (fun z : unitInterval × unitInterval => (((e₂a.trans e₂b) z.2).2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (hc2.comp continuous_snd))
    exact ((((continuous_const.sub hs).mul h1x).add (hs.mul h2x)).subtype_mk _).prodMk
      ((((continuous_const.sub hs).mul h1y).add (hs.mul h2y)).subtype_mk _)
  have hsq : Path.Homotopic (e₁a.trans e₁b) (e₂a.trans e₂b) :=
    ⟨{ toFun := sqHomFun
       continuous_toFun := hsqHom_cont
       map_zero_left := fun t => by apply Prod.ext <;> apply Subtype.ext <;> simp [sqHomFun]
       map_one_left := fun t => by apply Prod.ext <;> apply Subtype.ext <;> simp [sqHomFun]
       prop' := fun tau_s t ht => by
         rcases ht with rfl | rfl
         · apply Prod.ext <;> apply Subtype.ext <;>
             simp [sqHomFun, (e₁a.trans e₁b).source, (e₂a.trans e₂b).source]
         · apply Prod.ext <;> apply Subtype.ext <;>
             simp [sqHomFun, (e₁a.trans e₁b).target, (e₂a.trans e₂b).target] }⟩
  have hmap := hsq.map R
  have hR00 : R (0, 0) = x := Subtype.ext (by simp [R, S.station_zero, δ.source])
  have hR11 : R (1, 1) = ψs y := Subtype.ext (by simp [R, ψs, δ.target])
  have h1 : ((e₁a.trans e₁b).map R.continuous).cast hR00.symm hR11.symm =
      δ.trans (stationOrbitPath S s y) := by
    ext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp [R, e₁a, e₁b, S.station_zero, stationOrbitPath, δ.target]
  have h2 : ((e₂a.trans e₂b).map R.continuous).cast hR00.symm hR11.symm =
      (stationOrbitPath S s x).trans (δ.map ψs.continuous) := by
    ext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp [R, e₂a, e₂b, stationOrbitPath, ψs, δ.source]
  rw [← h1, ← h2]
  obtain ⟨H⟩ := hmap
  exact ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun t => (H.map_zero_left t).trans rfl
    map_one_left := fun t => (H.map_one_left t).trans rfl
    prop' := fun tau_s t ht => H.prop' tau_s t ht }⟩

theorem stationFlowCov_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, OrbitSpace.Model5)) 𝓘(ℝ, OrbitSpace.Model5) ∞
      (fun z : ℝ × UnivCov S => stationFlowCov S z.1 z.2) := by
  rintro ⟨s₀, q₀⟩
  let r₀ := stationFlowCov S s₀ q₀
  let x₀ := covProj S q₀
  let y₀ := covProj S r₀
  let Ur := extBallSet S y₀
  have hUr_el : IsElementaryOpen Ur := isElementaryOpen_extBallSet S y₀
  have hy₀Ur : y₀ ∈ Ur := self_mem_extBallSet S y₀
  -- Choose `ε > 0` and open ball `Wq ⊆ extBallSet S x₀` around `x₀` so `stationFlow s w ∈ Ur`
  -- for all `|s - s₀| < ε` and `w ∈ Wq`.
  let ψMap : ℝ × S.exterior → S.exterior :=
    fun z => ⟨S.stationFlow z.1 z.2.1, stationFlow_mem_exterior S z.1 z.2.2⟩
  have hψ_cont : Continuous ψMap :=
    (S.station_smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have h0_mem : (s₀, x₀) ∈ ψMap ⁻¹' Ur := by
    change ψMap (s₀, x₀) ∈ Ur
    have : ψMap (s₀, x₀) = y₀ := (covProj_stationFlowCov S s₀ q₀).symm
    rw [this]; exact hy₀Ur
  obtain ⟨A, B, hAo, hBo, hs₀A, hx₀B, hAB⟩ :=
    isOpen_prod_iff.mp (hUr_el.1.preimage hψ_cont) s₀ x₀ h0_mem
  obtain ⟨ε, hε, hball_s⟩ := Metric.isOpen_iff.mp hAo s₀ hs₀A
  obtain ⟨r_w, _, _, hUW, hWel, hx₀W⟩ :=
    exists_chartBall_in_exterior S x₀ (hBo.inter (isElementaryOpen_extBallSet S x₀).1)
      ⟨hx₀B, self_mem_extBallSet S x₀⟩
  let Wq : Set S.exterior :=
    {y : S.exterior | y.1 ∈ (chartAt Coord5 x₀.1).source ∧
      coord5ToEuc5 (chartAt Coord5 x₀.1 y.1) ∈
        Metric.ball (coord5ToEuc5 (chartAt Coord5 x₀.1 x₀.1)) r_w}
  -- Show `(s, q) ∈ ball s₀ ε × basicOpen Wq q₀` maps into `basicOpen Ur r₀ = (covChart S r₀).source`
  have hmaps : ∀ s ∈ Metric.ball s₀ ε, ∀ q ∈ SubgroupCover.basicOpen Wq q₀,
      stationFlowCov S s q ∈ (covChart S r₀).source := by
    intro s hs q hq
    -- Revert `q₀` via `SubgroupCover.ind`
    have hgen : ∀ (x : S.exterior) (γ : Path.Homotopic.Quotient (baseExtPt S) x),
        x = x₀ → SubgroupCover.mk x γ = q₀ →
        stationFlowCov S s q ∈ SubgroupCover.basicOpen Ur (stationFlowCov S s₀ (SubgroupCover.mk x γ)) := by
      intro x γ hxEq hqEq
      rw [← hqEq, SubgroupCover.mem_basicOpen_mk_iff] at hq
      rcases hq with ⟨w, δ, hδ, rfl⟩
      rw [stationFlowCov_mk, stationFlowCov_mk, SubgroupCover.mem_basicOpen_mk_iff]
      let ψs : C(S.exterior, S.exterior) :=
        ⟨fun z => ⟨S.stationFlow s z.1, stationFlow_mem_exterior S s z.2⟩,
         ((stationFlow_contMDiff S s).continuous.comp continuous_subtype_val).subtype_mk _⟩
      -- Path inside `Ur` from `ψ_{s₀} x` to `ψ_s w`: first `τ ↦ ψ_{(1-τ)s₀ + τ s} x`, then `ψ_s ∘ δ`
      let segS : Path (ψMap (s₀, x)) (ψMap (s, x)) :=
        { toFun := fun τ => ψMap ((1 - (τ : ℝ)) * s₀ + (τ : ℝ) * s, x)
          continuous_toFun := hψ_cont.comp
            ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)).prodMk continuous_const)
          source' := by simp
          target' := by simp }
      have hsegS_in : Set.range segS ⊆ Ur := by
        rintro _ ⟨τ, rfl⟩
        apply hAB
        refine ⟨hball_s ?_, hxEq ▸ hx₀B⟩
        rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
        have hdiff : (1 - (τ : ℝ)) * s₀ + (τ : ℝ) * s - s₀ = (τ : ℝ) * (s - s₀) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg τ.2.1]
        calc (τ : ℝ) * |s - s₀| ≤ 1 * |s - s₀| := mul_le_mul_of_nonneg_right τ.2.2 (abs_nonneg _)
          _ = |s - s₀| := one_mul _
          _ < ε := hs
      have hδs_in : Set.range (δ.map ψs.continuous) ⊆ Ur := by
        rintro _ ⟨τ, rfl⟩
        show ψMap (s, δ τ) ∈ Ur
        exact hAB ⟨hball_s hs, (hUW (hδ ⟨τ, rfl⟩)).1⟩
      refine ⟨ψs w, segS.trans (δ.map ψs.continuous), ?_, ?_⟩
      · rintro _ ⟨τ, rfl⟩
        rw [Path.trans_apply]
        split_ifs
        · exact hsegS_in ⟨_, rfl⟩
        · exact hδs_in ⟨_, rfl⟩
      · have hcomm := Path.Homotopic.Quotient.eq.mpr (stationOrbitPath_comm_homotopic S s δ)
        -- Also `(stationOrbitPath S s₀ x).trans segS` is homotopic to `stationOrbitPath S s x`
        let lineX : C(ℝ, S.exterior) := ⟨fun u => ψMap (u, x), hψ_cont.comp (continuous_id.prodMk continuous_const)⟩
        let pa : Path (0 : ℝ) s₀ := ⟨⟨fun τ => (τ : ℝ) * s₀, continuous_subtype_val.mul continuous_const⟩, by simp, by simp⟩
        let pb : Path s₀ s := ⟨⟨fun τ => (1 - (τ : ℝ)) * s₀ + (τ : ℝ) * s,
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)⟩, by simp, by simp⟩
        let pc : Path (0 : ℝ) s := ⟨⟨fun τ => (τ : ℝ) * s, continuous_subtype_val.mul continuous_const⟩, by simp, by simp⟩
        have hhomR : Path.Homotopic (pa.trans pb) pc :=
          ⟨{ toFun := fun z => (1 - (z.1 : ℝ)) * (pa.trans pb) z.2 + (z.1 : ℝ) * pc z.2
             continuous_toFun :=
               ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                 ((pa.trans pb).continuous.comp continuous_snd)).add
               ((continuous_subtype_val.comp continuous_fst).mul (pc.continuous.comp continuous_snd))
             map_zero_left := fun _ => by simp
             map_one_left := fun _ => by simp
             prop' := fun _ t ht => by
               rcases ht with rfl | rfl
               · simp [(pa.trans pb).source, pc.source]
               · simp [(pa.trans pb).target, pc.target]; ring }⟩
        have hx0_cast : lineX 0 = x := Subtype.ext (S.station_zero x.1)
        have hpa_pb_eq : ((pa.trans pb).map lineX.continuous).cast hx0_cast.symm rfl =
            (stationOrbitPath S s₀ x).trans segS := by
          ext τ
          rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
          split_ifs <;> rfl
        have hpc_eq : (pc.map lineX.continuous).cast hx0_cast.symm rfl = stationOrbitPath S s x := by
          ext τ; rfl
        have horb_eq : (Path.Homotopic.Quotient.mk (stationOrbitPath S s₀ x)).trans
            (Path.Homotopic.Quotient.mk segS) =
            Path.Homotopic.Quotient.mk (stationOrbitPath S s x) := by
          rw [← Path.Homotopic.Quotient.mk_trans, ← hpa_pb_eq, ← hpc_eq,
              Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
          congr 1
          exact Path.Homotopic.Quotient.eq.mpr (hhomR.map lineX)
        congr 1
        exact (calc
          (γ.trans (Path.Homotopic.Quotient.mk (stationOrbitPath S s₀ x))).trans
              (Path.Homotopic.Quotient.mk (segS.trans (δ.map ψs.continuous)))
            = γ.trans ((Path.Homotopic.Quotient.mk (stationOrbitPath S s₀ x)).trans
                ((Path.Homotopic.Quotient.mk segS).trans
                  (Path.Homotopic.Quotient.mk (δ.map ψs.continuous)))) := by
                rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
          _ = γ.trans (((Path.Homotopic.Quotient.mk (stationOrbitPath S s₀ x)).trans
                (Path.Homotopic.Quotient.mk segS)).trans
                  (Path.Homotopic.Quotient.mk (δ.map ψs.continuous))) := by
                rw [← Path.Homotopic.Quotient.trans_assoc
                  (Path.Homotopic.Quotient.mk (stationOrbitPath S s₀ x))]
          _ = γ.trans ((Path.Homotopic.Quotient.mk (stationOrbitPath S s x)).trans
                (Path.Homotopic.Quotient.mk (δ.map ψs.continuous))) := by
                rw [horb_eq]
          _ = γ.trans ((Path.Homotopic.Quotient.mk δ).trans
                (Path.Homotopic.Quotient.mk (stationOrbitPath S s w))) := by
                rw [← Path.Homotopic.Quotient.mk_trans, ← hcomm,
                    Path.Homotopic.Quotient.mk_trans]
          _ = (γ.trans (Path.Homotopic.Quotient.mk δ)).trans
                (Path.Homotopic.Quotient.mk (stationOrbitPath S s w)) := by
                rw [← Path.Homotopic.Quotient.trans_assoc γ]).symm
    exact SubgroupCover.ind
      (motive := fun q' => covProj S q' = x₀ → q' = q₀ →
        stationFlowCov S s q ∈ SubgroupCover.basicOpen Ur (stationFlowCov S s₀ q'))
      (fun x γ hx hq' => hgen x γ hx hq') q₀ rfl rfl
  -- Now locally near `(s₀, q₀)`, `stationFlowCov S s q = covLocalLift S r₀ (S.stationFlow s (covProjM S q))`!
  let N : Set (ℝ × UnivCov S) := Metric.ball s₀ ε ×ˢ SubgroupCover.basicOpen Wq q₀
  have hNo : IsOpen N := Metric.isOpen_ball.prod (SubgroupCover.isOpen_basicOpen hWel hx₀W)
  have h0N : (s₀, q₀) ∈ N := ⟨Metric.mem_ball_self hε, SubgroupCover.mem_basicOpen_self hx₀W⟩
  have hev : (fun z : ℝ × UnivCov S => stationFlowCov S z.1 z.2) =ᶠ[𝓝 (s₀, q₀)]
      (covLocalLift S r₀ ∘ fun z : ℝ × UnivCov S => S.stationFlow z.1 (covProjM S z.2)) := by
    filter_upwards [hNo.mem_nhds h0N] with ⟨s, q⟩ ⟨hs, hq⟩
    have hmem_src : stationFlowCov S s q ∈ (covChart S r₀).source := hmaps s hs q hq
    have hU := SubgroupCover.proj_mem_of_mem_basicOpen hmem_src
    have h1 : covLocalLift S r₀ (covProjM S (stationFlowCov S s q)) = stationFlowCov S s q := by
      rw [covLocalLift_eq_of_mem S r₀ ⟨hU.1, hU.2⟩]
      exact (covChart S r₀).left_inv hmem_src
    rw [covProjM_stationFlowCov] at h1
    exact h1.symm
  have hbase_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, OrbitSpace.Model5)) 𝓘(ℝ, Coord5) ∞
      (fun z : ℝ × UnivCov S => S.stationFlow z.1 (covProjM S z.2)) (s₀, q₀) :=
    (S.station_smooth.comp (contMDiff_fst.prodMk ((covProjM_contMDiff S).comp contMDiff_snd))).contMDiffAt
  have hlift_sm : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞ (covLocalLift S r₀)
      (S.stationFlow s₀ (covProjM S q₀)) := by
    rw [← covProjM_stationFlowCov S s₀ q₀]
    exact covLocalLift_contMDiffAt S r₀
  exact (hlift_sm.comp (s₀, q₀) hbase_sm).congr_of_eventuallyEq hev

theorem stationFlowCov_contMDiff_slice (S : SmoothVacuumBlackHoleExterior) (s : ℝ) :
    ContMDiff 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) ∞ (stationFlowCov S s) :=
  (stationFlowCov_smooth S).comp (contMDiff_const.prodMk contMDiff_id)

theorem stationFlowCov_orbit_contMDiff (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, OrbitSpace.Model5) ∞ (fun s => stationFlowCov S s q) :=
  (stationFlowCov_smooth S).comp (contMDiff_id.prodMk contMDiff_const)

theorem stationFlowCov_isom (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (q : UnivCov S)
    (u v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q) :
    (gCov S).form (stationFlowCov S s q)
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) q u)
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) q v) =
    (gCov S).form q u v := by
  have hcomm : covProjM S ∘ stationFlowCov S s = S.stationFlow s ∘ covProjM S :=
    funext (covProjM_stationFlowCov S s)
  have hchain : ∀ w : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) q,
      mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (stationFlowCov S s q)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) (stationFlowCov S s) q w) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (covProjM S q)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) q w) := fun w => by
    have h1 := mfderiv_comp_apply q
      ((covProjM_contMDiff S).mdifferentiable (by simp) _)
      ((stationFlowCov_contMDiff_slice S s).mdifferentiable (by simp) _) w
    have h2 := mfderiv_comp_apply q
      ((stationFlow_contMDiff S s).mdifferentiable (by simp) _)
      ((covProjM_contMDiff S).mdifferentiable (by simp) _) w
    rw [← h1, hcomm, h2]
  rw [covProjM_metric_isometry, covProjM_metric_isometry,
      hchain u, hchain v, covProjM_stationFlowCov, S.station_isom]

/-- Lifted stationary Killing vector field `TCov S` on `UnivCov S`. -/
def TCov (S : SmoothVacuumBlackHoleExterior) :
    PseudoRiemannianMetric.TangentField 𝓘(ℝ, OrbitSpace.Model5) (UnivCov S) :=
  pullFieldCov S S.T

theorem stationFlowCov_curveVelocity (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) (s : ℝ) :
    curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) (fun u => stationFlowCov S u q) s =
      TCov S (stationFlowCov S s q) := by
  apply (mfderiv_covProjM_isInvertible S (stationFlowCov S s q)).injective
  rw [TCov, mfderiv_covProjM_pullFieldCov]
  unfold curveVelocity
  have h1 := mfderiv_comp_apply s
    ((covProjM_contMDiff S).mdifferentiable (by simp) _)
    ((stationFlowCov_orbit_contMDiff S q).mdifferentiable (by simp) _) (1 : ℝ)
  have hfun : covProjM S ∘ (fun u => stationFlowCov S u q) =
      fun u => S.stationFlow u (covProjM S q) :=
    funext fun u => covProjM_stationFlowCov S u q
  rw [← h1, hfun, covProjM_stationFlowCov]
  exact stationFlow_curveVelocity S (covProjM S q) s

/-- The open sheet of `covProj S ⁻¹' (extEndSet S)` containing `q : UnivCov S`. -/
abbrev endSheet (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S) : Set (UnivCov S) :=
  SubgroupCover.basicOpen (extEndSet S) q

theorem isOpen_endSheet (S : SmoothVacuumBlackHoleExterior) {q : UnivCov S}
    (hq : covProj S q ∈ extEndSet S) : IsOpen (endSheet S q) :=
  SubgroupCover.isOpen_basicOpen (isElementaryOpen_extEndSet S) hq

theorem mem_endSheet_self (S : SmoothVacuumBlackHoleExterior) {q : UnivCov S}
    (hq : covProj S q ∈ extEndSet S) : q ∈ endSheet S q :=
  SubgroupCover.mem_basicOpen_self hq

theorem endSheet_eq_of_mem (S : SmoothVacuumBlackHoleExterior) {q w : UnivCov S}
    (hw : w ∈ endSheet S q) : endSheet S w = endSheet S q :=
  SubgroupCover.basicOpen_eq_of_mem hw

theorem stationFlowCov_mem_endSheet (S : SmoothVacuumBlackHoleExterior) (s : ℝ)
    {q : UnivCov S} (hq : covProj S q ∈ extEndSet S) :
    stationFlowCov S s q ∈ endSheet S q := by
  have hgen : ∀ (x : S.exterior) (γ : Path.Homotopic.Quotient (baseExtPt S) x),
      x ∈ extEndSet S →
      stationFlowCov S s (SubgroupCover.mk x γ) ∈ endSheet S (SubgroupCover.mk x γ) := by
    intro x γ hx
    rw [stationFlowCov_mk, SubgroupCover.mem_basicOpen_mk_iff]
    refine ⟨⟨S.stationFlow s x.1, stationFlow_mem_exterior S s x.2⟩,
      stationOrbitPath S s x, ?_, rfl⟩
    rintro _ ⟨τ, rfl⟩
    exact stationFlow_mem_endRegion S ((τ : ℝ) * s) hx
  revert hq
  exact SubgroupCover.ind
    (motive := fun q => covProj S q ∈ extEndSet S → stationFlowCov S s q ∈ endSheet S q)
    (fun x γ hx => hgen x γ hx) q

/-- Smooth asymptotic coordinate parameterization `endDomain S.R_end → UnivCov S` of the sheet
`endSheet S q` (for `covProj S q ∈ extEndSet S`). -/
def endSheetChart (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) (x : Coord5) : UnivCov S :=
  if hx : x ∈ endDomain S.R_end then
    sectionBasicOpen S (isElementaryOpen_extEndSet S) hq
      ⟨⟨S.endChart x, endRegion_subset_exterior S ⟨x, hx, rfl⟩⟩, ⟨x, hx, rfl⟩⟩
  else q

theorem endSheetChart_mem (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    endSheetChart S q hq x ∈ endSheet S q := by
  simp only [endSheetChart, hx, ↓reduceDIte]
  exact sectionBasicOpen_mem S (isElementaryOpen_extEndSet S) hq _

theorem covProjM_endSheetChart (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    covProjM S (endSheetChart S q hq x) = S.endChart x := by
  simp only [endSheetChart, hx, ↓reduceDIte]
  exact congrArg Subtype.val (covProj_sectionBasicOpen S (isElementaryOpen_extEndSet S) hq _)

theorem endSheetChart_left_inv (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    S.endChartInv (covProjM S (endSheetChart S q hq x)) = x := by
  rw [covProjM_endSheetChart S q hq hx]
  exact S.endChart_left_inv x hx

theorem endSheetChart_right_inv (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) {w : UnivCov S} (hw : w ∈ endSheet S q) :
    endSheetChart S q hq (S.endChartInv (covProjM S w)) = w ∧
      S.endChartInv (covProjM S w) ∈ endDomain S.R_end := by
  have hw_ext : covProj S w ∈ extEndSet S := SubgroupCover.proj_mem_of_mem_basicOpen hw
  rcases hw_ext with ⟨x, hx, hxe⟩
  have hx_eq : S.endChartInv (covProjM S w) = x := by
    change S.endChartInv (covProj S w).1 = x
    rw [← hxe, S.endChart_left_inv x hx]
  rw [hx_eq]
  refine ⟨?_, hx⟩
  simp only [endSheetChart, hx, ↓reduceDIte]
  have hsub : (⟨⟨S.endChart x, endRegion_subset_exterior S ⟨x, hx, rfl⟩⟩, ⟨x, hx, rfl⟩⟩ : extEndSet S) =
      ⟨covProj S w, ⟨x, hx, hxe⟩⟩ := by
    apply Subtype.ext; apply Subtype.ext
    exact hxe
  rw [hsub]
  exact sectionBasicOpen_covProj S (isElementaryOpen_extEndSet S) hq hw

theorem endSheetChart_station (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) (s : ℝ) {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    endSheetChart S q hq (timeShift5 s x) = stationFlowCov S s (endSheetChart S q hq x) := by
  have hxs : timeShift5 s x ∈ endDomain S.R_end := by
    simpa [endDomain, spatialRadius_timeShift5] using hx
  have h1 : endSheetChart S q hq (timeShift5 s x) ∈ endSheet S q :=
    endSheetChart_mem S q hq hxs
  have h2 : stationFlowCov S s (endSheetChart S q hq x) ∈ endSheet S q := by
    have hm := endSheetChart_mem S q hq hx
    have heq := endSheet_eq_of_mem S hm
    rw [← heq]
    exact stationFlowCov_mem_endSheet S s (SubgroupCover.proj_mem_of_mem_basicOpen hm)
  refine SubgroupCover.eq_of_mem_basicOpen_of_proj_eq (isElementaryOpen_extEndSet S) h1 h2 ?_
  apply Subtype.ext
  change covProjM S (endSheetChart S q hq (timeShift5 s x)) =
    covProjM S (stationFlowCov S s (endSheetChart S q hq x))
  rw [covProjM_endSheetChart S q hq hxs, covProjM_stationFlowCov,
      covProjM_endSheetChart S q hq hx, S.endChart_station s x hx]

theorem endSheetChart_contMDiffOn (S : SmoothVacuumBlackHoleExterior) (q : UnivCov S)
    (hq : covProj S q ∈ extEndSet S) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞ (endSheetChart S q hq)
      (endDomain S.R_end) := by
  intro x₀ hx₀
  apply ContMDiffAt.contMDiffWithinAt
  let w₀ := endSheetChart S q hq x₀
  have hcont_chart : ContinuousOn (endSheetChart S q hq) (endDomain S.R_end) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let D := endDomain S.R_end
    let gSub : D → UnivCov S :=
      sectionBasicOpen S (isElementaryOpen_extEndSet S) hq ∘
        fun x : D =>
          (⟨⟨S.endChart x.1, endRegion_subset_exterior S ⟨x.1, x.2, rfl⟩⟩,
            ⟨x.1, x.2, rfl⟩⟩ : extEndSet S)
    have hgSub_cont : Continuous gSub :=
      (continuous_sectionBasicOpen S (isElementaryOpen_extEndSet S) hq).comp
        (((S.endChart_smooth.continuousOn.comp_continuous continuous_subtype_val
          fun x => x.2).subtype_mk _).subtype_mk _)
    convert hgSub_cont using 1
    funext ⟨y, hy⟩
    simp [endSheetChart, gSub, D, hy]
  have hev : endSheetChart S q hq =ᶠ[𝓝 x₀] covLocalLift S w₀ ∘ S.endChart := by
    have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ endDomain S.R_end :=
      (isOpen_endDomain S.R_end).mem_nhds hx₀
    have h2 : ∀ᶠ x in 𝓝 x₀, endSheetChart S q hq x ∈ (covChart S w₀).source :=
      (hcont_chart.continuousAt ((isOpen_endDomain S.R_end).mem_nhds hx₀)).eventually
        ((covChart S w₀).open_source.mem_nhds (mem_chart_source OrbitSpace.Model5 w₀))
    filter_upwards [h1, h2] with x hx hsrc
    have hU := SubgroupCover.proj_mem_of_mem_basicOpen hsrc
    have hleft : covLocalLift S w₀ (covProjM S (endSheetChart S q hq x)) = endSheetChart S q hq x := by
      rw [covLocalLift_eq_of_mem S w₀ ⟨hU.1, hU.2⟩]
      exact (covChart S w₀).left_inv hsrc
    rw [covProjM_endSheetChart S q hq hx] at hleft
    exact hleft.symm
  have hend_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ S.endChart x₀ :=
    S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx₀)
  have hlift_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞ (covLocalLift S w₀)
      (S.endChart x₀) := by
    rw [← covProjM_endSheetChart S q hq hx₀]
    exact covLocalLift_contMDiffAt S w₀
  exact (hlift_at.comp x₀ hend_at).congr_of_eventuallyEq hev

/-- Project a `SmoothCurvePiece` in `UnivCov S` to `S.M` (landing in `S.exterior`). -/
def projectPiece (S : SmoothVacuumBlackHoleExterior) {p q : UnivCov S}
    (c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) p q) :
    SmoothCurvePiece 𝓘(ℝ, Coord5) (covProjM S p) (covProjM S q) where
  start := c.start
  finish := c.finish
  ordered := c.ordered
  curve := covProjM S ∘ c.curve
  start_eq := congrArg (covProjM S) c.start_eq
  finish_eq := congrArg (covProjM S) c.finish_eq
  smooth t ht := ((covProjM_contMDiff S) (c.curve t)).comp t (c.smooth t ht)

theorem curveVelocity_projectPiece (S : SmoothVacuumBlackHoleExterior) {p q : UnivCov S}
    (c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) p q) {t : ℝ}
    (ht : t ∈ Icc c.start c.finish) :
    curveVelocity (I := 𝓘(ℝ, Coord5)) (projectPiece S c).curve t =
      mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (c.curve t)
        (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) c.curve t) :=
  mfderiv_comp_apply t
    ((covProjM_contMDiff S).mdifferentiable (by simp) (c.curve t))
    ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)

theorem projectPiece_isFutureCausal (S : SmoothVacuumBlackHoleExterior) {p q : UnivCov S}
    {c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) p q}
    (hc : c.IsFutureCausal (timeOrientCov S)) :
    (projectPiece S c).IsFutureCausal S.timeOrient := by
  intro t ht
  obtain ⟨⟨h1, h2⟩, hnz⟩ := hc t ht
  rw [curveVelocity_projectPiece S c ht]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [covProjM_metric_isometry] at h1
    exact h1
  · rw [covProjM_metric_isometry] at h2
    have hT : (timeOrientCov S).field (c.curve t) = pullFieldCov S S.timeOrient.field (c.curve t) := rfl
    rw [hT, mfderiv_covProjM_pullFieldCov] at h2
    exact h2
  · intro h0
    exact hnz ((covTangentEquiv S (c.curve t)).injective (h0.trans (map_zero _).symm))

theorem projectPiece_mapsTo_exterior (S : SmoothVacuumBlackHoleExterior) {p q : UnivCov S}
    (c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) p q) :
    MapsTo (projectPiece S c).curve (Icc c.start c.finish) S.exterior :=
  fun t _ => covProjM_mem_exterior S (c.curve t)

/-- Project any causal chain in `UnivCov S` to a `CausalChainWithin S.exterior` in `S.M`. -/
def projectCausalChain (S : SmoothVacuumBlackHoleExterior) :
    ∀ {p q : UnivCov S}, (timeOrientCov S).CausalChainWithin univ p q →
      S.timeOrient.CausalChainWithin S.exterior (covProjM S p) (covProjM S q)
  | _, _, .nil p _ => .nil (covProjM S p) (covProjM_mem_exterior S p)
  | _, _, .snoc prev c hc _ =>
      .snoc (projectCausalChain S prev) (projectPiece S c)
        (projectPiece_isFutureCausal S hc) (projectPiece_mapsTo_exterior S c)

theorem image_projectCausalChain (S : SmoothVacuumBlackHoleExterior) {p q : UnivCov S}
    (P : (timeOrientCov S).CausalChainWithin univ p q) :
    (projectCausalChain S P).image = covProjM S '' P.image := by
  induction P with
  | nil _ => simp [projectCausalChain, TimeOrientation.CausalChainWithin.image]
  | snoc prev c hc _ ih =>
    simp only [projectCausalChain, TimeOrientation.CausalChainWithin.image, ih, image_union]
    congr 1
    ext y
    simp [projectPiece]

/-- Endpoint in `UnivCov S` obtained by transporting a lift `q₀` of `p ∈ S.exterior` along a path
`α : Path ⟨p, hp⟩ ⟨r, hr⟩` in `S.exterior`. -/
def transportCovAlongPath (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (hp : p ∈ S.exterior) (hr : r ∈ S.exterior)
    (α : Path (⟨p, hp⟩ : S.exterior) ⟨r, hr⟩) (q₀ : UnivCov S) : UnivCov S :=
  Quotient.liftOn q₀
    (fun z : (x : S.exterior) × Path.Homotopic.Quotient (baseExtPt S) x =>
      if hzx : z.1 = ⟨p, hp⟩ then
        SubgroupCover.mk ⟨r, hr⟩ ((z.2.cast rfl hzx.symm).trans (Path.Homotopic.Quotient.mk α))
      else q₀)
    (by
      rintro ⟨x₁, γ₁⟩ ⟨x₂, γ₂⟩ hrel
      obtain ⟨hx, hmem⟩ := hrel
      dsimp only at hx hmem
      subst hx
      by_cases hzx : x₁ = ⟨p, hp⟩
      · subst hzx
        simp only [↓reduceDIte, Path.Homotopic.Quotient.cast_rfl_rfl]
        exact SubgroupCover.mk_trans_eq_of_mk_eq
          (SubgroupCover.mk_eq_mk_same_iff.mpr (by
            simpa [Path.Homotopic.Quotient.cast_rfl_rfl] using hmem))
          (Path.Homotopic.Quotient.mk α)
      · simp [hzx])

theorem transportCovAlongPath_mk (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (hp : p ∈ S.exterior) (hr : r ∈ S.exterior)
    (α : Path (⟨p, hp⟩ : S.exterior) ⟨r, hr⟩)
    (x : S.exterior) (γ : Path.Homotopic.Quotient (baseExtPt S) x) (hx : x.1 = p) :
    transportCovAlongPath S hp hr α (SubgroupCover.mk x γ) =
      SubgroupCover.mk ⟨r, hr⟩ ((γ.cast rfl (Subtype.ext hx.symm)).trans (Path.Homotopic.Quotient.mk α)) := by
  have hzx : x = ⟨p, hp⟩ := Subtype.ext hx
  change (if h : x = ⟨p, hp⟩ then _ else _) = _
  simp [hzx]

/-- Clamped parameter into `[c.start, c.finish]` for lifting exterior curve pieces. -/
def pieceClamp (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r) (t : ℝ) : ℝ :=
  max c.start (min c.finish t)

theorem pieceClamp_mem (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r) (t : ℝ) :
    pieceClamp S c t ∈ Icc c.start c.finish :=
  ⟨le_max_left _ _, max_le c.ordered.le (min_le_left _ _)⟩

theorem pieceClamp_eq (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r) {t : ℝ} (ht : t ∈ Icc c.start c.finish) :
    pieceClamp S c t = t := by
  simp [pieceClamp, min_eq_right ht.2, max_eq_right ht.1]

def pieceExtCurve (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior) (t : ℝ) : S.exterior :=
  ⟨c.curve (pieceClamp S c t), hsub (pieceClamp_mem S c t)⟩

theorem pieceExtCurve_continuous (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior) :
    Continuous (pieceExtCurve S c hsub) := by
  have hc_on : ContinuousOn c.curve (Icc c.start c.finish) :=
    fun t ht => (c.smooth t ht).continuousAt.continuousWithinAt
  have hclamp_cont : Continuous (pieceClamp S c) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact (hc_on.comp_continuous hclamp_cont (pieceClamp_mem S c)).subtype_mk _

def piecePrefixPath (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (hp : p ∈ S.exterior) (t : ℝ) :
    Path (⟨p, hp⟩ : S.exterior) (pieceExtCurve S c hsub t) where
  toFun s := pieceExtCurve S c hsub ((1 - (s : ℝ)) * c.start + (s : ℝ) * pieceClamp S c t)
  continuous_toFun := (pieceExtCurve_continuous S c hsub).comp
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const))
  source' := Subtype.ext (by
    have h0 : (1 - ((0 : unitInterval) : ℝ)) * c.start +
        ((0 : unitInterval) : ℝ) * pieceClamp S c t = c.start := by simp
    change c.curve (pieceClamp S c ((1 - ((0 : unitInterval) : ℝ)) * c.start +
      ((0 : unitInterval) : ℝ) * pieceClamp S c t)) = p
    rw [h0, pieceClamp_eq S c ⟨le_rfl, c.ordered.le⟩, c.start_eq])
  target' := Subtype.ext (by
    have h1 : (1 - ((1 : unitInterval) : ℝ)) * c.start +
        ((1 : unitInterval) : ℝ) * pieceClamp S c t = pieceClamp S c t := by simp
    change c.curve (pieceClamp S c ((1 - ((1 : unitInterval) : ℝ)) * c.start +
      ((1 : unitInterval) : ℝ) * pieceClamp S c t)) = c.curve (pieceClamp S c t)
    rw [h1, pieceClamp_eq S c (pieceClamp_mem S c t)])

def pieceLiftCurve (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) (t : ℝ) : UnivCov S :=
  transportCovAlongPath S (hq₀ ▸ covProjM_mem_exterior S q₀)
    (pieceExtCurve S c hsub t).2
    (piecePrefixPath S c hsub (hq₀ ▸ covProjM_mem_exterior S q₀) t) q₀

theorem covProj_pieceLiftCurve (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) (t : ℝ) :
    covProj S (pieceLiftCurve S c hsub q₀ hq₀ t) = pieceExtCurve S c hsub t := by
  dsimp only [pieceLiftCurve]
  refine SubgroupCover.ind
    (motive := fun q => ∀ (hp' : p ∈ S.exterior), covProjM S q = p →
      covProj S (transportCovAlongPath S hp' (pieceExtCurve S c hsub t).2
        (piecePrefixPath S c hsub hp' t) q) = pieceExtCurve S c hsub t)
    (fun x γ hp' hx => ?_) q₀ (hq₀ ▸ covProjM_mem_exterior S q₀) hq₀
  rw [transportCovAlongPath_mk S hp' (pieceExtCurve S c hsub t).2 _ x γ hx]
  rfl

theorem covProjM_pieceLiftCurve (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) {t : ℝ}
    (ht : t ∈ Icc c.start c.finish) :
    covProjM S (pieceLiftCurve S c hsub q₀ hq₀ t) = c.curve t := by
  change (covProj S (pieceLiftCurve S c hsub q₀ hq₀ t)).1 = c.curve t
  rw [covProj_pieceLiftCurve]
  simp [pieceExtCurve, pieceClamp_eq S c ht]

def pieceSmoothCurve (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) (t : ℝ) : UnivCov S :=
  if t < c.start then covLocalLift S (pieceLiftCurve S c hsub q₀ hq₀ c.start) (c.curve t)
  else if c.finish < t then covLocalLift S (pieceLiftCurve S c hsub q₀ hq₀ c.finish) (c.curve t)
  else pieceLiftCurve S c hsub q₀ hq₀ t

theorem pieceSmoothCurve_on_Icc (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) {t : ℝ}
    (ht : t ∈ Icc c.start c.finish) :
    pieceSmoothCurve S c hsub q₀ hq₀ t = pieceLiftCurve S c hsub q₀ hq₀ t := by
  simp only [pieceSmoothCurve, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte]

theorem pieceLiftCurve_local_sheet (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀,
      pieceLiftCurve S c hsub q₀ hq₀ t ∈
        (covChart S (pieceLiftCurve S c hsub q₀ hq₀ t₀)).source := by
  let Ut₀ := extBallSet S (covProj S (pieceLiftCurve S c hsub q₀ hq₀ t₀))
  have hUel := isElementaryOpen_extBallSet S (covProj S (pieceLiftCurve S c hsub q₀ hq₀ t₀))
  have hγt₀ : pieceExtCurve S c hsub t₀ ∈ Ut₀ := by
    rw [← covProj_pieceLiftCurve S c hsub q₀ hq₀ t₀]; exact self_mem_extBallSet S _
  have hpre : IsOpen ((pieceExtCurve S c hsub) ⁻¹' Ut₀) :=
    hUel.1.preimage (pieceExtCurve_continuous S c hsub)
  have hclamp_cont : Continuous (pieceClamp S c) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hpre2 : ∀ᶠ t in 𝓝 t₀, ∀ s : unitInterval,
      pieceExtCurve S c hsub ((1 - (s : ℝ)) * pieceClamp S c t₀ + (s : ℝ) * pieceClamp S c t) ∈ Ut₀ := by
    have hγ_clamp0 : pieceExtCurve S c hsub (pieceClamp S c t₀) ∈ Ut₀ := by
      have : pieceExtCurve S c hsub (pieceClamp S c t₀) = pieceExtCurve S c hsub t₀ := by
        simp only [pieceExtCurve]
        congr 1; exact congrArg c.curve (pieceClamp_eq S c (pieceClamp_mem S c t₀))
      rw [this]; exact hγt₀
    obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.mp hpre (pieceClamp S c t₀) hγ_clamp0
    filter_upwards [hclamp_cont.continuousAt.eventually
      (Metric.ball_mem_nhds (pieceClamp S c t₀) hδ')] with t ht s
    apply hball'
    change pieceClamp S c t ∈ Metric.ball (pieceClamp S c t₀) δ' at ht
    rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
    have hdiff : (1 - (s : ℝ)) * pieceClamp S c t₀ + (s : ℝ) * pieceClamp S c t - pieceClamp S c t₀ =
        (s : ℝ) * (pieceClamp S c t - pieceClamp S c t₀) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg s.2.1]
    calc (s : ℝ) * |pieceClamp S c t - pieceClamp S c t₀| ≤
          1 * |pieceClamp S c t - pieceClamp S c t₀| :=
          mul_le_mul_of_nonneg_right s.2.2 (abs_nonneg _)
      _ = |pieceClamp S c t - pieceClamp S c t₀| := one_mul _
      _ < δ' := ht
  filter_upwards [hpre2] with t hseg_in
  let stepP : Path (pieceExtCurve S c hsub t₀) (pieceExtCurve S c hsub t) :=
    { toFun := fun s =>
        pieceExtCurve S c hsub ((1 - (s : ℝ)) * pieceClamp S c t₀ + (s : ℝ) * pieceClamp S c t)
      continuous_toFun := (pieceExtCurve_continuous S c hsub).comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
      source' := by
        have h0 : (1 - ((0 : unitInterval) : ℝ)) * pieceClamp S c t₀ +
            ((0 : unitInterval) : ℝ) * pieceClamp S c t = pieceClamp S c t₀ := by simp
        change pieceExtCurve S c hsub ((1 - ((0 : unitInterval) : ℝ)) * pieceClamp S c t₀ +
          ((0 : unitInterval) : ℝ) * pieceClamp S c t) = pieceExtCurve S c hsub t₀
        rw [h0]
        simp only [pieceExtCurve]
        congr 1; exact congrArg c.curve (pieceClamp_eq S c (pieceClamp_mem S c t₀))
      target' := by
        have h1 : (1 - ((1 : unitInterval) : ℝ)) * pieceClamp S c t₀ +
            ((1 : unitInterval) : ℝ) * pieceClamp S c t = pieceClamp S c t := by simp
        change pieceExtCurve S c hsub ((1 - ((1 : unitInterval) : ℝ)) * pieceClamp S c t₀ +
          ((1 : unitInterval) : ℝ) * pieceClamp S c t) = pieceExtCurve S c hsub t
        rw [h1]
        simp only [pieceExtCurve]
        congr 1; exact congrArg c.curve (pieceClamp_eq S c (pieceClamp_mem S c t)) }
  have hpeq_gen : ∀ (hp' : p ∈ S.exterior),
      (Path.Homotopic.Quotient.mk (piecePrefixPath S c hsub hp' t₀)).trans
        (Path.Homotopic.Quotient.mk stepP) =
      Path.Homotopic.Quotient.mk (piecePrefixPath S c hsub hp' t) := by
    intro hp'
    let segMap : C(Icc c.start c.finish, S.exterior) :=
      ⟨fun u => pieceExtCurve S c hsub u.1,
       (pieceExtCurve_continuous S c hsub).comp continuous_subtype_val⟩
    let aPt : Icc c.start c.finish := ⟨c.start, le_rfl, c.ordered.le⟩
    let bPt : Icc c.start c.finish := ⟨pieceClamp S c t₀, pieceClamp_mem S c t₀⟩
    let cPt : Icc c.start c.finish := ⟨pieceClamp S c t, pieceClamp_mem S c t⟩
    let q1 : Path aPt bPt :=
      { toFun := fun s => ⟨(1 - (s : ℝ)) * c.start + (s : ℝ) * pieceClamp S c t₀,
          ⟨by nlinarith [s.2.1, s.2.2, (pieceClamp_mem S c t₀).1],
           by nlinarith [s.2.1, s.2.2, c.ordered.le, (pieceClamp_mem S c t₀).2]⟩⟩
        continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _
        source' := Subtype.ext (by simp [aPt])
        target' := Subtype.ext (by simp [bPt]) }
    let q2 : Path bPt cPt :=
      { toFun := fun s => ⟨(1 - (s : ℝ)) * pieceClamp S c t₀ + (s : ℝ) * pieceClamp S c t,
          ⟨by nlinarith [s.2.1, s.2.2, (pieceClamp_mem S c t₀).1, (pieceClamp_mem S c t).1],
           by nlinarith [s.2.1, s.2.2, (pieceClamp_mem S c t₀).2, (pieceClamp_mem S c t).2]⟩⟩
        continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _
        source' := Subtype.ext (by simp [bPt])
        target' := Subtype.ext (by simp [cPt]) }
    let q3 : Path aPt cPt :=
      { toFun := fun s => ⟨(1 - (s : ℝ)) * c.start + (s : ℝ) * pieceClamp S c t,
          ⟨by nlinarith [s.2.1, s.2.2, (pieceClamp_mem S c t).1],
           by nlinarith [s.2.1, s.2.2, c.ordered.le, (pieceClamp_mem S c t).2]⟩⟩
        continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _
        source' := Subtype.ext (by simp [aPt])
        target' := Subtype.ext (by simp [cPt]) }
    have hhomIcc : Path.Homotopic (q1.trans q2) q3 :=
      ⟨{ toFun := fun z =>
           ⟨(1 - (z.1 : ℝ)) * ((q1.trans q2) z.2).1 + (z.1 : ℝ) * (q3 z.2).1,
            ⟨by nlinarith [z.1.2.1, z.1.2.2, ((q1.trans q2) z.2).2.1, (q3 z.2).2.1],
             by nlinarith [z.1.2.1, z.1.2.2, ((q1.trans q2) z.2).2.2, (q3 z.2).2.2]⟩⟩
         continuous_toFun := by
           have hs : Continuous (fun z : unitInterval × unitInterval => (z.1 : ℝ)) :=
             continuous_subtype_val.comp continuous_fst
           exact (((continuous_const.sub hs).mul
             (continuous_subtype_val.comp ((q1.trans q2).continuous.comp continuous_snd))).add
             (hs.mul (continuous_subtype_val.comp (q3.continuous.comp continuous_snd)))).subtype_mk _
         map_zero_left := fun s => Subtype.ext (by simp)
         map_one_left := fun s => Subtype.ext (by simp)
         prop' := fun tau_s s hs => by
           rcases hs with rfl | rfl
           · exact Subtype.ext (by simp [(q1.trans q2).source, q3.source]; ring)
           · exact Subtype.ext (by simp [(q1.trans q2).target, q3.target]; ring) }⟩
    have hmap := hhomIcc.map segMap
    have h0eq : segMap aPt = ⟨p, hp'⟩ :=
      Subtype.ext (by
        change c.curve (pieceClamp S c c.start) = p
        rw [pieceClamp_eq S c ⟨le_rfl, c.ordered.le⟩, c.start_eq])
    have h1eq : segMap cPt = pieceExtCurve S c hsub t :=
      Subtype.ext (by simp [segMap, cPt, pieceExtCurve, pieceClamp_eq S c (pieceClamp_mem S c t)])
    have h12_eq : ((q1.trans q2).map segMap.continuous).cast h0eq.symm h1eq.symm =
        (piecePrefixPath S c hsub hp' t₀).trans stepP := by
      ext s
      rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    have h3_eq : (q3.map segMap.continuous).cast h0eq.symm h1eq.symm =
        piecePrefixPath S c hsub hp' t := by
      ext s; rfl
    rw [← Path.Homotopic.Quotient.mk_trans, ← h12_eq, ← h3_eq,
        Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
    congr 1
    exact Path.Homotopic.Quotient.eq.mpr hmap
  change pieceLiftCurve S c hsub q₀ hq₀ t ∈
    SubgroupCover.basicOpen Ut₀ (pieceLiftCurve S c hsub q₀ hq₀ t₀)
  have hmem : ∀ (U : Set S.exterior),
      (∀ s : unitInterval,
        pieceExtCurve S c hsub ((1 - (s : ℝ)) * pieceClamp S c t₀ + (s : ℝ) * pieceClamp S c t) ∈ U) →
      pieceLiftCurve S c hsub q₀ hq₀ t ∈
        SubgroupCover.basicOpen U (pieceLiftCurve S c hsub q₀ hq₀ t₀) := by
    dsimp only [pieceLiftCurve]
    refine SubgroupCover.ind
      (motive := fun q => ∀ (hp' : p ∈ S.exterior), covProjM S q = p →
        ∀ (U : Set S.exterior),
          (∀ s : unitInterval,
            pieceExtCurve S c hsub ((1 - (s : ℝ)) * pieceClamp S c t₀ + (s : ℝ) * pieceClamp S c t) ∈ U) →
          transportCovAlongPath S hp' (pieceExtCurve S c hsub t).2
            (piecePrefixPath S c hsub hp' t) q ∈
            SubgroupCover.basicOpen U (transportCovAlongPath S hp' (pieceExtCurve S c hsub t₀).2
              (piecePrefixPath S c hsub hp' t₀) q))
      (fun x γ hp' hq₀' U hseg => ?_) q₀ (hq₀ ▸ covProjM_mem_exterior S q₀) hq₀
    rw [transportCovAlongPath_mk S hp' (pieceExtCurve S c hsub t).2 _ x γ hq₀',
        transportCovAlongPath_mk S hp' (pieceExtCurve S c hsub t₀).2 _ x γ hq₀',
        SubgroupCover.mem_basicOpen_mk_iff]
    refine ⟨pieceExtCurve S c hsub t, stepP, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩; exact hseg s
    · rw [Path.Homotopic.Quotient.trans_assoc, hpeq_gen hp']
  exact hmem Ut₀ hseg_in

theorem pieceSmoothCurve_eventuallyEq_covLocalLift (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc c.start c.finish) :
    pieceSmoothCurve S c hsub q₀ hq₀ =ᶠ[𝓝 t₀]
        fun t => covLocalLift S (pieceLiftCurve S c hsub q₀ hq₀ t₀) (c.curve t) := by
  by_cases h1 : t₀ = c.start
  · subst h1
    obtain ⟨η, hη, hsheetS⟩ :=
      Metric.eventually_nhds_iff.mp (pieceLiftCurve_local_sheet S c hsub q₀ hq₀ c.start)
    let ρ := min η (c.finish - c.start)
    have hρ : 0 < ρ := lt_min hη (sub_pos.mpr c.ordered)
    filter_upwards [Metric.ball_mem_nhds c.start hρ] with t ht
    have ht_η : t ∈ Metric.ball c.start η :=
      Metric.ball_subset_ball (min_le_left _ _) ht
    have ht_le_fin : t ≤ c.finish := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have : |t - c.start| < c.finish - c.start :=
        lt_of_lt_of_le ht (min_le_right _ _)
      linarith [(abs_lt.mp this).2]
    by_cases hlt : t < c.start
    · simp [pieceSmoothCurve, hlt]
    · have ht_ge : c.start ≤ t := not_lt.mp hlt
      rw [pieceSmoothCurve_on_Icc S c hsub q₀ hq₀ ⟨ht_ge, ht_le_fin⟩]
      have hsrc := hsheetS ht_η
      have hU := SubgroupCover.proj_mem_of_mem_basicOpen hsrc
      rw [← covProjM_pieceLiftCurve S c hsub q₀ hq₀ ⟨ht_ge, ht_le_fin⟩,
          covLocalLift_eq_of_mem S (pieceLiftCurve S c hsub q₀ hq₀ c.start) ⟨hU.1, hU.2⟩]
      exact ((covChart S (pieceLiftCurve S c hsub q₀ hq₀ c.start)).left_inv hsrc).symm
  · by_cases h2 : t₀ = c.finish
    · subst h2
      obtain ⟨η, hη, hsheetF⟩ :=
        Metric.eventually_nhds_iff.mp (pieceLiftCurve_local_sheet S c hsub q₀ hq₀ c.finish)
      let ρ := min η (c.finish - c.start)
      have hρ : 0 < ρ := lt_min hη (sub_pos.mpr c.ordered)
      filter_upwards [Metric.ball_mem_nhds c.finish hρ] with t ht
      have ht_η : t ∈ Metric.ball c.finish η :=
        Metric.ball_subset_ball (min_le_left _ _) ht
      have ht_ge_st : c.start ≤ t := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have : |t - c.finish| < c.finish - c.start :=
          lt_of_lt_of_le ht (min_le_right _ _)
        linarith [(abs_lt.mp this).1]
      by_cases hgt : c.finish < t
      · have hnotlt : ¬ t < c.start := by linarith
        simp [pieceSmoothCurve, hnotlt, hgt]
      · have ht_le : t ≤ c.finish := not_lt.mp hgt
        rw [pieceSmoothCurve_on_Icc S c hsub q₀ hq₀ ⟨ht_ge_st, ht_le⟩]
        have hsrc := hsheetF ht_η
        have hU := SubgroupCover.proj_mem_of_mem_basicOpen hsrc
        rw [← covProjM_pieceLiftCurve S c hsub q₀ hq₀ ⟨ht_ge_st, ht_le⟩,
            covLocalLift_eq_of_mem S (pieceLiftCurve S c hsub q₀ hq₀ c.finish) ⟨hU.1, hU.2⟩]
        exact ((covChart S (pieceLiftCurve S c hsub q₀ hq₀ c.finish)).left_inv hsrc).symm
    · have h_in : Ioo c.start c.finish ∈ 𝓝 t₀ :=
        isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne ht₀.1 (Ne.symm h1), lt_of_le_of_ne ht₀.2 h2⟩
      filter_upwards [h_in, pieceLiftCurve_local_sheet S c hsub q₀ hq₀ t₀] with t htI hsrc
      rw [pieceSmoothCurve_on_Icc S c hsub q₀ hq₀ ⟨htI.1.le, htI.2.le⟩,
          ← covProjM_pieceLiftCurve S c hsub q₀ hq₀ ⟨htI.1.le, htI.2.le⟩]
      have hU := SubgroupCover.proj_mem_of_mem_basicOpen hsrc
      rw [covLocalLift_eq_of_mem S (pieceLiftCurve S c hsub q₀ hq₀ t₀) ⟨hU.1, hU.2⟩]
      exact ((covChart S (pieceLiftCurve S c hsub q₀ hq₀ t₀)).left_inv hsrc).symm

/-- Lift a `SmoothCurvePiece` in `S.M` whose image lies in `S.exterior` to `UnivCov S`
starting at a prescribed lift `q₀` of `p`. -/
def liftExteriorPiece (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) :
    SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) q₀
      (transportCovAlongPath S (hq₀ ▸ covProjM_mem_exterior S q₀)
        (c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩)
        (pathOfExteriorPiece S c hsub (hq₀ ▸ covProjM_mem_exterior S q₀)
          (c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩)) q₀) where
  start := c.start
  finish := c.finish
  ordered := c.ordered
  curve := pieceSmoothCurve S c hsub q₀ hq₀
  start_eq := by
    rw [pieceSmoothCurve_on_Icc S c hsub q₀ hq₀ ⟨le_rfl, c.ordered.le⟩]
    dsimp only [pieceLiftCurve]
    refine SubgroupCover.ind
      (motive := fun q => ∀ (hp' : p ∈ S.exterior), covProjM S q = p →
        transportCovAlongPath S hp' (pieceExtCurve S c hsub c.start).2
          (piecePrefixPath S c hsub hp' c.start) q = q)
      (fun x γ hp' hq₀' => ?_) q₀ (hq₀ ▸ covProjM_mem_exterior S q₀) hq₀
    rw [transportCovAlongPath_mk S hp' (pieceExtCurve S c hsub c.start).2 _ x γ hq₀']
    have hzx : x = ⟨p, hp'⟩ := Subtype.ext hq₀'
    subst hzx
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    have hx0 : pieceExtCurve S c hsub c.start = ⟨p, hp'⟩ := Subtype.ext (by
      simp [pieceExtCurve, pieceClamp_eq S c ⟨le_rfl, c.ordered.le⟩, c.start_eq])
    have hp0 : (piecePrefixPath S c hsub hp' c.start).cast rfl hx0.symm =
        Path.refl (⟨p, hp'⟩ : S.exterior) := by
      ext s
      rw [Path.cast_coe]
      change (pieceExtCurve S c hsub ((1 - (s : ℝ)) * c.start + (s : ℝ) * pieceClamp S c c.start)).1 = p
      rw [pieceClamp_eq S c ⟨le_rfl, c.ordered.le⟩]
      have hlin : (1 - (s : ℝ)) * c.start + (s : ℝ) * c.start = c.start := by ring
      rw [hlin]
      exact congrArg Subtype.val hx0
    rw [subgroupCover_mk_eq_of_path_homotopic S hx0 γ (piecePrefixPath S c hsub hp' c.start)
          (Path.refl (⟨p, hp'⟩ : S.exterior)) (hp0 ▸ Path.Homotopic.refl _),
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  finish_eq := by
    let hr_ext : r ∈ S.exterior := c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩
    rw [pieceSmoothCurve_on_Icc S c hsub q₀ hq₀ ⟨c.ordered.le, le_rfl⟩]
    dsimp only [pieceLiftCurve]
    refine SubgroupCover.ind
      (motive := fun q => ∀ (hp' : p ∈ S.exterior), covProjM S q = p →
        transportCovAlongPath S hp' (pieceExtCurve S c hsub c.finish).2
          (piecePrefixPath S c hsub hp' c.finish) q =
        transportCovAlongPath S hp' hr_ext
          (pathOfExteriorPiece S c hsub hp' hr_ext) q)
      (fun x γ hp' hq₀' => ?_) q₀ (hq₀ ▸ covProjM_mem_exterior S q₀) hq₀
    rw [transportCovAlongPath_mk S hp' (pieceExtCurve S c hsub c.finish).2 _ x γ hq₀',
        transportCovAlongPath_mk S hp' hr_ext _ x γ hq₀']
    have hxf : pieceExtCurve S c hsub c.finish = ⟨r, hr_ext⟩ := Subtype.ext (by
      simp [pieceExtCurve, pieceClamp_eq S c ⟨c.ordered.le, le_rfl⟩, c.finish_eq])
    have hpf : (piecePrefixPath S c hsub hp' c.finish).cast rfl hxf.symm =
        pathOfExteriorPiece S c hsub hp' hr_ext := by
      ext s
      rw [Path.cast_coe]
      change (pieceExtCurve S c hsub ((1 - (s : ℝ)) * c.start + (s : ℝ) * pieceClamp S c c.finish)).1 = _
      rw [pieceClamp_eq S c ⟨c.ordered.le, le_rfl⟩]
      have hs_mem : (1 - (s : ℝ)) * c.start + (s : ℝ) * c.finish ∈ Icc c.start c.finish :=
        ⟨by nlinarith [s.2.1, s.2.2, c.ordered.le],
         by nlinarith [s.2.1, s.2.2, c.ordered.le]⟩
      simp [pieceExtCurve, pieceClamp_eq S c hs_mem, pathOfExteriorPiece]
    exact subgroupCover_mk_eq_of_path_homotopic S hxf
      (γ.cast rfl (Subtype.ext hq₀'.symm))
      (piecePrefixPath S c hsub hp' c.finish)
      (pathOfExteriorPiece S c hsub hp' hr_ext)
      (hpf ▸ Path.Homotopic.refl _)
  smooth := by
    intro t₀ ht₀
    have hlift_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞
        (covLocalLift S (pieceLiftCurve S c hsub q₀ hq₀ t₀)) (c.curve t₀) := by
      rw [← covProjM_pieceLiftCurve S c hsub q₀ hq₀ ht₀]
      exact covLocalLift_contMDiffAt S (pieceLiftCurve S c hsub q₀ hq₀ t₀)
    exact (hlift_at.comp t₀ (c.smooth t₀ ht₀)).congr_of_eventuallyEq
      (pieceSmoothCurve_eventuallyEq_covLocalLift S c hsub q₀ hq₀ ht₀)

theorem covProjM_liftExteriorPiece_curve (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p)
    {t : ℝ} (ht : t ∈ Icc c.start c.finish) :
    covProjM S ((liftExteriorPiece S c hsub q₀ hq₀).curve t) = c.curve t := by
  change covProjM S (pieceSmoothCurve S c hsub q₀ hq₀ t) = c.curve t
  rw [pieceSmoothCurve_on_Icc S c hsub q₀ hq₀ ht]
  exact covProjM_pieceLiftCurve S c hsub q₀ hq₀ ht

theorem liftExteriorPiece_isFutureTimelike (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (htl : c.IsFutureTimelike S.timeOrient)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) :
    (liftExteriorPiece S c hsub q₀ hq₀).IsFutureTimelike (timeOrientCov S) := by
  let cLift := liftExteriorPiece S c hsub q₀ hq₀
  refine ⟨fun t ht => (cLift.smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
  have hht : t ∈ Icc c.start c.finish := ht
  have hvel_eq : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (covProjM S) (cLift.curve t)
      (curveVelocity (I := 𝓘(ℝ, OrbitSpace.Model5)) cLift.curve t) =
      curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t := by
    have hev_lift := pieceSmoothCurve_eventuallyEq_covLocalLift S c hsub q₀ hq₀ hht
    let qt := pieceLiftCurve S c hsub q₀ hq₀ t
    have hproj_qt : covProjM S qt = c.curve t := covProjM_pieceLiftCurve S c hsub q₀ hq₀ hht
    have hev_inv0 := covProjM_comp_covLocalLift_eventuallyEq S qt
    rw [hproj_qt] at hev_inv0
    have hev_inv := (c.smooth t hht).continuousAt.eventually hev_inv0
    have hev_proj : (covProjM S ∘ cLift.curve) =ᶠ[𝓝 t] c.curve := by
      filter_upwards [hev_lift, hev_inv] with s hs1 hs2
      change covProjM S (pieceSmoothCurve S c hsub q₀ hq₀ s) = c.curve s
      rw [hs1]
      exact hs2
    have hmf := hev_proj.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5))
    have hch := mfderiv_comp_apply t
      ((covProjM_contMDiff S).mdifferentiable (by simp) (cLift.curve t))
      ((cLift.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    exact hch.symm.trans (congrArg (fun L => L (1 : ℝ)) hmf)
  have hct : covProjM S (cLift.curve t) = c.curve t :=
    covProjM_liftExteriorPiece_curve S c hsub q₀ hq₀ hht
  obtain ⟨h1, h2⟩ := htl.2 t ht
  constructor
  · rw [covProjM_metric_isometry, hvel_eq]
    exact hct.symm ▸ h1
  · rw [covProjM_metric_isometry]
    have hT : (timeOrientCov S).field (cLift.curve t) = pullFieldCov S S.timeOrient.field (cLift.curve t) := rfl
    rw [hT, mfderiv_covProjM_pullFieldCov, hvel_eq]
    exact hct.symm ▸ h2

/-- Lift a `TimelikeChainWithin S.exterior p r` forward from a lift `q₀` of `p`. -/
theorem exists_lift_timelikeChain_forward (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (P : TimelikeChainWithin S.timeOrient S.exterior p r)
    (q₀ : UnivCov S) (hq₀ : covProjM S q₀ = p) :
    ∃ q₁ : UnivCov S, covProjM S q₁ = r ∧ (timeOrientCov S).Chronological q₀ q₁ := by
  induction P generalizing q₀ with
  | single c htl hsub =>
    let cLift := liftExteriorPiece S c hsub q₀ hq₀
    have htl_lift := liftExteriorPiece_isFutureTimelike S c hsub htl q₀ hq₀
    refine ⟨_, ?_, TimeOrientation.TimelikePiece.chronological ⟨cLift, htl_lift⟩⟩
    rw [← cLift.finish_eq]
    exact (covProjM_liftExteriorPiece_curve S c hsub q₀ hq₀ ⟨c.ordered.le, le_rfl⟩).trans c.finish_eq
  | snoc prev c htl hsub ih =>
    obtain ⟨qm, hqm, hchr1⟩ := ih q₀ hq₀
    let cLift := liftExteriorPiece S c hsub qm hqm
    have htl_lift := liftExteriorPiece_isFutureTimelike S c hsub htl qm hqm
    refine ⟨_, ?_, hchr1.trans (TimeOrientation.TimelikePiece.chronological ⟨cLift, htl_lift⟩)⟩
    rw [← cLift.finish_eq]
    exact (covProjM_liftExteriorPiece_curve S c hsub qm hqm ⟨c.ordered.le, le_rfl⟩).trans c.finish_eq

/-- Lift a single `SmoothCurvePiece` in `S.exterior` backward from a lift `q₁` of its target `r`. -/
theorem exists_lift_exteriorPiece_backward (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (c : SmoothCurvePiece 𝓘(ℝ, Coord5) p r)
    (hsub : MapsTo c.curve (Icc c.start c.finish) S.exterior)
    (htl : c.IsFutureTimelike S.timeOrient)
    (q₁ : UnivCov S) (hq₁ : covProjM S q₁ = r) :
    ∃ q₀ : UnivCov S, covProjM S q₀ = p ∧ (timeOrientCov S).Chronological q₀ q₁ := by
  have hp : p ∈ S.exterior := c.start_eq ▸ hsub ⟨le_rfl, c.ordered.le⟩
  have hr : r ∈ S.exterior := hq₁ ▸ covProjM_mem_exterior S q₁
  let P_path := pathOfExteriorPiece S c hsub hp hr
  revert hq₁
  refine SubgroupCover.ind
    (motive := fun q₁ => covProjM S q₁ = r →
      ∃ q₀ : UnivCov S, covProjM S q₀ = p ∧ (timeOrientCov S).Chronological q₀ q₁)
    (fun x γ hxr => ?_) q₁
  have hxr' : x = ⟨r, hr⟩ := Subtype.ext hxr
  subst hxr'
  let q₀ : UnivCov S := SubgroupCover.mk ⟨p, hp⟩ (γ.trans (Path.Homotopic.Quotient.mk P_path).symm)
  have hq₀_p : covProjM S q₀ = p := rfl
  let cLift := liftExteriorPiece S c hsub q₀ hq₀_p
  have htl_lift := liftExteriorPiece_isFutureTimelike S c hsub htl q₀ hq₀_p
  have hend : transportCovAlongPath S hp (c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩)
      (pathOfExteriorPiece S c hsub hp (c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩)) q₀ =
      SubgroupCover.mk ⟨r, hr⟩ γ := by
    rw [transportCovAlongPath_mk S hp (c.finish_eq ▸ hsub ⟨c.ordered.le, le_rfl⟩) _
        ⟨p, hp⟩ (γ.trans (Path.Homotopic.Quotient.mk P_path).symm) rfl]
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    change SubgroupCover.mk ⟨r, hr⟩
      ((γ.trans (Path.Homotopic.Quotient.mk P_path).symm).trans
        (Path.Homotopic.Quotient.mk P_path)) = SubgroupCover.mk ⟨r, hr⟩ γ
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  exact ⟨q₀, rfl, hend ▸ TimeOrientation.TimelikePiece.chronological ⟨cLift, htl_lift⟩⟩

/-- Lift a `TimelikeChainWithin S.exterior p r` backward from a lift `q₁` of `r`. -/
theorem exists_lift_timelikeChain_backward (S : SmoothVacuumBlackHoleExterior) {p r : S.M}
    (P : TimelikeChainWithin S.timeOrient S.exterior p r)
    (q₁ : UnivCov S) (hq₁ : covProjM S q₁ = r) :
    ∃ q₀ : UnivCov S, covProjM S q₀ = p ∧ (timeOrientCov S).Chronological q₀ q₁ := by
  induction P generalizing q₁ with
  | single c htl hsub =>
    exact exists_lift_exteriorPiece_backward S c hsub htl q₁ hq₁
  | snoc prev c htl hsub ih =>
    obtain ⟨qm, hqm, hchr2⟩ := exists_lift_exteriorPiece_backward S c hsub htl q₁ hq₁
    obtain ⟨q₀, hq₀, hchr1⟩ := ih qm hqm
    exact ⟨q₀, hq₀, hchr1.trans hchr2⟩

/-- Every point `q : UnivCov S` lies in `I⁺(endSheet S q_past) ∩ I⁻(endSheet S q_fut)` for some
asymptotic end sheets `q_past, q_fut` with `covProj S q_past, covProj S q_fut ∈ extEndSet S`. -/
theorem exists_endSheets_chronological_around (S : SmoothVacuumBlackHoleExterior)
    (q : UnivCov S) :
    ∃ (q₁ q₂ : UnivCov S),
      covProj S q₁ ∈ extEndSet S ∧ covProj S q₂ ∈ extEndSet S ∧
      (timeOrientCov S).Chronological q₁ q ∧ (timeOrientCov S).Chronological q q₂ := by
  have hqE : covProjM S q ∈ S.exterior := covProjM_mem_exterior S q
  rcases hqE.2 with ⟨a, ha, haq⟩
  rcases hqE.1 with ⟨b, hb, hqb⟩
  obtain ⟨Pa⟩ := exists_timelikeChainWithin_exterior S (endRegion_subset_exterior S ha) hqE haq
  obtain ⟨Pb⟩ := exists_timelikeChainWithin_exterior S hqE (endRegion_subset_exterior S hb) hqb
  obtain ⟨q₁, hq₁, hchr₁⟩ := exists_lift_timelikeChain_backward S Pa q rfl
  obtain ⟨q₂, hq₂, hchr₂⟩ := exists_lift_timelikeChain_forward S Pb q rfl
  exact ⟨q₁, q₂, show covProjM S q₁ ∈ S.endRegion from hq₁.symm ▸ ha,
    show covProjM S q₂ ∈ S.endRegion from hq₂.symm ▸ hb, hchr₁, hchr₂⟩

/-- If a continuous curve `γ : ℝ → UnivCov S` on `[a, b]` (`a ≤ b`) projects into an elementary
open set `U ⊆ S.exterior`, then its entire `[a, b]`-image stays in `SubgroupCover.basicOpen U (γ a)`. -/
theorem curve_stays_in_basicOpen (S : SmoothVacuumBlackHoleExterior)
    {U : Set S.exterior} (hU : IsElementaryOpen U)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → UnivCov S}
    (hcont : ContinuousOn γ (Icc a b))
    (hproj : ∀ t ∈ Icc a b, covProj S (γ t) ∈ U) :
    ∀ t ∈ Icc a b, γ t ∈ SubgroupCover.basicOpen U (γ a) := by
  let S_in : Set (Icc a b) := {t : Icc a b | γ t.1 ∈ SubgroupCover.basicOpen U (γ a)}
  have hγ_res : Continuous (fun t : Icc a b => γ t.1) :=
    hcont.comp_continuous continuous_subtype_val fun t => t.2
  have hopen : IsOpen S_in :=
    (SubgroupCover.isOpen_basicOpen hU (hproj a ⟨le_rfl, hab⟩)).preimage hγ_res
  have hclosed : IsClosed S_in := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro t ht_not
    have hpt : covProj S (γ t.1) ∈ U := hproj t.1 t.2
    refine ⟨(fun s : Icc a b => γ s.1) ⁻¹' SubgroupCover.basicOpen U (γ t.1), ?_,
      (SubgroupCover.isOpen_basicOpen hU hpt).preimage hγ_res,
      SubgroupCover.mem_basicOpen_self hpt⟩
    intro s hs hs_in
    have heq : SubgroupCover.basicOpen U (γ t.1) = SubgroupCover.basicOpen U (γ a) :=
      (SubgroupCover.basicOpen_eq_of_mem hs).symm.trans (SubgroupCover.basicOpen_eq_of_mem hs_in)
    have ht_in : γ t.1 ∈ SubgroupCover.basicOpen U (γ a) :=
      heq ▸ SubgroupCover.mem_basicOpen_self hpt
    exact ht_not ht_in
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hne : S_in.Nonempty :=
    ⟨⟨a, le_rfl, hab⟩, SubgroupCover.mem_basicOpen_self (hproj a ⟨le_rfl, hab⟩)⟩
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  intro t ht
  have : (⟨t, ht⟩ : Icc a b) ∈ S_in := hall ▸ mem_univ _
  exact this

/-- If a causal chain `P` in `UnivCov S` from `p` to `q` projects into an elementary open set
`U ⊆ S.exterior`, then `P.image ⊆ SubgroupCover.basicOpen U p` (and in particular `q` lies in
`SubgroupCover.basicOpen U p`). -/
theorem causalChain_stays_in_basicOpen (S : SmoothVacuumBlackHoleExterior)
    {U : Set S.exterior} (hU : IsElementaryOpen U)
    {p q : UnivCov S} (P : (timeOrientCov S).CausalChainWithin univ p q)
    (hproj : ∀ w ∈ P.image, covProj S w ∈ U) :
    P.image ⊆ SubgroupCover.basicOpen U p := by
  induction P with
  | nil _ =>
    simpa [TimeOrientation.CausalChainWithin.image] using
      SubgroupCover.mem_basicOpen_self (hproj p (by simp [TimeOrientation.CausalChainWithin.image]))
  | @snoc m r prev c hc _ ih =>
    have hprev_sub : prev.image ⊆ SubgroupCover.basicOpen U p :=
      ih fun w hw => hproj w (by simp only [TimeOrientation.CausalChainWithin.image]; exact Or.inl hw)
    have hm_in : m ∈ SubgroupCover.basicOpen U p := hprev_sub prev.finish_mem
    have hsheet_eq : SubgroupCover.basicOpen U m = SubgroupCover.basicOpen U p :=
      SubgroupCover.basicOpen_eq_of_mem hm_in
    have hc_cont : ContinuousOn c.curve (Icc c.start c.finish) :=
      fun t ht => (c.smooth t ht).continuousAt.continuousWithinAt
    have hc_in : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ SubgroupCover.basicOpen U p := by
      intro t ht
      have h1 := curve_stays_in_basicOpen S hU c.ordered.le hc_cont
        (fun s hs => hproj (c.curve s)
          (by simp only [TimeOrientation.CausalChainWithin.image]; exact Or.inr ⟨s, hs, rfl⟩)) t ht
      rwa [c.start_eq, hsheet_eq] at h1
    intro w hw
    simp only [TimeOrientation.CausalChainWithin.image, mem_union, mem_image] at hw
    rcases hw with hw | ⟨t, ht, rfl⟩
    · exact hprev_sub hw
    · exact hc_in t ht

/-- **Strong causality of `(UnivCov S, timeOrientCov S)`**. -/
theorem timeOrientCov_stronglyCausal (S : SmoothVacuumBlackHoleExterior) :
    (timeOrientCov S).StronglyCausal := by
  intro q W hWo hqW
  -- Pick a basicOpen neighborhood `basicOpen U₀ q ⊆ W` with `IsElementaryOpen U₀`
  obtain ⟨B, ⟨U₁, q₁, hU₁el, -, rfl⟩, hqB, hBW⟩ :=
    ((SubgroupCover.isTopologicalBasis_basisSets
      (X := S.exterior) (x₀ := baseExtPt S) (H := ⊥)).mem_nhds_iff).mp (hWo.mem_nhds hqW)
  have hB_eq : SubgroupCover.basicOpen U₁ q = SubgroupCover.basicOpen U₁ q₁ :=
    SubgroupCover.basicOpen_eq_of_mem hqB
  have hqU₁ : covProj S q ∈ U₁ := SubgroupCover.proj_mem_of_mem_basicOpen hqB
  have hU₁M_open : IsOpen (Subtype.val '' U₁) :=
    (isOpen_exterior S).isOpenMap_subtype_val U₁ hU₁el.1
  obtain ⟨VM, hVMo, hqVM, hVM_sub, hcapM⟩ :=
    S.exterior_stronglyCausal (covProjM S q) (covProjM_mem_exterior S q)
      (Subtype.val '' U₁) hU₁M_open ⟨covProj S q, hqU₁, rfl⟩
  obtain ⟨_, _, _, hVU₁, hVel, hqV⟩ :=
    exists_chartBall_in_exterior S (covProj S q)
      ((hVMo.preimage continuous_subtype_val).inter hU₁el.1) ⟨hqVM, hqU₁⟩
  refine ⟨SubgroupCover.basicOpen _ q,
    SubgroupCover.isOpen_basicOpen hVel hqV,
    SubgroupCover.mem_basicOpen_self hqV,
    (SubgroupCover.basicOpen_mono (hVU₁.trans Set.inter_subset_right) q).trans (hB_eq.trans_subset hBW),
    fun {a b} ha hb P => ?_⟩
  have haVM : covProjM S a ∈ VM := (hVU₁ (SubgroupCover.proj_mem_of_mem_basicOpen ha)).1
  have hbVM : covProjM S b ∈ VM := (hVU₁ (SubgroupCover.proj_mem_of_mem_basicOpen hb)).1
  have hproj_in_U₁ : ∀ w ∈ P.image, covProj S w ∈ U₁ := by
    intro w hw
    have hM : covProjM S w ∈ Subtype.val '' U₁ := by
      apply hcapM haVM hbVM (projectCausalChain S P)
      rw [image_projectCausalChain]
      exact ⟨w, hw, rfl⟩
    rcases hM with ⟨y, hy, hyw⟩
    have : y = covProj S w := Subtype.ext hyw
    rwa [← this]
  have ha_in_U₁q : a ∈ SubgroupCover.basicOpen U₁ q :=
    SubgroupCover.basicOpen_mono (hVU₁.trans Set.inter_subset_right) q ha
  have hsheet_a : SubgroupCover.basicOpen U₁ a = SubgroupCover.basicOpen U₁ q :=
    SubgroupCover.basicOpen_eq_of_mem ha_in_U₁q
  exact (causalChain_stays_in_basicOpen S hU₁el P hproj_in_U₁).trans
    (hsheet_a.trans_subset (hB_eq.trans_subset hBW))

/-- Witnessed block chain on `UnivCov S` over a finite cover of `K ⊆ S.exterior` for compact
diamond trapping. -/
private inductive LiftColoredChain (S : SmoothVacuumBlackHoleExterior) {ι : Type*}
    (C : ι → Set S.exterior) : UnivCov S → UnivCov S → Type _
  | nil (p : UnivCov S) : LiftColoredChain S C p p
  | snoc {p q r : UnivCov S} (prev : LiftColoredChain S C p q) (i : ι)
      (block : (timeOrientCov S).CausalChainWithin univ q r)
      (first : covProj S q ∈ C i) (last : covProj S r ∈ C i) : LiftColoredChain S C p r

private def LiftColoredChain.append {S : SmoothVacuumBlackHoleExterior} {ι : Type*}
    {C : ι → Set S.exterior} {p q r : UnivCov S}
    (P : LiftColoredChain S C p q) :
    LiftColoredChain S C q r → LiftColoredChain S C p r
  | .nil _ => P
  | .snoc Q i block a b => .snoc (P.append Q) i block a b

private def LiftColoredChain.blockCount {S : SmoothVacuumBlackHoleExterior} {ι : Type*}
    {C : ι → Set S.exterior} {p q : UnivCov S} : LiftColoredChain S C p q → ℕ
  | .nil _ => 0
  | .snoc P _ _ _ _ => P.blockCount + 1

private def LiftColoredChain.colors {S : SmoothVacuumBlackHoleExterior} {ι : Type*} [DecidableEq ι]
    {C : ι → Set S.exterior} {p q : UnivCov S} : LiftColoredChain S C p q → Finset ι
  | .nil _ => ∅
  | .snoc P i _ _ _ => insert i P.colors

private def LiftColoredChain.distinct {S : SmoothVacuumBlackHoleExterior} {ι : Type*} [DecidableEq ι]
    {C : ι → Set S.exterior} {p q : UnivCov S} : LiftColoredChain S C p q → Prop
  | .nil _ => True
  | .snoc P i _ _ _ => P.distinct ∧ i ∉ P.colors

private theorem LiftColoredChain.cut_at_color {S : SmoothVacuumBlackHoleExterior}
    {ι : Type*} [DecidableEq ι] {C : ι → Set S.exterior} {p q : UnivCov S}
    (P : LiftColoredChain S C p q) (hd : P.distinct) {i : ι} (hi : i ∈ P.colors) :
    ∃ a : UnivCov S, ∃ Q : LiftColoredChain S C p a,
      ∃ (_ : (timeOrientCov S).CausalChainWithin univ a q),
        Q.distinct ∧ i ∉ Q.colors ∧ covProj S a ∈ C i := by
  induction P with
  | nil => simp [colors] at hi
  | @snoc a b prev j block first last ih =>
    simp only [distinct] at hd
    simp only [colors, Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact ⟨a, prev, block, hd.1, hd.2, first⟩
    · obtain ⟨x, Q, tail, hdQ, hn, hx⟩ := ih hd.1 hi
      exact ⟨x, Q, tail.append block, hdQ, hn, hx⟩

private theorem LiftColoredChain.compress {S : SmoothVacuumBlackHoleExterior}
    {ι : Type*} [DecidableEq ι] {C : ι → Set S.exterior} {p q : UnivCov S}
    (P : LiftColoredChain S C p q) :
    ∃ Q : LiftColoredChain S C p q, Q.distinct := by
  induction P with
  | nil => exact ⟨.nil p, trivial⟩
  | snoc prev i block first last ih =>
    obtain ⟨Q, hd⟩ := ih
    by_cases hi : i ∈ Q.colors
    · obtain ⟨x, pre, tail, dp, np, hs⟩ := Q.cut_at_color hd hi
      exact ⟨.snoc pre i (tail.append block) hs last, ⟨dp, np⟩⟩
    · exact ⟨.snoc Q i block first last, ⟨hd, hi⟩⟩

private theorem LiftColoredChain.blockCount_le {S : SmoothVacuumBlackHoleExterior}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {C : ι → Set S.exterior} {p q : UnivCov S}
    (P : LiftColoredChain S C p q) (hd : P.distinct) :
    P.blockCount ≤ Fintype.card ι := by
  have eq : P.blockCount = P.colors.card := by
    induction P with
    | nil => simp [blockCount, colors]
    | snoc prev i _ _ _ ih =>
      simp only [distinct] at hd
      simp only [blockCount, colors, Finset.card_insert_of_notMem hd.2, ih hd.1]
  rw [eq]
  exact Finset.card_le_univ _

/-- Precompactness of every causal diamond in `UnivCov S`: for every `p, q : UnivCov S`,
`(timeOrientCov S).causalDiamond p q` is contained in a compact subset `Ω ⊆ UnivCov S`. -/
theorem exists_compact_superset_causalDiamond_univCov (S : SmoothVacuumBlackHoleExterior)
    (p q : UnivCov S) :
    ∃ Ω : Set (UnivCov S), IsCompact Ω ∧ (timeOrientCov S).causalDiamond p q ⊆ Ω := by
  classical
  let p₀ := covProjM S p
  let q₀ := covProjM S q
  have hp₀ : p₀ ∈ S.exterior := covProjM_mem_exterior S p
  have hq₀ : q₀ ∈ S.exterior := covProjM_mem_exterior S q
  let KM : Set S.M := {x ∈ S.exterior |
    S.timeOrient.CausalWithin S.exterior p₀ x ∧ S.timeOrient.CausalWithin S.exterior x q₀}
  have hKM_compact : IsCompact KM := S.exterior_compactDiamonds p₀ hp₀ q₀ hq₀
  let K : Set S.exterior := Subtype.val ⁻¹' KM
  have hK_compact : IsCompact K := by
    have himg : K = (fun x : KM => (⟨x.1, x.2.1⟩ : S.exterior)) '' univ := by
      ext y
      constructor
      · intro hy; exact ⟨⟨y.1, hy⟩, trivial, rfl⟩
      · rintro ⟨⟨z, hz⟩, -, rfl⟩; exact hz
    rw [himg]
    have : CompactSpace KM := isCompact_iff_compactSpace.mp hKM_compact
    exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
  -- Around each `x ∈ S.exterior`, build `(Vx, Cx, Wx)` with `Vx ⊆ Cx ⊆ Wx`, `IsOpen Vx`,
  -- `IsCompact Cx`, `IsElementaryOpen Wx`, and strong-causality capture of `Cx` in `Wx`.
  have hcell : ∀ x : S.exterior,
      ∃ (Vx Cx Wx : Set S.exterior),
        IsOpen Vx ∧ x ∈ Vx ∧ Vx ⊆ Cx ∧ IsCompact Cx ∧ Cx ⊆ Wx ∧ IsElementaryOpen Wx ∧
        ∀ {a b : S.exterior}, a ∈ Cx → b ∈ Cx →
          ∀ Q : S.timeOrient.CausalChainWithin S.exterior a.1 b.1,
            Q.image ⊆ Subtype.val '' Wx := by
    intro x
    let Wx := extBallSet S x
    have hWx_el : IsElementaryOpen Wx := isElementaryOpen_extBallSet S x
    have hxW : x ∈ Wx := self_mem_extBallSet S x
    have hWM_open : IsOpen (Subtype.val '' Wx) :=
      (isOpen_exterior S).isOpenMap_subtype_val Wx hWx_el.1
    obtain ⟨UM, hUMo, hxUM, hUM_sub, hcap⟩ :=
      S.exterior_stronglyCausal x.1 x.2 (Subtype.val '' Wx) hWM_open ⟨x, hxW, rfl⟩
    let c := chartAt Coord5 x.1
    let z₀ := coord5ToEuc5 (c x.1)
    have hxc : x.1 ∈ c.source := mem_chart_source Coord5 x.1
    let Tgt : Set OrbitSpace.Model5 :=
      extBallTarget S x ∩ coord5ToEuc5.symm ⁻¹' (c.target ∩ c.symm ⁻¹' UM)
    have hTgt_open : IsOpen Tgt :=
      Metric.isOpen_ball.inter
        ((c.continuousOn_invFun.isOpen_inter_preimage c.open_target hUMo).preimage
          coord5ToEuc5.symm.continuous)
    have hz₀_Tgt : z₀ ∈ Tgt := by
      refine ⟨Metric.mem_ball_self (extBallRadius_pos S x), ?_⟩
      change coord5ToEuc5.symm (coord5ToEuc5 (c x.1)) ∈ c.target ∩ c.symm ⁻¹' UM
      rw [coord5ToEuc5.symm_apply_apply]
      refine ⟨c.map_source hxc, ?_⟩
      show c.symm (c x.1) ∈ UM
      rw [c.left_inv hxc]; exact hxUM
    obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp hTgt_open z₀ hz₀_Tgt
    let r' := ρ / 2
    have hr' : 0 < r' := half_pos hρ
    have hcb_sub : Metric.closedBall z₀ r' ⊆ Tgt :=
      (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball_ρ
    let Vx : Set S.exterior := {y : S.exterior | y.1 ∈ c.source ∧ coord5ToEuc5 (c y.1) ∈ Metric.ball z₀ r'}
    let Cx : Set S.exterior := {y : S.exterior | y.1 ∈ c.source ∧ coord5ToEuc5 (c y.1) ∈ Metric.closedBall z₀ r'}
    have hVx_open : IsOpen Vx :=
      (c.continuousOn.isOpen_inter_preimage c.open_source
        (Metric.isOpen_ball.preimage coord5ToEuc5.continuous)).preimage continuous_subtype_val
    have hCx_compact : IsCompact Cx := by
      let back : Metric.closedBall z₀ r' → S.exterior := fun z =>
        have ht := hcb_sub z.2
        have hm := extBall_target_maps S x ht.1
        ⟨c.symm (coord5ToEuc5.symm z.1), hm.1⟩
      have hback_cont : Continuous back :=
        (c.continuousOn_invFun.comp_continuous
          (coord5ToEuc5.symm.continuous.comp continuous_subtype_val)
          fun z => (hcb_sub z.2).2.1).subtype_mk _
      have himg : Cx = back '' univ := by
        ext y
        constructor
        · intro hy
          refine ⟨⟨coord5ToEuc5 (c y.1), hy.2⟩, trivial, ?_⟩
          apply Subtype.ext
          change c.symm (coord5ToEuc5.symm (coord5ToEuc5 (c y.1))) = y.1
          rw [coord5ToEuc5.symm_apply_apply]
          exact c.left_inv hy.1
        · rintro ⟨z, -, rfl⟩
          have ht := hcb_sub z.2
          exact ⟨c.map_target ht.2.1, by rw [c.right_inv ht.2.1, coord5ToEuc5.apply_symm_apply]; exact z.2⟩
      rw [himg]
      have : CompactSpace (Metric.closedBall z₀ r') :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall z₀ r')
      exact isCompact_univ.image hback_cont
    have hCx_UM : ∀ y ∈ Cx, y.1 ∈ UM := fun y hy => by
      have ht := hcb_sub hy.2
      have hyeq : c.symm (coord5ToEuc5.symm (coord5ToEuc5 (c y.1))) = y.1 := by
        rw [coord5ToEuc5.symm_apply_apply]; exact c.left_inv hy.1
      rw [← hyeq]
      exact ht.2.2
    have hCx_Wx : Cx ⊆ Wx := fun y hy => ⟨hy.1, (hcb_sub hy.2).1⟩
    exact ⟨Vx, Cx, Wx, hVx_open, ⟨hxc, Metric.mem_ball_self hr'⟩,
      fun y hy => ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩,
      hCx_compact, hCx_Wx, hWx_el, fun ha hb Q => hcap (hCx_UM _ ha) (hCx_UM _ hb) Q⟩
  choose V C W hVo hxV hVC hCc hCW hWel hCap using hcell
  obtain ⟨Sfin, hSfin⟩ := hK_compact.elim_finite_subcover V hVo
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  let idx := {x : S.exterior // x ∈ Sfin}
  -- Step operator `stepSet i A = ⋃ r ∈ A ∩ covProj ⁻¹' C i, basicOpen (W i) r ∩ covProj ⁻¹' C i`
  let stepSet (i : idx) (A : Set (UnivCov S)) : Set (UnivCov S) :=
    ⋃ r ∈ A ∩ covProj S ⁻¹' C i.1,
      (SubgroupCover.basicOpen (W i.1) r ∩ covProj S ⁻¹' C i.1)
  have hstep_compact : ∀ (i : idx) {A : Set (UnivCov S)}, IsCompact A → IsCompact (stepSet i A) := by
    intro i A hAc
    let A' := A ∩ covProj S ⁻¹' C i.1
    have hA'_compact : IsCompact A' :=
      hAc.inter_right ((hCc i.1).isClosed.preimage (continuous_covProj S))
    have hA'_cov : A' ⊆ ⋃ r : A', SubgroupCover.basicOpen (W i.1) r.1 := by
      intro r hr
      exact mem_iUnion.mpr ⟨⟨r, hr⟩, SubgroupCover.mem_basicOpen_self (hCW i.1 hr.2)⟩
    obtain ⟨F, hF⟩ := hA'_compact.elim_finite_subcover
      (fun r : A' => SubgroupCover.basicOpen (W i.1) r.1)
      (fun r => SubgroupCover.isOpen_basicOpen (hWel i.1) (hCW i.1 r.2.2))
      hA'_cov
    have hstep_eq : stepSet i A =
        ⋃ r ∈ F, (SubgroupCover.basicOpen (W i.1) r.1 ∩ covProj S ⁻¹' C i.1) := by
      ext w
      simp only [stepSet, mem_iUnion]
      constructor
      · rintro ⟨r, hrA', hw⟩
        obtain ⟨r₀, hr₀F, hr_in⟩ := mem_iUnion₂.mp (hF hrA')
        rw [SubgroupCover.basicOpen_eq_of_mem hr_in] at hw
        exact ⟨r₀, hr₀F, hw⟩
      · rintro ⟨r₀, _, hw⟩
        exact ⟨r₀.1, r₀.2, hw⟩
    rw [hstep_eq]
    refine F.isCompact_biUnion fun r _ => ?_
    have hrW : covProj S r.1 ∈ W i.1 := hCW i.1 r.2.2
    let Ci_in_Wi : Set (W i.1) := Subtype.val ⁻¹' C i.1
    have hCi_compact : IsCompact Ci_in_Wi := by
      have himg : Ci_in_Wi = (fun y : C i.1 => (⟨y.1, hCW i.1 y.2⟩ : W i.1)) '' univ := by
        ext z
        constructor
        · intro hz; exact ⟨⟨z.1, hz⟩, trivial, rfl⟩
        · rintro ⟨⟨y, hy⟩, -, rfl⟩; exact hy
      rw [himg]
      have : CompactSpace (C i.1) := isCompact_iff_compactSpace.mp (hCc i.1)
      exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
    have himg_sheet : SubgroupCover.basicOpen (W i.1) r.1 ∩ covProj S ⁻¹' C i.1 =
        sectionBasicOpen S (hWel i.1) hrW '' Ci_in_Wi := by
      ext w
      constructor
      · rintro ⟨hwB, hwC⟩
        refine ⟨⟨covProj S w, SubgroupCover.proj_mem_of_mem_basicOpen hwB⟩, hwC, ?_⟩
        exact sectionBasicOpen_covProj S (hWel i.1) hrW hwB
      · rintro ⟨y, hyC, rfl⟩
        refine ⟨sectionBasicOpen_mem S (hWel i.1) hrW y, ?_⟩
        change covProj S (sectionBasicOpen S (hWel i.1) hrW y) ∈ C i.1
        rw [covProj_sectionBasicOpen]
        exact hyC
    rw [himg_sheet]
    exact hCi_compact.image (continuous_sectionBasicOpen S (hWel i.1) hrW)
  let reachN : ℕ → Set (UnivCov S) := fun n =>
    Nat.rec ({p} : Set (UnivCov S)) (fun _ A => A ∪ ⋃ i : idx, stepSet i A) n
  have hreach_compact : ∀ n : ℕ, IsCompact (reachN n) := by
    intro n
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih => exact ih.union (isCompact_iUnion fun i => hstep_compact i ih)
  have hreach_mono : ∀ {m n : ℕ}, m ≤ n → reachN m ⊆ reachN n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans subset_union_left
  refine ⟨reachN (Fintype.card idx), hreach_compact _, ?_⟩
  -- Every `z ∈ causalDiamond p q` is reached by a compressed `LiftColoredChain` of length `≤ card idx`!
  intro z hz
  obtain ⟨P₁⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff (timeOrientCov S)).2 hz.1)
  obtain ⟨P₂⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff (timeOrientCov S)).2 hz.2)
  have hP₁_in_K : ∀ w ∈ P₁.image, covProj S w ∈ K := by
    intro w hw
    have hw_diam : w ∈ (timeOrientCov S).causalDiamond p q := by
      have h1 := (P₁.append P₂).image_subset_causalDiamond (P₁.image_prefix_append P₂ hw)
      exact h1
    obtain ⟨Q₁⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
      ((TimeOrientation.causalWithin_univ_iff (timeOrientCov S)).2 hw_diam.1)
    obtain ⟨Q₂⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
      ((TimeOrientation.causalWithin_univ_iff (timeOrientCov S)).2 hw_diam.2)
    exact ⟨(covProj S w).2, (projectCausalChain S Q₁).causalWithin,
      (projectCausalChain S Q₂).causalWithin⟩
  -- Subdivide any piece projecting into `K` into a `LiftColoredChain`
  have hpiece_to_colored : ∀ {a b : UnivCov S} (c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) a b),
      c.IsFutureCausal (timeOrientCov S) →
      (∀ t ∈ Icc c.start c.finish, covProj S (c.curve t) ∈ K) →
      Nonempty (LiftColoredChain S (fun i : idx => C i.1) a b) := by
    intro a b c hc hcin
    let U (i : idx) := interior (c.curve ⁻¹' (covProj S ⁻¹' V i.1))
    have hcov : Icc c.start c.finish ⊆ ⋃ i : idx, U i := by
      intro t ht
      obtain ⟨x, hxS, hxt⟩ := mem_iUnion₂.mp (hSfin (hcin t ht))
      have H := (c.smooth t ht).continuousAt.preimage_mem_nhds
        (((hVo x).preimage (continuous_covProj S)).mem_nhds hxt)
      exact mem_iUnion.mpr ⟨⟨x, hxS⟩, mem_interior_iff_mem_nhds.mpr H⟩
    obtain ⟨δ, δpos, leb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun _ : idx => isOpen_interior) hcov
    obtain ⟨n, hn⟩ := exists_nat_gt ((c.finish - c.start) / δ)
    have np : 0 < (n : ℝ) := (div_pos (sub_pos.mpr c.ordered) δpos).trans hn
    let d := (c.finish - c.start) / (n : ℝ)
    have dp : 0 < d := div_pos (sub_pos.mpr c.ordered) np
    have ds : d < δ := (div_lt_iff₀ np).2 (by simpa only [mul_comm] using (div_lt_iff₀ δpos).1 hn)
    let τ (k : ℕ) := c.start + (k : ℝ) * d
    have tzero : τ 0 = c.start := by simp [τ]
    have tn : τ n = c.finish := by dsimp [τ, d]; rw [mul_div_cancel₀ _ np.ne']; ring
    have mono : StrictMono τ := fun k l h => by
      have h' : (k : ℝ) < (l : ℝ) := by exact_mod_cast h
      change c.start + (k : ℝ) * d < c.start + (l : ℝ) * d
      linarith [mul_lt_mul_of_pos_right h' dp]
    have tm (k : ℕ) (hk : k ≤ n) : τ k ∈ Icc c.start c.finish :=
      ⟨tzero ▸ mono.monotone (Nat.zero_le k), tn ▸ mono.monotone hk⟩
    have step (k : ℕ) : dist (τ (k + 1)) (τ k) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (mono (Nat.lt_succ_self k)))]
      have eq : τ (k + 1) - τ k = d := by simp only [τ, Nat.cast_add, Nat.cast_one]; ring
      rwa [eq]
    have cum : ∀ k ≤ n, Nonempty (LiftColoredChain S (fun i : idx => C i.1) (c.curve (τ 0)) (c.curve (τ k))) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨.nil _⟩
      | succ k ih =>
        intro hk
        have h := Nat.le_of_succ_le hk
        obtain ⟨Pprev⟩ := ih h
        have kt := tm k h
        have kt' := tm (k + 1) hk
        obtain ⟨i, hi⟩ := leb (τ k) kt
        have hA : covProj S (c.curve (τ k)) ∈ C i.1 :=
          hVC i.1 (interior_subset (s := c.curve ⁻¹' (covProj S ⁻¹' V i.1)) (hi (Metric.mem_ball_self δpos)))
        have hB : covProj S (c.curve (τ (k + 1))) ∈ C i.1 :=
          hVC i.1 (interior_subset (s := c.curve ⁻¹' (covProj S ⁻¹' V i.1)) (hi (step k)))
        have ord := mono (Nat.lt_succ_self k)
        let block : (timeOrientCov S).CausalChainWithin univ (c.curve (τ k)) (c.curve (τ (k + 1))) :=
          .snoc (.nil _ (mem_univ _)) (c.restrict kt.1 kt'.2 ord) (hc.restrict kt.1 kt'.2 ord)
            (fun _ _ => mem_univ _)
        exact ⟨.snoc Pprev i block hA hB⟩
    have H := cum n le_rfl
    rwa [tzero, tn, c.start_eq, c.finish_eq] at H
  have hchain_to_colored : ∀ {a b : UnivCov S} (Q : (timeOrientCov S).CausalChainWithin univ a b),
      (∀ w ∈ Q.image, covProj S w ∈ K) →
      Nonempty (LiftColoredChain S (fun i : idx => C i.1) a b) := by
    intro a b Q hQin
    induction Q with
    | nil _ => exact ⟨.nil a⟩
    | snoc prev c hc _ ih =>
      obtain ⟨L₁⟩ := ih fun w hw => hQin w
        (by simp only [TimeOrientation.CausalChainWithin.image]; exact Or.inl hw)
      obtain ⟨L₂⟩ := hpiece_to_colored c hc fun t ht => hQin (c.curve t)
        (by simp only [TimeOrientation.CausalChainWithin.image]; exact Or.inr ⟨t, ht, rfl⟩)
      exact ⟨L₁.append L₂⟩
  obtain ⟨L_raw⟩ := hchain_to_colored P₁ hP₁_in_K
  obtain ⟨L_comp, hdist⟩ := L_raw.compress
  -- Walk `L_comp` to show its endpoint `z` lies in `reachN L_comp.blockCount`
  have hwalk : ∀ {b : UnivCov S} (L : LiftColoredChain S (fun i : idx => C i.1) p b),
      b ∈ reachN L.blockCount := by
    intro b L
    induction L with
    | nil => exact mem_singleton p
    | @snoc a b prev i block first last ih =>
      show b ∈ reachN prev.blockCount ∪ ⋃ j : idx, stepSet j (reachN prev.blockCount)
      right
      refine mem_iUnion.mpr ⟨i, ?_⟩
      refine mem_iUnion₂.mpr ⟨a, ⟨ih, first⟩, ?_, last⟩
      have hprojW : ∀ w ∈ block.image, covProj S w ∈ W i.1 := by
        intro w hw
        have hM : covProjM S w ∈ Subtype.val '' W i.1 := by
          apply hCap i.1 first last (projectCausalChain S block)
          rw [image_projectCausalChain]
          exact ⟨w, hw, rfl⟩
        rcases hM with ⟨y, hy, hyw⟩
        have : y = covProj S w := Subtype.ext hyw
        rwa [← this]
      exact causalChain_stays_in_basicOpen S (hWel i.1) block hprojW block.finish_mem
  exact hreach_mono (L_comp.blockCount_le hdist) (hwalk L_comp)

/-- **Closedness of the global causal relation on `UnivCov S`**. -/
theorem timeOrientCov_isClosed_causal (S : SmoothVacuumBlackHoleExterior) :
    IsClosed {z : UnivCov S × UnivCov S | (timeOrientCov S).Causal z.1 z.2} := by
  let T := timeOrientCov S
  have strong := timeOrientCov_stronglyCausal S
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.2
  intro z hz
  obtain ⟨p, _, hp⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological z.1).2 univ Filter.univ_mem
  obtain ⟨q, _, hq⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological z.2).1 univ Filter.univ_mem
  let U : Set (UnivCov S × UnivCov S) := {w | T.Chronological p w.1 ∧ T.Chronological w.2 q}
  have oU : IsOpen U :=
    (T.isOpen_chronological.preimage (continuous_const.prodMk continuous_fst)).inter
      (T.isOpen_chronological.preimage (continuous_snd.prodMk continuous_const))
  obtain ⟨Ω, hΩ, hdiam_sub⟩ := exists_compact_superset_causalDiamond_univCov S p q
  obtain ⟨V, cV, realize, major⟩ :=
    exists_compact_weight_graph strong (DCov_smooth S) (DCov_compatible S) (DCov_torsion S) hΩ
  let R := (fun e : UnivCov S × UnivCov S × ℝ => (e.1, e.2.1)) '' V
  have cR : IsClosed R :=
    (cV.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
  have notR : z ∉ R := by
    rintro ⟨e, he, eq⟩
    obtain ⟨P, _, _⟩ := realize e he
    apply hz
    rw [← eq]
    exact P.ambient_causal
  filter_upwards [(oU.inter cR.isOpen_compl).mem_nhds ⟨⟨hp, hq⟩, notR⟩] with ⟨x, y⟩ ⟨inU, outR⟩ hc
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 hc)
  obtain ⟨w, hw, _⟩ := major P fun a ha => by
    have h := P.image_subset_causalDiamond ha
    exact hdiam_sub ⟨inU.1.causal.trans h.1, h.2.trans inU.2.causal⟩
  exact outR ⟨(x, y, w), hw, rfl⟩

/-- **Compactness of causal diamonds on `UnivCov S`** (global hyperbolicity of `UnivCov S`). -/
theorem timeOrientCov_compactDiamonds (S : SmoothVacuumBlackHoleExterior) (p q : UnivCov S) :
    IsCompact ((timeOrientCov S).causalDiamond p q) := by
  obtain ⟨Ω, hΩ, hsub⟩ := exists_compact_superset_causalDiamond_univCov S p q
  have hcl := timeOrientCov_isClosed_causal S
  have hdiam_cl : IsClosed ((timeOrientCov S).causalDiamond p q) :=
    (hcl.preimage (continuous_const.prodMk continuous_id)).inter
      (hcl.preimage (continuous_id.prodMk continuous_const))
  exact hΩ.of_isClosed_subset hdiam_cl hsub

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
