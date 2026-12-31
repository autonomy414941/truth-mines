module

public import TruthMines.Results.BlackHoleUniqueness.OpenMetricRealization
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalCollarChart
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2WitnessBase

/-!
# Witness Spherical-Shell Spacetimes, Global Hyperbolicity, and `C⁰ ∩ W^{1,1}_loc` Extension

Constructs the open spherical-shell manifolds `MWit ⊂ MExtWit ⊂ Vec4`, the smooth Lorentzian
metric `gWit` and time orientation `TWit` on `MWit` with global hyperbolicity
(`IsGloballyHyperbolicSpacetime4 gWit TWit`), and the even-reflected `C⁰ ∩ W^{1,1}_loc` Lorentzian
extension `(MExtWit, gExtWit, ιWit)` across the spherical Cauchy horizon `{r = 2}`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators NNReal ENNReal RealInnerProductSpace

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 spatialProj4_joinTimeSpatial4)

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ### 1. Linear Projections and Spherical Coordinates on `Vec4` -/

/-- Continuous linear spatial projection `(w₀, w₁, w₂, w₃) ↦ (w₁, w₂, w₃)`. -/
def spatialProjCLM4 : Vec4 →L[ℝ] Vec3 :=
  ∑ i : Fin 3,
    (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ))

lemma spatialProjCLM4_apply (w : Vec4) : spatialProjCLM4 w = spatialProj4 w := by
  ext k
  simp [spatialProjCLM4, spatialProj4, Fin.sum_univ_three]
  fin_cases k <;> simp

/-- Continuous linear time-space join `(t, x) ↦ joinTimeSpatial4 t x`. -/
def joinTimeSpatialCLM4 : ℝ × Vec3 →L[ℝ] Vec4 :=
  (ContinuousLinearMap.fst ℝ ℝ Vec3).smulRight (basisVec4 0) +
    ∑ i : Fin 3,
      ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ Vec3)).smulRight (basisVec4 i.succ)

lemma joinTimeSpatialCLM4_apply (t : ℝ) (x : Vec3) :
    joinTimeSpatialCLM4 (t, x) = joinTimeSpatial4 t x := by
  ext μ
  simp [joinTimeSpatialCLM4, joinTimeSpatial4, basisVec4, Fin.sum_univ_three]
  fin_cases μ <;> simp <;> rfl

lemma spatialProj4_joinTimeSpatial4 (t : ℝ) (x : Vec3) :
    spatialProj4 (joinTimeSpatial4 t x) = x := by
  ext i
  fin_cases i <;> simp [spatialProj4, joinTimeSpatial4]

lemma joinTimeSpatial4_zero_coord (t : ℝ) (x : Vec3) :
    (joinTimeSpatial4 t x) 0 = t := rfl

lemma joinTimeSpatial4_eta (w : Vec4) :
    joinTimeSpatial4 (w 0) (spatialProj4 w) = w := by
  ext μ
  fin_cases μ <;> rfl

/-- Squared spatial radius `r(w)² = w₁² + w₂² + w₃²` and spatial radius `r(w) = ‖spatialProj4 w‖`. -/
def rSqSpatial4 (w : Vec4) : ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i.succ w) ^ 2

def rSpatial4 (w : Vec4) : ℝ :=
  Real.sqrt (rSqSpatial4 w)

def xiSpatial4 (w : Vec4) : Vec3 :=
  (rSpatial4 w)⁻¹ • spatialProj4 w

lemma rSqSpatial4_eq_norm_sq (w : Vec4) :
    rSqSpatial4 w = ‖spatialProj4 w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [rSqSpatial4, spatialProj4, Real.norm_eq_abs, sq_abs]

lemma rSpatial4_eq_norm (w : Vec4) :
    rSpatial4 w = ‖spatialProj4 w‖ := by
  unfold rSpatial4
  rw [rSqSpatial4_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma rSpatial4_nonneg (w : Vec4) : 0 ≤ rSpatial4 w :=
  Real.sqrt_nonneg _

lemma continuous_rSpatial4 : Continuous rSpatial4 := by
  have h : rSpatial4 = fun w => ‖spatialProjCLM4 w‖ := by
    funext w; rw [rSpatial4_eq_norm, spatialProjCLM4_apply]
  rw [h]
  exact continuous_norm.comp spatialProjCLM4.continuous

lemma xiSpatial4_mem_sphere {w : Vec4} (hr : 0 < rSpatial4 w) :
    xiSpatial4 w ∈ Metric.sphere (0 : Vec3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  unfold xiSpatial4
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, ← rSpatial4_eq_norm,
    inv_mul_cancel₀ hr.ne']

lemma norm_xiSpatial4 {w : Vec4} (hr : 0 < rSpatial4 w) :
    ‖xiSpatial4 w‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (xiSpatial4_mem_sphere hr)

lemma inner_xiSpatial4_self {w : Vec4} (hr : 0 < rSpatial4 w) :
    ⟪xiSpatial4 w, xiSpatial4 w⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_xiSpatial4 hr, one_pow]

/-- Null/angular decomposition covectors and transverse screen projection on `Vec4`. -/
def duCLM4 : Vec4 →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

def dvCLM4 (w : Vec4) : Vec4 →L[ℝ] ℝ :=
  (innerBilin3 (xiSpatial4 w)).comp spatialProjCLM4

def vPerpCLM4 (w : Vec4) : Vec4 →L[ℝ] Vec3 :=
  (rSpatial4 w)⁻¹ • (spatialProjCLM4 - (dvCLM4 w).smulRight (xiSpatial4 w))

lemma duCLM4_apply (X : Vec4) : duCLM4 X = X 0 := rfl

lemma dvCLM4_apply (w X : Vec4) :
    dvCLM4 w X = ⟪xiSpatial4 w, spatialProj4 X⟫ := by
  simp [dvCLM4, innerBilin3_apply, spatialProjCLM4_apply]

lemma vPerpCLM4_apply (w X : Vec4) :
    vPerpCLM4 w X =
      (rSpatial4 w)⁻¹ • (spatialProj4 X - ⟪xiSpatial4 w, spatialProj4 X⟫ • xiSpatial4 w) := by
  simp [vPerpCLM4, dvCLM4_apply, spatialProjCLM4_apply]

lemma inner_xiSpatial4_vPerpCLM4 {w : Vec4} (hr : 0 < rSpatial4 w) (X : Vec4) :
    ⟪xiSpatial4 w, vPerpCLM4 w X⟫ = 0 := by
  rw [vPerpCLM4_apply, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_xiSpatial4_self hr]
  ring

lemma spatialProj4_decomp {w : Vec4} (hr : 0 < rSpatial4 w) (X : Vec4) :
    spatialProj4 X = dvCLM4 w X • xiSpatial4 w + rSpatial4 w • vPerpCLM4 w X := by
  rw [vPerpCLM4_apply, dvCLM4_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  abel

lemma norm_spatialProj4_sq_decomp {w : Vec4} (hr : 0 < rSpatial4 w) (X : Vec4) :
    ‖spatialProj4 X‖ ^ 2 =
      (dvCLM4 w X) ^ 2 + (rSpatial4 w) ^ 2 * ‖vPerpCLM4 w X‖ ^ 2 := by
  conv_lhs => rw [spatialProj4_decomp hr X]
  have hcomm : ⟪vPerpCLM4 w X, xiSpatial4 w⟫ = 0 := by
    rw [real_inner_comm, inner_xiSpatial4_vPerpCLM4 hr X]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_xiSpatial4_self hr, inner_xiSpatial4_vPerpCLM4 hr X, hcomm, real_inner_self_eq_norm_sq]
  ring

lemma contDiff_rSqSpatial4 : ContDiff ℝ (⊤ : ℕ∞) rSqSpatial4 := by
  unfold rSqSpatial4
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff).pow 2

lemma hasFDerivAt_rSqSpatial4 (w : Vec4) :
    HasFDerivAt rSqSpatial4
      ((2 : ℝ) • ((innerBilin3 (spatialProj4 w)).comp spatialProjCLM4)) w := by
  have heq : rSqSpatial4 = fun z : Vec4 => ⟪spatialProjCLM4 z, spatialProjCLM4 z⟫ := by
    funext z
    rw [rSqSpatial4_eq_norm_sq, real_inner_self_eq_norm_sq, spatialProjCLM4_apply]
  rw [heq]
  have hd := spatialProjCLM4.hasFDerivAt (x := w) |>.inner ℝ (spatialProjCLM4.hasFDerivAt (x := w))
  refine hd.congr_fderiv ?_
  ext X
  simp [innerBilin3_apply, spatialProjCLM4_apply, real_inner_comm]
  ring

lemma hasFDerivAt_rSpatial4 {w : Vec4} (hr : 0 < rSpatial4 w) :
    HasFDerivAt rSpatial4 (dvCLM4 w) w := by
  have hrsq_pos : 0 < rSqSpatial4 w := by
    rw [rSqSpatial4_eq_norm_sq, ← rSpatial4_eq_norm]; positivity
  have hd := (Real.hasDerivAt_sqrt hrsq_pos.ne').comp_hasFDerivAt w (hasFDerivAt_rSqSpatial4 w)
  refine hd.congr_fderiv ?_
  ext X
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    dvCLM4_apply, innerBilin3_apply, spatialProjCLM4_apply, xiSpatial4,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  change (1 / (2 * rSpatial4 w)) * (2 * ⟪spatialProj4 w, spatialProj4 X⟫) = _
  field_simp [hr.ne']

lemma hasFDerivAt_xiSpatial4 {w : Vec4} (hr : 0 < rSpatial4 w) :
    HasFDerivAt xiSpatial4 (vPerpCLM4 w) w := by
  have hinv : HasFDerivAt (fun z : Vec4 => (rSpatial4 z)⁻¹)
      (-((rSpatial4 w) ^ 2)⁻¹ • dvCLM4 w) w := by
    have hd := (hasDerivAt_inv hr.ne').comp_hasFDerivAt w (hasFDerivAt_rSpatial4 hr)
    refine hd.congr_fderiv ?_
    ext X; simp [smul_eq_mul]
  have hsp : HasFDerivAt spatialProj4 spatialProjCLM4 w := by
    have heq : spatialProj4 = (spatialProjCLM4 : Vec4 → Vec3) :=
      funext fun z => (spatialProjCLM4_apply z).symm
    rw [heq]; exact spatialProjCLM4.hasFDerivAt
  have hsmul := hinv.smul hsp
  refine hsmul.congr_fderiv ?_
  ext X i
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, vPerpCLM4_apply, spatialProjCLM4_apply,
    dvCLM4_apply, xiSpatial4, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.ne']
  ring

lemma contDiffOn_rSpatial4 :
    ContDiffOn ℝ (⊤ : ℕ∞) rSpatial4 {w : Vec4 | 0 < rSpatial4 w} := by
  intro w (hr : 0 < rSpatial4 w)
  have hrsq : rSqSpatial4 w ≠ 0 := by
    rw [rSqSpatial4_eq_norm_sq, ← rSpatial4_eq_norm]; positivity
  exact (contDiff_rSqSpatial4.contDiffAt.sqrt hrsq).contDiffWithinAt

lemma contDiffOn_xiSpatial4 :
    ContDiffOn ℝ (⊤ : ℕ∞) xiSpatial4 {w : Vec4 | 0 < rSpatial4 w} := by
  have hopen : IsOpen {w : Vec4 | 0 < rSpatial4 w} :=
    isOpen_lt continuous_const continuous_rSpatial4
  intro w hr
  have hr_at := contDiffOn_rSpatial4.contDiffAt (hopen.mem_nhds hr)
  have hsp : ContDiffAt ℝ (⊤ : ℕ∞) spatialProj4 w := by
    have heq : spatialProj4 = (spatialProjCLM4 : Vec4 → Vec3) :=
      funext fun z => (spatialProjCLM4_apply z).symm
    rw [heq]; exact spatialProjCLM4.contDiff.contDiffAt
  exact ((hr_at.inv (ne_of_gt hr)).smul hsp).contDiffWithinAt

/-! ### 2. Open Spherical-Shell Manifolds `MWit ⊂ MExtWit ⊂ Vec4` -/

lemma one_lt_two_sub_δ0Wit : 1 < 2 - δ0Wit := by
  linarith [δ0Wit_lt_one]

/-- Interior spherical-shell spacetime `MWit = {w ∈ Vec4 | u ∈ (-1, 1), r ∈ (2 - δ₀, 2)}`. -/
def shellOpenM : TopologicalSpace.Opens Vec4 :=
  ⟨{w : Vec4 | -1 < w 0 ∧ w 0 < 1 ∧ 2 - δ0Wit < rSpatial4 w ∧ rSpatial4 w < 2}, by
    have c0 : Continuous fun w : Vec4 => w 0 := (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous
    exact (isOpen_lt continuous_const c0).inter <|
      (isOpen_lt c0 continuous_const).inter <|
        (isOpen_lt continuous_const continuous_rSpatial4).inter
          (isOpen_lt continuous_rSpatial4 continuous_const)⟩

/-- Extended two-sided spherical-shell manifold
`MExtWit = {w ∈ Vec4 | u ∈ (-1, 1), r ∈ (2 - δ₀, 2 + δ₀)}`. -/
def shellOpenExt : TopologicalSpace.Opens Vec4 :=
  ⟨{w : Vec4 | -1 < w 0 ∧ w 0 < 1 ∧ 2 - δ0Wit < rSpatial4 w ∧ rSpatial4 w < 2 + δ0Wit}, by
    have c0 : Continuous fun w : Vec4 => w 0 := (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous
    exact (isOpen_lt continuous_const c0).inter <|
      (isOpen_lt c0 continuous_const).inter <|
        (isOpen_lt continuous_const continuous_rSpatial4).inter
          (isOpen_lt continuous_rSpatial4 continuous_const)⟩

abbrev MWit : Type := shellOpenM
abbrev MExtWit : Type := shellOpenExt

lemma rSpatial4_pos_of_mem_ext {w : Vec4} (hw : w ∈ (shellOpenExt : Set Vec4)) :
    0 < rSpatial4 w :=
  lt_trans zero_lt_one (lt_trans one_lt_two_sub_δ0Wit hw.2.2.1)

lemma shellOpenM_subset_shellOpenExt : (shellOpenM : Set Vec4) ⊆ (shellOpenExt : Set Vec4) := by
  intro w ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, lt_trans h4 (by linarith [δ0Wit_pos])⟩

lemma rSpatial4_pos_of_mem_M {w : Vec4} (hw : w ∈ (shellOpenM : Set Vec4)) :
    0 < rSpatial4 w :=
  rSpatial4_pos_of_mem_ext (shellOpenM_subset_shellOpenExt hw)

lemma abs_r_sub_two_lt_δ0Wit_of_mem_ext {w : Vec4} (hw : w ∈ (shellOpenExt : Set Vec4)) :
    |rSpatial4 w - 2| < δ0Wit :=
  abs_lt.mpr ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩

instance instConnectedSpaceMExtWit : ConnectedSpace MExtWit := by
  let U_u := Set.Ioo (-1 : ℝ) 1
  let U_r := Set.Ioo (2 - δ0Wit) (2 + δ0Wit)
  have : ConnectedSpace U_u := Subtype.connectedSpace (isConnected_Ioo (by norm_num))
  have : ConnectedSpace U_r :=
    Subtype.connectedSpace (isConnected_Ioo (by linarith [δ0Wit_pos]))
  let F : U_u × U_r × S2Wit → MExtWit := fun p =>
    ⟨joinTimeSpatial4 p.1.1 (p.2.1.1 • iotaS2Wit p.2.2), by
      have hr_pos : 0 < p.2.1.1 :=
        lt_trans zero_lt_one (lt_trans one_lt_two_sub_δ0Wit p.2.1.2.1)
      have hr_eq : rSpatial4 (joinTimeSpatial4 p.1.1 (p.2.1.1 • iotaS2Wit p.2.2)) = p.2.1.1 := by
        dsimp [iotaS2Wit]
        rw [rSpatial4_eq_norm, spatialProj4_joinTimeSpatial4, norm_smul,
          Real.norm_eq_abs, abs_of_pos hr_pos, norm_eq_of_mem_sphere p.2.2, mul_one]
      exact ⟨p.1.2.1, p.1.2.2, by rw [hr_eq]; exact p.2.1.2.1, by rw [hr_eq]; exact p.2.1.2.2⟩⟩
  have hF_cont : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : U_u × U_r × S2Wit => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : U_u × U_r × S2Wit => p.2.1.1 • iotaS2Wit p.2.2 :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have heq : (fun p : U_u × U_r × S2Wit => joinTimeSpatial4 p.1.1 (p.2.1.1 • iotaS2Wit p.2.2)) =
        fun p => joinTimeSpatialCLM4 (p.1.1, p.2.1.1 • iotaS2Wit p.2.2) :=
      funext fun p => (joinTimeSpatialCLM4_apply _ _).symm
    rw [heq]
    exact joinTimeSpatialCLM4.continuous.comp (h1.prodMk h2)
  have hF_surj : Function.Surjective F := by
    intro w
    have hr_pos := rSpatial4_pos_of_mem_ext w.2
    let u_p : U_u := ⟨(w : Vec4) 0, w.2.1, w.2.2.1⟩
    let r_p : U_r := ⟨rSpatial4 w, w.2.2.2.1, w.2.2.2.2⟩
    let ϑ_p : S2Wit := ⟨xiSpatial4 w, xiSpatial4_mem_sphere hr_pos⟩
    refine ⟨(u_p, r_p, ϑ_p), Subtype.ext ?_⟩
    dsimp [F, u_p, r_p, ϑ_p, iotaS2Wit, xiSpatial4]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, joinTimeSpatial4_eta]
  exact connectedSpace_iff_univ.mpr
    (Set.range_eq_univ.mpr hF_surj ▸ isConnected_range hF_cont)

/-! ### 3. Half-Space Ambient Metric Form and Lorentzian Index-One Algebra -/

/-- Ambient half-space covariant `(0, 2)` form at `w ∈ Vec4` and transverse parameter `v_eff ≤ 0`. -/
def formHalfWit (w : Vec4) (v_eff : ℝ) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  (-2 * omegaSqWit v_eff (xiSpatial4 w)) •
      (duCLM4.smulRight (dvCLM4 w) + (dvCLM4 w).smulRight duCLM4) +
    (bScreenWit v_eff (xiSpatial4 w)).bilinearComp (vPerpCLM4 w) (vPerpCLM4 w)

lemma formHalfWit_apply (w : Vec4) (v_eff : ℝ) (X Y : Vec4) :
    formHalfWit w v_eff X Y =
      -2 * omegaSqWit v_eff (xiSpatial4 w) * (X 0 * dvCLM4 w Y + dvCLM4 w X * Y 0) +
        bScreenWit v_eff (xiSpatial4 w) (vPerpCLM4 w X) (vPerpCLM4 w Y) := by
  simp [formHalfWit, duCLM4]; ring

lemma formHalfWit_symm (w : Vec4) (v_eff : ℝ) (X Y : Vec4) :
    formHalfWit w v_eff X Y = formHalfWit w v_eff Y X := by
  simp only [formHalfWit_apply, bScreenWit_symm (v_eff) (xiSpatial4 w)]
  ring

lemma formHalfWit_index_one {w : Vec4} (hr : 0 < rSpatial4 w)
    {v_eff : ℝ} (hv_lo : -δ0Wit < v_eff) (hv_hi : v_eff ≤ 0) :
    ∃ t : Vec4, formHalfWit w v_eff t t = -1 ∧
      ∀ u : Vec4, formHalfWit w v_eff t u = 0 → u ≠ 0 → 0 < formHalfWit w v_eff u u := by
  have hξ : xiSpatial4 w ∈ Metric.sphere (0 : Vec3) 1 := xiSpatial4_mem_sphere hr
  obtain ⟨hΩ_lo, hΩ_hi⟩ := omegaSqWit_bounds hv_lo hv_hi hξ
  have hΩ_pos : 0 < omegaSqWit v_eff (xiSpatial4 w) := lt_of_lt_of_le zero_lt_one hΩ_lo
  let s := (2 * Real.sqrt (omegaSqWit v_eff (xiSpatial4 w)))⁻¹
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_sq : 4 * omegaSqWit v_eff (xiSpatial4 w) * s ^ 2 = 1 := by
    dsimp [s]
    have hsq : Real.sqrt (omegaSqWit v_eff (xiSpatial4 w)) ^ 2 =
        omegaSqWit v_eff (xiSpatial4 w) := Real.sq_sqrt hΩ_pos.le
    have hne : Real.sqrt (omegaSqWit v_eff (xiSpatial4 w)) ≠ 0 :=
      (Real.sqrt_pos.mpr hΩ_pos).ne'
    field_simp [hne]
    nlinarith [hsq]
  let t : Vec4 := joinTimeSpatial4 s (s • xiSpatial4 w)
  have ht0 : t 0 = s := rfl
  have htdv : dvCLM4 w t = s := by
    rw [dvCLM4_apply, spatialProj4_joinTimeSpatial4, inner_smul_right,
      inner_xiSpatial4_self hr, mul_one]
  have htvp : vPerpCLM4 w t = 0 := by
    rw [vPerpCLM4_apply, spatialProj4_joinTimeSpatial4, inner_smul_right,
      inner_xiSpatial4_self hr, mul_one, sub_self, smul_zero]
  refine ⟨t, ?_, ?_⟩
  · rw [formHalfWit_apply, ht0, htdv, htvp]
    simp only [map_zero, add_zero]
    linarith [hs_sq]
  · intro u htu hu_ne
    rw [formHalfWit_apply, ht0, htdv, htvp] at htu
    simp only [map_zero, zero_apply, add_zero] at htu
    have hsum0 : u 0 + dvCLM4 w u = 0 := by
      have hfac : -2 * omegaSqWit v_eff (xiSpatial4 w) * s ≠ 0 := by nlinarith
      have : (-2 * omegaSqWit v_eff (xiSpatial4 w) * s) * (u 0 + dvCLM4 w u) = 0 := by
        linarith [htu]
      exact (mul_eq_zero.mp this).resolve_left hfac
    have hdv_eq : dvCLM4 w u = -(u 0) := by linarith
    obtain ⟨hb_lo, _⟩ := bScreenWit_quad_bounds hv_lo hv_hi hξ (inner_xiSpatial4_vPerpCLM4 hr u)
    rw [formHalfWit_apply, hdv_eq]
    have hquad : 4 * (u 0) ^ 2 + (1 / 2 : ℝ) * ‖vPerpCLM4 w u‖ ^ 2 ≤ formHalfWit w v_eff u u := by
      rw [formHalfWit_apply, hdv_eq]
      nlinarith [sq_nonneg (u 0)]
    by_contra hnot
    rw [not_lt] at hnot
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg ‖vPerpCLM4 w u‖]
    have hvp0 : vPerpCLM4 w u = 0 := by
      have hnorm0 : ‖vPerpCLM4 w u‖ ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg ‖vPerpCLM4 w u‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hdv0 : dvCLM4 w u = 0 := by rw [hdv_eq, hu0, neg_zero]
    have hsp0 : spatialProj4 u = 0 := by
      rw [spatialProj4_decomp hr u, hdv0, hvp0, zero_smul, smul_zero, add_zero]
    apply hu_ne
    rw [← joinTimeSpatial4_eta u, hu0, hsp0]
    ext μ; fin_cases μ <;> rfl

lemma formHalfWit_nondegenerate {w : Vec4} (hr : 0 < rSpatial4 w)
    {v_eff : ℝ} (hv_lo : -δ0Wit < v_eff) (hv_hi : v_eff ≤ 0) :
    Function.Injective (formHalfWit w v_eff) := by
  obtain ⟨t, _, hpos⟩ := formHalfWit_index_one hr hv_lo hv_hi
  intro u₁ u₂ h
  by_contra hne
  have hd_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have hd_zero : ∀ z : Vec4, formHalfWit w v_eff (u₁ - u₂) z = 0 := fun z => by
    have hz := DFunLike.congr_fun h z
    rw [map_sub, sub_apply, hz, sub_self]
  have htd : formHalfWit w v_eff t (u₁ - u₂) = 0 := by
    rw [formHalfWit_symm, hd_zero t]
  have hgt := hpos (u₁ - u₂) htd hd_ne
  rw [hd_zero (u₁ - u₂)] at hgt
  exact lt_irrefl 0 hgt

/-! ### 4. Smooth Lorentzian Spacetime `(MWit, gWit, TWit)` and Global Hyperbolicity -/

lemma contDiffOn_formHalfWit_M (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => formHalfWit w (rSpatial4 w - 2) (basisVec4 μ) (basisVec4 ν))
      (shellOpenM : Set Vec4) := by
  let U : Set Vec4 := (shellOpenM : Set Vec4)
  have hU : IsOpen U := shellOpenM.isOpen
  have hU_r : U ⊆ {w : Vec4 | 0 < rSpatial4 w} := fun w hw => rSpatial4_pos_of_mem_M hw
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) rSpatial4 U := contDiffOn_rSpatial4.mono hU_r
  have hξ : ContDiffOn ℝ (⊤ : ℕ∞) xiSpatial4 U := contDiffOn_xiSpatial4.mono hU_r
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => rSpatial4 w - 2) U :=
    hr.sub contDiffOn_const
  have hv_mem : MapsTo (fun w : Vec4 => rSpatial4 w - 2) U (Set.Ioo (-δ0Wit) 0) :=
    fun w hw => ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
  have hψ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => psiWit (rSpatial4 w - 2)) U :=
    contDiffOn_psiWit.comp hv hv_mem
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => aLogWit (rSpatial4 w - 2)) U :=
    contDiffOn_aLogWit.comp hv hv_mem
  have hξi : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (xiSpatial4 w) i) U :=
    fun i => (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hξ
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 - ((xiSpatial4 w) 2) ^ 2) U :=
    contDiffOn_const.sub ((hξi 2).pow 2)
  have hα : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => alphaWit (rSpatial4 w - 2) (xiSpatial4 w)) U :=
    (hq.pow 2).mul ha
  have hΩ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => omegaSqWit (rSpatial4 w - 2) (xiSpatial4 w)) U :=
    Real.contDiff_exp.comp_contDiffOn hα
  have hdv_vec : ∀ X : Vec4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => dvCLM4 w X) U := fun X => by
    have heq : (fun w : Vec4 => dvCLM4 w X) =
        fun w => ∑ i : Fin 3, (xiSpatial4 w) i * (spatialProj4 X) i := by
      funext w
      simp [dvCLM4_apply, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [heq]
    exact ContDiffOn.sum fun i _ => (hξi i).mul contDiffOn_const
  have hvp_vec : ∀ (X : Vec4) (i : Fin 3),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (vPerpCLM4 w X) i) U := fun X i => by
    have heq : (fun w : Vec4 => (vPerpCLM4 w X) i) =
        fun w => (rSpatial4 w)⁻¹ * ((spatialProj4 X) i - dvCLM4 w X * (xiSpatial4 w) i) := by
      funext w; simp [vPerpCLM4_apply, dvCLM4_apply]
    rw [heq]
    exact (hr.inv fun w hw => (rSpatial4_pos_of_mem_M hw).ne').mul
      (contDiffOn_const.sub ((hdv_vec X).mul (hξi i)))
  have hinner_vp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => ⟪vPerpCLM4 w (basisVec4 μ), vPerpCLM4 w (basisVec4 ν)⟫) U := by
    have heq : (fun w : Vec4 => ⟪vPerpCLM4 w (basisVec4 μ), vPerpCLM4 w (basisVec4 ν)⟫) =
        fun w => ∑ i : Fin 3, (vPerpCLM4 w (basisVec4 μ)) i * (vPerpCLM4 w (basisVec4 ν)) i := by
      funext w; simp [PiLp.inner_apply, mul_comm]
    rw [heq]
    exact ContDiffOn.sum fun i _ => (hvp_vec _ i).mul (hvp_vec _ i)
  have hwcross : ∀ X : Vec4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => wCrossFunctional (xiSpatial4 w) (vPerpCLM4 w X)) U :=
    fun X => by
      have heq : (fun w : Vec4 => wCrossFunctional (xiSpatial4 w) (vPerpCLM4 w X)) =
          fun w => -(xiSpatial4 w) 1 * (vPerpCLM4 w X) 0 + (xiSpatial4 w) 0 * (vPerpCLM4 w X) 1 :=
        funext fun w => wCrossFunctional_apply _ _
      rw [heq]
      exact ((hξi 1).neg.mul (hvp_vec X 0)).add ((hξi 0).mul (hvp_vec X 1))
  have hsig_vp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => sigmaBilinS2 (xiSpatial4 w)
        (vPerpCLM4 w (basisVec4 μ)) (vPerpCLM4 w (basisVec4 ν))) U := by
    have heq : (fun w : Vec4 => sigmaBilinS2 (xiSpatial4 w)
        (vPerpCLM4 w (basisVec4 μ)) (vPerpCLM4 w (basisVec4 ν))) =
        fun w => (vPerpCLM4 w (basisVec4 μ)) 2 * (vPerpCLM4 w (basisVec4 ν)) 2 -
          wCrossFunctional (xiSpatial4 w) (vPerpCLM4 w (basisVec4 μ)) *
            wCrossFunctional (xiSpatial4 w) (vPerpCLM4 w (basisVec4 ν)) :=
      funext fun w => sigmaBilinS2_apply _ _ _
    rw [heq]
    exact ((hvp_vec _ 2).mul (hvp_vec _ 2)).sub ((hwcross _).mul (hwcross _))
  have hb_vp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => bScreenWit (rSpatial4 w - 2) (xiSpatial4 w)
        (vPerpCLM4 w (basisVec4 μ)) (vPerpCLM4 w (basisVec4 ν))) U := by
    have heq : (fun w : Vec4 => bScreenWit (rSpatial4 w - 2) (xiSpatial4 w)
        (vPerpCLM4 w (basisVec4 μ)) (vPerpCLM4 w (basisVec4 ν))) =
        fun w => Real.exp (2 * alphaWit (rSpatial4 w - 2) (xiSpatial4 w)) *
          (Real.cosh ((1 - ((xiSpatial4 w) 2) ^ 2) * psiWit (rSpatial4 w - 2)) *
            ⟪vPerpCLM4 w (basisVec4 μ), vPerpCLM4 w (basisVec4 ν)⟫ +
          psiWit (rSpatial4 w - 2) *
            sinhcReal ((1 - ((xiSpatial4 w) 2) ^ 2) * psiWit (rSpatial4 w - 2)) *
            sigmaBilinS2 (xiSpatial4 w)
              (vPerpCLM4 w (basisVec4 μ)) (vPerpCLM4 w (basisVec4 ν))) :=
      funext fun w => bScreenWit_apply _ _ _ _
    rw [heq]
    exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hα)).mul <|
      ((Real.contDiff_cosh.comp_contDiffOn (hq.mul hψ)).mul hinner_vp).add <|
        ((hψ.mul (contDiff_sinhcReal.comp_contDiffOn (hq.mul hψ))).mul hsig_vp)
  have hfull : (fun w : Vec4 => formHalfWit w (rSpatial4 w - 2) (basisVec4 μ) (basisVec4 ν)) =
      fun w => -2 * omegaSqWit (rSpatial4 w - 2) (xiSpatial4 w) *
        ((basisVec4 μ) 0 * dvCLM4 w (basisVec4 ν) + dvCLM4 w (basisVec4 μ) * (basisVec4 ν) 0) +
        bScreenWit (rSpatial4 w - 2) (xiSpatial4 w)
          (vPerpCLM4 w (basisVec4 μ)) (vPerpCLM4 w (basisVec4 ν)) :=
    funext fun w => formHalfWit_apply _ _ _ _
  rw [hfull]
  exact ((contDiffOn_const.mul hΩ).mul
    ((contDiffOn_const.mul (hdv_vec _)).add ((hdv_vec _).mul contDiffOn_const))).add hb_vp

lemma contMDiff_val_opens (U : TopologicalSpace.Opens Vec4) :
    ContMDiff I₄ I₄ ∞ (Subtype.val : U → Vec4) := fun x =>
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source Vec4 x)

def projPairCLM4 (μ ν : Fin 4) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ)

lemma formHalfWit_eq_sum_proj (w : Vec4) (v_eff : ℝ) :
    formHalfWit w v_eff =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        formHalfWit w v_eff (basisVec4 μ) (basisVec4 ν) • projPairCLM4 μ ν := by
  ext X Y
  conv_lhs =>
    rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 4) ℝ) X,
        ← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 4) ℝ) Y]
  simp only [projPairCLM4, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basisVec4]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- Smooth Lorentzian metric `gWit` on `MWit`. -/
def gWit : LorentzianMetric I₄ MWit where
  form x := formHalfWit (x : Vec4) (rSpatial4 x - 2)
  smooth_form := by
    apply open_smooth_bilinear shellOpenM
    have heq : (fun x : MWit => formHalfWit (x : Vec4) (rSpatial4 x - 2)) =
        fun x : MWit => ∑ μ : Fin 4, ∑ ν : Fin 4,
          formHalfWit (x : Vec4) (rSpatial4 x - 2) (basisVec4 μ) (basisVec4 ν) •
            projPairCLM4 μ ν :=
      funext fun x => formHalfWit_eq_sum_proj _ _
    rw [heq]
    refine ContMDiff.sum fun μ _ => ContMDiff.sum fun ν _ => ?_
    have hentry : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞
        (fun x : MWit => formHalfWit (x : Vec4) (rSpatial4 x - 2) (basisVec4 μ) (basisVec4 ν)) :=
      fun x => ((contDiffOn_formHalfWit_M μ ν).contDiffAt
        (shellOpenM.isOpen.mem_nhds x.2)).contMDiffAt.comp x (contMDiff_val_opens shellOpenM x)
    exact hentry.smul contMDiff_const
  symmetric x := formHalfWit_symm (x : Vec4) (rSpatial4 x - 2)
  nondegenerate x :=
    formHalfWit_nondegenerate (rSpatial4_pos_of_mem_M x.2)
      (by linarith [x.2.2.2.1]) (by linarith [x.2.2.2.2])
  index_one x :=
    formHalfWit_index_one (rSpatial4_pos_of_mem_M x.2)
      (by linarith [x.2.2.2.1]) (by linarith [x.2.2.2.2])

/-- Time orientation `TWit = e₀ + (0, ξ(w))` on `(MWit, gWit)` pointing toward `r ↑ 2` (`v ↑ 0`). -/
def TWit : TimeOrientation gWit where
  field x := (basisVec4 0 + joinTimeSpatial4 0 (xiSpatial4 x) : Vec4)
  continuous := by
    have hvec_cont : Continuous (fun x : MWit =>
        (basisVec4 0 + joinTimeSpatial4 0 (xiSpatial4 (x : Vec4)) : Vec4)) := by
      have hξ_cont : Continuous (fun x : MWit => xiSpatial4 (x : Vec4)) :=
        (contDiffOn_xiSpatial4.mono fun w hw => rSpatial4_pos_of_mem_M hw).continuousOn.comp_continuous
          continuous_subtype_val fun x => x.2
      have heq : (fun x : MWit => (basisVec4 0 + joinTimeSpatial4 0 (xiSpatial4 (x : Vec4)) : Vec4)) =
          fun x : MWit => basisVec4 0 + joinTimeSpatialCLM4 (0, xiSpatial4 (x : Vec4)) :=
        funext fun x => by rw [joinTimeSpatialCLM4_apply]
      rw [heq]
      exact continuous_const.add
        (joinTimeSpatialCLM4.continuous.comp (continuous_const.prodMk hξ_cont))
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [FiberBundle.continuousAt_section Vec4 x₀]
    convert hvec_cont.continuousAt using 1
    funext x
    let e := trivializationAt Vec4 (TangentSpace I₄) x₀
    have hx : x ∈ e.baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I₄) x₀ ▸ mem_chart_source Vec4 x
    let v : Vec4 := basisVec4 0 + joinTimeSpatial4 0 (xiSpatial4 (x : Vec4))
    have hsymm : e.symm x v = (v : TangentSpace I₄ x) := by
      rw [← e.symmL_apply (R := ℝ) hx]
      exact DFunLike.congr_fun (open_triv_inv shellOpenM x₀ x) v
    have hmk : TotalSpace.mk' Vec4 x (v : TangentSpace I₄ x) =
        TotalSpace.mk' Vec4 x (e.symm x v) := by rw [hsymm]
    change (e (TotalSpace.mk' Vec4 x (v : TangentSpace I₄ x))).2 = v
    rw [hmk]
    exact congrArg Prod.snd (e.apply_mk_symm hx v)
  timelike x := by
    have hr := rSpatial4_pos_of_mem_M x.2
    have hξ := xiSpatial4_mem_sphere hr
    have hv_lo : -δ0Wit < rSpatial4 (x : Vec4) - 2 := by linarith [x.2.2.2.1]
    have hv_hi : rSpatial4 (x : Vec4) - 2 ≤ 0 := by linarith [x.2.2.2.2]
    obtain ⟨hΩ_lo, _⟩ := omegaSqWit_bounds hv_lo hv_hi hξ
    let V : Vec4 := basisVec4 0 + joinTimeSpatial4 0 (xiSpatial4 (x : Vec4))
    have hV0 : V 0 = 1 := by simp [V, basisVec4, joinTimeSpatial4]
    have hVsp : spatialProj4 V = xiSpatial4 (x : Vec4) := by
      ext i; fin_cases i <;> simp [V, spatialProj4, basisVec4, joinTimeSpatial4,
        EuclideanSpace.single]
    have hVdv : dvCLM4 (x : Vec4) V = 1 := by
      rw [dvCLM4_apply, hVsp, inner_xiSpatial4_self hr]
    have hVvp : vPerpCLM4 (x : Vec4) V = 0 := by
      rw [vPerpCLM4_apply, hVsp, inner_xiSpatial4_self hr, one_smul, sub_self, smul_zero]
    change formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2) V V < 0
    rw [formHalfWit_apply, hV0, hVdv, hVvp]
    simp only [map_zero, add_zero]
    linarith

/-- Smooth Levi-Civita covariant derivative on `(MWit, gWit)`. -/
def cLCWit : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : MWit → Type _) :=
  gWit.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat

lemma hcompat_cLCWit : gWit.toPseudoRiemannianMetric.Compatible cLCWit :=
  gWit.toPseudoRiemannianMetric.adjusted_compatible AtlasConnection.chosenFlat

lemma htorsion_cLCWit : cLCWit.torsion = 0 :=
  gWit.toPseudoRiemannianMetric.adjusted_torsion_free AtlasConnection.chosenFlat
    AtlasConnection.chosenFlat_torsion

lemma hreg_cLCWit :
    ∀ U : Set MWit, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ cLCWit.toFun U :=
  gWit.toPseudoRiemannianMetric.compatible_torsionFree_smooth cLCWit hcompat_cLCWit htorsion_cLCWit

/-- Pointwise causal cone inequality on `(MWit, gWit, TWit)`: any future-causal vector `X` at
`x ∈ MWit` satisfies `0 ≤ X 0`, `0 ≤ dvCLM4 x X`, and `|X μ| ≤ 18 * (X 0 + dvCLM4 x X)`. -/
lemma futureCausalAt_bounds_gWit (x : MWit) (X : Vec4)
    (hfc : gWit.FutureCausalAt (TWit.field x) X) :
    0 ≤ X 0 ∧ 0 ≤ dvCLM4 (x : Vec4) X ∧ ∀ μ : Fin 4, |X μ| ≤ 18 * (X 0 + dvCLM4 (x : Vec4) X) := by
  have hr := rSpatial4_pos_of_mem_M x.2
  have hξ := xiSpatial4_mem_sphere hr
  have hv_lo : -δ0Wit < rSpatial4 (x : Vec4) - 2 := by linarith [x.2.2.2.1]
  have hv_hi : rSpatial4 (x : Vec4) - 2 ≤ 0 := by linarith [x.2.2.2.2]
  obtain ⟨hΩ_lo, hΩ_hi⟩ := omegaSqWit_bounds hv_lo hv_hi hξ
  obtain ⟨hb_lo, _⟩ := bScreenWit_quad_bounds hv_lo hv_hi hξ (inner_xiSpatial4_vPerpCLM4 hr X)
  rcases hfc with ⟨hXX, hTX⟩
  let V : Vec4 := basisVec4 0 + joinTimeSpatial4 0 (xiSpatial4 (x : Vec4))
  have hV0 : V 0 = 1 := by simp [V, basisVec4, joinTimeSpatial4]
  have hVsp : spatialProj4 V = xiSpatial4 (x : Vec4) := by
    ext i; fin_cases i <;> simp [V, spatialProj4, basisVec4, joinTimeSpatial4,
      EuclideanSpace.single]
  have hVdv : dvCLM4 (x : Vec4) V = 1 := by rw [dvCLM4_apply, hVsp, inner_xiSpatial4_self hr]
  have hVvp : vPerpCLM4 (x : Vec4) V = 0 := by
    rw [vPerpCLM4_apply, hVsp, inner_xiSpatial4_self hr, one_smul, sub_self, smul_zero]
  have hXX' : formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2) X X ≤ 0 := hXX
  have hTX' : formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2) V X ≤ 0 := hTX
  rw [formHalfWit_apply, hV0, hVdv, hVvp] at hTX'
  simp only [map_zero, zero_apply, add_zero] at hTX'
  rw [formHalfWit_apply] at hXX'
  have hsum_nn : 0 ≤ X 0 + dvCLM4 (x : Vec4) X := by nlinarith
  have hprod_ge : (1 / 2 : ℝ) * ‖vPerpCLM4 (x : Vec4) X‖ ^ 2 ≤
      4 * omegaSqWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) * (X 0 * dvCLM4 (x : Vec4) X) := by
    linarith
  have hprod_nn : 0 ≤ X 0 * dvCLM4 (x : Vec4) X := by
    have hΩ_pos : 0 < 4 * omegaSqWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) := by linarith
    have : 0 ≤ 4 * omegaSqWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) *
        (X 0 * dvCLM4 (x : Vec4) X) :=
      le_trans (by positivity) hprod_ge
    exact nonneg_of_mul_nonneg_right this hΩ_pos
  have hX0_nn : 0 ≤ X 0 := by
    by_contra hlt; rw [not_le] at hlt
    have hdv_pos : 0 < dvCLM4 (x : Vec4) X := by linarith
    nlinarith
  have hdv_nn : 0 ≤ dvCLM4 (x : Vec4) X := by
    by_contra hlt; rw [not_le] at hlt
    have hX0_pos : 0 < X 0 := by linarith
    nlinarith
  refine ⟨hX0_nn, hdv_nn, fun μ => ?_⟩
  have hvp_sq : ‖vPerpCLM4 (x : Vec4) X‖ ^ 2 ≤ 16 * (X 0 * dvCLM4 (x : Vec4) X) := by nlinarith
  have hsp_sq : ‖spatialProj4 X‖ ^ 2 ≤ (17 * (X 0 + dvCLM4 (x : Vec4) X)) ^ 2 := by
    rw [norm_spatialProj4_sq_decomp hr X]
    have hr2 : (rSpatial4 (x : Vec4)) ^ 2 ≤ 4 := by nlinarith [rSpatial4_nonneg x, x.2.2.2.2]
    have hr_vp : (rSpatial4 (x : Vec4)) ^ 2 * ‖vPerpCLM4 (x : Vec4) X‖ ^ 2 ≤
        64 * (X 0 * dvCLM4 (x : Vec4) X) := by
      have h1 := mul_le_mul_of_nonneg_left hvp_sq (sq_nonneg (rSpatial4 (x : Vec4)))
      have h2 := mul_le_mul_of_nonneg_right hr2 (by positivity : 0 ≤ 16 * (X 0 * dvCLM4 (x : Vec4) X))
      linarith
    nlinarith [sq_nonneg (X 0), sq_nonneg (dvCLM4 (x : Vec4) X)]
  have hsp_le : ‖spatialProj4 X‖ ≤ 17 * (X 0 + dvCLM4 (x : Vec4) X) := by
    have h1 := Real.sqrt_le_sqrt hsp_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  fin_cases μ
  · change |X 0| ≤ _; rw [abs_of_nonneg hX0_nn]; linarith
  · exact le_trans (PiLp.norm_apply_le (spatialProj4 X) 0) (by linarith)
  · exact le_trans (PiLp.norm_apply_le (spatialProj4 X) 1) (by linarith)
  · exact le_trans (PiLp.norm_apply_le (spatialProj4 X) 2) (by linarith)

lemma curveVelocity_val_opens {U : TopologicalSpace.Opens Vec4}
    {γ : ℝ → U} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ t) :
    (curveVelocity (I := I₄) γ t : Vec4) = deriv (fun s => (γ s : Vec4)) t := by
  have hval : mfderiv I₄ I₄ (Subtype.val : U → Vec4) (γ t) = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := γ t)
  have hcomp := mfderiv_comp t
    ((contMDiff_val_opens U (γ t)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    (hγ.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
  have happ : mfderiv 𝓘(ℝ, ℝ) I₄ ((Subtype.val : U → Vec4) ∘ γ) t (1 : ℝ) =
      mfderiv I₄ I₄ (Subtype.val : U → Vec4) (γ t) (mfderiv 𝓘(ℝ, ℝ) I₄ γ t (1 : ℝ)) :=
    DFunLike.congr_fun hcomp (1 : ℝ)
  have hval_app : mfderiv I₄ I₄ (Subtype.val : U → Vec4) (γ t) (mfderiv 𝓘(ℝ, ℝ) I₄ γ t (1 : ℝ)) =
      (mfderiv 𝓘(ℝ, ℝ) I₄ γ t (1 : ℝ) : Vec4) :=
    DFunLike.congr_fun hval (mfderiv 𝓘(ℝ, ℝ) I₄ γ t (1 : ℝ))
  rw [hval_app] at happ
  have hhd : DifferentiableAt ℝ ((Subtype.val : U → Vec4) ∘ γ) t :=
    ((contMDiff_val_opens U (γ t)).comp t hγ).contDiffAt.differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hmf : (mfderiv 𝓘(ℝ, ℝ) I₄ ((Subtype.val : U → Vec4) ∘ γ) t (1 : ℝ) : Vec4) =
      deriv (fun s => (γ s : Vec4)) t := by
    have hf := DFunLike.congr_fun
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := (Subtype.val : U → Vec4) ∘ γ) (x := t))
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
    rw [hhd.hasDerivAt.hasFDerivAt.fderiv] at hf
    exact hf.trans (one_smul ℝ (deriv (fun s => (γ s : Vec4)) t))
  exact happ.symm.trans hmf

lemma smoothCurvePiece_causal_trapping {a b : MWit}
    (c : SmoothCurvePiece I₄ a b) (hc : c.IsFutureCausal TWit)
    {t : ℝ} (ht : t ∈ Set.Icc c.start c.finish) :
    (a : Vec4) 0 ≤ (c.curve t : Vec4) 0 ∧
    (c.curve t : Vec4) 0 ≤ (b : Vec4) 0 ∧
    rSpatial4 a ≤ rSpatial4 (c.curve t) ∧
    rSpatial4 (c.curve t) ≤ rSpatial4 b ∧
    ∀ μ : Fin 4, |(c.curve t : Vec4) μ - (a : Vec4) μ| ≤
      18 * (((b : Vec4) 0 - (a : Vec4) 0) + (rSpatial4 b - rSpatial4 a)) := by
  let w : ℝ → Vec4 := fun s => (c.curve s : Vec4)
  let vVel : ℝ → Vec4 := fun s => (curveVelocity (I := I₄) c.curve s : Vec4)
  have hw_hd : ∀ s ∈ Set.Icc c.start c.finish, HasDerivAt w (vVel s) s := fun s hs => by
    have hd : DifferentiableAt ℝ w s :=
      ((contMDiff_val_opens shellOpenM (c.curve s)).comp s (c.smooth s hs)).contDiffAt.differentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
    dsimp [vVel]
    rw [curveVelocity_val_opens (c.smooth s hs)]
    exact hd.hasDerivAt
  have hu_hd : ∀ s ∈ Set.Icc c.start c.finish,
      HasDerivAt (fun τ => (w τ) 0) ((vVel s) 0) s :=
    fun s hs => (duCLM4.hasFDerivAt.comp_hasDerivAt s (hw_hd s hs))
  have hr_hd : ∀ s ∈ Set.Icc c.start c.finish,
      HasDerivAt (fun τ => rSpatial4 (w τ)) (dvCLM4 (w s) (vVel s)) s := fun s hs =>
    HasFDerivAt.comp_hasDerivAt s
      (hasFDerivAt_rSpatial4 (rSpatial4_pos_of_mem_M (c.curve s).2)) (hw_hd s hs)
  have hmono_of_hd : ∀ (f f' : ℝ → ℝ),
      (∀ s ∈ Set.Icc c.start c.finish, HasDerivAt f (f' s) s) →
      (∀ s ∈ Set.Icc c.start c.finish, 0 ≤ f' s) →
      MonotoneOn f (Set.Icc c.start c.finish) := by
    intro f f' hfd hnn
    refine monotoneOn_of_deriv_nonneg (convex_Icc c.start c.finish) ?_ ?_ ?_
    · intro s hs; exact (hfd s hs).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (hfd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hfd s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact hnn s ⟨hs.1.le, hs.2.le⟩
  have hu_mono := hmono_of_hd (fun τ => (w τ) 0) (fun s => (vVel s) 0) hu_hd
    (fun s hs => (futureCausalAt_bounds_gWit (c.curve s) (vVel s) (hc s hs).1).1)
  have hr_mono := hmono_of_hd (fun τ => rSpatial4 (w τ))
    (fun s => dvCLM4 (w s) (vVel s)) hr_hd
    (fun s hs => (futureCausalAt_bounds_gWit (c.curve s) (vVel s) (hc s hs).1).2.1)
  have hstart_mem : c.start ∈ Set.Icc c.start c.finish := ⟨le_rfl, c.ordered.le⟩
  have hfin_mem : c.finish ∈ Set.Icc c.start c.finish := ⟨c.ordered.le, le_rfl⟩
  have hu_lo : (a : Vec4) 0 ≤ (c.curve t : Vec4) 0 := by
    have h := hu_mono hstart_mem ht ht.1
    dsimp [w] at h; rwa [c.start_eq] at h
  have hu_hi : (c.curve t : Vec4) 0 ≤ (b : Vec4) 0 := by
    have h := hu_mono ht hfin_mem ht.2
    dsimp [w] at h; rwa [c.finish_eq] at h
  have hr_lo : rSpatial4 a ≤ rSpatial4 (c.curve t) := by
    have h := hr_mono hstart_mem ht ht.1
    dsimp [w] at h; rwa [c.start_eq] at h
  have hr_hi : rSpatial4 (c.curve t) ≤ rSpatial4 b := by
    have h := hr_mono ht hfin_mem ht.2
    dsimp [w] at h; rwa [c.finish_eq] at h
  refine ⟨hu_lo, hu_hi, hr_lo, hr_hi, fun μ => ?_⟩
  have hμ_hd : ∀ s ∈ Set.Icc c.start c.finish,
      HasDerivAt (fun τ => (w τ) μ) ((vVel s) μ) s :=
    fun s hs => ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hw_hd s hs))
  have hplus := hmono_of_hd
    (fun τ => 18 * ((w τ) 0 + rSpatial4 (w τ)) - (w τ) μ)
    (fun s => 18 * ((vVel s) 0 + dvCLM4 (w s) (vVel s)) - (vVel s) μ)
    (fun s hs => (((hu_hd s hs).add (hr_hd s hs)).const_mul 18).sub (hμ_hd s hs))
    (fun s hs => by
      have hbnd := (futureCausalAt_bounds_gWit (c.curve s) (vVel s) (hc s hs).1).2.2 μ
      linarith [(abs_le.mp hbnd).2])
  have hminus := hmono_of_hd
    (fun τ => 18 * ((w τ) 0 + rSpatial4 (w τ)) + (w τ) μ)
    (fun s => 18 * ((vVel s) 0 + dvCLM4 (w s) (vVel s)) + (vVel s) μ)
    (fun s hs => (((hu_hd s hs).add (hr_hd s hs)).const_mul 18).add (hμ_hd s hs))
    (fun s hs => by
      have hbnd := (futureCausalAt_bounds_gWit (c.curve s) (vVel s) (hc s hs).1).2.2 μ
      linarith [(abs_le.mp hbnd).1])
  have hp1 := hplus hstart_mem ht ht.1
  have hm1 := hminus hstart_mem ht ht.1
  dsimp [w] at hp1 hm1
  rw [c.start_eq] at hp1 hm1
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma causalChain_trapping {a b : MWit}
    (P : TWit.CausalChainWithin Set.univ a b) :
    (a : Vec4) 0 ≤ (b : Vec4) 0 ∧ rSpatial4 a ≤ rSpatial4 b ∧
    ∀ y ∈ P.image,
      (a : Vec4) 0 ≤ (y : Vec4) 0 ∧ (y : Vec4) 0 ≤ (b : Vec4) 0 ∧
      rSpatial4 a ≤ rSpatial4 y ∧ rSpatial4 y ≤ rSpatial4 b ∧
      ∀ μ : Fin 4, |(y : Vec4) μ - (a : Vec4) μ| ≤
        18 * (((b : Vec4) 0 - (a : Vec4) 0) + (rSpatial4 b - rSpatial4 a)) := by
  induction P with
  | nil _ =>
    refine ⟨le_rfl, le_rfl, fun y hy => ?_⟩
    simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff] at hy
    subst hy
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ => by simp⟩
  | @snoc q r prev c hc _ ih =>
    obtain ⟨h_pq_u, h_pq_r, h_prev⟩ := ih
    have hfin := smoothCurvePiece_causal_trapping c hc ⟨c.ordered.le, le_rfl⟩
    have hfin_u : (q : Vec4) 0 ≤ (r : Vec4) 0 := by
      have h := hfin.1; rwa [c.finish_eq] at h
    have hfin_r : rSpatial4 q ≤ rSpatial4 r := by
      have h := hfin.2.2.1; rwa [c.finish_eq] at h
    refine ⟨le_trans h_pq_u hfin_u, le_trans h_pq_r hfin_r, fun y hy => ?_⟩
    simp only [TimeOrientation.CausalChainWithin.image, mem_union, mem_image] at hy
    rcases hy with hy_prev | ⟨t, ht, rfl⟩
    · obtain ⟨hu1, hu2, hr1, hr2, hcoord⟩ := h_prev y hy_prev
      refine ⟨hu1, le_trans hu2 hfin_u, hr1, le_trans hr2 hfin_r, fun μ => ?_⟩
      exact le_trans (hcoord μ) (by linarith [hfin_u, hfin_r])
    · obtain ⟨hu1, hu2, hr1, hr2, hcoord⟩ := smoothCurvePiece_causal_trapping c hc ht
      obtain ⟨_, _, _, _, hq_coord⟩ := h_prev q prev.finish_mem
      refine ⟨le_trans h_pq_u hu1, hu2, le_trans h_pq_r hr1, hr2, fun μ => ?_⟩
      calc |((c.curve t : MWit) : Vec4) μ - (a : Vec4) μ|
          ≤ |((c.curve t : MWit) : Vec4) μ - (q : Vec4) μ| +
            |(q : Vec4) μ - (a : Vec4) μ| := abs_sub_le _ _ _
        _ ≤ 18 * (((r : Vec4) 0 - (q : Vec4) 0) + (rSpatial4 r - rSpatial4 q)) +
            18 * (((q : Vec4) 0 - (a : Vec4) 0) + (rSpatial4 q - rSpatial4 a)) :=
          add_le_add (hcoord μ) (hq_coord μ)
        _ = 18 * (((r : Vec4) 0 - (a : Vec4) 0) + (rSpatial4 r - rSpatial4 a)) := by ring

lemma stronglyCausal_TWit : TWit.StronglyCausal := by
  intro x W hW hxW
  rw [Metric.isOpen_iff] at hW
  obtain ⟨ε, hε_pos, hballW⟩ := hW x hxW
  let δ : ℝ := ε / 200
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos,
    Metric.ball_subset_ball (by dsimp [δ]; linarith) |>.trans hballW, ?_⟩
  intro a b ha hb P y hy
  apply hballW
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at ha hb ⊢
  obtain ⟨_, _, htr⟩ := causalChain_trapping P
  obtain ⟨_, _, _, _, hcoord⟩ := htr y hy
  have hu_diff : |(b : Vec4) 0 - (a : Vec4) 0| ≤ ‖(b : Vec4) - (a : Vec4)‖ :=
    PiLp.norm_apply_le ((b : Vec4) - (a : Vec4)) 0
  have hr_diff : |rSpatial4 b - rSpatial4 a| ≤ ‖(b : Vec4) - (a : Vec4)‖ := by
    rw [rSpatial4_eq_norm, rSpatial4_eq_norm]
    exact le_trans (abs_norm_sub_norm_le _ _)
      (by
        rw [← spatialProjCLM4_apply, ← spatialProjCLM4_apply, ← map_sub]
        rw [spatialProjCLM4_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, spatialProj4, Real.norm_eq_abs,
          sq_abs, Fin.isValue]
        change ((b : Vec4) - (a : Vec4)) 1 ^ 2 + ((b : Vec4) - (a : Vec4)) 2 ^ 2 +
            ((b : Vec4) - (a : Vec4)) 3 ^ 2 ≤ _
        linarith [sq_nonneg (((b : Vec4) - (a : Vec4)) 0)])
  have hba_lt : ‖(b : Vec4) - (a : Vec4)‖ < 2 * δ := by
    calc ‖(b : Vec4) - (a : Vec4)‖
        = ‖((b : Vec4) - (x : Vec4)) - ((a : Vec4) - (x : Vec4))‖ := by
          congr 1; abel
      _ ≤ ‖(b : Vec4) - (x : Vec4)‖ + ‖(a : Vec4) - (x : Vec4)‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hb ha
      _ = 2 * δ := by ring
  have h72_pos : 0 < 72 * δ := mul_pos (by norm_num) hδ_pos
  have h144_pos : 0 < 144 * δ := mul_pos (by norm_num) hδ_pos
  have hya_sq : ‖(y : Vec4) - (a : Vec4)‖ ^ 2 ≤ (144 * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ μ : Fin 4, ‖((y : Vec4) - (a : Vec4)) μ‖ ^ 2 ≤ (72 * δ) ^ 2 := fun μ => by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos h72_pos]
      have h1 := hcoord μ
      have h2 := (abs_le.mp hu_diff).2
      have h3 := (abs_le.mp hr_diff).2
      linarith
    calc ∑ μ : Fin 4, ‖((y : Vec4) - (a : Vec4)) μ‖ ^ 2
        ≤ ∑ _μ : Fin 4, (72 * δ) ^ 2 := Finset.sum_le_sum fun μ _ => hterm μ
      _ = (144 * δ) ^ 2 := by simp; ring
  have hya : ‖(y : Vec4) - (a : Vec4)‖ ≤ 144 * δ := by
    have h1 := Real.sqrt_le_sqrt hya_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq h144_pos.le] at h1
  calc ‖(y : Vec4) - (x : Vec4)‖
      ≤ ‖(y : Vec4) - (a : Vec4)‖ + ‖(a : Vec4) - (x : Vec4)‖ :=
        norm_sub_le_norm_sub_add_norm_sub (y : Vec4) (a : Vec4) (x : Vec4)
    _ < 144 * δ + δ := add_lt_add_of_le_of_lt hya ha
    _ < ε := by dsimp [δ]; linarith

lemma isGloballyHyperbolic_gWit : IsGloballyHyperbolicSpacetime4 gWit TWit where
  strongly_causal := stronglyCausal_TWit
  compact_diamonds p q := by
    by_cases hord : (p : Vec4) 0 ≤ (q : Vec4) 0 ∧ rSpatial4 p ≤ rSpatial4 q
    · rcases hord with ⟨hupq, hrpq⟩
      let K_amb : Set Vec4 :=
        {w : Vec4 | (p : Vec4) 0 ≤ w 0 ∧ w 0 ≤ (q : Vec4) 0 ∧
          rSpatial4 p ≤ rSpatial4 w ∧ rSpatial4 w ≤ rSpatial4 q}
      have hK_sub_M : K_amb ⊆ (shellOpenM : Set Vec4) := fun w ⟨hu1, hu2, hr1, hr2⟩ =>
        ⟨lt_of_lt_of_le p.2.1 hu1, lt_of_le_of_lt hu2 q.2.2.1,
         lt_of_lt_of_le p.2.2.2.1 hr1, lt_of_le_of_lt hr2 q.2.2.2.2⟩
      have hK_closed : IsClosed K_amb := by
        have c0 : Continuous fun w : Vec4 => w 0 := (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous
        exact (isClosed_le continuous_const c0).inter <|
          (isClosed_le c0 continuous_const).inter <|
            (isClosed_le continuous_const continuous_rSpatial4).inter
              (isClosed_le continuous_rSpatial4 continuous_const)
      have hK_bdd : Bornology.IsBounded K_amb := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : Vec4)]
        refine ⟨4, fun w ⟨_, _, _, hr2⟩ => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hw_mem := hK_sub_M ‹w ∈ K_amb›
        have hw0_sq : (w 0) ^ 2 ≤ 1 := by nlinarith [hw_mem.1, hw_mem.2.1]
        have hr_le : rSpatial4 w ≤ 2 := le_trans hr2 q.2.2.2.2.le
        have hsp_sq : (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 = (rSpatial4 w) ^ 2 := by
          have h := rSqSpatial4_eq_norm_sq w
          rw [← rSpatial4_eq_norm] at h
          simpa [rSqSpatial4, Fin.sum_univ_three] using h
        have hsq : ‖w‖ ^ 2 ≤ 4 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [rSpatial4_nonneg w]
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h1
      have hK_comp_amb : IsCompact K_amb := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
      let K_M : Set MWit := (Subtype.val : MWit → Vec4) ⁻¹' K_amb
      have hKM_eq_img : (Subtype.val : MWit → Vec4) '' K_M = K_amb := by
        apply Set.image_preimage_eq_of_subset
        rwa [Subtype.range_coe]
      have hKM_comp : IsCompact K_M := by
        rw [Subtype.isCompact_iff, hKM_eq_img]
        exact hK_comp_amb
      obtain ⟨V, hV_comp, hV_real, hV_dom⟩ :=
        GeodesicExponential.exists_compact_weight_graph stronglyCausal_TWit
          hreg_cLCWit hcompat_cLCWit htorsion_cLCWit hKM_comp
      let C_rel : Set (MWit × MWit) := (fun e : MWit × MWit × ℝ => (e.1, e.2.1)) '' V
      have hC_closed : IsClosed C_rel :=
        (hV_comp.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
      have hdiamond_eq : TWit.causalDiamond p q =
          {x ∈ K_M | (p, x) ∈ C_rel ∧ (x, q) ∈ C_rel} := by
        ext x
        constructor
        · rintro ⟨hpx, hxq⟩
          obtain ⟨P₁⟩ := TWit.causalWithin_iff_nonempty_chain.mp
            ((TWit.causalWithin_univ_iff).mpr hpx)
          obtain ⟨P₂⟩ := TWit.causalWithin_iff_nonempty_chain.mp
            ((TWit.causalWithin_univ_iff).mpr hxq)
          obtain ⟨hpx_u, hpx_r, hP₁_img⟩ := causalChain_trapping P₁
          obtain ⟨hxq_u, hxq_r, hP₂_img⟩ := causalChain_trapping P₂
          have hx_KM : x ∈ K_M := ⟨hpx_u, hxq_u, hpx_r, hxq_r⟩
          have hP₁_sub : P₁.image ⊆ K_M := fun y hy => by
            obtain ⟨hu1, hu2, hr1, hr2, _⟩ := hP₁_img y hy
            exact ⟨hu1, le_trans hu2 hxq_u, hr1, le_trans hr2 hxq_r⟩
          have hP₂_sub : P₂.image ⊆ K_M := fun y hy => by
            obtain ⟨hu1, hu2, hr1, hr2, _⟩ := hP₂_img y hy
            exact ⟨le_trans hpx_u hu1, hu2, le_trans hpx_r hr1, hr2⟩
          obtain ⟨w₁, hw₁, _⟩ := hV_dom P₁ hP₁_sub
          obtain ⟨w₂, hw₂, _⟩ := hV_dom P₂ hP₂_sub
          exact ⟨hx_KM, ⟨(p, x, w₁), hw₁, rfl⟩, ⟨(x, q, w₂), hw₂, rfl⟩⟩
        · rintro ⟨_, ⟨e₁, he₁, heq₁⟩, ⟨e₂, he₂, heq₂⟩⟩
          obtain ⟨P₁, _, _⟩ := hV_real e₁ he₁
          obtain ⟨P₂, _, _⟩ := hV_real e₂ he₂
          have h1 : TWit.Causal e₁.1 e₁.2.1 :=
            (TWit.causalWithin_univ_iff).mp P₁.causalWithin
          have h2 : TWit.Causal e₂.1 e₂.2.1 :=
            (TWit.causalWithin_univ_iff).mp P₂.causalWithin
          rcases Prod.mk.inj heq₁ with ⟨he₁_1, he₁_2⟩
          rcases Prod.mk.inj heq₂ with ⟨he₂_1, he₂_2⟩
          rw [he₁_1, he₁_2] at h1
          rw [he₂_1, he₂_2] at h2
          exact ⟨h1, h2⟩
      rw [hdiamond_eq]
      refine hKM_comp.inter_right ?_
      exact (hC_closed.preimage (continuous_const.prodMk continuous_id)).inter
        (hC_closed.preimage (continuous_id.prodMk continuous_const))
    · have hempty : TWit.causalDiamond p q = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨hpx, hxq⟩
        obtain ⟨P₁⟩ := TWit.causalWithin_iff_nonempty_chain.mp
          ((TWit.causalWithin_univ_iff).mpr hpx)
        obtain ⟨P₂⟩ := TWit.causalWithin_iff_nonempty_chain.mp
          ((TWit.causalWithin_univ_iff).mpr hxq)
        obtain ⟨hu1, hr1, _⟩ := causalChain_trapping P₁
        obtain ⟨hu2, hr2, _⟩ := causalChain_trapping P₂
        exact hord ⟨le_trans hu1 hu2, le_trans hr1 hr2⟩
      rw [hempty]
      exact isCompact_empty

/-! ### 5. Continuous Reflected Metric `gExtWit` and Proper `C⁰` Embedding `ιWit` -/

lemma continuous_formHalfWit_ext (μ ν : Fin 4) :
    Continuous (fun x : MExtWit =>
      formHalfWit (x : Vec4) (-|rSpatial4 x - 2|) (basisVec4 μ) (basisVec4 ν)) := by
  have hr_cont : Continuous (fun x : MExtWit => rSpatial4 x) :=
    continuous_rSpatial4.comp continuous_subtype_val
  have hv_cont : Continuous (fun x : MExtWit => -|rSpatial4 x - 2|) :=
    ((hr_cont.sub continuous_const).abs).neg
  have hv_mem : ∀ x : MExtWit, -|rSpatial4 x - 2| ∈ Set.Ioc (-δ0Wit) 0 := fun x =>
    ⟨neg_lt_neg (abs_r_sub_two_lt_δ0Wit_of_mem_ext x.2), neg_nonpos.mpr (abs_nonneg _)⟩
  have hψ_cont : Continuous (fun x : MExtWit => psiWit (-|rSpatial4 x - 2|)) :=
    continuousOn_psiWit.comp_continuous hv_cont hv_mem
  have ha_cont : Continuous (fun x : MExtWit => aLogWit (-|rSpatial4 x - 2|)) :=
    continuousOn_aLogWit.comp_continuous hv_cont hv_mem
  have hξ_cont : Continuous (fun x : MExtWit => xiSpatial4 x) :=
    (contDiffOn_xiSpatial4.mono fun w hw => rSpatial4_pos_of_mem_ext hw).continuousOn.comp_continuous
      continuous_subtype_val fun x => x.2
  have hξi : ∀ i : Fin 3, Continuous (fun x : MExtWit => (xiSpatial4 x) i) :=
    fun i => (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hξ_cont
  have hq : Continuous (fun x : MExtWit => 1 - ((xiSpatial4 x) 2) ^ 2) :=
    continuous_const.sub ((hξi 2).pow 2)
  have hα : Continuous (fun x : MExtWit => alphaWit (-|rSpatial4 x - 2|) (xiSpatial4 x)) :=
    (hq.pow 2).mul ha_cont
  have hΩ : Continuous (fun x : MExtWit => omegaSqWit (-|rSpatial4 x - 2|) (xiSpatial4 x)) :=
    Real.continuous_exp.comp hα
  have hdv_vec : ∀ X : Vec4, Continuous (fun x : MExtWit => dvCLM4 (x : Vec4) X) := fun X => by
    have heq : (fun x : MExtWit => dvCLM4 (x : Vec4) X) =
        fun x : MExtWit => ∑ i : Fin 3, (xiSpatial4 (x : Vec4)) i * (spatialProj4 X) i := by
      funext x; simp [dvCLM4_apply, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    rw [heq]
    exact continuous_finsetSum _ fun i _ => (hξi i).mul continuous_const
  have hvp_vec : ∀ (X : Vec4) (i : Fin 3),
      Continuous (fun x : MExtWit => (vPerpCLM4 (x : Vec4) X) i) := fun X i => by
    have heq : (fun x : MExtWit => (vPerpCLM4 (x : Vec4) X) i) =
        fun x : MExtWit =>
          (rSpatial4 (x : Vec4))⁻¹ *
            ((spatialProj4 X) i - dvCLM4 (x : Vec4) X * (xiSpatial4 (x : Vec4)) i) := by
      funext x; simp [vPerpCLM4_apply, dvCLM4_apply]
    rw [heq]
    exact (hr_cont.inv₀ fun x => (rSpatial4_pos_of_mem_ext x.2).ne').mul
      (continuous_const.sub ((hdv_vec X).mul (hξi i)))
  have hinner_vp : Continuous
      (fun x : MExtWit => ⟪vPerpCLM4 (x : Vec4) (basisVec4 μ), vPerpCLM4 (x : Vec4) (basisVec4 ν)⟫) := by
    have heq : (fun x : MExtWit =>
        ⟪vPerpCLM4 (x : Vec4) (basisVec4 μ), vPerpCLM4 (x : Vec4) (basisVec4 ν)⟫) =
        fun x : MExtWit =>
          ∑ i : Fin 3, (vPerpCLM4 (x : Vec4) (basisVec4 μ)) i *
            (vPerpCLM4 (x : Vec4) (basisVec4 ν)) i := by
      funext x; simp [PiLp.inner_apply, mul_comm]
    rw [heq]
    exact continuous_finsetSum _ fun i _ => (hvp_vec _ i).mul (hvp_vec _ i)
  have hwcross : ∀ X : Vec4,
      Continuous (fun x : MExtWit => wCrossFunctional (xiSpatial4 (x : Vec4)) (vPerpCLM4 (x : Vec4) X)) :=
    fun X => by
      have heq : (fun x : MExtWit =>
          wCrossFunctional (xiSpatial4 (x : Vec4)) (vPerpCLM4 (x : Vec4) X)) =
          fun x : MExtWit =>
            -(xiSpatial4 (x : Vec4)) 1 * (vPerpCLM4 (x : Vec4) X) 0 +
              (xiSpatial4 (x : Vec4)) 0 * (vPerpCLM4 (x : Vec4) X) 1 :=
        funext fun x => wCrossFunctional_apply _ _
      rw [heq]
      exact ((hξi 1).neg.mul (hvp_vec X 0)).add ((hξi 0).mul (hvp_vec X 1))
  have hsig_vp : Continuous
      (fun x : MExtWit => sigmaBilinS2 (xiSpatial4 (x : Vec4))
        (vPerpCLM4 (x : Vec4) (basisVec4 μ)) (vPerpCLM4 (x : Vec4) (basisVec4 ν))) := by
    have heq : (fun x : MExtWit => sigmaBilinS2 (xiSpatial4 (x : Vec4))
        (vPerpCLM4 (x : Vec4) (basisVec4 μ)) (vPerpCLM4 (x : Vec4) (basisVec4 ν))) =
        fun x : MExtWit =>
          (vPerpCLM4 (x : Vec4) (basisVec4 μ)) 2 * (vPerpCLM4 (x : Vec4) (basisVec4 ν)) 2 -
            wCrossFunctional (xiSpatial4 (x : Vec4)) (vPerpCLM4 (x : Vec4) (basisVec4 μ)) *
              wCrossFunctional (xiSpatial4 (x : Vec4)) (vPerpCLM4 (x : Vec4) (basisVec4 ν)) :=
      funext fun x => sigmaBilinS2_apply _ _ _
    rw [heq]
    exact ((hvp_vec _ 2).mul (hvp_vec _ 2)).sub ((hwcross _).mul (hwcross _))
  have hb_vp : Continuous
      (fun x : MExtWit => bScreenWit (-|rSpatial4 (x : Vec4) - 2|) (xiSpatial4 (x : Vec4))
        (vPerpCLM4 (x : Vec4) (basisVec4 μ)) (vPerpCLM4 (x : Vec4) (basisVec4 ν))) := by
    have heq : (fun x : MExtWit => bScreenWit (-|rSpatial4 (x : Vec4) - 2|) (xiSpatial4 (x : Vec4))
        (vPerpCLM4 (x : Vec4) (basisVec4 μ)) (vPerpCLM4 (x : Vec4) (basisVec4 ν))) =
        fun x : MExtWit =>
          Real.exp (2 * alphaWit (-|rSpatial4 (x : Vec4) - 2|) (xiSpatial4 (x : Vec4))) *
            (Real.cosh ((1 - ((xiSpatial4 (x : Vec4)) 2) ^ 2) * psiWit (-|rSpatial4 (x : Vec4) - 2|)) *
              ⟪vPerpCLM4 (x : Vec4) (basisVec4 μ), vPerpCLM4 (x : Vec4) (basisVec4 ν)⟫ +
            psiWit (-|rSpatial4 (x : Vec4) - 2|) *
              sinhcReal ((1 - ((xiSpatial4 (x : Vec4)) 2) ^ 2) * psiWit (-|rSpatial4 (x : Vec4) - 2|)) *
              sigmaBilinS2 (xiSpatial4 (x : Vec4))
                (vPerpCLM4 (x : Vec4) (basisVec4 μ)) (vPerpCLM4 (x : Vec4) (basisVec4 ν))) :=
      funext fun x => bScreenWit_apply _ _ _ _
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul hα)).mul <|
      ((Real.continuous_cosh.comp (hq.mul hψ_cont)).mul hinner_vp).add <|
        ((hψ_cont.mul (contDiff_sinhcReal.continuous.comp (hq.mul hψ_cont))).mul hsig_vp)
  have hfull : (fun x : MExtWit =>
      formHalfWit (x : Vec4) (-|rSpatial4 (x : Vec4) - 2|) (basisVec4 μ) (basisVec4 ν)) =
      fun x : MExtWit => -2 * omegaSqWit (-|rSpatial4 (x : Vec4) - 2|) (xiSpatial4 (x : Vec4)) *
        ((basisVec4 μ) 0 * dvCLM4 (x : Vec4) (basisVec4 ν) +
          dvCLM4 (x : Vec4) (basisVec4 μ) * (basisVec4 ν) 0) +
        bScreenWit (-|rSpatial4 (x : Vec4) - 2|) (xiSpatial4 (x : Vec4))
          (vPerpCLM4 (x : Vec4) (basisVec4 μ)) (vPerpCLM4 (x : Vec4) (basisVec4 ν)) :=
    funext fun x => formHalfWit_apply _ _ _ _
  rw [hfull]
  exact ((continuous_const.mul hΩ).mul
    ((continuous_const.mul (hdv_vec _)).add ((hdv_vec _).mul continuous_const))).add hb_vp

/-- Even-reflected `C⁰` Lorentzian metric `gExtWit` on `MExtWit`. -/
def gExtWit : ContinuousLorentzianMetric4 MExtWit where
  form x := formHalfWit (x : Vec4) (-|rSpatial4 x - 2|)
  continuous_form := by
    have hA0 : ContMDiff I₄ 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) 0
        (fun x : MExtWit => formHalfWit (x : Vec4) (-|rSpatial4 (x : Vec4) - 2|)) := by
      have heq : (fun x : MExtWit => formHalfWit (x : Vec4) (-|rSpatial4 (x : Vec4) - 2|)) =
          fun x : MExtWit => ∑ μ : Fin 4, ∑ ν : Fin 4,
            formHalfWit (x : Vec4) (-|rSpatial4 (x : Vec4) - 2|) (basisVec4 μ) (basisVec4 ν) •
              projPairCLM4 μ ν :=
        funext fun x => formHalfWit_eq_sum_proj _ _
      rw [heq]
      refine ContMDiff.sum fun μ _ => ContMDiff.sum fun ν _ => ?_
      have hentry : ContMDiff I₄ 𝓘(ℝ, ℝ) 0
          (fun x : MExtWit =>
            formHalfWit (x : Vec4) (-|rSpatial4 (x : Vec4) - 2|) (basisVec4 μ) (basisVec4 ν)) :=
        contMDiff_zero_iff.mpr (continuous_formHalfWit_ext μ ν)
      exact hentry.smul contMDiff_const
    have hA : Continuous (fun x : MExtWit => formHalfWit (x : Vec4) (-|rSpatial4 (x : Vec4) - 2|)) :=
      contMDiff_zero_iff.mp hA0
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [FiberBundle.continuousAt_section (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) x₀]
    convert hA.continuousAt using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply,
      open_triv_inv, Trivialization.linearMapAt_apply]
    split_ifs with hc
    · rfl
    · exact False.elim (hc ⟨mem_chart_source Vec4 y, Set.mem_univ _⟩)
  symmetric x := formHalfWit_symm (x : Vec4) (-|rSpatial4 x - 2|)
  nondegenerate x :=
    formHalfWit_nondegenerate (rSpatial4_pos_of_mem_ext x.2)
      (neg_lt_neg (abs_r_sub_two_lt_δ0Wit_of_mem_ext x.2))
      (neg_nonpos.mpr (abs_nonneg _))
  index_one x :=
    formHalfWit_index_one (rSpatial4_pos_of_mem_ext x.2)
      (neg_lt_neg (abs_r_sub_two_lt_δ0Wit_of_mem_ext x.2))
      (neg_nonpos.mpr (abs_nonneg _))

/-- Smoothness into an open Euclidean domain `U : Opens Vec4` follows from smoothness into `Vec4`. -/
lemma contMDiff_codRestrict_opens_wit {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [ChartedSpace H M]
    (U : TopologicalSpace.Opens Vec4) {f : M → Vec4}
    (hf : ContMDiff IM I₄ ∞ f) (hmem : ∀ x, f x ∈ U) :
    ContMDiff IM I₄ ∞ (fun x : M => (⟨f x, hmem x⟩ : U)) := by
  intro x
  let y : U := ⟨f x, hmem x⟩
  have hy_tgt : f x ∈ (chartAt Vec4 y).target :=
    (chartAt Vec4 y).map_source (mem_chart_source Vec4 y)
  have hsymm : ContMDiffAt I₄ I₄ ∞ (chartAt Vec4 y).symm (f x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hy_tgt
  have hcomp : ContMDiffAt IM I₄ ∞ ((chartAt Vec4 y).symm ∘ f) x :=
    hsymm.comp x (hf x)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(hf x).continuousAt.preimage_mem_nhds
    ((chartAt Vec4 y).open_target.mem_nhds hy_tgt)] with x' hx'
  exact Subtype.ext ((chartAt Vec4 y).right_inv hx').symm

/-- Canonical open isometric inclusion `ιWit : MWit → MExtWit`. -/
def ιWit (x : MWit) : MExtWit :=
  ⟨(x : Vec4), shellOpenM_subset_shellOpenExt x.2⟩

lemma contMDiff_ιWit : ContMDiff I₄ I₄ ∞ ιWit :=
  contMDiff_codRestrict_opens_wit shellOpenExt (contMDiff_val_opens shellOpenM)
    (fun y => shellOpenM_subset_shellOpenExt y.2)

lemma mfderiv_ιWit_apply (x : MWit) (v : Vec4) :
    (mfderiv I₄ I₄ ιWit x v : Vec4) = v := by
  have hval_ext : mfderiv I₄ I₄ (Subtype.val : MExtWit → Vec4) (ιWit x) =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := ιWit x)
  have hval_M : mfderiv I₄ I₄ (Subtype.val : MWit → Vec4) x =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := x)
  have hcomp := mfderiv_comp x
    ((contMDiff_val_opens shellOpenExt (ιWit x)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    ((contMDiff_ιWit x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
  have hv := DFunLike.congr_fun hcomp v
  have hext_v : mfderiv I₄ I₄ (Subtype.val : MExtWit → Vec4) (ιWit x) (mfderiv I₄ I₄ ιWit x v) =
      (mfderiv I₄ I₄ ιWit x v : Vec4) :=
    DFunLike.congr_fun hval_ext (mfderiv I₄ I₄ ιWit x v)
  have hM_v : mfderiv I₄ I₄ (Subtype.val : MWit → Vec4) x v = v :=
    DFunLike.congr_fun hval_M v
  have heq : (Subtype.val : MExtWit → Vec4) ∘ ιWit = (Subtype.val : MWit → Vec4) := rfl
  rw [heq, hM_v] at hv
  exact (hv.trans hext_v).symm

lemma range_ιWit : Set.range ιWit = {x : MExtWit | rSpatial4 x < 2} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact y.2.2.2.2
  · intro hr
    exact ⟨⟨(x : Vec4), x.2.1, x.2.2.1, x.2.2.2.1, hr⟩, rfl⟩

lemma norm_e0_vec3 : ‖(EuclideanSpace.single 0 (1 : ℝ) : Vec3)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [EuclideanSpace.single]

/-- Explicit horizon point `(0, 2, 0, 0) ∈ MExtWit \ range ιWit`. -/
def horizonPointExtWit : MExtWit :=
  ⟨joinTimeSpatial4 0 ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)), by
    have hr : rSpatial4 (joinTimeSpatial4 0 ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))) = 2 := by
      rw [rSpatial4_eq_norm, spatialProj4_joinTimeSpatial4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num), norm_e0_vec3, mul_one]
    exact ⟨by rw [joinTimeSpatial4_zero_coord]; norm_num,
      by rw [joinTimeSpatial4_zero_coord]; norm_num,
      by rw [hr]; linarith [δ0Wit_pos], by rw [hr]; linarith [δ0Wit_pos]⟩⟩

lemma horizonPointExtWit_notMem_range : horizonPointExtWit ∉ Set.range ιWit := by
  rw [range_ιWit]
  change ¬ rSpatial4 (horizonPointExtWit : Vec4) < 2
  have hr : rSpatial4 (horizonPointExtWit : Vec4) = 2 := by
    dsimp [horizonPointExtWit]
    rw [rSpatial4_eq_norm, spatialProj4_joinTimeSpatial4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num), norm_e0_vec3, mul_one]
  linarith

lemma isProperC0Extension_gExtWit : IsProperC0Extension4 gWit gExtWit ιWit where
  smooth_emb := contMDiff_ιWit
  injective x₁ x₂ h := Subtype.ext (congrArg (Subtype.val : MExtWit → Vec4) h)
  isOpenMap U hU := by
    have hU_vec : IsOpen ((Subtype.val : MWit → Vec4) '' U) :=
      shellOpenM.isOpen.isOpenMap_subtype_val U hU
    have himg : ιWit '' U = (Subtype.val : MExtWit → Vec4) ⁻¹' ((Subtype.val : MWit → Vec4) '' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        refine ⟨x, hx, Subtype.ext hxy⟩
    rw [himg]
    exact hU_vec.preimage continuous_subtype_val
  proper_range h := horizonPointExtWit_notMem_range (h ▸ mem_univ _)
  isometry x u v := by
    have hu := mfderiv_ιWit_apply x u
    have hv := mfderiv_ιWit_apply x v
    change formHalfWit (x : Vec4) (-|rSpatial4 (x : Vec4) - 2|)
        (mfderiv I₄ I₄ ιWit x u : Vec4) (mfderiv I₄ I₄ ιWit x v : Vec4) =
      formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2) (u : Vec4) (v : Vec4)
    rw [hu, hv]
    have hneg : rSpatial4 (x : Vec4) - 2 < 0 := sub_neg.mpr x.2.2.2.2
    rw [abs_of_neg hneg, neg_neg]

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
