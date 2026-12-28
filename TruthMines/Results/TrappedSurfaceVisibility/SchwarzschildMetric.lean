module

public import TruthMines.Results.TrappedSurfaceVisibility.Statement
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.CoreCausalityBridge
public import TruthMines.BlackHoleUniqueness.IntrinsicVacuumRealization
public import TruthMines.DegenerateErgoregionKillingExtension.KerrSchildVacuum4
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Cartesian ingoing Schwarzschild metric

The witness uses the native smooth Lorentzian metric on the entire ingoing
Kerr–Schild chart, including the horizon and the interior. The mass is
normalized to one half. Time and radial derivatives, rather than any
coordinate-dependent causal-order predicate, determine its future cones.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter
open scoped Manifold ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I" => 𝓘(ℝ, V₄)



/-- Square of the Euclidean spatial radius, with the time index excluded. -/
def radiusSq (x : V₄) : ℝ := ∑ i : Fin 3, (x i.succ)^2

/-- The usual areal radius in Cartesian Kerr–Schild coordinates. -/
def radius (x : V₄) : ℝ := Real.sqrt (radiusSq x)

theorem radiusSq_nonneg (x : V₄) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem radius_sq (x : V₄) : radius x ^ 2 = radiusSq x :=
  Real.sq_sqrt (radiusSq_nonneg x)

theorem radiusSq_smooth : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff).pow 2

/-- The connected ingoing chart, with the curvature singularity removed. -/
def domain : TopologicalSpace.Opens V₄ :=
  ⟨{x | 0 < radiusSq x}, isOpen_lt continuous_const radiusSq_smooth.continuous⟩

theorem radius_pos {x : V₄} (hx : x ∈ domain) : 0 < radius x :=
  Real.sqrt_pos.2 hx

theorem radius_smooth {x : V₄} (hx : x ∈ domain) : ContDiffAt ℝ ∞ radius x :=
  radiusSq_smooth.contDiffAt.sqrt (ne_of_gt hx)

private def coord (i : Fin 4) : V₄ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i

/-- Cartesian unit radial coordinates on the punctured spatial domain. -/
def radialDir (x : V₄) (i : Fin 3) : ℝ := x i.succ / radius x

theorem radialDir_sq_sum {x : V₄} (hx : x ∈ domain) :
    ∑ i : Fin 3, radialDir x i ^ 2 = 1 := by
  calc
    (∑ i : Fin 3, radialDir x i ^ 2) =
        (∑ i : Fin 3, (x i.succ)^2) / radius x ^ 2 := by
      simp only [radialDir, div_pow, Finset.sum_div]
    _ = 1 := by
      rw [← radiusSq, radius_sq, div_self (ne_of_gt hx)]

/-- Covector dr on the punctured spatial domain. -/
def radialCovector (x : V₄) : V₄ →L[ℝ] ℝ :=
  ∑ i : Fin 3, radialDir x i • coord i.succ

theorem radialCovector_apply (x v : V₄) :
    radialCovector x v = ∑ i : Fin 3, radialDir x i * v i.succ := by
  simp [radialCovector, coord, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    PiLp.proj_apply, smul_eq_mul]

/-- The genuine ingoing Kerr–Schild covector dt+dr and metric eta+r^{-1}(dt+dr)^2. -/
def metricForm (x : V₄) : V₄ →L[ℝ] V₄ →L[ℝ] ℝ :=
  -(coord 0).smulRight (coord 0) +
    (∑ i : Fin 3, (coord i.succ).smulRight (coord i.succ)) +
    (radius x)⁻¹ • (coord 0 + radialCovector x).smulRight (coord 0 + radialCovector x)

theorem metricForm_eval (x u v : V₄) :
    metricForm x u v =
      -(u 0 * v 0) + (∑ i : Fin 3, u i.succ * v i.succ) +
        (radius x)⁻¹ * (u 0 + radialCovector x u) * (v 0 + radialCovector x v) := by
  simp only [metricForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, coord, PiLp.proj_apply, smul_eq_mul]
  ring

/-- Future time normal (not unit length): the normal to t=constant,
normalised to have time component 1. -/
def timeNormal (x : V₄) : V₄ :=
  WithLp.toLp 2 (Fin.cases 1 fun i : Fin 3 => -radialDir x i / (radius x + 1))

@[simp] theorem timeNormal_zero (x : V₄) : timeNormal x 0 = 1 := rfl

@[simp] theorem timeNormal_succ (x : V₄) (i : Fin 3) :
    timeNormal x i.succ = -radialDir x i / (radius x + 1) := rfl

theorem radialCovector_timeNormal {x : V₄} (hx : x ∈ domain) :
    radialCovector x (timeNormal x) = -1 / (radius x + 1) := by
  rw [radialCovector_apply]
  simp only [timeNormal_succ]
  calc
    (∑ i : Fin 3, radialDir x i * (-radialDir x i / (radius x + 1))) =
        ∑ i : Fin 3, -(radialDir x i ^ 2) / (radius x + 1) := by
      apply Finset.sum_congr rfl; intro i _; ring
    _ = -1 / (radius x + 1) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, radialDir_sq_sum hx]

/-- The one negative direction, and its exact pairing with an arbitrary vector. -/
theorem metricForm_timeNormal {x : V₄} (hx : x ∈ domain) (v : V₄) :
    metricForm x (timeNormal x) v = -(radius x / (radius x + 1)) * v 0 := by
  rw [metricForm_eval, timeNormal_zero, radialCovector_timeNormal hx]
  have hs :
      (∑ i : Fin 3, timeNormal x i.succ * v i.succ) =
        -(radialCovector x v) / (radius x + 1) := by
    rw [radialCovector_apply, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [timeNormal_succ]
    ring
  rw [hs]
  have hr : radius x ≠ 0 := (radius_pos hx).ne'
  have hr1 : radius x + 1 ≠ 0 := by positivity
  field_simp [hr, hr1] <;> ring

theorem metricForm_timeNormal_neg {x : V₄} (hx : x ∈ domain) :
    metricForm x (timeNormal x) (timeNormal x) < 0 := by
  rw [metricForm_timeNormal hx, timeNormal_zero, mul_one, neg_lt_zero]
  exact div_pos (radius_pos hx) (by positivity)

theorem metricForm_spatial_pos {x : V₄} (hx : x ∈ domain) {v : V₄}
    (hv0 : v 0 = 0) (hv : v ≠ 0) : 0 < metricForm x v v := by
  have hn : ∃ i : Fin 3, v i.succ ≠ 0 := by
    by_contra! h
    apply hv
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hv0
    · exact h j
  obtain ⟨i, hi⟩ := hn
  have hp : (0 : ℝ) < ∑ j : Fin 3, v j.succ * v j.succ :=
    Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  simp only [metricForm_eval, hv0, zero_mul, neg_zero, zero_add]
  have hq : 0 ≤ (radius x)⁻¹ * radialCovector x v * radialCovector x v := by
    rw [mul_assoc]
    exact mul_nonneg (inv_nonneg.2 (radius_pos hx).le) (mul_self_nonneg _)
  linarith

theorem causal_cartesian_bound {x : V₄} (hx : x ∈ domain) {v : V₄}
    (hv : metricForm x v v ≤ 0) :
    (∑ i : Fin 3, (v i.succ)^2) ≤ (v 0)^2 := by
  rw [metricForm_eval] at hv
  have hq : 0 ≤ (radius x)⁻¹ * (v 0+radialCovector x v) * (v 0+radialCovector x v) := by
    rw [mul_assoc]
    exact mul_nonneg (inv_nonneg.2 (radius_pos hx).le) (mul_self_nonneg _)
  simp_rw [pow_two]
  linarith

theorem radialCovector_sq_le {x : V₄} (hx : x ∈ domain) (v : V₄) :
    (radialCovector x v)^2 ≤ ∑ i : Fin 3, (v i.succ)^2 := by
  rw [radialCovector_apply]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (radialDir x) (fun i => v i.succ)
  rw [radialDir_sq_sum hx, one_mul] at h
  exact h

/-- An exact future radial speed inequality; in particular, there can be no future
increase towards the horizon from the interior. -/
theorem future_radial_bound {x v : V₄} (hx : x ∈ domain)
    (hdt : 0 ≤ v 0) (hcone : metricForm x v v ≤ 0) :
    (radius x + 1) * radialCovector x v ≤ (radius x - 1) * v 0 := by
  let r := radius x
  let t := v 0
  let s := radialCovector x v
  have hr : 0 < r := radius_pos hx
  have hprod := radialCovector_sq_le hx v
  have hs : s^2 ≤ t^2 := hprod.trans (causal_cartesian_bound hx hcone)
  have habs : |s| ≤ t := abs_le_of_sq_le_sq hs hdt
  have hts : 0 ≤ t+s := by linarith [(abs_le.mp habs).1]
  have he : 0 ≥ -(t*t) + s*s + r⁻¹*(t+s)*(t+s) := by
    rw [metricForm_eval] at hcone
    simp_rw [pow_two] at hprod
    dsimp [r,t,s] at *
    linarith
  have hfactor : (t+s)*((r+1)*s-(r-1)*t) ≤ 0 := by
    calc
      (t+s)*((r+1)*s-(r-1)*t) =
          r * (-(t*t)+s*s+r⁻¹*(t+s)*(t+s)) := by field_simp [hr.ne'] <;> ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le he
  by_cases hzero : t+s = 0
  · nlinarith [mul_nonneg hr.le hdt]
  · have hpositive : 0 < t+s := lt_of_le_of_ne hts (Ne.symm hzero)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hfactor hpositive)

/-! The native coordinate-realization bridge is reused, not duplicated.
The earlier Kerr–Schild vacuum theorem uses the finite product norm on
the same Cartesian coordinates. Transport through the continuous linear
equivalence to EuclideanSpace before applying the native metric bridge. -/

open TruthMines.DegenerateErgoregionKillingExtension
  (kerrSchildRadiusSq4 kerrSchildRadius4 kerrSchildDisc4 kerrSchildRegDomain4
    kerrSchildKerrMetric4 kerrSchildProfile4 kerrSchildNullCov4
    kerrSchildInvMat4 kerrSchildNullVec4 minkowskiMat4)

/-- The identity on all four Cartesian coordinates, with only the product norm changed. -/
def productCoordinates : V₄ ≃L[ℝ] (Fin 4 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

theorem productCoordinates_apply (x : V₄) (i : Fin 4) :
    productCoordinates x i = x i := rfl

theorem legacy_radiusSq (x : V₄) :
    kerrSchildRadiusSq4 0 (productCoordinates x) = radiusSq x := by
  have hr := radiusSq_nonneg x
  have he : radiusSq x = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    simp [radiusSq, Fin.sum_univ_three]
  unfold kerrSchildRadiusSq4
  simp only [productCoordinates_apply, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_zero, zero_mul, add_zero]
  rw [← he, Real.sqrt_sq hr]
  ring

theorem legacy_radius (x : V₄) :
    kerrSchildRadius4 0 (productCoordinates x) = radius x := by
  rw [kerrSchildRadius4, legacy_radiusSq, radius]

theorem legacy_domain {x : V₄} (hx : x ∈ domain) :
    productCoordinates x ∈ kerrSchildRegDomain4 0 := by
  have hr : 0 < radiusSq x := hx
  refine ⟨?_, ?_⟩
  · change 0 < kerrSchildDisc4 0 (productCoordinates x)
    have he : radiusSq x = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      simp [radiusSq, Fin.sum_univ_three]
    unfold kerrSchildDisc4
    simp only [productCoordinates_apply, zero_pow (by decide : 2 ≠ 0),
      sub_zero, mul_zero, zero_mul, add_zero]
    rw [← he]
    positivity
  · simpa only [legacy_radiusSq] using hr

/-- The exact previously proved Kerr–Schild metric with zero angular
momentum and mass one half, now on the Euclidean coordinate model. -/
def metricMatrix : V₄ → Matrix (Fin 4) (Fin 4) ℝ :=
  kerrSchildKerrMetric4 (1/2) 0 ∘ productCoordinates

private theorem legacy_profile {x : V₄} (hx : x ∈ domain) :
    kerrSchildProfile4 (1/2) 0 (productCoordinates x) = (radius x)⁻¹ := by
  rw [kerrSchildProfile4]
  dsimp only
  rw [legacy_radius]
  have h := (radius_pos hx).ne'
  field_simp [h]
  ring

private theorem legacy_null_zero {x : V₄} :
    kerrSchildNullCov4 0 (productCoordinates x) 0 = 1 := rfl

private theorem legacy_null_succ {x : V₄} (hx : x ∈ domain) (i : Fin 3) :
    kerrSchildNullCov4 0 (productCoordinates x) i.succ = radialDir x i := by
  have hr := (radius_pos hx).ne'
  fin_cases i <;>
    simp [kerrSchildNullCov4, TruthMines.DegenerateErgoregionKillingExtension.mkVec4,
      legacy_radius, productCoordinates_apply, radialDir] <;>
    field_simp [hr] <;> ring

private theorem legacy_null_pair {x : V₄} (hx : x ∈ domain) (v : V₄) :
    (∑ i : Fin 4, kerrSchildNullCov4 0 (productCoordinates x) i * v i) =
    v 0 + radialCovector x v := by
  rw [Fin.sum_univ_succ, legacy_null_zero, one_mul, radialCovector_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [legacy_null_succ hx]

theorem matrixForm_eq {x : V₄} (hx : x ∈ domain) (u v : V₄) :
    TruthMines.Results.RotatingDegenerateHawkingRigidity.bilinForm4 (metricMatrix x) u v =
      metricForm x u v := by
  rw [metricForm_eval]
  unfold TruthMines.Results.RotatingDegenerateHawkingRigidity.bilinForm4 metricMatrix
  simp only [Function.comp_apply, kerrSchildKerrMetric4, Matrix.of_apply,
    legacy_profile hx, add_mul, Finset.sum_add_distrib]
  have hflat :
      (∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat4 i j * u i * v j) =
        -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ := by
    simp only [minkowskiMat4, Matrix.diagonal_apply]
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, neg_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> rfl
  rw [hflat]
  congr 1
  rw [← legacy_null_pair hx u, ← legacy_null_pair hx v]
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem metricMatrix_smooth (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => metricMatrix x i j) domain :=
  (TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_kerrSchildKerrMetric4
    (1/2) 0 i j).comp productCoordinates.contDiff.contDiffOn (fun _ hx => legacy_domain hx)

theorem metricMatrix_signature :
    TruthMines.Results.RotatingDegenerateHawkingRigidity.IsLorentzianMetric4 metricMatrix domain := by
  intro x hx
  refine ⟨TruthMines.DegenerateErgoregionKillingExtension.isSymm_kerrSchildKerrMetric4
      (1/2) 0 (productCoordinates x), ?_, ?_, ?_⟩
  · change (kerrSchildKerrMetric4 (1/2) 0 (productCoordinates x)).det < 0
    rw [TruthMines.DegenerateErgoregionKillingExtension.det_kerrSchildKerrMetric4 (legacy_domain hx)]
    norm_num
  · exact ⟨timeNormal x, by
      unfold TruthMines.Results.RotatingDegenerateHawkingRigidity.quadForm4
      rw [matrixForm_eq hx]
      exact metricForm_timeNormal_neg hx⟩
  · refine ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
      EuclideanSpace.single 3 1, ?_⟩
    intro a b c hn
    let v : V₄ := a • EuclideanSpace.single 1 1 + b • EuclideanSpace.single 2 1 +
      c • EuclideanSpace.single 3 1
    change 0 < TruthMines.Results.RotatingDegenerateHawkingRigidity.bilinForm4
      (metricMatrix x) v v
    rw [matrixForm_eq hx]
    apply metricForm_spatial_pos hx
    · simp [v, EuclideanSpace.single_apply]
    · intro hz
      have ha := congrArg (fun y : V₄ => y 1) hz
      have hb := congrArg (fun y : V₄ => y 2) hz
      have hc := congrArg (fun y : V₄ => y 3) hz
      simp [v, EuclideanSpace.single_apply] at ha hb hc
      rcases hn with h|h|h <;> contradiction

/-- Reuse the established native metric constructor on the full open
Cartesian chart. -/
def metric : LorentzianMetric I domain :=
  TruthMines.Results.StationaryKillingPrehorizonExclusion.coreLorentzianMetric4
    domain.isOpen metricMatrix_smooth metricMatrix_signature

theorem metric_eval (p : domain) (u v : V₄) :
    metric.form p u v = metricForm p.1 u v := by
  change TruthMines.Results.StationaryKillingPrehorizonExclusion.matrixBilinCLM4
    (metricMatrix p.1) u v = _
  rw [TruthMines.Results.StationaryKillingPrehorizonExclusion.matrixBilinCLM4_apply,
    matrixForm_eq p.2]

private theorem dTime (i : Fin 4) (x : V₄) :
    TruthMines.Results.RotatingDegenerateHawkingRigidity.pderiv4 i (fun z => z 0) x =
      if i = 0 then 1 else 0 := by
  unfold TruthMines.Results.RotatingDegenerateHawkingRigidity.pderiv4
  rw [show (fun z : V₄ => z 0) = coord 0 from rfl, ContinuousLinearMap.fderiv]
  simp [coord, TruthMines.Results.RotatingDegenerateHawkingRigidity.basisVec4,
    EuclideanSpace.single_apply, eq_comm]

theorem time_temporal {x : V₄} (hx : x ∈ domain) :
    TruthMines.Results.RotatingDegenerateHawkingRigidity.gradNormSq4
      metricMatrix (fun z => z 0) x < 0 := by
  unfold TruthMines.Results.RotatingDegenerateHawkingRigidity.gradNormSq4
  simp only [dTime, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change (kerrSchildKerrMetric4 (1/2) 0 (productCoordinates x))⁻¹ 0 0 < 0
  rw [TruthMines.DegenerateErgoregionKillingExtension.inv_kerrSchildKerrMetric4 (legacy_domain hx)]
  simp [kerrSchildInvMat4, kerrSchildNullVec4,
    TruthMines.DegenerateErgoregionKillingExtension.mkVec4, minkowskiMat4, legacy_profile hx]
  have h := inv_pos.mpr (radius_pos hx)
  linarith

/-- Orient the spacetime with the globally temporal Cartesian time coordinate;
the stationary coordinate vector itself is not timelike inside the horizon. -/
def orientation : TimeOrientation metric :=
  TruthMines.Results.StationaryKillingPrehorizonExclusion.coreTimeOrientation4
    domain.isOpen metricMatrix_smooth metricMatrix_signature
    (coord 0).contDiff.contDiffOn (fun _ hx => time_temporal hx)

/-- The exact future cone in the Cartesian coordinates. -/
theorem futureCausal_nonzero_iff (p : domain) (v : V₄) :
    (metric.FutureCausalAt (orientation.field p) v ∧ v ≠ 0) ↔
      metricForm p.1 v v ≤ 0 ∧ 0 < v 0 := by
  have h := TruthMines.Results.StationaryKillingPrehorizonExclusion.futureCausalAt_iff_quad_and_dirDeriv
    domain.isOpen metricMatrix_smooth metricMatrix_signature
    (coord 0).contDiff.contDiffOn (fun _ hx => time_temporal hx) p v
  change (metric.FutureCausalAt (orientation.field p) v ∧ v ≠ 0) ↔
    metricForm p.1 v v ≤ 0 ∧ 0 < v 0
  rw [h]
  unfold TruthMines.Results.RotatingDegenerateHawkingRigidity.quadForm4
  rw [matrixForm_eq p.2]
  rw [TruthMines.Results.StationaryKillingPrehorizonExclusion.dirDeriv4_eq_fderiv_apply]
  rw [show (fun z : V₄ => z 0) = coord 0 from rfl, ContinuousLinearMap.fderiv]
  rfl

theorem stronglyCausal : orientation.StronglyCausal :=
  TruthMines.Results.StationaryKillingPrehorizonExclusion.coreTimeOrientation4_stronglyCausal
    domain.isOpen metricMatrix_smooth metricMatrix_signature (coord 0).contDiff.contDiffOn
    (fun _ hx => time_temporal hx)

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
