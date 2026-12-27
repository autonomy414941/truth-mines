module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import TruthMines.Results.SubextremalKerrHorizonGluing.DoubleNullBridge4

/-!
# Double-Null Characteristic Constraint System and Finite-Regularity `u`-Jet Completion

Provides the zero-loss finite-regularity (`C^r`) 1D linear non-autonomous `v`-transport ODE and
parameter-integral engine on `{v ∈ (v_lo, v_hi), X² + Y² < 4}`, together with the 3-jet double-null
metric completion turning tangential sphere data into a 4D Lorentzian `doubleNullMetric4` satisfying
all 10 components of `ricci4 g = 0` and all 40 components of `covDerivRicci4 g = 0` along `{u = 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology BoundedContinuousFunction
open scoped ContDiff NNReal BoundedContinuousFunction

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false

/-- Compact unit interval `[0, 1]` used for zero-loss `C^r` Volterra/ray operators. -/
abbrev UnitInterval01 : Type := Set.Icc (0 : ℝ) 1

/-! ### 1. Projection `projH4 : (u, v, X, Y) ↦ (0, v, X, Y)` and Open Cylinder `cylH4` -/

/-- Continuous linear projection `(u, v, X, Y) ↦ (0, v, X, Y)` onto `{z 0 = 0}`. -/
def projH4CLM : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 1).smulRight (basisVec4 1) +
  (coordCLM4 2).smulRight (basisVec4 2) +
  (coordCLM4 3).smulRight (basisVec4 3)

/-- Pointwise projection `projH4 z = mkVec4 0 (z 1) (z 2) (z 3)`. -/
def projH4 (z : Vec4) : Vec4 :=
  projH4CLM z

lemma projH4_eq_mkVec4 (z : Vec4) :
    projH4 z = mkVec4 0 (z 1) (z 2) (z 3) := by
  ext i
  fin_cases i <;>
    simp [projH4, projH4CLM, coordCLM4_apply, mkVec4, basisVec4_apply]

@[simp] lemma projH4_zero (z : Vec4) : projH4 z 0 = 0 := by
  rw [projH4_eq_mkVec4]; rfl

@[simp] lemma projH4_one (z : Vec4) : projH4 z 1 = z 1 := by
  rw [projH4_eq_mkVec4]; rfl

@[simp] lemma projH4_two (z : Vec4) : projH4 z 2 = z 2 := by
  rw [projH4_eq_mkVec4]; rfl

@[simp] lemma projH4_three (z : Vec4) : projH4 z 3 = z 3 := by
  rw [projH4_eq_mkVec4]; rfl

@[simp] lemma projH4_idem (z : Vec4) : projH4 (projH4 z) = projH4 z := by
  ext i; fin_cases i <;> simp

lemma projH4_eq_self {z : Vec4} (hz : z 0 = 0) : projH4 z = z := by
  ext i; fin_cases i <;> simp [hz]

lemma contDiff_projH4 {r : WithTop ℕ∞} : ContDiff ℝ r projH4 :=
  projH4CLM.contDiff

lemma projH4CLM_basisVec4_zero : projH4CLM (basisVec4 0) = 0 := by
  change projH4 (basisVec4 0) = 0
  ext i; fin_cases i <;> simp [basisVec4_apply]

lemma projH4CLM_basisVec4_ne_zero {μ : Fin 4} (hμ : μ ≠ 0) :
    projH4CLM (basisVec4 μ) = basisVec4 μ := by
  change projH4 (basisVec4 μ) = basisVec4 μ
  ext i; fin_cases μ <;> (try contradiction) <;> fin_cases i <;> simp [basisVec4_apply]

lemma pderiv4_comp_projH4_zero (f : Vec4 → ℝ) (z : Vec4) :
    pderiv4 0 (fun w => f (projH4 w)) z = 0 := by
  by_cases hdf : DifferentiableAt ℝ (fun w => f (projH4 w)) z
  · refine pderiv4_eq_of_hasDerivAt hdf ?_
    have hconst : (fun t : ℝ => f (projH4 (z + t • basisVec4 0))) = fun _ => f (projH4 z) := by
      ext t; congr 1; ext i; fin_cases i <;> simp [basisVec4_apply]
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (f (projH4 z))
  · unfold pderiv4
    rw [fderiv_zero_of_not_differentiableAt hdf]
    simp

lemma pderiv4_comp_projH4_ne_zero {f : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f (projH4 z)) {μ : Fin 4} (hμ : μ ≠ 0) :
    pderiv4 μ (fun w => f (projH4 w)) z = pderiv4 μ f (projH4 z) := by
  unfold pderiv4
  have hcomp : HasFDerivAt (fun w => f (projH4 w))
      ((fderiv ℝ f (projH4 z)).comp projH4CLM) z :=
    hf.hasFDerivAt.comp z projH4CLM.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, projH4CLM_basisVec4_ne_zero hμ]

/-- Open cylinder `cylH4 v_lo v_hi = {z : Vec4 | z 1 ∈ (v_lo, v_hi) ∧ X² + Y² < 4}`. -/
def cylH4 (v_lo v_hi : ℝ) : Set Vec4 :=
  {z : Vec4 | z 1 ∈ Ioo v_lo v_hi ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4}

lemma isOpen_cylH4 (v_lo v_hi : ℝ) : IsOpen (cylH4 v_lo v_hi) := by
  have h1 : IsOpen {z : Vec4 | z 1 ∈ Ioo v_lo v_hi} :=
    isOpen_Ioo.preimage (coordCLM4 1).continuous
  have h2 : IsOpen {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 < 4} :=
    isOpen_lt (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
      continuous_const
  exact h1.inter h2

@[simp] lemma projH4_mem_cylH4 {v_lo v_hi : ℝ} {z : Vec4} :
    projH4 z ∈ cylH4 v_lo v_hi ↔ z ∈ cylH4 v_lo v_hi := by
  simp [cylH4]

lemma norm_projH4_le (z : Vec4) : ‖projH4 z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_four, projH4_zero, projH4_one, projH4_two, projH4_three,
    Real.norm_eq_abs, abs_zero, sq_abs]
  nlinarith [sq_nonneg (z 0)]

/-! ### 2. Zero-Loss Finite-Regularity `C^r` Ray Composition and 1D `v`-Parameter Integrals -/

/-- Continuous linear map `P₁ : z ↦ mkVec4 0 (z 1) 0 0`. -/
def projCoord1CLM4 : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 1).smulRight (basisVec4 1)

/-- Continuous linear map `P₂₃ : z ↦ mkVec4 0 0 (z 2) (z 3)`. -/
def projCoord23CLM4 : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 2).smulRight (basisVec4 2) +
  (coordCLM4 3).smulRight (basisVec4 3)

/-- Affine ray `rayH4 v_a v_b t z = mkVec4 0 ((1 - t) * v_a + t * v_b) (z 2) (z 3)` inside `{u = 0}`;
when `v_b = z 1`, this connects `(0, v₀, z 2, z 3)` to `(0, z 1, z 2, z 3)`. -/
def rayToZ4 (v₀ t : ℝ) (z : Vec4) : Vec4 :=
  mkVec4 0 ((1 - t) * v₀) 0 0 + (t • projCoord1CLM4 z + projCoord23CLM4 z)

lemma rayToZ4_eq_mkVec4 (v₀ t : ℝ) (z : Vec4) :
    rayToZ4 v₀ t z = mkVec4 0 ((1 - t) * v₀ + t * z 1) (z 2) (z 3) := by
  ext i
  fin_cases i <;>
    simp [rayToZ4, projCoord1CLM4, projCoord23CLM4, coordCLM4_apply, mkVec4,
      basisVec4_apply]

lemma rayToZ4_mem_cylH4 {v_lo v_hi v₀ t : ℝ} {z : Vec4}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi) (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ cylH4 v_lo v_hi) :
    rayToZ4 v₀ t z ∈ cylH4 v_lo v_hi := by
  rw [rayToZ4_eq_mkVec4]
  refine ⟨?_, by simpa using hz.2⟩
  simpa only [mkVec4_one, smul_eq_mul] using
    (convex_Ioo v_lo v_hi) hv₀ hz.1 (by linarith [ht.2]) ht.1 (by ring)

lemma norm_rayToZ4_diff_le {v₀ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z₁ z₂ : Vec4) :
    ‖rayToZ4 v₀ t z₁ - rayToZ4 v₀ t z₂‖ ≤ ‖z₁ - z₂‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_four, rayToZ4_eq_mkVec4, PiLp.sub_apply,
    mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, Real.norm_eq_abs, sq_abs]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h1 : ((1 - t) * v₀ + t * z₁ 1 - ((1 - t) * v₀ + t * z₂ 1)) ^ 2 =
      t ^ 2 * (z₁ 1 - z₂ 1) ^ 2 := by ring
  rw [h1]
  nlinarith [sq_nonneg (z₁ 0 - z₂ 0), sq_nonneg (z₁ 1 - z₂ 1), ht2]

/-- Map `z ↦ (t ↦ f (rayToZ4 v₀ t z))` into `UnitInterval01 →ᵇ F`, clamped outside `cylH4` via
a local compact box around each `z₀ ∈ cylH4 v_lo v_hi`. On `cylH4 v_lo v_hi`, if `f` is continuous
on `cylH4 v_lo v_hi`, `t ↦ f (rayToZ4 v₀ t z)` is continuous on `[0, 1]`. -/
def rayMapI01 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v_lo v_hi v₀ : ℝ) (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    (f : Vec4 → F) (hf : ContinuousOn f (cylH4 v_lo v_hi)) (z : Vec4) :
    UnitInterval01 →ᵇ F := by
  classical
  exact if hz : z ∈ cylH4 v_lo v_hi then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : UnitInterval01 => f (rayToZ4 v₀ (t : ℝ) z),
       hf.comp_continuous
         (by
           have hc : Continuous (fun t : UnitInterval01 => rayToZ4 v₀ (t : ℝ) z) := by
             have hfn : (fun t : UnitInterval01 => rayToZ4 v₀ (t : ℝ) z) =
                 fun t : UnitInterval01 =>
                   mkVec4 0 v₀ (z 2) (z 3) + (t : ℝ) • mkVec4 0 (z 1 - v₀) 0 0 := by
               ext t i; fin_cases i <;> simp [rayToZ4_eq_mkVec4]; ring
             rw [hfn]
             exact continuous_const.add (continuous_subtype_val.smul continuous_const)
           exact hc)
         (fun t => rayToZ4_mem_cylH4 hv₀ t.2 hz)⟩
  else 0

lemma rayMapI01_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {f : Vec4 → F} (hf : ContinuousOn f (cylH4 v_lo v_hi))
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (t : UnitInterval01) :
    rayMapI01 v_lo v_hi v₀ hv₀ f hf z t = f (rayToZ4 v₀ (t : ℝ) z) := by
  simp only [rayMapI01, hz, ↓reduceDIte]
  rfl

/-- Multiplication by `(t : ℝ)` on `UnitInterval01 →ᵇ F` as a continuous linear map. -/
def mulTimeI01 (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (UnitInterval01 →ᵇ F) →L[ℝ] (UnitInterval01 →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : UnitInterval01 => (t : ℝ) • u t,
           continuous_subtype_val.smul u.continuous⟩
      map_add' := fun u₁ u₂ => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_add (t : ℝ) (u₁ t) (u₂ t)
      map_smul' := fun c u => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_comm (t : ℝ) c (u t) }
    1
    (fun u => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun t => ?_
      change ‖(t : ℝ) • u t‖ ≤ ‖u‖
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      calc (t : ℝ) * ‖u t‖
          ≤ 1 * ‖u‖ := mul_le_mul t.2.2 (BoundedContinuousFunction.norm_coe_le_norm u t)
              (norm_nonneg _) zero_le_one
        _ = ‖u‖ := one_mul _)

/-- Inner linear map `dz ↦ (t ↦ A t (t • P₁ dz + P₂₃ dz))` for fixed `A`. -/
def rayDerivInnerI01 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : UnitInterval01 →ᵇ (Vec4 →L[ℝ] F)) : Vec4 →L[ℝ] (UnitInterval01 →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun (dz : Vec4) =>
        mulTimeI01 F (BoundedContinuousFunction.mkOfCompact
          ⟨fun t => A t (projCoord1CLM4 dz),
           A.continuous.clm_apply continuous_const⟩) +
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t => A t (projCoord23CLM4 dz),
           A.continuous.clm_apply continuous_const⟩
      map_add' := fun d₁ d₂ => by
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • A t (projCoord1CLM4 (d₁ + d₂)) + A t (projCoord23CLM4 (d₁ + d₂)) =
          ((t : ℝ) • A t (projCoord1CLM4 d₁) + A t (projCoord23CLM4 d₁)) +
          ((t : ℝ) • A t (projCoord1CLM4 d₂) + A t (projCoord23CLM4 d₂))
        simp only [map_add, smul_add]
        abel
      map_smul' := fun c d => by
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • A t (projCoord1CLM4 (c • d)) + A t (projCoord23CLM4 (c • d)) =
          c • ((t : ℝ) • A t (projCoord1CLM4 d) + A t (projCoord23CLM4 d))
        simp only [map_smul, smul_add, smul_comm (t : ℝ) c] }
    ((‖projCoord1CLM4‖ + ‖projCoord23CLM4‖) * ‖A‖)
    (fun dz => by
      have hc_nn : 0 ≤ ‖projCoord1CLM4‖ + ‖projCoord23CLM4‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnn : 0 ≤ (‖projCoord1CLM4‖ + ‖projCoord23CLM4‖) * ‖A‖ * ‖dz‖ :=
        mul_nonneg (mul_nonneg hc_nn (norm_nonneg A)) (norm_nonneg dz)
      refine (BoundedContinuousFunction.norm_le hnn).mpr fun t => ?_
      change ‖(t : ℝ) • A t (projCoord1CLM4 dz) + A t (projCoord23CLM4 dz)‖ ≤ _
      have h1 : ‖(t : ℝ) • A t (projCoord1CLM4 dz)‖ ≤ ‖A‖ * (‖projCoord1CLM4‖ * ‖dz‖) := by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        calc (t : ℝ) * ‖A t (projCoord1CLM4 dz)‖
            ≤ 1 * (‖A t‖ * ‖projCoord1CLM4 dz‖) :=
              mul_le_mul t.2.2 ((A t).le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ ‖A‖ * (‖projCoord1CLM4‖ * ‖dz‖) := by
              rw [one_mul]
              exact mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A t)
                (projCoord1CLM4.le_opNorm dz) (norm_nonneg _) (norm_nonneg A)
      have h2 : ‖A t (projCoord23CLM4 dz)‖ ≤ ‖A‖ * (‖projCoord23CLM4‖ * ‖dz‖) :=
        le_trans ((A t).le_opNorm _)
          (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A t)
            (projCoord23CLM4.le_opNorm dz) (norm_nonneg _) (norm_nonneg A))
      calc ‖(t : ℝ) • A t (projCoord1CLM4 dz) + A t (projCoord23CLM4 dz)‖
          ≤ ‖(t : ℝ) • A t (projCoord1CLM4 dz)‖ + ‖A t (projCoord23CLM4 dz)‖ :=
            norm_add_le _ _
        _ ≤ ‖A‖ * (‖projCoord1CLM4‖ * ‖dz‖) + ‖A‖ * (‖projCoord23CLM4‖ * ‖dz‖) :=
            add_le_add h1 h2
        _ = (‖projCoord1CLM4‖ + ‖projCoord23CLM4‖) * ‖A‖ * ‖dz‖ := by ring)

/-- Pointwise evaluation `(A, dz) ↦ (t ↦ A t (t • P₁ dz + P₂₃ dz))` assembling the Fréchet
derivative of `rayMapI01` from `rayMapI01` of `fderiv ℝ f`. -/
def rayDerivAssembleI01 (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (UnitInterval01 →ᵇ (Vec4 →L[ℝ] F)) →L[ℝ] (Vec4 →L[ℝ] (UnitInterval01 →ᵇ F)) :=
  LinearMap.mkContinuous
    { toFun := rayDerivInnerI01
      map_add' := fun A₁ A₂ => by
        ext dz : 1
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • (A₁ t + A₂ t) (projCoord1CLM4 dz) + (A₁ t + A₂ t) (projCoord23CLM4 dz) =
          ((t : ℝ) • A₁ t (projCoord1CLM4 dz) + A₁ t (projCoord23CLM4 dz)) +
          ((t : ℝ) • A₂ t (projCoord1CLM4 dz) + A₂ t (projCoord23CLM4 dz))
        simp only [_root_.add_apply, smul_add]
        abel
      map_smul' := fun c A => by
        ext dz : 1
        refine BoundedContinuousFunction.ext fun t => ?_
        change (t : ℝ) • (c • A t) (projCoord1CLM4 dz) + (c • A t) (projCoord23CLM4 dz) =
          c • ((t : ℝ) • A t (projCoord1CLM4 dz) + A t (projCoord23CLM4 dz))
        simp only [_root_.smul_apply, smul_add, smul_comm (t : ℝ) c] }
    (‖projCoord1CLM4‖ + ‖projCoord23CLM4‖)
    (fun A => by
      have hc_nn : 0 ≤ ‖projCoord1CLM4‖ + ‖projCoord23CLM4‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      unfold rayDerivInnerI01
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hc_nn (norm_nonneg A)) _)

/-- Compact convex capsule inside `cylH4 v_lo v_hi` containing `rayToZ4 v₀ t z` for all
`z ∈ closedBall z₀ ε` and `t ∈ [0, 1]`. -/
private lemma exists_compact_convex_ray_box {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi) {z₀ : Vec4} (hz₀ : z₀ ∈ cylH4 v_lo v_hi) :
    ∃ (ε : ℝ) (K : Set Vec4),
      0 < ε ∧
      Metric.closedBall z₀ ε ⊆ cylH4 v_lo v_hi ∧
      IsCompact K ∧ Convex ℝ K ∧ K ⊆ cylH4 v_lo v_hi ∧
      ∀ z ∈ Metric.closedBall z₀ ε, ∀ t ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ t z ∈ K := by
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_cylH4 v_lo v_hi) z₀ hz₀
  let a_lo := min v₀ (z₀ 1)
  let b_hi := max v₀ (z₀ 1)
  have ha_gt : v_lo < a_lo := lt_min hv₀.1 hz₀.1.1
  have hb_lt : b_hi < v_hi := max_lt hv₀.2 hz₀.1.2
  let r₂₃ := Real.sqrt ((z₀ 2) ^ 2 + (z₀ 3) ^ 2)
  have hr₂₃_lt : r₂₃ < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; exact Real.sqrt_lt_sqrt (by positivity) hz₀.2
  let ε := min (δ₁ / 2) (min ((a_lo - v_lo) / 2) (min ((v_hi - b_hi) / 2) ((2 - r₂₃) / 4)))
  have hε_pos : 0 < ε := by
    refine lt_min (half_pos hδ₁_pos) (lt_min ?_ (lt_min ?_ ?_))
    · linarith
    · linarith
    · linarith
  have hcb_sub : Metric.closedBall z₀ ε ⊆ cylH4 v_lo v_hi := fun z hz =>
    hball₁ (lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)))
  let R_rad := r₂₃ + 2 * ε
  have hR_pos : 0 < R_rad := by
    have hr0 : 0 ≤ r₂₃ := Real.sqrt_nonneg _
    linarith
  have hR_lt2 : R_rad < 2 := by
    have h1 : ε ≤ (2 - r₂₃) / 4 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    dsimp [R_rad]; linarith
  let K : Set Vec4 :=
    {w : Vec4 | w 0 ∈ Icc (-1 : ℝ) 1 ∧
      w 1 ∈ Icc (a_lo - ε) (b_hi + ε) ∧
      (w 2) ^ 2 + (w 3) ^ 2 ≤ R_rad ^ 2}
  have hK_sub : K ⊆ cylH4 v_lo v_hi := by
    intro w hw
    have he1 : ε ≤ (a_lo - v_lo) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have he2 : ε ≤ (v_hi - b_hi) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    refine ⟨⟨by linarith [hw.2.1.1, he1, ha_gt], by linarith [hw.2.1.2, he2, hb_lt]⟩, ?_⟩
    have hR2 : R_rad ^ 2 < 4 := by nlinarith [hR_pos, hR_lt2]
    linarith [hw.2.2, hR2]
  have hK_bdd : Bornology.IsBounded K := by
    refine Metric.isBounded_iff_subset_closedBall (0 : Vec4) |>.mpr
      ⟨1 + max |a_lo - ε| |b_hi + ε| + 2, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    have hw0 : (w 0) ^ 2 ≤ 1 := by nlinarith [hw.1.1, hw.1.2]
    let M₁ := max |a_lo - ε| |b_hi + ε|
    have hM1_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (le_max_left _ _)
    have hw1_abs : |w 1| ≤ M₁ := by
      rw [abs_le]
      exact ⟨by linarith [hw.2.1.1, neg_abs_le (a_lo - ε), le_max_left |a_lo - ε| |b_hi + ε|],
             by linarith [hw.2.1.2, le_abs_self (b_hi + ε), le_max_right |a_lo - ε| |b_hi + ε|]⟩
    have hw1 : (w 1) ^ 2 ≤ M₁ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM1_nn])
    have hw23 : (w 2) ^ 2 + (w 3) ^ 2 ≤ 4 := le_trans hw.2.2 (by nlinarith [hR_pos, hR_lt2])
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + M₁ + 2)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hK_closed : IsClosed K := by
    have h0 : IsClosed {w : Vec4 | w 0 ∈ Icc (-1 : ℝ) 1} :=
      isClosed_Icc.preimage (coordCLM4 0).continuous
    have h1 : IsClosed {w : Vec4 | w 1 ∈ Icc (a_lo - ε) (b_hi + ε)} :=
      isClosed_Icc.preimage (coordCLM4 1).continuous
    have h2 : IsClosed {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≤ R_rad ^ 2} :=
      isClosed_le (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const
    exact h0.inter (h1.inter h2)
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have h0_eq : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    have h1_eq : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
    have h2_eq : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
    have h3_eq : (a • x + b • y) 3 = a * x 3 + b * y 3 := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [h0_eq]; exact (convex_Icc (-1 : ℝ) 1) hx.1 hy.1 ha hb hab
    · rw [h1_eq]; exact (convex_Icc (a_lo - ε) (b_hi + ε)) hx.2.1 hy.2.1 ha hb hab
    · rw [h2_eq, h3_eq]
      -- Cauchy-Schwarz / convexity of squared Euclidean norm in 2D:
      have hdiff : (a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2 =
          (a + b) * (a * ((x 2) ^ 2 + (x 3) ^ 2) + b * ((y 2) ^ 2 + (y 3) ^ 2)) -
          a * b * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) := by ring
      rw [hdiff, hab, one_mul]
      have hnonneg : 0 ≤ a * b * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :=
        mul_nonneg (mul_nonneg ha hb) (by positivity)
      calc a * ((x 2) ^ 2 + (x 3) ^ 2) + b * ((y 2) ^ 2 + (y 3) ^ 2) -
            a * b * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2)
          ≤ a * R_rad ^ 2 + b * R_rad ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left hx.2.2 ha,
              mul_le_mul_of_nonneg_left hy.2.2 hb, hnonneg]
        _ = (a + b) * R_rad ^ 2 := by ring
        _ = R_rad ^ 2 := by rw [hab, one_mul]
  refine ⟨ε, K, hε_pos, hcb_sub, Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd,
    hK_conv, hK_sub, ?_⟩
  intro z hz t ht
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hz_coord : ∀ i : Fin 4, |z i - z₀ i| ≤ ε := fun i => by
    have hi : ‖(z - z₀) i‖ ≤ ‖z - z₀‖ := PiLp.norm_apply_le (z - z₀) i
    simpa [Real.norm_eq_abs] using le_trans hi hz
  rw [rayToZ4_eq_mkVec4]
  refine ⟨by simp, ⟨?_, ?_⟩, ?_⟩
  · simp only [mkVec4_one]
    have hz1 : a_lo - ε ≤ z 1 := by
      have h1 := (abs_le.mp (hz_coord 1)).1
      have h2 : a_lo ≤ z₀ 1 := min_le_right _ _
      linarith
    have hv0_ge : a_lo - ε ≤ v₀ := by
      have h2 : a_lo ≤ v₀ := min_le_left _ _
      linarith
    nlinarith [ht.1, ht.2, hz1, hv0_ge]
  · simp only [mkVec4_one]
    have hz1 : z 1 ≤ b_hi + ε := by
      have h1 := (abs_le.mp (hz_coord 1)).2
      have h2 : z₀ 1 ≤ b_hi := le_max_right _ _
      linarith
    have hv0_le : v₀ ≤ b_hi + ε := by
      have h2 : v₀ ≤ b_hi := le_max_left _ _
      linarith
    nlinarith [ht.1, ht.2, hz1, hv0_le]
  · simp only [mkVec4_two, mkVec4_three]
    -- Triangle inequality in ℝ²: `√(z₂² + z₃²) ≤ √(z₀₂² + z₀₃²) + |z₂ - z₀₂| + |z₃ - z₀₃| ≤ r₂₃ + 2ε`
    have h2 : |z 2 - z₀ 2| ≤ ε := hz_coord 2
    have h3 : |z 3 - z₀ 3| ≤ ε := hz_coord 3
    have htri : (z 2) ^ 2 + (z 3) ^ 2 ≤ (r₂₃ + 2 * ε) ^ 2 := by
      have hr2 : r₂₃ ^ 2 = (z₀ 2) ^ 2 + (z₀ 3) ^ 2 :=
        Real.sq_sqrt (by positivity)
      set dx := z 2 - z₀ 2
      set dy := z 3 - z₀ 3
      have hz2 : z 2 = z₀ 2 + dx := by ring
      have hz3 : z 3 = z₀ 3 + dy := by ring
      rw [hz2, hz3]
      have hcs : (z₀ 2 * dx + z₀ 3 * dy) ≤ r₂₃ * (2 * ε) := by
        have h1 : z₀ 2 * dx + z₀ 3 * dy ≤ |z₀ 2| * |dx| + |z₀ 3| * |dy| := by
          linarith [le_abs_self (z₀ 2 * dx), le_abs_self (z₀ 3 * dy),
            abs_mul (z₀ 2) dx, abs_mul (z₀ 3) dy]
        have h2a : |z₀ 2| ≤ r₂₃ := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [r₂₃]; linarith [sq_nonneg (z₀ 3)])
        have h3a : |z₀ 3| ≤ r₂₃ := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [r₂₃]; linarith [sq_nonneg (z₀ 2)])
        have hr_nn : 0 ≤ r₂₃ := Real.sqrt_nonneg _
        nlinarith [abs_nonneg dx, abs_nonneg dy, h2, h3, h2a, h3a]
      have hdx2 : dx ^ 2 + dy ^ 2 ≤ (2 * ε) ^ 2 := by
        have hd1 : dx ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hε_pos])
        have hd2 : dy ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hε_pos])
        linarith [sq_nonneg ε]
      nlinarith [hr2, hcs, hdx2]
    exact htri

/-- Zero-loss `C^0` continuity of `rayMapI01` on `cylH4 v_lo v_hi`. -/
lemma continuousOn_rayMapI01 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {f : Vec4 → F} (hf : ContinuousOn f (cylH4 v_lo v_hi)) :
    ContinuousOn (rayMapI01 v_lo v_hi v₀ hv₀ f hf) (cylH4 v_lo v_hi) := by
  intro z₀ hz₀
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro c hc_pos
  obtain ⟨ε, K, hε_pos, hcb_sub, hK_cpt, _, hK_sub, hK_ray⟩ :=
    exists_compact_convex_ray_box hv₀ hz₀
  have huc : UniformContinuousOn f K :=
    hK_cpt.uniformContinuousOn_of_continuous (hf.mono hK_sub)
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (c / 2) (half_pos hc_pos)
  refine ⟨min ε η, lt_min hε_pos hη_pos, fun z hz_dist => ?_⟩
  have hz_cb : z ∈ Metric.closedBall z₀ ε :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hz_dist (min_le_left _ _)))
  have hz_cyl : z ∈ cylH4 v_lo v_hi := hcb_sub hz_cb
  have hz₀_cb : z₀ ∈ Metric.closedBall z₀ ε := Metric.mem_closedBall_self hε_pos.le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt
    ((BoundedContinuousFunction.norm_le (half_pos hc_pos).le).mpr fun t => ?_)
    (half_lt_self hc_pos)
  rw [BoundedContinuousFunction.sub_apply, rayMapI01_apply hv₀ hf hz_cyl t,
    rayMapI01_apply hv₀ hf hz₀ t, ← dist_eq_norm]
  apply le_of_lt
  apply hη_uc _ (hK_ray z hz_cb (t : ℝ) t.2) _ (hK_ray z₀ hz₀_cb (t : ℝ) t.2)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_rayToZ4_diff_le t.2 z z₀)
    (lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_right _ _))

/-- Zero-loss Fréchet derivative of `rayMapI01` at any `z₀ ∈ cylH4 v_lo v_hi` when `f` is `C^1`
on `cylH4 v_lo v_hi` (requiring NO second derivative of `f`!). -/
lemma hasFDerivAt_rayMapI01 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {f : Vec4 → F} (hf : ContDiffOn ℝ 1 f (cylH4 v_lo v_hi))
    {z₀ : Vec4} (hz₀ : z₀ ∈ cylH4 v_lo v_hi) :
    have hdf_cont : ContinuousOn (fderiv ℝ f) (cylH4 v_lo v_hi) :=
      hf.continuousOn_fderiv_of_isOpen (isOpen_cylH4 v_lo v_hi) le_rfl
    HasFDerivAt (rayMapI01 v_lo v_hi v₀ hv₀ f hf.continuousOn)
      (rayDerivAssembleI01 F (rayMapI01 v_lo v_hi v₀ hv₀ (fderiv ℝ f) hdf_cont z₀)) z₀ := by
  intro hdf_cont
  obtain ⟨ε, K, hε_pos, hcb_sub, hK_cpt, hK_conv, hK_sub, hK_ray⟩ :=
    exists_compact_convex_ray_box hv₀ hz₀
  have huc : UniformContinuousOn (fderiv ℝ f) K :=
    hK_cpt.uniformContinuousOn_of_continuous (hdf_cont.mono hK_sub)
  have hf_diff : ∀ w ∈ K, DifferentiableAt ℝ f w := fun w hw =>
    (hf.contDiffAt ((isOpen_cylH4 v_lo v_hi).mem_nhds (hK_sub hw))).differentiableAt one_ne_zero
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc c hc_pos
  filter_upwards [Metric.ball_mem_nhds (0 : Vec4) (lt_min hε_pos hη_pos)] with dz hdz
  have hdz_lt : ‖dz‖ < min ε η := by simpa using hdz
  have hz_cb : z₀ + dz ∈ Metric.closedBall z₀ ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact le_of_lt (lt_of_lt_of_le hdz_lt (min_le_left _ _))
  have hz₀_cb : z₀ ∈ Metric.closedBall z₀ ε := Metric.mem_closedBall_self hε_pos.le
  have hz_cyl : z₀ + dz ∈ cylH4 v_lo v_hi := hcb_sub hz_cb
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg hc_pos.le (norm_nonneg dz))).mpr fun t => ?_
  let x := rayToZ4 v₀ (t : ℝ) z₀
  let y := rayToZ4 v₀ (t : ℝ) (z₀ + dz)
  have hx_K : x ∈ K := hK_ray z₀ hz₀_cb (t : ℝ) t.2
  have hy_K : y ∈ K := hK_ray (z₀ + dz) hz_cb (t : ℝ) t.2
  have hyx_eq : y - x = (t : ℝ) • projCoord1CLM4 dz + projCoord23CLM4 dz := by
    dsimp [x, y, rayToZ4]
    simp only [map_add, smul_add]
    abel
  have hyx_norm : ‖y - x‖ ≤ ‖dz‖ := by
    have h1 := norm_rayToZ4_diff_le (v₀ := v₀) t.2 (z₀ + dz) z₀
    simpa [x, y] using h1
  let g_lin : Vec4 → F := fun w => f w - fderiv ℝ f x w
  have hg_diff : ∀ w ∈ segment ℝ x y, DifferentiableAt ℝ g_lin w := fun w hw =>
    (hf_diff w (hK_conv.segment_subset hx_K hy_K hw)).sub (fderiv ℝ f x).differentiableAt
  have hg_fd : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ g_lin w‖ ≤ c := by
    intro w hw
    have hw_K : w ∈ K := hK_conv.segment_subset hx_K hy_K hw
    have hfd : fderiv ℝ g_lin w = fderiv ℝ f w - fderiv ℝ f x :=
      ((hf_diff w hw_K).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).fderiv
    rw [hfd, ← dist_eq_norm]
    have hwx_le : ‖w - x‖ ≤ ‖y - x‖ := by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have hrw : a • x + b • y - x = b • (y - x) := by
        calc a • x + b • y - x = (a + b - 1) • x + b • (y - x) := by module
          _ = b • (y - x) := by rw [hab, sub_self, zero_smul, zero_add]
      rw [hrw, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    apply le_of_lt
    apply hη_uc w hw_K x hx_K
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_trans hwx_le hyx_norm) (lt_of_lt_of_le hdz_lt (min_le_right _ _))
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fd
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hval : ((rayMapI01 v_lo v_hi v₀ hv₀ f hf.continuousOn (z₀ + dz) -
      rayMapI01 v_lo v_hi v₀ hv₀ f hf.continuousOn z₀ -
      (rayDerivAssembleI01 F (rayMapI01 v_lo v_hi v₀ hv₀ (fderiv ℝ f) hdf_cont z₀)) dz) t) =
      g_lin y - g_lin x := by
    simp only [BoundedContinuousFunction.sub_apply,
      rayMapI01_apply hv₀ hf.continuousOn hz_cyl t,
      rayMapI01_apply hv₀ hf.continuousOn hz₀ t]
    have hass : ((rayDerivAssembleI01 F
        (rayMapI01 v_lo v_hi v₀ hv₀ (fderiv ℝ f) hdf_cont z₀)) dz) t =
        (t : ℝ) • (fderiv ℝ f x) (projCoord1CLM4 dz) + (fderiv ℝ f x) (projCoord23CLM4 dz) := by
      change (t : ℝ) • (rayMapI01 v_lo v_hi v₀ hv₀ (fderiv ℝ f) hdf_cont z₀ t) (projCoord1CLM4 dz) +
          (rayMapI01 v_lo v_hi v₀ hv₀ (fderiv ℝ f) hdf_cont z₀ t) (projCoord23CLM4 dz) = _
      rw [rayMapI01_apply hv₀ hdf_cont hz₀ t]
    rw [hass]
    dsimp [g_lin, x, y]
    have hmap : fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀) (rayToZ4 v₀ (t : ℝ) (z₀ + dz)) -
        fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀) (rayToZ4 v₀ (t : ℝ) z₀) =
        fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀) (y - x) := by
      rw [← map_sub]
    have hlin : fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀) (y - x) =
        (t : ℝ) • (fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀)) (projCoord1CLM4 dz) +
        (fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀)) (projCoord23CLM4 dz) := by
      rw [hyx_eq, map_add, map_smul]
    calc f (rayToZ4 v₀ (t : ℝ) (z₀ + dz)) - f (rayToZ4 v₀ (t : ℝ) z₀) -
          ((t : ℝ) • (fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀)) (projCoord1CLM4 dz) +
            (fderiv ℝ f (rayToZ4 v₀ (t : ℝ) z₀)) (projCoord23CLM4 dz))
        = f y - f x - fderiv ℝ f x (y - x) := by
            dsimp [x, y]; rw [hlin]
      _ = (f y - fderiv ℝ f x y) - (f x - fderiv ℝ f x x) := by
            rw [map_sub]; abel
  rw [hval]
  calc ‖g_lin y - g_lin x‖
      ≤ c * ‖y - x‖ := hmvt
    _ ≤ c * ‖dz‖ := mul_le_mul_of_nonneg_left hyx_norm hc_pos.le

/-- **Zero-Loss Finite-Regularity `C^r` Smoothness of `rayMapI01`**:
For every `r : ℕ`, if `f : Vec4 → F` is `C^r` on `cylH4 v_lo v_hi`, then
`rayMapI01 v_lo v_hi v₀ hv₀ f` is `C^r` on `cylH4 v_lo v_hi` with **zero derivative loss**. -/
theorem contDiffOn_rayMapI01 (r : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
      {f : Vec4 → F} (hf : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) f (cylH4 v_lo v_hi)),
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (rayMapI01 v_lo v_hi v₀ hv₀ f hf.continuousOn) (cylH4 v_lo v_hi) := by
  induction r with
  | zero =>
      intro F _ _ v_lo v_hi v₀ hv₀ f hf
      simpa using continuousOn_rayMapI01 hv₀ hf.continuousOn
  | succ m ih =>
      intro F _ _ v_lo v_hi v₀ hv₀ f hf
      have hopen := isOpen_cylH4 v_lo v_hi
      have hf1 : ContDiffOn ℝ 1 f (cylH4 v_lo v_hi) :=
        hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.succ_pos m)))
      have hdf_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) (cylH4 v_lo v_hi) :=
        hf.fderiv_of_isOpen hopen (by norm_cast)
      have hcast : (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) + 1 := by
        norm_cast
      let hf_cont : ContinuousOn f (cylH4 v_lo v_hi) := hf1.continuousOn
      change ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (rayMapI01 v_lo v_hi v₀ hv₀ f hf_cont) (cylH4 v_lo v_hi)
      rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun z hz => (hasFDerivAt_rayMapI01 hv₀ hf1 hz).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have hcd_comp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
          ((rayDerivAssembleI01 F) ∘
            rayMapI01 v_lo v_hi v₀ hv₀ (fderiv ℝ f) hdf_cd.continuousOn)
          (cylH4 v_lo v_hi) :=
        (rayDerivAssembleI01 F).contDiff.comp_contDiffOn (ih hv₀ hdf_cd)
      exact hcd_comp.congr fun z hz => (hasFDerivAt_rayMapI01 hv₀ hf1 hz).fderiv

/-- **Zero-Loss Finite-Regularity `C^r` Smoothness of 1D `v`-Parameter Integrals**:
For any `r : ℕ`, `v₀ ∈ (v_lo, v_hi)`, and `f : Vec4 → ℝ` of class `C^r` on `cylH4 v_lo v_hi`,
`F(z) := ∫ s in v₀..(z 1), f (mkVec4 0 s (z 2) (z 3))` is of class `C^r` on `cylH4 v_lo v_hi`
(and independent of `z 0`), with `pderiv4 1 F z = f (projH4 z)` for `r ≥ 1` and `z ∈ cylH4 v_lo v_hi`. -/
theorem contDiffOn_v_integral {r : ℕ} {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) f (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => ∫ s in v₀..(z 1), f (mkVec4 0 s (z 2) (z 3))) (cylH4 v_lo v_hi) := by
  -- Express via continuous linear integral on `UnitInterval01 →ᵇ ℝ`:
  let int01 : (UnitInterval01 →ᵇ ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u => ∫ t in (0 : ℝ)..1, u (projIcc (0 : ℝ) 1 zero_le_one t)
        map_add' := fun u₁ u₂ => by
          have hc₁ : Continuous (fun t : ℝ => u₁ (projIcc (0 : ℝ) 1 zero_le_one t)) :=
            u₁.continuous.comp continuous_projIcc
          have hc₂ : Continuous (fun t : ℝ => u₂ (projIcc (0 : ℝ) 1 zero_le_one t)) :=
            u₂.continuous.comp continuous_projIcc
          exact intervalIntegral.integral_add (hc₁.intervalIntegrable 0 1)
            (hc₂.intervalIntegrable 0 1)
        map_smul' := fun c u => by
          simp [intervalIntegral.integral_smul] }
      1
      (fun u => by
        rw [one_mul]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := ‖u‖) (f := fun t => u (projIcc (0 : ℝ) 1 zero_le_one t))
          (fun t _ => BoundedContinuousFunction.norm_coe_le_norm u _)
        simpa using h)
  have hray_cd := contDiffOn_rayMapI01 r hv₀ hf
  have hprod_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z : Vec4 => (z 1 - v₀) * int01 (rayMapI01 v_lo v_hi v₀ hv₀ f hf.continuousOn z))
      (cylH4 v_lo v_hi) :=
    ((contDiffOn_coord4 1 _).sub contDiffOn_const).mul (int01.contDiff.comp_contDiffOn hray_cd)
  refine hprod_cd.congr fun z hz => ?_
  change (∫ s in v₀..(z 1), f (mkVec4 0 s (z 2) (z 3))) =
    (z 1 - v₀) * ∫ t in (0 : ℝ)..1,
      rayMapI01 v_lo v_hi v₀ hv₀ f hf.continuousOn z (projIcc (0 : ℝ) 1 zero_le_one t)
  have hcongr : (∫ t in (0 : ℝ)..1,
        rayMapI01 v_lo v_hi v₀ hv₀ f hf.continuousOn z (projIcc (0 : ℝ) 1 zero_le_one t)) =
      ∫ t in (0 : ℝ)..1, f (mkVec4 0 (v₀ + t * (z 1 - v₀)) (z 2) (z 3)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [projIcc_of_mem zero_le_one ht, rayMapI01_apply hv₀ hf.continuousOn hz]
    dsimp only
    rw [rayToZ4_eq_mkVec4]
    congr 1; ext i; fin_cases i <;> simp; ring
  rw [hcongr]
  by_cases hne : z 1 - v₀ = 0
  · have heq_v : z 1 = v₀ := sub_eq_zero.mp hne
    simp [hne, heq_v]
  · have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => f (mkVec4 0 s (z 2) (z 3))) hne v₀
    simp only [mul_zero, zero_add, mul_one] at hsub
    have hcomm : (∫ t in (0 : ℝ)..1, f (mkVec4 0 (v₀ + t * (z 1 - v₀)) (z 2) (z 3))) =
        ∫ t in (0 : ℝ)..1, f (mkVec4 0 ((z 1 - v₀) * t + v₀) (z 2) (z 3)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      congr 1; ext i; fin_cases i <;> simp; ring
    rw [hcomm, smul_eq_mul] at *
    have hmul := congr_arg (fun x => (z 1 - v₀) * x) hsub
    simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    have hrw : (z 1 - v₀ + v₀) = z 1 := sub_add_cancel (z 1) v₀
    rw [hrw] at hmul
    exact hmul.symm

lemma pderiv4_one_v_integral {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {f : Vec4 → ℝ} (hf : ContinuousOn f (cylH4 v_lo v_hi))
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi)
    (hdiff : DifferentiableAt ℝ (fun w => ∫ s in v₀..(w 1), f (mkVec4 0 s (w 2) (w 3))) z) :
    pderiv4 1 (fun w => ∫ s in v₀..(w 1), f (mkVec4 0 s (w 2) (w 3))) z = f (projH4 z) := by
  refine pderiv4_eq_of_hasDerivAt hdiff ?_
  have hsh : (fun t : ℝ => ∫ s in v₀..((z + t • basisVec4 1) 1),
      f (mkVec4 0 s ((z + t • basisVec4 1) 2) ((z + t • basisVec4 1) 3))) =
      fun t : ℝ => ∫ s in v₀..(z 1 + t), f (mkVec4 0 s (z 2) (z 3)) := by
    ext t; simp [basisVec4_apply]
  rw [hsh]
  let g : ℝ → ℝ := fun s => f (mkVec4 0 s (z 2) (z 3))
  have hg_cont : ContinuousOn g (Ioo v_lo v_hi) := by
    refine hf.comp (Continuous.continuousOn ?_) (fun s hs => ⟨hs, hz.2⟩)
    have hfn : (fun s : ℝ => mkVec4 0 s (z 2) (z 3)) =
        fun s : ℝ => mkVec4 0 0 (z 2) (z 3) + s • basisVec4 1 := by
      ext s i; fin_cases i <;> simp [basisVec4_apply]
    rw [hfn]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have huIcc : Set.uIcc v₀ (z 1) ⊆ Ioo v_lo v_hi :=
    Icc_subset_Ioo (lt_min hv₀.1 hz.1.1) (max_lt hv₀.2 hz.1.2)
  have hint_int : IntervalIntegrable g volume v₀ (z 1) :=
    (hg_cont.mono huIcc).intervalIntegrable
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 (z 1)) volume :=
    hg_cont.stronglyMeasurableAtFilter isOpen_Ioo (z 1) hz.1
  have hg_at : ContinuousAt g (z 1) :=
    hg_cont.continuousAt (isOpen_Ioo.mem_nhds hz.1)
  have hd_right := intervalIntegral.integral_hasDerivAt_right hint_int hg_meas hg_at
  have hd_add : HasDerivAt (fun t : ℝ => z 1 + t) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
  have hd_right0 : HasDerivAt (fun r : ℝ => ∫ s in v₀..r, g s) (g (z 1)) (z 1 + 0) := by
    simpa using hd_right
  have hcomp := hd_right0.comp (0 : ℝ) hd_add
  rw [mul_one] at hcomp
  have hgz : g (z 1) = f (projH4 z) := by
    dsimp [g]; rw [projH4_eq_mkVec4]
  rwa [hgz] at hcomp

/-! ### 3. Zero-Loss Finite-Regularity `C^r` Linear Non-Autonomous `v`-Transport ODE Solver -/

/-- Inverse `(1 - T)⁻¹` on the unit open ball `‖T‖ < 1` of continuous linear endomorphisms on a
Banach space `B`, extended by `0` outside `{‖T‖ < 1}`. -/
def invOneSubCLM {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (T : B →L[ℝ] B) : B →L[ℝ] B := by
  classical
  exact if h : ‖T‖ < 1 then ↑(Units.oneSub T h)⁻¹ else 0

lemma one_sub_mul_invOneSubCLM {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T : B →L[ℝ] B} (h : ‖T‖ < 1) :
    (1 - T) * invOneSubCLM T = 1 := by
  simp only [invOneSubCLM, h, ↓reduceDIte]
  exact Units.mul_inv (Units.oneSub T h)

lemma invOneSubCLM_mul_one_sub {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T : B →L[ℝ] B} (h : ‖T‖ < 1) :
    invOneSubCLM T * (1 - T) = 1 := by
  simp only [invOneSubCLM, h, ↓reduceDIte]
  exact Units.inv_mul (Units.oneSub T h)

lemma invOneSubCLM_fixed_point {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T : B →L[ℝ] B} (h : ‖T‖ < 1) (b : B) :
    invOneSubCLM T b = b + T (invOneSubCLM T b) := by
  have hm := congr_arg (fun L : B →L[ℝ] B => L b) (one_sub_mul_invOneSubCLM h)
  change (invOneSubCLM T b - T (invOneSubCLM T b)) = b at hm
  exact eq_add_of_sub_eq hm

lemma norm_invOneSubCLM_le {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T : B →L[ℝ] B} (h : ‖T‖ < 1) :
    ‖invOneSubCLM T‖ ≤ (1 - ‖T‖)⁻¹ := by
  have h1 : invOneSubCLM T = 1 + T * invOneSubCLM T := by
    have hm := one_sub_mul_invOneSubCLM h
    calc invOneSubCLM T
        = (1 - T) * invOneSubCLM T + T * invOneSubCLM T := by noncomm_ring
      _ = 1 + T * invOneSubCLM T := by rw [hm]
  have hn : ‖invOneSubCLM T‖ ≤ 1 + ‖T‖ * ‖invOneSubCLM T‖ := by
    calc ‖invOneSubCLM T‖
        = ‖(1 : B →L[ℝ] B) + T * invOneSubCLM T‖ := by rw [← h1]
      _ ≤ ‖(1 : B →L[ℝ] B)‖ + ‖T * invOneSubCLM T‖ := norm_add_le _ _
      _ ≤ 1 + ‖T‖ * ‖invOneSubCLM T‖ :=
          add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
  have hpos : 0 < 1 - ‖T‖ := sub_pos.mpr h
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith

lemma invOneSubCLM_sub {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {S T : B →L[ℝ] B} (hS : ‖S‖ < 1) (hT : ‖T‖ < 1) :
    invOneSubCLM S - invOneSubCLM T = invOneSubCLM S * (S - T) * invOneSubCLM T := by
  calc invOneSubCLM S - invOneSubCLM T
      = invOneSubCLM S * ((1 - T) * invOneSubCLM T) -
          (invOneSubCLM S * (1 - S)) * invOneSubCLM T := by
          rw [one_sub_mul_invOneSubCLM hT, mul_one, invOneSubCLM_mul_one_sub hS, one_mul]
    _ = invOneSubCLM S * (S - T) * invOneSubCLM T := by noncomm_ring

/-- Continuous linear map `(L, R) ↦ (H ↦ L * H * R)` assembling the Fréchet derivative of
`invOneSubCLM` via `ContinuousLinearMap.compL`. -/
def sandwichPairCLM (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L R : B →L[ℝ] B) : (B →L[ℝ] B) →L[ℝ] (B →L[ℝ] B) :=
  ((ContinuousLinearMap.compL ℝ B B B) L).comp
    ((ContinuousLinearMap.compL ℝ B B B).flip R)

@[simp] lemma sandwichPairCLM_apply {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L R H : B →L[ℝ] B) : sandwichPairCLM B L R H = L * H * R := rfl

lemma hasFDerivAt_invOneSubCLM {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T₀ : B →L[ℝ] B} (hT₀ : ‖T₀‖ < 1) :
    HasFDerivAt invOneSubCLM (sandwichPairCLM B (invOneSubCLM T₀) (invOneSubCLM T₀)) T₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  let δ := (1 - ‖T₀‖) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hT₀)
  let M := δ⁻¹ * ((1 - ‖T₀‖)⁻¹) ^ 2
  have hM_nn : 0 ≤ M := by positivity
  let η := min δ (c / (M + 1))
  have hη_pos : 0 < η := lt_min hδ_pos (div_pos hc_pos (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : B →L[ℝ] B) hη_pos] with H hH
  have hH_lt : ‖H‖ < η := by simpa using hH
  have hH_δ : ‖H‖ < δ := lt_of_lt_of_le hH_lt (min_le_left _ _)
  have hTH_lt : ‖T₀ + H‖ < 1 := by
    have hle := norm_add_le T₀ H
    dsimp [δ] at hH_δ
    linarith
  have hTH_inv : ‖invOneSubCLM (T₀ + H)‖ ≤ δ⁻¹ := by
    have h1 : δ ≤ 1 - ‖T₀ + H‖ := by
      have hn : ‖T₀ + H‖ ≤ ‖T₀‖ + δ := le_trans (norm_add_le _ _) (by linarith)
      dsimp [δ] at hn ⊢; linarith
    exact le_trans (norm_invOneSubCLM_le hTH_lt) (inv_anti₀ hδ_pos h1)
  have hdiff1 : invOneSubCLM (T₀ + H) - invOneSubCLM T₀ =
      invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ := by
    simpa using invOneSubCLM_sub hTH_lt hT₀
  have hdiff2 : invOneSubCLM (T₀ + H) - invOneSubCLM T₀ -
      (sandwichPairCLM B (invOneSubCLM T₀) (invOneSubCLM T₀)) H =
      invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ * H * invOneSubCLM T₀ := by
    rw [sandwichPairCLM_apply, hdiff1]
    calc invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ -
          invOneSubCLM T₀ * H * invOneSubCLM T₀
        = (invOneSubCLM (T₀ + H) - invOneSubCLM T₀) * H * invOneSubCLM T₀ := by noncomm_ring
      _ = invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ * H * invOneSubCLM T₀ := by rw [hdiff1]
  rw [hdiff2]
  have hT0_inv : ‖invOneSubCLM T₀‖ ≤ (1 - ‖T₀‖)⁻¹ := norm_invOneSubCLM_le hT₀
  have hprod_le : ‖invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ * H * invOneSubCLM T₀‖ ≤
      M * ‖H‖ * ‖H‖ := by
    have step1 : ‖invOneSubCLM (T₀ + H) * H‖ ≤ ‖invOneSubCLM (T₀ + H)‖ * ‖H‖ := norm_mul_le _ _
    have step2 : ‖invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀‖ ≤
        ‖invOneSubCLM (T₀ + H)‖ * ‖H‖ * ‖invOneSubCLM T₀‖ :=
      le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right step1 (norm_nonneg _))
    have step3 : ‖invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ * H‖ ≤
        ‖invOneSubCLM (T₀ + H)‖ * ‖H‖ * ‖invOneSubCLM T₀‖ * ‖H‖ :=
      le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right step2 (norm_nonneg _))
    have step4 : ‖invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ * H * invOneSubCLM T₀‖ ≤
        ‖invOneSubCLM (T₀ + H)‖ * ‖H‖ * ‖invOneSubCLM T₀‖ * ‖H‖ * ‖invOneSubCLM T₀‖ :=
      le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right step3 (norm_nonneg _))
    calc ‖invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ * H * invOneSubCLM T₀‖
        ≤ ‖invOneSubCLM (T₀ + H)‖ * ‖H‖ * ‖invOneSubCLM T₀‖ * ‖H‖ * ‖invOneSubCLM T₀‖ := step4
      _ = (‖invOneSubCLM (T₀ + H)‖ * ‖invOneSubCLM T₀‖ * ‖invOneSubCLM T₀‖) * (‖H‖ * ‖H‖) := by ring
      _ ≤ (δ⁻¹ * (1 - ‖T₀‖)⁻¹ * (1 - ‖T₀‖)⁻¹) * (‖H‖ * ‖H‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg H) (norm_nonneg H))
          have p1 := mul_le_mul hTH_inv hT0_inv (norm_nonneg _) (by positivity)
          exact mul_le_mul p1 hT0_inv (norm_nonneg _) (by positivity)
      _ = M * ‖H‖ * ‖H‖ := by dsimp [M]; ring
  have hMH_le : M * ‖H‖ ≤ c := by
    have h1 : ‖H‖ ≤ c / (M + 1) := le_of_lt (lt_of_lt_of_le hH_lt (min_le_right _ _))
    have hMp_pos : 0 < M + 1 := by linarith
    calc M * ‖H‖ ≤ (M + 1) * ‖H‖ := by nlinarith [norm_nonneg H]
      _ ≤ (M + 1) * (c / (M + 1)) := mul_le_mul_of_nonneg_left h1 hMp_pos.le
      _ = c := mul_div_cancel₀ c (ne_of_gt hMp_pos)
  calc ‖invOneSubCLM (T₀ + H) * H * invOneSubCLM T₀ * H * invOneSubCLM T₀‖
      ≤ (M * ‖H‖) * ‖H‖ := hprod_le
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hMH_le (norm_nonneg H)

theorem contDiffOn_invOneSubCLM (r : ℕ) {B : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (invOneSubCLM (B := B))
      (Metric.ball (0 : B →L[ℝ] B) 1) := by
  induction r with
  | zero =>
      change ContDiffOn ℝ 0 (invOneSubCLM (B := B)) (Metric.ball (0 : B →L[ℝ] B) 1)
      rw [contDiffOn_zero]
      intro T hT
      have hT_lt : ‖T‖ < 1 := by simpa using hT
      exact (hasFDerivAt_invOneSubCLM hT_lt).continuousAt.continuousWithinAt
  | succ m ih =>
      have hcast : (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) + 1 := by
        norm_cast
      rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
      refine ⟨fun T hT => (hasFDerivAt_invOneSubCLM (by simpa using hT)).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      let mulL := ContinuousLinearMap.compL ℝ B B B
      let mulR := (ContinuousLinearMap.compL ℝ B B B).flip
      have hL : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
          (fun T => mulL (invOneSubCLM T)) (Metric.ball (0 : B →L[ℝ] B) 1) :=
        mulL.contDiff.comp_contDiffOn ih
      have hR : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
          (fun T => mulR (invOneSubCLM T)) (Metric.ball (0 : B →L[ℝ] B) 1) :=
        mulR.contDiff.comp_contDiffOn ih
      have hS_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
          (fun T => sandwichPairCLM B (invOneSubCLM T) (invOneSubCLM T))
          (Metric.ball (0 : B →L[ℝ] B) 1) :=
        hL.clm_comp hR
      exact hS_cd.congr fun T hT => (hasFDerivAt_invOneSubCLM (by simpa using hT)).fderiv

/-- Exponentially weighted Volterra integral operator on `UnitInterval01 →ᵇ (Fin n → ℝ)`:
`(W_Λ M w)(t)ᵢ = e^{-Λ t} ∫ s in 0..t, e^{Λ s} (M s (w s))ᵢ`, with operator norm `≤ Λ⁻¹`. -/
def weightedVolterraInnerI01 {n : ℕ} (Λ : ℝ) (_hΛ : 0 < Λ)
    (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : UnitInterval01 →ᵇ (Fin n → ℝ)) : UnitInterval01 →ᵇ (Fin n → ℝ) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : UnitInterval01 => fun i : Fin n =>
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i),
     continuous_pi fun i => by
       have hcont_ig : Continuous (fun s : ℝ =>
           Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
             (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
         (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
           (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
             ((M.continuous.comp continuous_projIcc).clm_apply
               (w.continuous.comp continuous_projIcc))))
       have hprim : Continuous (fun r : ℝ =>
           ∫ s in (0 : ℝ)..r, Real.exp (Λ * s) *
             (M (projIcc (0 : ℝ) 1 zero_le_one s)
               (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
         intervalIntegral.continuous_primitive (fun a b => hcont_ig.intervalIntegrable a b) 0
       exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
         (hprim.comp continuous_subtype_val)⟩

@[simp] lemma weightedVolterraInnerI01_apply {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : UnitInterval01 →ᵇ (Fin n → ℝ)) (t : UnitInterval01) (i : Fin n) :
    weightedVolterraInnerI01 Λ hΛ M w t i =
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) := rfl

lemma norm_weightedVolterraInnerI01_le {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : UnitInterval01 →ᵇ (Fin n → ℝ)) :
    ‖weightedVolterraInnerI01 Λ hΛ M w‖ ≤ Λ⁻¹ * ‖M‖ * ‖w‖ := by
  have hbound_nn : 0 ≤ Λ⁻¹ * ‖M‖ * ‖w‖ := by positivity
  refine (BoundedContinuousFunction.norm_le hbound_nn).mpr fun t => ?_
  refine (pi_norm_le_iff_of_nonneg hbound_nn).mpr fun i => ?_
  rw [weightedVolterraInnerI01_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  let C := ‖M‖ * ‖w‖
  have hpt : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      ‖Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
        (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖ ≤ C * Real.exp (Λ * s) := by
    intro s _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    let st := projIcc (0 : ℝ) 1 zero_le_one s
    calc ‖M st (w st) i‖
        ≤ ‖M st (w st)‖ := norm_le_pi_norm (M st (w st)) i
      _ ≤ ‖M st‖ * ‖w st‖ := (M st).le_opNorm (w st)
      _ ≤ ‖M‖ * ‖w‖ := mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm M st)
          (BoundedContinuousFunction.norm_coe_le_norm w st) (norm_nonneg _) (norm_nonneg M)
  have hint1 : IntervalIntegrable (fun s : ℝ =>
      Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
        (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) volume 0 (t : ℝ) := by
    refine Continuous.intervalIntegrable ?_ 0 (t : ℝ)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
        ((M.continuous.comp continuous_projIcc).clm_apply
          (w.continuous.comp continuous_projIcc))))
  have hint2 : IntervalIntegrable (fun s : ℝ => C * Real.exp (Λ * s)) volume 0 (t : ℝ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (t : ℝ)
  have hle_int : ‖∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
          (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖ ≤
      ∫ s in (0 : ℝ)..(t : ℝ), C * Real.exp (Λ * s) := by
    calc ‖∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖
        ≤ ∫ s in (0 : ℝ)..(t : ℝ),
            ‖Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), C * Real.exp (Λ * s) :=
          intervalIntegral.integral_mono_on ht0 hint1.norm hint2 hpt
  have hexp_int : (∫ s in (0 : ℝ)..(t : ℝ), C * Real.exp (Λ * s)) =
      C * ((Real.exp (Λ * (t : ℝ)) - 1) / Λ) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun x : ℝ => Real.exp (Λ * x) / Λ) (Real.exp (Λ * s)) s := by
      intro s _
      have hd := (((hasDerivAt_id s).const_mul Λ).exp).div_const Λ
      have heq : Real.exp (Λ * s) * (Λ * 1) / Λ = Real.exp (Λ * s) := by
        field_simp [ne_of_gt hΛ]
      exact hd.congr_deriv heq
    have hint_e : IntervalIntegrable (fun s : ℝ => Real.exp (Λ * s)) volume 0 (t : ℝ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (t : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_e]
    simp [sub_div]
  calc Real.exp (-Λ * (t : ℝ)) *
        ‖∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖
      ≤ Real.exp (-Λ * (t : ℝ)) * (C * ((Real.exp (Λ * (t : ℝ)) - 1) / Λ)) :=
        mul_le_mul_of_nonneg_left (hle_int.trans_eq hexp_int) (Real.exp_pos _).le
    _ = C * ((1 - Real.exp (-Λ * (t : ℝ))) / Λ) := by
        have hexp_mul : Real.exp (-Λ * (t : ℝ)) * Real.exp (Λ * (t : ℝ)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (-Λ * (t : ℝ)) * (C * ((Real.exp (Λ * (t : ℝ)) - 1) / Λ))
            = C * ((Real.exp (-Λ * (t : ℝ)) * Real.exp (Λ * (t : ℝ)) -
                Real.exp (-Λ * (t : ℝ))) / Λ) := by ring
          _ = C * ((1 - Real.exp (-Λ * (t : ℝ))) / Λ) := by rw [hexp_mul]
    _ ≤ C * (1 / Λ) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg M) (norm_nonneg w))
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-Λ * (t : ℝ))]) hΛ.le
    _ = Λ⁻¹ * ‖M‖ * ‖w‖ := by dsimp [C]; ring

def weightedVolterraMidI01 {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :
    (UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun w => weightedVolterraInnerI01 Λ hΛ M w
      map_add' := fun w₁ w₂ => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [BoundedContinuousFunction.add_apply, Pi.add_apply, weightedVolterraInnerI01_apply]
        have hc₁ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w₁ (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M.continuous.comp continuous_projIcc).clm_apply
                (w₁.continuous.comp continuous_projIcc))))
        have hc₂ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w₂ (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M.continuous.comp continuous_projIcc).clm_apply
                (w₂.continuous.comp continuous_projIcc))))
        have hadd_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w₁ (projIcc (0 : ℝ) 1 zero_le_one s) + w₂ (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ =>
              Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
                (w₁ (projIcc (0 : ℝ) 1 zero_le_one s)) i) +
              Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
                (w₂ (projIcc (0 : ℝ) 1 zero_le_one s)) i) := by
          ext s; simp only [map_add, Pi.add_apply]; ring
        rw [hadd_fn, intervalIntegral.integral_add (hc₁.intervalIntegrable 0 _)
          (hc₂.intervalIntegrable 0 _), mul_add]
      map_smul' := fun c w => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [RingHom.id_apply, BoundedContinuousFunction.smul_apply, Pi.smul_apply,
          smul_eq_mul, weightedVolterraInnerI01_apply]
        have hsmul_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (c • w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ => c * (Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) := by
          ext s
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsmul_fn, intervalIntegral.integral_const_mul]; ring }
    (Λ⁻¹ * ‖M‖)
    (fun w => norm_weightedVolterraInnerI01_le hΛ M w)

@[simp] lemma weightedVolterraMidI01_apply {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : UnitInterval01 →ᵇ (Fin n → ℝ)) :
    weightedVolterraMidI01 Λ hΛ M w = weightedVolterraInnerI01 Λ hΛ M w := rfl

def weightedVolterraI01 (n : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) :
    (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) →L[ℝ]
      ((UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ))) :=
  LinearMap.mkContinuous
    { toFun := fun (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) =>
        weightedVolterraMidI01 Λ hΛ M
      map_add' := fun M₁ M₂ => by
        ext w : 1
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [_root_.add_apply, BoundedContinuousFunction.add_apply, Pi.add_apply,
          weightedVolterraMidI01_apply, weightedVolterraInnerI01_apply]
        have hc₁ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M₁ (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M₁.continuous.comp continuous_projIcc).clm_apply
                (w.continuous.comp continuous_projIcc))))
        have hc₂ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M₂ (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M₂.continuous.comp continuous_projIcc).clm_apply
                (w.continuous.comp continuous_projIcc))))
        have hadd_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * ((M₁ (projIcc (0 : ℝ) 1 zero_le_one s))
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i +
              (M₂ (projIcc (0 : ℝ) 1 zero_le_one s))
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ =>
              Real.exp (Λ * s) * (M₁ (projIcc (0 : ℝ) 1 zero_le_one s)
                (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) +
              Real.exp (Λ * s) * (M₂ (projIcc (0 : ℝ) 1 zero_le_one s)
                (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) := by
          ext s; ring
        rw [hadd_fn, intervalIntegral.integral_add (hc₁.intervalIntegrable 0 _)
          (hc₂.intervalIntegrable 0 _), mul_add]
      map_smul' := fun c M => by
        ext w : 1
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [RingHom.id_apply, _root_.smul_apply, BoundedContinuousFunction.smul_apply,
          Pi.smul_apply, smul_eq_mul, weightedVolterraMidI01_apply, weightedVolterraInnerI01_apply]
        have hsmul_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * (c * (M (projIcc (0 : ℝ) 1 zero_le_one s))
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ => c * (Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) := by
          ext s; ring
        rw [hsmul_fn, intervalIntegral.integral_const_mul]; ring }
    Λ⁻¹
    (fun M => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      unfold weightedVolterraMidI01
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (inv_nonneg.mpr hΛ.le) (norm_nonneg M)) _)

@[simp] lemma weightedVolterraI01_apply {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : UnitInterval01 →ᵇ (Fin n → ℝ)) (t : UnitInterval01) (i : Fin n) :
    weightedVolterraI01 n Λ hΛ M w t i =
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) := rfl

lemma norm_weightedVolterraI01_le {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (M : UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :
    ‖weightedVolterraI01 n Λ hΛ M‖ ≤ Λ⁻¹ * ‖M‖ := by
  letI : NormedAddCommGroup (Fin n → ℝ) := inferInstance
  letI : NormedSpace ℝ (Fin n → ℝ) := inferInstance
  letI : NormedAddCommGroup ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := inferInstance
  letI : NormedSpace ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := inferInstance
  letI : NormedAddCommGroup (UnitInterval01 →ᵇ (Fin n → ℝ)) := inferInstance
  letI : NormedSpace ℝ (UnitInterval01 →ᵇ (Fin n → ℝ)) := inferInstance
  letI : NormedAddCommGroup (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  letI : NormedSpace ℝ (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  letI : NormedAddCommGroup ((UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ))) := inferInstance
  letI : NormedSpace ℝ ((UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ))) := inferInstance
  letI : NormSMulClass ℝ (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  have h1 : ‖weightedVolterraI01 n Λ hΛ‖ ≤ Λ⁻¹ := by
    unfold weightedVolterraI01
    exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hΛ.le) _
  exact le_trans ((weightedVolterraI01 n Λ hΛ).le_opNorm M)
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg M))

/-- Initial-value slice projection `z ↦ mkVec4 0 v₀ (z 2) (z 3)` inside `{u = 0, v = v₀}`. -/
def initSlice4 (v₀ : ℝ) (z : Vec4) : Vec4 :=
  mkVec4 0 v₀ 0 0 + projCoord23CLM4 z

lemma initSlice4_eq_mkVec4 (v₀ : ℝ) (z : Vec4) :
    initSlice4 v₀ z = mkVec4 0 v₀ (z 2) (z 3) := by
  ext i
  fin_cases i <;>
    simp [initSlice4, projCoord23CLM4, coordCLM4_apply, mkVec4, basisVec4_apply]

lemma contDiff_initSlice4 {r : WithTop ℕ∞} (v₀ : ℝ) :
    ContDiff ℝ r (initSlice4 v₀) :=
  contDiff_const.add projCoord23CLM4.contDiff

lemma initSlice4_mem_cylH4 {v_lo v_hi v₀ : ℝ} (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) :
    initSlice4 v₀ z ∈ cylH4 v_lo v_hi := by
  rw [initSlice4_eq_mkVec4]
  exact ⟨hv₀, by simpa using hz.2⟩

@[simp] lemma initSlice4_projH4 (v₀ : ℝ) (z : Vec4) :
    initSlice4 v₀ (projH4 z) = initSlice4 v₀ z := by
  rw [initSlice4_eq_mkVec4, initSlice4_eq_mkVec4]
  simp

/-- Continuous linear map `v ↦ (t ↦ e^{α t} • v)` into `UnitInterval01 →ᵇ (Fin n → ℝ)`. -/
def constExpI01 (n : ℕ) (α : ℝ) :
    (Fin n → ℝ) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : UnitInterval01 => Real.exp (α * (t : ℝ)) • v,
           (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
             continuous_const⟩
      map_add' := fun v₁ v₂ => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_add _ v₁ v₂
      map_smul' := fun c v => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_comm (Real.exp (α * (t : ℝ))) c v }
    (Real.exp |α|)
    (fun v => by
      have hnn : 0 ≤ Real.exp |α| * ‖v‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg v)
      refine (BoundedContinuousFunction.norm_le hnn).mpr fun t => ?_
      change ‖Real.exp (α * (t : ℝ)) • v‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg v)
      calc α * (t : ℝ) ≤ |α * (t : ℝ)| := le_abs_self _
        _ = |α| * |(t : ℝ)| := abs_mul _ _
        _ = |α| * (t : ℝ) := by rw [abs_of_nonneg t.2.1]
        _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left t.2.2 (abs_nonneg α)
        _ = |α| := mul_one _)

@[simp] lemma constExpI01_apply {n : ℕ} (α : ℝ) (v : Fin n → ℝ) (t : UnitInterval01) :
    constExpI01 n α v t = Real.exp (α * (t : ℝ)) • v := rfl

/-- Continuous linear map `u ↦ (t ↦ e^{-Λ t} • ∫ s in 0..t, u s)` on
`UnitInterval01 →ᵇ (Fin n → ℝ)`. -/
def weightedForcingI01 (n : ℕ) (Λ : ℝ) :
    (UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : UnitInterval01 => fun i : Fin n =>
            Real.exp (-Λ * (t : ℝ)) *
              ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i,
           continuous_pi fun i => by
             have hc : Continuous (fun s : ℝ => u (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
               (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
                 (u.continuous.comp continuous_projIcc)
             have hp : Continuous (fun r : ℝ =>
                 ∫ s in (0 : ℝ)..r, u (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
               intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
             exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
               (hp.comp continuous_subtype_val)⟩
      map_add' := fun u₁ u₂ => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        change Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), (u₁ + u₂) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
          Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), u₁ (projIcc (0 : ℝ) 1 zero_le_one s) i) +
          Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), u₂ (projIcc (0 : ℝ) 1 zero_le_one s) i)
        have hc₁ : Continuous (fun s : ℝ => u₁ (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
          (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
            (u₁.continuous.comp continuous_projIcc)
        have hc₂ : Continuous (fun s : ℝ => u₂ (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
          (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
            (u₂.continuous.comp continuous_projIcc)
        have hfn : (fun s : ℝ => (u₁ + u₂) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
            fun s : ℝ => u₁ (projIcc (0 : ℝ) 1 zero_le_one s) i +
              u₂ (projIcc (0 : ℝ) 1 zero_le_one s) i := by
          ext s; rfl
        rw [hfn, intervalIntegral.integral_add (hc₁.intervalIntegrable 0 _)
          (hc₂.intervalIntegrable 0 _), mul_add]
      map_smul' := fun c u => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        change Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), (c • u) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
          c * (Real.exp (-Λ * (t : ℝ)) *
            ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i)
        have hfn : (fun s : ℝ => (c • u) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
            fun s : ℝ => c * (u (projIcc (0 : ℝ) 1 zero_le_one s) i) := by
          ext s; rfl
        rw [hfn, intervalIntegral.integral_const_mul]; ring }
    (Real.exp |Λ|)
    (fun u => by
      have hnn : 0 ≤ Real.exp |Λ| * ‖u‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg u)
      refine (BoundedContinuousFunction.norm_le hnn).mpr fun t => ?_
      refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i => ?_
      change ‖Real.exp (-Λ * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-Λ * (t : ℝ)) ≤ Real.exp |Λ| := by
        apply Real.exp_le_exp.mpr
        calc -Λ * (t : ℝ) ≤ |-Λ * (t : ℝ)| := le_abs_self _
          _ = |Λ| * (t : ℝ) := by rw [abs_mul, abs_neg, abs_of_nonneg t.2.1]
          _ ≤ |Λ| * 1 := mul_le_mul_of_nonneg_left t.2.2 (abs_nonneg Λ)
          _ = |Λ| := mul_one _
      have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i‖ ≤ ‖u‖ := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
          (C := ‖u‖) (f := fun s => u (projIcc (0 : ℝ) 1 zero_le_one s) i)
          (fun s _ => le_trans (norm_le_pi_norm _ i) (BoundedContinuousFunction.norm_coe_le_norm u _))
        rw [sub_zero, abs_of_nonneg t.2.1] at h
        exact le_trans h (mul_le_of_le_one_right (norm_nonneg u) t.2.2)
      exact mul_le_mul hexp_le hint_le (norm_nonneg _) (Real.exp_pos _).le)

@[simp] lemma weightedForcingI01_apply {n : ℕ} (Λ : ℝ)
    (u : UnitInterval01 →ᵇ (Fin n → ℝ)) (t : UnitInterval01) (i : Fin n) :
    weightedForcingI01 n Λ u t i =
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i := rfl

/-- Evaluation at `1 ∈ [0, 1]` as a continuous linear map. -/
def evalOneI01 (n : ℕ) : (UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w => w ⟨1, right_mem_Icc.mpr zero_le_one⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun w => by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_coe_le_norm w ⟨1, right_mem_Icc.mpr zero_le_one⟩)

@[simp] lemma evalOneI01_apply {n : ℕ} (w : UnitInterval01 →ᵇ (Fin n → ℝ)) :
    evalOneI01 n w = w ⟨1, right_mem_Icc.mpr zero_le_one⟩ := rfl

section LinearVODECore

variable {n : ℕ} {v_lo v_hi v₀ : ℝ}
  (hv₀ : v₀ ∈ Ioo v_lo v_hi)
  {A : Vec4 → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))} (hA : ContinuousOn A (cylH4 v_lo v_hi))
  {F : Vec4 → (Fin n → ℝ)} (hF : ContinuousOn F (cylH4 v_lo v_hi))
  (y₀ : Vec4 → (Fin n → ℝ))

def linODEOp (Λ : ℝ) (hΛ : 0 < Λ) (z : Vec4) :
    (UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ)) :=
  weightedVolterraI01 n Λ hΛ (((z 1 : ℝ) - v₀) • rayMapI01 v_lo v_hi v₀ hv₀ A hA z)

def linODERhs (Λ : ℝ) (z : Vec4) : UnitInterval01 →ᵇ (Fin n → ℝ) :=
  constExpI01 n (-Λ) (y₀ (initSlice4 v₀ z)) +
    ((z 1 : ℝ) - v₀) • weightedForcingI01 n Λ (rayMapI01 v_lo v_hi v₀ hv₀ F hF z)

def linODESolCurve (Λ : ℝ) (hΛ : 0 < Λ) (z : Vec4) : UnitInterval01 →ᵇ (Fin n → ℝ) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : UnitInterval01 =>
      Real.exp (Λ * (t : ℝ)) • (invOneSubCLM (linODEOp hv₀ hA Λ hΛ z)
        (linODERhs hv₀ hF y₀ Λ z) t),
     (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
       (invOneSubCLM (linODEOp hv₀ hA Λ hΛ z) (linODERhs hv₀ hF y₀ Λ z)).continuous⟩

@[simp] lemma linODESolCurve_apply (Λ : ℝ) (hΛ : 0 < Λ) (z : Vec4) (t : UnitInterval01) :
    linODESolCurve hv₀ hA hF y₀ Λ hΛ z t =
      Real.exp (Λ * (t : ℝ)) • (invOneSubCLM (linODEOp hv₀ hA Λ hΛ z)
        (linODERhs hv₀ hF y₀ Λ z) t) := rfl

/-- Fixed-point integral characterization: whenever `‖linODEOp‖ < 1` at `z ∈ cylH4`,
`u = linODESolCurve` satisfies the unweighted `[0, 1]` Volterra integral equation. -/
lemma linODESolCurve_integral_eq {Λ : ℝ} (hΛ : 0 < Λ) {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi)
    (hnorm : ‖linODEOp hv₀ hA Λ hΛ z‖ < 1) (t : UnitInterval01) (i : Fin n) :
    let u := linODESolCurve hv₀ hA hF y₀ Λ hΛ z
    u t i = y₀ (initSlice4 v₀ z) i +
      (z 1 - v₀) * ∫ s in (0 : ℝ)..(t : ℝ),
        (A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
          (u (projIcc (0 : ℝ) 1 zero_le_one s)) i +
         F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i) := by
  intro u
  set w := invOneSubCLM (linODEOp hv₀ hA Λ hΛ z) (linODERhs hv₀ hF y₀ Λ z)
  have hfp : w t i = _ := congr_fun (congr_arg (fun g : UnitInterval01 →ᵇ (Fin n → ℝ) => g t)
    (invOneSubCLM_fixed_point hnorm (linODERhs hv₀ hF y₀ Λ z))) i
  simp only [BoundedContinuousFunction.add_apply, Pi.add_apply, linODERhs, linODEOp,
    BoundedContinuousFunction.smul_apply, Pi.smul_apply, smul_eq_mul,
    constExpI01_apply, weightedForcingI01_apply, weightedVolterraI01_apply,
    _root_.smul_apply] at hfp
  have hu_eq : u t i = Real.exp (Λ * (t : ℝ)) * w t i := by
    simp [u, w]
  have hw_unfold : ((invOneSubCLM ((weightedVolterraI01 n Λ hΛ)
      ((z 1 - v₀) • rayMapI01 v_lo v_hi v₀ hv₀ A hA z)))
      ((constExpI01 n (-Λ)) (y₀ (initSlice4 v₀ z)) +
        (z 1 - v₀) • (weightedForcingI01 n Λ) (rayMapI01 v_lo v_hi v₀ hv₀ F hF z))) = w := rfl
  rw [hw_unfold] at hfp
  rw [hu_eq, hfp]
  have hexp_cancel : Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hA_int : (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (Λ * s) * ((z 1 - v₀) * (rayMapI01 v_lo v_hi v₀ hv₀ A hA z
          (projIcc (0 : ℝ) 1 zero_le_one s) (w (projIcc (0 : ℝ) 1 zero_le_one s)) i))) =
      (z 1 - v₀) * ∫ s in (0 : ℝ)..(t : ℝ),
        A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
          (u (projIcc (0 : ℝ) 1 zero_le_one s)) i := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 t.2.2⟩
    let st := projIcc (0 : ℝ) 1 zero_le_one s
    have hst_val : (st : ℝ) = s := congr_arg Subtype.val (projIcc_of_mem zero_le_one hs01)
    rw [rayMapI01_apply hv₀ hA hz st]
    have hust : u st = Real.exp (Λ * s) • w st := by
      simp only [u, linODESolCurve_apply, hst_val]; rfl
    rw [hust, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hF_int : (∫ s in (0 : ℝ)..(t : ℝ),
        rayMapI01 v_lo v_hi v₀ hv₀ F hF z (projIcc (0 : ℝ) 1 zero_le_one s) i) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [rayMapI01_apply hv₀ hF hz]
  rw [hA_int, hF_int]
  have hcA : Continuous (fun s : ℝ =>
      A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
        (u (projIcc (0 : ℝ) 1 zero_le_one s)) i) := by
    have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    have h1 := (rayMapI01 v_lo v_hi v₀ hv₀ A hA z).continuous.comp hp
    have h2 := u.continuous.comp hp
    have h3 := (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp (h1.clm_apply h2)
    refine h3.congr fun s => ?_
    simp [rayMapI01_apply hv₀ hA hz]
  have hcF : Continuous (fun s : ℝ =>
      F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i) := by
    have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    have h1 := (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
      ((rayMapI01 v_lo v_hi v₀ hv₀ F hF z).continuous.comp hp)
    refine h1.congr fun s => ?_
    simp [rayMapI01_apply hv₀ hF hz]
  rw [intervalIntegral.integral_add (hcA.intervalIntegrable 0 _) (hcF.intervalIntegrable 0 _)]
  calc Real.exp (Λ * (t : ℝ)) * (Real.exp (-Λ * (t : ℝ)) * y₀ (initSlice4 v₀ z) i +
        (z 1 - v₀) * (Real.exp (-Λ * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ),
            F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i) +
        Real.exp (-Λ * (t : ℝ)) * ((z 1 - v₀) *
          ∫ s in (0 : ℝ)..(t : ℝ),
            A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
              (u (projIcc (0 : ℝ) 1 zero_le_one s)) i))
      = (Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ))) *
          (y₀ (initSlice4 v₀ z) i + (z 1 - v₀) *
            ((∫ s in (0 : ℝ)..(t : ℝ),
                A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
                  (u (projIcc (0 : ℝ) 1 zero_le_one s)) i) +
             (∫ s in (0 : ℝ)..(t : ℝ),
                F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i))) := by ring
    _ = y₀ (initSlice4 v₀ z) i + (z 1 - v₀) *
          ((∫ s in (0 : ℝ)..(t : ℝ),
              A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
                (u (projIcc (0 : ℝ) 1 zero_le_one s)) i) +
           (∫ s in (0 : ℝ)..(t : ℝ),
              F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i)) := by
          rw [hexp_cancel, one_mul]

/-- Uniqueness characterization: ANY `u : UnitInterval01 →ᵇ (Fin n → ℝ)` satisfying the unweighted
`[0, 1]` Volterra integral equation at `z ∈ cylH4` equals `linODESolCurve Λ hΛ z` for every
`Λ > 0` with `‖linODEOp Λ hΛ z‖ < 1`. -/
lemma eq_linODESolCurve_of_integral {Λ : ℝ} (hΛ : 0 < Λ) {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi)
    (hnorm : ‖linODEOp hv₀ hA Λ hΛ z‖ < 1)
    (u : UnitInterval01 →ᵇ (Fin n → ℝ))
    (hu : ∀ (t : UnitInterval01) (i : Fin n),
      u t i = y₀ (initSlice4 v₀ z) i +
        (z 1 - v₀) * ∫ s in (0 : ℝ)..(t : ℝ),
          (A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
            (u (projIcc (0 : ℝ) 1 zero_le_one s)) i +
           F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i)) :
    u = linODESolCurve hv₀ hA hF y₀ Λ hΛ z := by
  let w : UnitInterval01 →ᵇ (Fin n → ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : UnitInterval01 => Real.exp (-Λ * (t : ℝ)) • u t,
       (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul u.continuous⟩
  have hw_app : ∀ s : UnitInterval01, w s = Real.exp (-Λ * (s : ℝ)) • u s := fun _ => rfl
  have hw_fp : (1 - linODEOp hv₀ hA Λ hΛ z) w = linODERhs hv₀ hF y₀ Λ z := by
    refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
    change w t i - linODEOp hv₀ hA Λ hΛ z w t i = linODERhs hv₀ hF y₀ Λ z t i
    simp only [hw_app, Pi.smul_apply, smul_eq_mul, linODEOp, linODERhs, weightedVolterraI01_apply,
      BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      Pi.add_apply, constExpI01_apply, weightedForcingI01_apply, _root_.smul_apply]
    rw [hu t i]
    have hcA : Continuous (fun s : ℝ =>
        A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
          (u (projIcc (0 : ℝ) 1 zero_le_one s)) i) := by
      have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
      have h1 := (rayMapI01 v_lo v_hi v₀ hv₀ A hA z).continuous.comp hp
      have h2 := u.continuous.comp hp
      have h3 := (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp (h1.clm_apply h2)
      refine h3.congr fun s => ?_
      simp [rayMapI01_apply hv₀ hA hz]
    have hcF : Continuous (fun s : ℝ =>
        F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i) := by
      have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
      have h1 := (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
        ((rayMapI01 v_lo v_hi v₀ hv₀ F hF z).continuous.comp hp)
      refine h1.congr fun s => ?_
      simp [rayMapI01_apply hv₀ hF hz]
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable 0 _) (hcF.intervalIntegrable 0 _)]
    have hA_int : (∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * ((z 1 - v₀) * (rayMapI01 v_lo v_hi v₀ hv₀ A hA z
            (projIcc (0 : ℝ) 1 zero_le_one s)
            (Real.exp (-Λ * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) •
              u (projIcc (0 : ℝ) 1 zero_le_one s)) i))) =
        (z 1 - v₀) * ∫ s in (0 : ℝ)..(t : ℝ),
          A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
            (u (projIcc (0 : ℝ) 1 zero_le_one s)) i := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 t.2.2⟩
      let st := projIcc (0 : ℝ) 1 zero_le_one s
      have hst_val : (st : ℝ) = s := congr_arg Subtype.val (projIcc_of_mem zero_le_one hs01)
      change Real.exp (Λ * s) * ((z 1 - v₀) * (rayMapI01 v_lo v_hi v₀ hv₀ A hA z st
          (Real.exp (-Λ * (st : ℝ)) • u st) i)) =
        (z 1 - v₀) * A (rayToZ4 v₀ (st : ℝ) z) (u st) i
      rw [rayMapI01_apply hv₀ hA hz st, map_smul, Pi.smul_apply, smul_eq_mul, hst_val]
      have hexp_s : Real.exp (Λ * s) * Real.exp (-Λ * s) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc Real.exp (Λ * s) * ((z 1 - v₀) * (Real.exp (-Λ * s) *
              A (rayToZ4 v₀ s z) (u st) i))
          = (Real.exp (Λ * s) * Real.exp (-Λ * s)) *
              ((z 1 - v₀) * A (rayToZ4 v₀ s z) (u st) i) := by ring
        _ = (z 1 - v₀) * A (rayToZ4 v₀ s z) (u st) i := by rw [hexp_s, one_mul]
    have hF_int : (∫ s in (0 : ℝ)..(t : ℝ),
          rayMapI01 v_lo v_hi v₀ hv₀ F hF z (projIcc (0 : ℝ) 1 zero_le_one s) i) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [rayMapI01_apply hv₀ hF hz]
    rw [hA_int, hF_int]
    ring
  have hw_eq : w = invOneSubCLM (linODEOp hv₀ hA Λ hΛ z) (linODERhs hv₀ hF y₀ Λ z) := by
    have h1 := congr_arg (invOneSubCLM (linODEOp hv₀ hA Λ hΛ z)) hw_fp
    have h2 : invOneSubCLM (linODEOp hv₀ hA Λ hΛ z) ((1 - linODEOp hv₀ hA Λ hΛ z) w) =
        (invOneSubCLM (linODEOp hv₀ hA Λ hΛ z) * (1 - linODEOp hv₀ hA Λ hΛ z)) w := rfl
    rw [h2, invOneSubCLM_mul_one_sub hnorm] at h1
    exact h1
  refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
  have hwi := congr_fun (congr_arg (fun g : UnitInterval01 →ᵇ (Fin n → ℝ) => g t) hw_eq) i
  change Real.exp (-Λ * (t : ℝ)) * u t i = _ at hwi
  simp only [linODESolCurve_apply, Pi.smul_apply, smul_eq_mul, ← hwi]
  have hexp_t : Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc u t i = (Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ))) * u t i := by
          rw [hexp_t, one_mul]
    _ = Real.exp (Λ * (t : ℝ)) * (Real.exp (-Λ * (t : ℝ)) * u t i) := by ring

/-- Adaptive weight `Λ(z) = 2 * (1 + |z 1 - v₀| * ‖rayMapI01 A z‖) ≥ 2 > 0` making
`‖linODEOp (adaptiveLambda z) z‖ ≤ 1/2 < 1` globally at every `z`. -/
def adaptiveLambda (z : Vec4) : ℝ :=
  2 * (1 + |z 1 - v₀| * ‖rayMapI01 v_lo v_hi v₀ hv₀ A hA z‖)

lemma adaptiveLambda_pos (z : Vec4) : 0 < adaptiveLambda hv₀ hA z := by
  unfold adaptiveLambda
  have hnn : 0 ≤ |z 1 - v₀| * ‖rayMapI01 v_lo v_hi v₀ hv₀ A hA z‖ := by positivity
  linarith

lemma norm_linODEOp_adaptiveLambda_lt_one (z : Vec4) :
    ‖linODEOp hv₀ hA (adaptiveLambda hv₀ hA z) (adaptiveLambda_pos hv₀ hA z) z‖ < 1 := by
  letI : NormedAddCommGroup (Fin n → ℝ) := inferInstance
  letI : NormedSpace ℝ (Fin n → ℝ) := inferInstance
  letI : NormedAddCommGroup ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := inferInstance
  letI : NormedSpace ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := inferInstance
  letI : NormedAddCommGroup (UnitInterval01 →ᵇ (Fin n → ℝ)) := inferInstance
  letI : NormedSpace ℝ (UnitInterval01 →ᵇ (Fin n → ℝ)) := inferInstance
  letI : NormedAddCommGroup (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  letI : NormedSpace ℝ (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  letI : NormedAddCommGroup ((UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ))) := inferInstance
  letI : NormedSpace ℝ ((UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ))) := inferInstance
  letI : NormSMulClass ℝ (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  have hpos := adaptiveLambda_pos hv₀ hA z
  let c : ℝ := (z 1 : ℝ) - v₀
  have hle := norm_weightedVolterraI01_le (n := n) hpos
    (c • rayMapI01 v_lo v_hi v₀ hv₀ A hA z)
  change ‖linODEOp hv₀ hA (adaptiveLambda hv₀ hA z) hpos z‖ ≤ _ at hle
  rw [norm_smul, Real.norm_eq_abs] at hle
  dsimp only [c] at hle
  set K := |z 1 - v₀| * ‖rayMapI01 v_lo v_hi v₀ hv₀ A hA z‖
  have hK_nn : 0 ≤ K := by positivity
  have hlt : (adaptiveLambda hv₀ hA z)⁻¹ * K < 1 := by
    rw [inv_mul_lt_iff₀ hpos, mul_one]
    unfold adaptiveLambda
    linarith
  exact lt_of_le_of_lt hle hlt

/-- Global zero-loss solution `y(z)` of the linear non-autonomous `v`-transport ODE
`∂_v y = A(projH4 z) y + F(projH4 z)`, `y|_{v = v₀} = y₀|_{v = v₀}`. -/
def solveLinearVODE (z : Vec4) : Fin n → ℝ :=
  evalOneI01 n (linODESolCurve hv₀ hA hF y₀
    (adaptiveLambda hv₀ hA z) (adaptiveLambda_pos hv₀ hA z) z)

lemma solveLinearVODE_eq_fixed_lambda {Λ : ℝ} (hΛ : 0 < Λ) {z : Vec4}
    (hz : z ∈ cylH4 v_lo v_hi) (hnorm : ‖linODEOp hv₀ hA Λ hΛ z‖ < 1) :
    solveLinearVODE hv₀ hA hF y₀ z =
      evalOneI01 n (linODESolCurve hv₀ hA hF y₀ Λ hΛ z) := by
  unfold solveLinearVODE
  congr 1
  exact eq_linODESolCurve_of_integral hv₀ hA hF y₀ hΛ hz hnorm _
    (linODESolCurve_integral_eq hv₀ hA hF y₀ (adaptiveLambda_pos hv₀ hA z) hz
      (norm_linODEOp_adaptiveLambda_lt_one hv₀ hA z))

lemma solveLinearVODE_projH4 (z : Vec4) :
    solveLinearVODE hv₀ hA hF y₀ (projH4 z) = solveLinearVODE hv₀ hA hF y₀ z := by
  have hray_eq : ∀ t : ℝ, rayToZ4 v₀ t (projH4 z) = rayToZ4 v₀ t z := fun t => by
    rw [rayToZ4_eq_mkVec4, rayToZ4_eq_mkVec4]; simp
  have hrmA : rayMapI01 v_lo v_hi v₀ hv₀ A hA (projH4 z) =
      rayMapI01 v_lo v_hi v₀ hv₀ A hA z := by
    by_cases hz : z ∈ cylH4 v_lo v_hi
    · have hpz : projH4 z ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hz
      refine BoundedContinuousFunction.ext fun t => ?_
      rw [rayMapI01_apply hv₀ hA hpz t, rayMapI01_apply hv₀ hA hz t, hray_eq]
    · have hpz : projH4 z ∉ cylH4 v_lo v_hi := mt projH4_mem_cylH4.mp hz
      simp [rayMapI01, hz, hpz]
  have hrmF : rayMapI01 v_lo v_hi v₀ hv₀ F hF (projH4 z) =
      rayMapI01 v_lo v_hi v₀ hv₀ F hF z := by
    by_cases hz : z ∈ cylH4 v_lo v_hi
    · have hpz : projH4 z ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hz
      refine BoundedContinuousFunction.ext fun t => ?_
      rw [rayMapI01_apply hv₀ hF hpz t, rayMapI01_apply hv₀ hF hz t, hray_eq]
    · have hpz : projH4 z ∉ cylH4 v_lo v_hi := mt projH4_mem_cylH4.mp hz
      simp [rayMapI01, hz, hpz]
  have hΛ : adaptiveLambda hv₀ hA (projH4 z) = adaptiveLambda hv₀ hA z := by
    simp [adaptiveLambda, hrmA]
  unfold solveLinearVODE
  congr 1
  refine BoundedContinuousFunction.ext fun t => ?_
  simp only [linODESolCurve_apply, hΛ, linODEOp, linODERhs, projH4_one, initSlice4_projH4,
    hrmA, hrmF]

lemma solveLinearVODE_at_v0 {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz1 : z 1 = v₀) :
    solveLinearVODE hv₀ hA hF y₀ z = y₀ (mkVec4 0 v₀ (z 2) (z 3)) := by
  ext i
  unfold solveLinearVODE
  rw [evalOneI01_apply]
  have hint := linODESolCurve_integral_eq hv₀ hA hF y₀ (adaptiveLambda_pos hv₀ hA z) hz
    (norm_linODEOp_adaptiveLambda_lt_one hv₀ hA z) ⟨1, right_mem_Icc.mpr zero_le_one⟩ i
  dsimp only at hint
  rw [hint, hz1, sub_self, zero_mul, add_zero, initSlice4_eq_mkVec4]

/-- Ray scaling property: `linODESolCurve z τ = solveLinearVODE (rayToZ4 v₀ τ z)` for all
`τ ∈ [0, 1]`. -/
lemma linODESolCurve_eq_solveLinearVODE_ray {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi)
    (τ : UnitInterval01) :
    linODESolCurve hv₀ hA hF y₀ (adaptiveLambda hv₀ hA z) (adaptiveLambda_pos hv₀ hA z) z τ =
      solveLinearVODE hv₀ hA hF y₀ (rayToZ4 v₀ (τ : ℝ) z) := by
  let z_τ := rayToZ4 v₀ (τ : ℝ) z
  have hz_τ : z_τ ∈ cylH4 v_lo v_hi := rayToZ4_mem_cylH4 hv₀ τ.2 hz
  let u := linODESolCurve hv₀ hA hF y₀ (adaptiveLambda hv₀ hA z)
    (adaptiveLambda_pos hv₀ hA z) z
  let mulτ : UnitInterval01 → UnitInterval01 := fun t =>
    ⟨(τ : ℝ) * (t : ℝ), mul_nonneg τ.2.1 t.2.1,
      by nlinarith [τ.2.1, τ.2.2, t.2.1, t.2.2]⟩
  have hmulτ_cont : Continuous mulτ :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  let u_τ : UnitInterval01 →ᵇ (Fin n → ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t => u (mulτ t), u.continuous.comp hmulτ_cont⟩
  have hu_τ_eq : u_τ = linODESolCurve hv₀ hA hF y₀
      (adaptiveLambda hv₀ hA z_τ) (adaptiveLambda_pos hv₀ hA z_τ) z_τ := by
    refine eq_linODESolCurve_of_integral hv₀ hA hF y₀
      (adaptiveLambda_pos hv₀ hA z_τ) hz_τ
      (norm_linODEOp_adaptiveLambda_lt_one hv₀ hA z_τ) u_τ fun t i => ?_
    change u (mulτ t) i = _
    have hu_int := linODESolCurve_integral_eq hv₀ hA hF y₀
      (adaptiveLambda_pos hv₀ hA z) hz
      (norm_linODEOp_adaptiveLambda_lt_one hv₀ hA z) (mulτ t) i
    dsimp only at hu_int
    rw [hu_int]
    have hinit : initSlice4 v₀ z_τ = initSlice4 v₀ z := by
      rw [initSlice4_eq_mkVec4, initSlice4_eq_mkVec4]
      dsimp [z_τ]; rw [rayToZ4_eq_mkVec4]; simp
    rw [hinit]
    congr 1
    have hv_diff : z_τ 1 - v₀ = (z 1 - v₀) * (τ : ℝ) := by
      dsimp [z_τ]; rw [rayToZ4_eq_mkVec4]; simp; ring
    rw [hv_diff]
    by_cases hτ0 : (τ : ℝ) = 0
    · change (z 1 - v₀) * ∫ s in (0 : ℝ)..((τ : ℝ) * (t : ℝ)), _ = _
      simp [hτ0]
    · have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun r : ℝ =>
          A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) z)
            (u (projIcc (0 : ℝ) 1 zero_le_one r)) i +
          F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) z) i)
        hτ0 (a := (0 : ℝ)) (b := (t : ℝ))
      simp only [mul_zero, smul_eq_mul] at hsub
      have hmul := congr_arg (fun x => ((z 1 - v₀) * (τ : ℝ)) * x) hsub
      set I_int := ∫ s in (0 : ℝ)..((τ : ℝ) * (t : ℝ)),
        (A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
          (u (projIcc (0 : ℝ) 1 zero_le_one s)) i +
         F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i)
      have hcancel : ((z 1 - v₀) * (τ : ℝ)) * ((τ : ℝ)⁻¹ * I_int) = (z 1 - v₀) * I_int := by
        calc ((z 1 - v₀) * (τ : ℝ)) * ((τ : ℝ)⁻¹ * I_int)
            = (z 1 - v₀) * ((τ : ℝ) * (τ : ℝ)⁻¹) * I_int := by ring
          _ = (z 1 - v₀) * 1 * I_int := by rw [mul_inv_cancel₀ hτ0]
          _ = (z 1 - v₀) * I_int := by ring
      rw [hcancel] at hmul
      change (z 1 - v₀) * I_int = _
      rw [← hmul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 t.2.2⟩
      have hτs01 : (τ : ℝ) * s ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg τ.2.1 hs01.1, by nlinarith [τ.2.1, τ.2.2, hs01.1, hs01.2]⟩
      have hp1 : projIcc (0 : ℝ) 1 zero_le_one ((τ : ℝ) * s) =
          mulτ (projIcc (0 : ℝ) 1 zero_le_one s) := by
        ext; simp [mulτ, projIcc_of_mem zero_le_one hs01, projIcc_of_mem zero_le_one hτs01]
      have hray_comp : rayToZ4 v₀ ((τ : ℝ) * s) z = rayToZ4 v₀ s z_τ := by
        dsimp [z_τ]
        rw [rayToZ4_eq_mkVec4, rayToZ4_eq_mkVec4, rayToZ4_eq_mkVec4]
        ext j; fin_cases j <;> simp; ring
      rw [hp1]
      have hp_val : (mulτ (projIcc (0 : ℝ) 1 zero_le_one s) : ℝ) = (τ : ℝ) * s := by
        simp [mulτ, projIcc_of_mem zero_le_one hs01]
      have hs_val : (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
        congr_arg Subtype.val (projIcc_of_mem zero_le_one hs01)
      rw [hp_val, hs_val, hray_comp]
      rfl
  have heval := congr_arg (evalOneI01 n) hu_τ_eq
  simp only [evalOneI01_apply] at heval
  have h1 : mulτ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = τ := by
    ext; simp [mulτ]
  change u (mulτ ⟨1, right_mem_Icc.mpr zero_le_one⟩) = solveLinearVODE hv₀ hA hF y₀ z_τ at heval
  rwa [h1] at heval

/-- Global 1D `v`-integral equation satisfied by `solveLinearVODE` on `cylH4 v_lo v_hi`. -/
lemma solveLinearVODE_v_integral_eq {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (i : Fin n) :
    solveLinearVODE hv₀ hA hF y₀ z i =
      y₀ (mkVec4 0 v₀ (z 2) (z 3)) i +
        ∫ s in v₀..(z 1),
          (A (mkVec4 0 s (z 2) (z 3)) (solveLinearVODE hv₀ hA hF y₀ (mkVec4 0 s (z 2) (z 3))) i +
           F (mkVec4 0 s (z 2) (z 3)) i) := by
  have hint := linODESolCurve_integral_eq hv₀ hA hF y₀ (adaptiveLambda_pos hv₀ hA z) hz
    (norm_linODEOp_adaptiveLambda_lt_one hv₀ hA z) ⟨1, right_mem_Icc.mpr zero_le_one⟩ i
  dsimp only at hint
  have hlhs : solveLinearVODE hv₀ hA hF y₀ z i =
      linODESolCurve hv₀ hA hF y₀ (adaptiveLambda hv₀ hA z)
        (adaptiveLambda_pos hv₀ hA z) z ⟨1, right_mem_Icc.mpr zero_le_one⟩ i := rfl
  rw [hlhs, hint, initSlice4_eq_mkVec4]
  congr 1
  have hcongr : (∫ τ in (0 : ℝ)..1,
        (A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) z)
          (linODESolCurve hv₀ hA hF y₀ (adaptiveLambda hv₀ hA z)
            (adaptiveLambda_pos hv₀ hA z) z (projIcc (0 : ℝ) 1 zero_le_one τ)) i +
         F (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) z) i)) =
      ∫ τ in (0 : ℝ)..1,
        (A (mkVec4 0 ((z 1 - v₀) * τ + v₀) (z 2) (z 3))
          (solveLinearVODE hv₀ hA hF y₀ (mkVec4 0 ((z 1 - v₀) * τ + v₀) (z 2) (z 3))) i +
         F (mkVec4 0 ((z 1 - v₀) * τ + v₀) (z 2) (z 3)) i) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rw [linODESolCurve_eq_solveLinearVODE_ray hv₀ hA hF y₀ hz (projIcc (0 : ℝ) 1 zero_le_one τ)]
    have hτ_val : (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) = τ :=
      congr_arg Subtype.val (projIcc_of_mem zero_le_one hτ)
    rw [hτ_val, rayToZ4_eq_mkVec4]
    have hpt : mkVec4 0 ((1 - τ) * v₀ + τ * z 1) (z 2) (z 3) =
        mkVec4 0 ((z 1 - v₀) * τ + v₀) (z 2) (z 3) := by
      ext j; fin_cases j <;> simp; ring
    rw [hpt]
  rw [hcongr]
  by_cases hne : z 1 - v₀ = 0
  · have hv : z 1 = v₀ := sub_eq_zero.mp hne
    simp [hne, hv]
  · have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ =>
        A (mkVec4 0 s (z 2) (z 3)) (solveLinearVODE hv₀ hA hF y₀ (mkVec4 0 s (z 2) (z 3))) i +
        F (mkVec4 0 s (z 2) (z 3)) i) hne v₀
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hsub
    have hmul := congr_arg (fun x => (z 1 - v₀) * x) hsub
    simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_add_cancel] at hmul
    exact hmul

end LinearVODECore

/-- **Zero-Loss Finite-Regularity `C^r` Smoothness of `solveLinearVODE`**:
If `A`, `F`, and `y₀` are `C^r` on `cylH4 v_lo v_hi`, then `solveLinearVODE` is `C^r` on
`cylH4 v_lo v_hi` with **zero derivative loss**. -/
theorem contDiffOn_solveLinearVODE {r n : ℕ} {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {A : Vec4 → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hA : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) A (cylH4 v_lo v_hi))
    {F : Vec4 → (Fin n → ℝ)}
    (hF : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) F (cylH4 v_lo v_hi))
    {y₀ : Vec4 → (Fin n → ℝ)}
    (hy₀ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) y₀ (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (solveLinearVODE hv₀ hA.continuousOn hF.continuousOn y₀) (cylH4 v_lo v_hi) := by
  letI : NormedAddCommGroup (Fin n → ℝ) := inferInstance
  letI : NormedSpace ℝ (Fin n → ℝ) := inferInstance
  letI : NormedAddCommGroup ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := inferInstance
  letI : NormedSpace ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := inferInstance
  letI : NormedAddCommGroup (UnitInterval01 →ᵇ (Fin n → ℝ)) := inferInstance
  letI : NormedSpace ℝ (UnitInterval01 →ᵇ (Fin n → ℝ)) := inferInstance
  letI : NormedAddCommGroup (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  letI : NormedSpace ℝ (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  letI : NormedAddCommGroup ((UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ))) := inferInstance
  letI : NormedSpace ℝ ((UnitInterval01 →ᵇ (Fin n → ℝ)) →L[ℝ] (UnitInterval01 →ᵇ (Fin n → ℝ))) := inferInstance
  letI : NormSMulClass ℝ (UnitInterval01 →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  have hopen := isOpen_cylH4 v_lo v_hi
  intro z₀ hz₀
  let Λ₀ := adaptiveLambda hv₀ hA.continuousOn z₀
  have hΛ₀ : 0 < Λ₀ := adaptiveLambda_pos hv₀ hA.continuousOn z₀
  have hOp_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (linODEOp hv₀ hA.continuousOn Λ₀ hΛ₀) (cylH4 v_lo v_hi) := by
    have hrm := contDiffOn_rayMapI01 r hv₀ hA
    have hsm : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun z : Vec4 => ((z 1 : ℝ) - v₀) • rayMapI01 v_lo v_hi v₀ hv₀ A hA.continuousOn z)
        (cylH4 v_lo v_hi) :=
      ((contDiffOn_coord4 1 _).sub (contDiffOn_const (c := v₀))).smul hrm
    exact (weightedVolterraI01 n Λ₀ hΛ₀).contDiff.comp_contDiffOn hsm
  have hRhs_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (linODERhs hv₀ hF.continuousOn y₀ Λ₀) (cylH4 v_lo v_hi) := by
    have hy_init : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun z => y₀ (initSlice4 v₀ z)) (cylH4 v_lo v_hi) :=
      hy₀.comp (contDiff_initSlice4 v₀).contDiffOn fun _ hz => initSlice4_mem_cylH4 hv₀ hz
    have h1 := (constExpI01 n (-Λ₀)).contDiff.comp_contDiffOn hy_init
    have hrmF := contDiffOn_rayMapI01 r hv₀ hF
    have h2 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun z : Vec4 => ((z 1 : ℝ) - v₀) •
          weightedForcingI01 n Λ₀ (rayMapI01 v_lo v_hi v₀ hv₀ F hF.continuousOn z))
        (cylH4 v_lo v_hi) :=
      ((contDiffOn_coord4 1 _).sub (contDiffOn_const (c := v₀))).smul
        ((weightedForcingI01 n Λ₀).contDiff.comp_contDiffOn hrmF)
    exact h1.add h2
  let U₀ : Set Vec4 :=
    {z ∈ cylH4 v_lo v_hi | linODEOp hv₀ hA.continuousOn Λ₀ hΛ₀ z ∈ Metric.ball 0 1}
  have hU₀_open : IsOpen U₀ :=
    hOp_cd.continuousOn.isOpen_inter_preimage hopen Metric.isOpen_ball
  have hz₀_U₀ : z₀ ∈ U₀ := by
    refine ⟨hz₀, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_linODEOp_adaptiveLambda_lt_one hv₀ hA.continuousOn z₀
  have hInv_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => invOneSubCLM (linODEOp hv₀ hA.continuousOn Λ₀ hΛ₀ z)) U₀ :=
    (contDiffOn_invOneSubCLM r).comp (hOp_cd.mono inter_subset_left) fun _ hz => hz.2
  have hApply_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => Real.exp Λ₀ • evalOneI01 n
        (invOneSubCLM (linODEOp hv₀ hA.continuousOn Λ₀ hΛ₀ z)
          (linODERhs hv₀ hF.continuousOn y₀ Λ₀ z))) U₀ := by
    have hw_cd := hInv_cd.clm_apply (hRhs_cd.mono inter_subset_left)
    exact (contDiffOn_const (c := Real.exp Λ₀)).smul
      ((evalOneI01 n).contDiff.comp_contDiffOn hw_cd)
  have hloc_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (solveLinearVODE hv₀ hA.continuousOn hF.continuousOn y₀) U₀ := by
    refine hApply_cd.congr fun z hz => ?_
    have hnorm_z : ‖linODEOp hv₀ hA.continuousOn Λ₀ hΛ₀ z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2
    rw [solveLinearVODE_eq_fixed_lambda hv₀ hA.continuousOn hF.continuousOn y₀ hΛ₀ hz.1 hnorm_z]
    simp [evalOneI01_apply, linODESolCurve_apply]
  exact (hloc_cd.contDiffAt (hU₀_open.mem_nhds hz₀_U₀)).contDiffWithinAt

/-- When `1 ≤ r`, `solveLinearVODE` satisfies the pointwise `v`-transport differential equation
`pderiv4 1 (y · i) z = A (projH4 z) (y z) i + F (projH4 z) i` and `pderiv4 0 (y · i) z = 0`
for all `z ∈ cylH4 v_lo v_hi`. -/
theorem pderiv4_one_solveLinearVODE {r n : ℕ} (hr : 1 ≤ r) {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {A : Vec4 → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hA : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) A (cylH4 v_lo v_hi))
    {F : Vec4 → (Fin n → ℝ)}
    (hF : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) F (cylH4 v_lo v_hi))
    {y₀ : Vec4 → (Fin n → ℝ)}
    (hy₀ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) y₀ (cylH4 v_lo v_hi))
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (i : Fin n) :
    let y := solveLinearVODE hv₀ hA.continuousOn hF.continuousOn y₀
    pderiv4 1 (fun w => y w i) z = A (projH4 z) (y z) i + F (projH4 z) i := by
  intro y
  have hy_cd := contDiffOn_solveLinearVODE hv₀ hA hF hy₀
  have h1_le : (1 : WithTop ℕ∞) ≤ ((r : ℕ∞) : WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hr)
  let proj_i : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hyi_cd : ContDiffOn ℝ 1 (fun w => y w i) (cylH4 v_lo v_hi) :=
    (proj_i.contDiff.comp_contDiffOn hy_cd).of_le h1_le
  let g_rhs : Vec4 → ℝ := fun w => A w (y w) i + F w i
  have hg_cont : ContinuousOn g_rhs (cylH4 v_lo v_hi) :=
    ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn
      (hA.continuousOn.clm_apply hy_cd.continuousOn)).add
      ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hF.continuousOn)
  let init_i : Vec4 → ℝ := fun w => y₀ (mkVec4 0 v₀ (w 2) (w 3)) i
  have hinit_cd : ContDiffOn ℝ 1 init_i (cylH4 v_lo v_hi) := by
    have hcomp := (hy₀.of_le h1_le).comp (contDiff_initSlice4 v₀).contDiffOn
      fun _ hw => initSlice4_mem_cylH4 hv₀ hw
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp_contDiffOn hcomp
    exact hproj.congr fun w _ => by simp [init_i, initSlice4_eq_mkVec4]
  let int_i : Vec4 → ℝ := fun w => ∫ s in v₀..(w 1), g_rhs (mkVec4 0 s (w 2) (w 3))
  have heq_on : ∀ w ∈ cylH4 v_lo v_hi, y w i = init_i w + int_i w := fun w hw =>
    solveLinearVODE_v_integral_eq hv₀ hA.continuousOn hF.continuousOn y₀ hw i
  have hyi_diff : DifferentiableAt ℝ (fun w => y w i) z :=
    (hyi_cd.contDiffAt ((isOpen_cylH4 v_lo v_hi).mem_nhds hz)).differentiableAt one_ne_zero
  have hinit_diff : DifferentiableAt ℝ init_i z :=
    (hinit_cd.contDiffAt ((isOpen_cylH4 v_lo v_hi).mem_nhds hz)).differentiableAt one_ne_zero
  have hint_ev : int_i =ᶠ[𝓝 z] fun w => y w i - init_i w := by
    filter_upwards [(isOpen_cylH4 v_lo v_hi).mem_nhds hz] with w hw
    linarith [heq_on w hw]
  have hint_diff : DifferentiableAt ℝ int_i z :=
    (hyi_diff.sub hinit_diff).congr_of_eventuallyEq hint_ev
  have hp_init : pderiv4 1 init_i z = 0 := by
    refine pderiv4_eq_of_hasDerivAt hinit_diff ?_
    have hconst : (fun t : ℝ => init_i (z + t • basisVec4 1)) = fun _ => init_i z := by
      ext t; simp [init_i, basisVec4_apply]
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (init_i z)
  have hp_int : pderiv4 1 int_i z = g_rhs (projH4 z) :=
    pderiv4_one_v_integral hv₀ hg_cont hz hint_diff
  have hev_y : (fun w => y w i) =ᶠ[𝓝 z] fun w => init_i w + int_i w := by
    filter_upwards [(isOpen_cylH4 v_lo v_hi).mem_nhds hz] with w hw using heq_on w hw
  rw [pderiv4_eq_of_eventuallyEq hev_y 1, pderiv4_add hinit_diff hint_diff 1, hp_init,
    zero_add, hp_int]
  dsimp [g_rhs, y]
  rw [solveLinearVODE_projH4]

/-- **Global Uniqueness of Linear Non-Autonomous `v`-Transport ODEs on `cylH4`**:
Any two `C^1` functions `y₁, y₂ : Vec4 → (Fin n → ℝ)` on `cylH4 v_lo v_hi` that are independent
of `u = z 0`, agree at `v = v₀`, and satisfy `pderiv4 1 (y · i) z = A(projH4 z)(y z) i + F(projH4 z) i`
on `cylH4 v_lo v_hi` coincide everywhere on `cylH4 v_lo v_hi`. -/
theorem unique_linear_v_ode_on_cylH4 {n : ℕ} {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {A : Vec4 → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))} (hA : ContinuousOn A (cylH4 v_lo v_hi))
    {F : Vec4 → (Fin n → ℝ)}
    {y₁ y₂ : Vec4 → (Fin n → ℝ)}
    (hy₁_cd : ContDiffOn ℝ 1 y₁ (cylH4 v_lo v_hi))
    (hy₂_cd : ContDiffOn ℝ 1 y₂ (cylH4 v_lo v_hi))
    (hy₁_proj : ∀ z ∈ cylH4 v_lo v_hi, y₁ (projH4 z) = y₁ z)
    (hy₂_proj : ∀ z ∈ cylH4 v_lo v_hi, y₂ (projH4 z) = y₂ z)
    (hinit : ∀ z ∈ cylH4 v_lo v_hi, z 1 = v₀ → y₁ z = y₂ z)
    (hode₁ : ∀ z ∈ cylH4 v_lo v_hi, ∀ i : Fin n,
      pderiv4 1 (fun w => y₁ w i) z = A (projH4 z) (y₁ z) i + F (projH4 z) i)
    (hode₂ : ∀ z ∈ cylH4 v_lo v_hi, ∀ i : Fin n,
      pderiv4 1 (fun w => y₂ w i) z = A (projH4 z) (y₂ z) i + F (projH4 z) i) :
    ∀ z ∈ cylH4 v_lo v_hi, y₁ z = y₂ z := by
  intro z hz
  let d : Vec4 → (Fin n → ℝ) := fun w => y₁ w - y₂ w
  have hd_cd : ContDiffOn ℝ 1 d (cylH4 v_lo v_hi) := hy₁_cd.sub hy₂_cd
  have hF0 : ContinuousOn (0 : Vec4 → (Fin n → ℝ)) (cylH4 v_lo v_hi) := continuousOn_const
  -- Restrict `d` along the ray `t ↦ rayToZ4 v₀ t z`:
  let u_d : UnitInterval01 →ᵇ (Fin n → ℝ) :=
    rayMapI01 v_lo v_hi v₀ hv₀ d hd_cd.continuousOn z
  have hu_int : ∀ (t : UnitInterval01) (i : Fin n),
      u_d t i = (0 : Vec4 → (Fin n → ℝ)) (initSlice4 v₀ z) i +
        (z 1 - v₀) * ∫ s in (0 : ℝ)..(t : ℝ),
          (A (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z)
            (u_d (projIcc (0 : ℝ) 1 zero_le_one s)) i +
           (0 : Vec4 → (Fin n → ℝ)) (rayToZ4 v₀ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) z) i) := by
    intro t i
    simp only [Pi.zero_apply, zero_add, add_zero]
    rw [rayMapI01_apply hv₀ hd_cd.continuousOn hz t]
    let g_line : ℝ → ℝ := fun r => d (rayToZ4 v₀ r z) i
    have hg0 : g_line 0 = 0 := by
      dsimp [g_line, d]
      rw [rayToZ4_eq_mkVec4]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      have hmem0 : mkVec4 0 v₀ (z 2) (z 3) ∈ cylH4 v_lo v_hi := ⟨hv₀, hz.2⟩
      rw [hinit _ hmem0 rfl, sub_self]
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt g_line
          ((z 1 - v₀) * (A (rayToZ4 v₀ s z) (d (rayToZ4 v₀ s z)) i)) s := by
      intro s hs
      rw [Set.uIcc_of_le t.2.1] at hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 t.2.2⟩
      have hws : rayToZ4 v₀ s z ∈ cylH4 v_lo v_hi := rayToZ4_mem_cylH4 hv₀ hs01 hz
      let proj_i : (Fin n → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
      have hdi_diff : DifferentiableAt ℝ (fun w => d w i) (rayToZ4 v₀ s z) :=
        ((proj_i.contDiff.comp_contDiffOn hd_cd).contDiffAt
          ((isOpen_cylH4 v_lo v_hi).mem_nhds hws)).differentiableAt one_ne_zero
      have hray_deriv : HasFDerivAt (fun r : ℝ => rayToZ4 v₀ r z)
          (ContinuousLinearMap.toSpanSingleton ℝ ((z 1 - v₀) • basisVec4 1)) s := by
        have hfn : (fun r : ℝ => rayToZ4 v₀ r z) =
            fun r : ℝ => mkVec4 0 v₀ (z 2) (z 3) + id r • ((z 1 - v₀) • basisVec4 1) := by
          ext r j; fin_cases j <;> simp [rayToZ4_eq_mkVec4, basisVec4_apply]; ring
        rw [hfn]
        have h1 := ((hasDerivAt_id s).smul_const ((z 1 - v₀) • basisVec4 1)).hasFDerivAt.const_add
          (mkVec4 0 v₀ (z 2) (z 3))
        rwa [one_smul] at h1
      have hcomp := (hdi_diff.hasFDerivAt.comp s hray_deriv).hasDerivAt
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, map_smul, smul_eq_mul] at hcomp
      have hp_d : fderiv ℝ (fun w => d w i) (rayToZ4 v₀ s z) (basisVec4 1) =
          A (rayToZ4 v₀ s z) (d (rayToZ4 v₀ s z)) i := by
        change pderiv4 1 (fun w => d w i) (rayToZ4 v₀ s z) = _
        have hy1_d : DifferentiableAt ℝ (fun w => y₁ w i) (rayToZ4 v₀ s z) :=
          ((proj_i.contDiff.comp_contDiffOn hy₁_cd).contDiffAt
            ((isOpen_cylH4 v_lo v_hi).mem_nhds hws)).differentiableAt one_ne_zero
        have hy2_d : DifferentiableAt ℝ (fun w => y₂ w i) (rayToZ4 v₀ s z) :=
          ((proj_i.contDiff.comp_contDiffOn hy₂_cd).contDiffAt
            ((isOpen_cylH4 v_lo v_hi).mem_nhds hws)).differentiableAt one_ne_zero
        have hsub_p : pderiv4 1 (fun w => y₁ w i - y₂ w i) (rayToZ4 v₀ s z) =
            pderiv4 1 (fun w => y₁ w i) (rayToZ4 v₀ s z) -
              pderiv4 1 (fun w => y₂ w i) (rayToZ4 v₀ s z) :=
          pderiv4_sub hy1_d hy2_d 1
        change pderiv4 1 (fun w => y₁ w i - y₂ w i) (rayToZ4 v₀ s z) = _
        rw [hsub_p, hode₁ _ hws i, hode₂ _ hws i]
        have hp_self : projH4 (rayToZ4 v₀ s z) = rayToZ4 v₀ s z :=
          projH4_eq_self (by rw [rayToZ4_eq_mkVec4]; rfl)
        rw [hp_self]
        dsimp [d]
        have hmap : A (rayToZ4 v₀ s z) (y₁ (rayToZ4 v₀ s z) - y₂ (rayToZ4 v₀ s z)) i =
            A (rayToZ4 v₀ s z) (y₁ (rayToZ4 v₀ s z)) i -
              A (rayToZ4 v₀ s z) (y₂ (rayToZ4 v₀ s z)) i := by
          rw [map_sub]; rfl
        rw [hmap]; ring
      rwa [hp_d] at hcomp
    have hint_g : IntervalIntegrable
        (fun s : ℝ => (z 1 - v₀) * (A (rayToZ4 v₀ s z) (d (rayToZ4 v₀ s z)) i))
        volume 0 (t : ℝ) := by
      have hc : ContinuousOn
          (fun s : ℝ => (z 1 - v₀) * (A (rayToZ4 v₀ s z) (d (rayToZ4 v₀ s z)) i))
          (Icc 0 1) := by
        have hray_c : Continuous (fun s : ℝ => rayToZ4 v₀ s z) := by
          have hfn : (fun s : ℝ => rayToZ4 v₀ s z) =
              fun s : ℝ => mkVec4 0 v₀ (z 2) (z 3) + s • ((z 1 - v₀) • basisVec4 1) := by
            ext s j; fin_cases j <;> simp [rayToZ4_eq_mkVec4, basisVec4_apply]; ring
          rw [hfn]; exact continuous_const.add (continuous_id.smul continuous_const)
        have hAc : ContinuousOn (fun s : ℝ => A (rayToZ4 v₀ s z)) (Icc 0 1) :=
          hA.comp hray_c.continuousOn fun s hs => rayToZ4_mem_cylH4 hv₀ hs hz
        have hdc : ContinuousOn (fun s : ℝ => d (rayToZ4 v₀ s z)) (Icc 0 1) :=
          hd_cd.continuousOn.comp hray_c.continuousOn fun s hs => rayToZ4_mem_cylH4 hv₀ hs hz
        exact continuousOn_const.mul
          ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn (hAc.clm_apply hdc))
      exact (hc.mono (by rw [Set.uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
    have heq_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_g
    rw [hg0, sub_zero] at heq_ftc
    dsimp only [g_line] at heq_ftc
    rw [← heq_ftc, intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 t.2.2⟩
    let st := projIcc (0 : ℝ) 1 zero_le_one s
    have hst_eq : st = ⟨s, hs01⟩ := projIcc_of_mem zero_le_one hs01
    have hst_val : (st : ℝ) = s := congr_arg Subtype.val hst_eq
    change _ = A (rayToZ4 v₀ (st : ℝ) z) (u_d st) i
    rw [rayMapI01_apply hv₀ hd_cd.continuousOn hz st, hst_val]
  have hu_eq := eq_linODESolCurve_of_integral hv₀ hA hF0 (0 : Vec4 → (Fin n → ℝ))
    (adaptiveLambda_pos hv₀ hA z) hz
    (norm_linODEOp_adaptiveLambda_lt_one hv₀ hA z) u_d hu_int
  have hrhs0 : linODERhs hv₀ hF0 (0 : Vec4 → (Fin n → ℝ)) (adaptiveLambda hv₀ hA z) z = 0 := by
    refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
    have hrm0 : rayMapI01 v_lo v_hi v₀ hv₀ (0 : Vec4 → (Fin n → ℝ)) hF0 z = 0 := by
      refine BoundedContinuousFunction.ext fun s => ?_
      rw [rayMapI01_apply hv₀ hF0 hz s]; rfl
    simp [linODERhs, hrm0]
  have hu_zero : u_d ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [hu_eq]
    simp [linODESolCurve_apply, hrhs0]
  rw [rayMapI01_apply hv₀ hd_cd.continuousOn hz ⟨1, right_mem_Icc.mpr zero_le_one⟩] at hu_zero
  have hray1 : rayToZ4 v₀ 1 z = projH4 z := by
    rw [rayToZ4_eq_mkVec4, projH4_eq_mkVec4]
    ext j; fin_cases j <;> simp
  change d (rayToZ4 v₀ 1 z) = 0 at hu_zero
  rw [hray1] at hu_zero
  dsimp [d] at hu_zero
  rw [hy₁_proj z hz, hy₂_proj z hz] at hu_zero
  exact sub_eq_zero.mp hu_zero

end TruthMines.SubextremalKerrHorizonGluing
