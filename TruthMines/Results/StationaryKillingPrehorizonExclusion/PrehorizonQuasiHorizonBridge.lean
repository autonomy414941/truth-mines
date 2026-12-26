/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.StationaryPrehorizonClosure.Limit
public import TruthMines.Results.StationaryPrehorizonClosure.Solution
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.TwistAndTemporalShear

/-!
# Immersion-to-Graph Prehorizon Reduction, Relative Closedness Glue, and Quasi-Horizon Exclusion

Bridges arbitrary smooth immersed local stationary Killing prehorizons
(`IsLocalStationaryKillingPrehorizon4`) to `TruthMines.Results.StationaryPrehorizonClosure.local_prehorizon_closed`
and `SmoothStationaryVacuumDOC4.no_closed_invariant_quasi_horizon`, establishing
`Claim.no_local_stationary_killing_prehorizon`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff Real Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

/-! ### 1. Six-Orientation Spatial Coordinate Permutations and Pullback Vacuum Charts -/

/-- Sign `±1` encoded by a boolean (`true ↦ 1`, `false ↦ -1`). -/
def signOfBool (b : Bool) : ℝ :=
  if b then 1 else -1

lemma signOfBool_ne_zero (b : Bool) : signOfBool b ≠ 0 := by
  cases b <;> norm_num [signOfBool]

lemma signOfBool_mul_self (b : Bool) : signOfBool b * signOfBool b = 1 := by
  cases b <;> norm_num [signOfBool]

@[simp] lemma signOfBool_sq (b : Bool) : signOfBool b ^ 2 = 1 := by
  rw [sq, signOfBool_mul_self]

/-- Raw forward spatial-axis/sign swap on `LegVec4 = Fin 4 → ℝ`: swaps coordinate `k.succ` with `3`
and multiplies the new `3`-rd coordinate by `signOfBool b`. -/
def chartFwdRaw4 (k : Fin 3) (b : Bool) : LegVec4 →L[ℝ] LegVec4 :=
  ContinuousLinearMap.pi fun μ =>
    (if μ = 3 then signOfBool b else 1) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (Equiv.swap k.succ 3 μ))

/-- Raw inverse spatial-axis/sign swap on `LegVec4 = Fin 4 → ℝ`. -/
def chartInvRaw4 (k : Fin 3) (b : Bool) : LegVec4 →L[ℝ] LegVec4 :=
  ContinuousLinearMap.pi fun μ =>
    (if μ = k.succ then signOfBool b else 1) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (Equiv.swap k.succ 3 μ))

@[simp] lemma chartFwdRaw4_apply (k : Fin 3) (b : Bool) (y : LegVec4) (μ : Fin 4) :
    chartFwdRaw4 k b y μ = (if μ = 3 then signOfBool b else 1) * y (Equiv.swap k.succ 3 μ) :=
  rfl

@[simp] lemma chartInvRaw4_apply (k : Fin 3) (b : Bool) (y : LegVec4) (μ : Fin 4) :
    chartInvRaw4 k b y μ = (if μ = k.succ then signOfBool b else 1) * y (Equiv.swap k.succ 3 μ) :=
  rfl

lemma chartInvRaw4_chartFwdRaw4 (k : Fin 3) (b : Bool) (y : LegVec4) :
    chartInvRaw4 k b (chartFwdRaw4 k b y) = y := by
  ext μ
  simp only [chartInvRaw4_apply, chartFwdRaw4_apply, Equiv.swap_apply_self]
  by_cases hμ : μ = k.succ
  · subst hμ
    simp [Equiv.swap_apply_left, ← mul_assoc, signOfBool_mul_self]
  · have hsw : Equiv.swap k.succ 3 μ ≠ 3 := by
      intro h3
      apply hμ
      have := congrArg (Equiv.swap k.succ 3) h3
      simpa [Equiv.swap_apply_self, Equiv.swap_apply_right] using this
    simp [hμ, hsw]

lemma chartFwdRaw4_chartInvRaw4 (k : Fin 3) (b : Bool) (y : LegVec4) :
    chartFwdRaw4 k b (chartInvRaw4 k b y) = y := by
  ext μ
  simp only [chartFwdRaw4_apply, chartInvRaw4_apply, Equiv.swap_apply_self]
  by_cases hμ : μ = 3
  · subst hμ
    simp [Equiv.swap_apply_right, ← mul_assoc, signOfBool_mul_self]
  · have hsw : Equiv.swap k.succ 3 μ ≠ k.succ := by
      intro hk
      apply hμ
      have := congrArg (Equiv.swap k.succ 3) hk
      simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using this
    simp [hμ, hsw]

/-- Forward chart map `Vec4 →L[ℝ] LegVec4`. -/
def chartFwd4 (k : Fin 3) (b : Bool) : Vec4 →L[ℝ] LegVec4 :=
  (chartFwdRaw4 k b).comp toLeg4.toContinuousLinearMap

/-- Inverse chart map `LegVec4 →L[ℝ] Vec4`. -/
def chartInv4 (k : Fin 3) (b : Bool) : LegVec4 →L[ℝ] Vec4 :=
  toLeg4.symm.toContinuousLinearMap.comp (chartInvRaw4 k b)

/-- Endomorphism form `Vec4 →L[ℝ] Vec4` of `chartFwd4`. -/
def chartFwdVec4 (k : Fin 3) (b : Bool) : Vec4 →L[ℝ] Vec4 :=
  toLeg4.symm.toContinuousLinearMap.comp (chartFwd4 k b)

/-- Endomorphism form `Vec4 →L[ℝ] Vec4` of `chartInv4`. -/
def chartInvVec4 (k : Fin 3) (b : Bool) : Vec4 →L[ℝ] Vec4 :=
  (chartInv4 k b).comp toLeg4.toContinuousLinearMap

@[simp] lemma chartInv4_chartFwd4 (k : Fin 3) (b : Bool) (x : Vec4) :
    chartInv4 k b (chartFwd4 k b x) = x := by
  ext μ
  change chartInvRaw4 k b (chartFwdRaw4 k b (toLeg4 x)) μ = x μ
  rw [chartInvRaw4_chartFwdRaw4]; rfl

@[simp] lemma chartFwd4_chartInv4 (k : Fin 3) (b : Bool) (y : LegVec4) :
    chartFwd4 k b (chartInv4 k b y) = y :=
  chartFwdRaw4_chartInvRaw4 k b y

@[simp] lemma chartInvVec4_chartFwdVec4 (k : Fin 3) (b : Bool) (x : Vec4) :
    chartInvVec4 k b (chartFwdVec4 k b x) = x :=
  chartInv4_chartFwd4 k b x

@[simp] lemma chartFwdVec4_chartInvVec4 (k : Fin 3) (b : Bool) (x : Vec4) :
    chartFwdVec4 k b (chartInvVec4 k b x) = x := by
  ext μ
  change chartFwdRaw4 k b (chartInvRaw4 k b (toLeg4 x)) μ = x μ
  rw [chartFwdRaw4_chartInvRaw4]; rfl

@[simp] lemma chartFwd4_zero_coord (k : Fin 3) (b : Bool) (x : Vec4) :
    chartFwd4 k b x 0 = x 0 := by
  have h0k : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  change (if (0 : Fin 4) = 3 then signOfBool b else 1) * x (Equiv.swap k.succ 3 0) = x 0
  simp [h03, Equiv.swap_apply_of_ne_of_ne h0k h03]

@[simp] lemma chartInv4_zero_coord (k : Fin 3) (b : Bool) (y : LegVec4) :
    chartInv4 k b y 0 = y 0 := by
  have h0k : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  change (if (0 : Fin 4) = k.succ then signOfBool b else 1) * y (Equiv.swap k.succ 3 0) = y 0
  simp [h0k, Equiv.swap_apply_of_ne_of_ne h0k h03]

@[simp] lemma chartFwd4_three_coord (k : Fin 3) (b : Bool) (x : Vec4) :
    chartFwd4 k b x 3 = signOfBool b * x k.succ := by
  change (if (3 : Fin 4) = 3 then signOfBool b else 1) * x (Equiv.swap k.succ 3 3) = _
  simp [Equiv.swap_apply_right]

lemma chartInv4_seku_basis0 (k : Fin 3) (b : Bool) :
    chartInv4 k b (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 0) = basisVec4 0 := by
  ext μ
  rw [basisVec4_coord_ite]
  change (if μ = k.succ then signOfBool b else 1) *
    (if Equiv.swap k.succ 3 μ = 0 then (1 : ℝ) else 0) = if μ = 0 then 1 else 0
  have h0k : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have hsw0 : Equiv.swap k.succ 3 μ = 0 ↔ μ = 0 := by
    constructor
    · intro h
      have := congrArg (Equiv.swap k.succ 3) h
      simpa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne h0k h03] using this
    · rintro rfl; exact Equiv.swap_apply_of_ne_of_ne h0k h03
  by_cases hμ : μ = 0
  · subst hμ; simp [h0k, Equiv.swap_apply_of_ne_of_ne h0k h03]
  · simp [hμ, hsw0.not.mpr hμ]

lemma chartInv4_seku_basis3 (k : Fin 3) (b : Bool) :
    chartInv4 k b (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 3) =
      signOfBool b • basisVec4 k.succ := by
  ext μ
  change (if μ = k.succ then signOfBool b else 1) *
    (if Equiv.swap k.succ 3 μ = 3 then (1 : ℝ) else 0) = signOfBool b * basisVec4 k.succ μ
  rw [basisVec4_coord_ite]
  have hsw3 : Equiv.swap k.succ 3 μ = 3 ↔ μ = k.succ := by
    constructor
    · intro h
      have := congrArg (Equiv.swap k.succ 3) h
      simpa [Equiv.swap_apply_self, Equiv.swap_apply_right] using this
    · rintro rfl; exact Equiv.swap_apply_left k.succ 3
  by_cases hμ : μ = k.succ
  · subst hμ; simp
  · simp [hμ, hsw3.not.mpr hμ]

lemma chartInvVec4_basis0 (k : Fin 3) (b : Bool) :
    chartInvVec4 k b (basisVec4 0) = basisVec4 0 := by
  have h1 : toLeg4 (basisVec4 0) = TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 0 := by
    ext ν; rw [toLeg4_apply, basisVec4_coord_ite]; rfl
  change chartInv4 k b (toLeg4 (basisVec4 0)) = basisVec4 0
  rw [h1, chartInv4_seku_basis0]

lemma chartInvVec4_stationaryFlow (k : Fin 3) (b : Bool) (s : ℝ) (x : Vec4) :
    chartInvVec4 k b (stationaryFlow4 s x) = stationaryFlow4 s (chartInvVec4 k b x) := by
  unfold stationaryFlow4
  rw [map_add, map_smul, chartInvVec4_basis0]

/-- Constant `4 × 4` Jacobian matrix of `chartInvVec4 k b`. -/
def chartInvMat4 (k : Fin 3) (b : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m a => chartInvVec4 k b (basisVec4 a) m

/-- Constant `4 × 4` Jacobian matrix of `chartFwdVec4 k b`. -/
def chartFwdMat4 (k : Fin 3) (b : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m a => chartFwdVec4 k b (basisVec4 a) m

lemma jacobianMat4_chartInvVec4 (k : Fin 3) (b : Bool) (x : Vec4) :
    jacobianMat4 (chartInvVec4 k b) x = chartInvMat4 k b := by
  ext m a
  unfold jacobianMat4 pderiv4 chartInvMat4
  have hclm : (fun z : Vec4 => chartInvVec4 k b z m) =
      (EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ).comp (chartInvVec4 k b) := rfl
  rw [hclm, ContinuousLinearMap.fderiv]
  rfl

lemma chartInvMat4_mul_chartFwdMat4 (k : Fin 3) (b : Bool) :
    chartInvMat4 k b * chartFwdMat4 k b = 1 := by
  ext m a
  simp only [Matrix.mul_apply, Matrix.one_apply, chartInvMat4, chartFwdMat4]
  have hlin : ∑ r : Fin 4, chartFwdVec4 k b (basisVec4 a) r • basisVec4 r =
      chartFwdVec4 k b (basisVec4 a) := by
    ext ν
    have hsum : (∑ r : Fin 4, chartFwdVec4 k b (basisVec4 a) r • basisVec4 r) ν =
        ∑ r : Fin 4, chartFwdVec4 k b (basisVec4 a) r * basisVec4 r ν := by
      simp [Fin.sum_univ_four]
    rw [hsum]
    simp [basisVec4_coord_ite]
  have hcomp := congrArg (fun v : Vec4 => chartInvVec4 k b v m) hlin
  rw [map_sum, chartInvVec4_chartFwdVec4] at hcomp
  have hcomp' : (∑ r : Fin 4, chartFwdVec4 k b (basisVec4 a) r *
      chartInvVec4 k b (basisVec4 r) m) = basisVec4 a m := by
    rw [← hcomp]
    simp [Fin.sum_univ_four]
  rw [basisVec4_coord_ite] at hcomp'
  rw [← hcomp']
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

lemma isUnit_det_chartInvMat4 (k : Fin 3) (b : Bool) :
    IsUnit (chartInvMat4 k b).det := by
  have h1 := congrArg Matrix.det (chartInvMat4_mul_chartFwdMat4 k b)
  rw [Matrix.det_mul, Matrix.det_one] at h1
  exact isUnit_iff_exists_inv.mpr ⟨(chartFwdMat4 k b).det, h1⟩

/-! ### 2. Pullback Vacuum Charts `(gChart S k b, UChart S k b)` and `2 × 2` Inverse Function Theorem -/

/-- Pullback metric `Ψ_{k,b}^* S.g` on `Vec4`. -/
def gVecChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) : Sym2Field4 :=
  pullbackSym2_4 (chartInvVec4 k b) S.g

/-- Pullback domain `Ψ_{k,b}⁻¹(S.exteriorDomain)` in `Vec4`. -/
def UVecChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) : Set Vec4 :=
  chartInvVec4 k b ⁻¹' S.exteriorDomain

/-- Pullback metric on `LegVec4 = Fin 4 → ℝ` matching `StationaryPrehorizonClosure`. -/
def gChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) :
    TruthMines.Results.SmoothExtremalKerrUniqueness.Sym2Field4 :=
  toLegMetric4 (gVecChart S k b)

/-- Pullback open domain on `LegVec4 = Fin 4 → ℝ` matching `StationaryPrehorizonClosure`. -/
def UChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) : Set LegVec4 :=
  toLeg4 '' UVecChart S k b

lemma mem_UChart_iff (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) (y : LegVec4) :
    y ∈ UChart S k b ↔ chartInv4 k b y ∈ S.exteriorDomain := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [UVecChart, chartInvVec4] using hx
  · intro hy
    refine ⟨toLeg4.symm y, ?_, toLeg4.apply_symm_apply y⟩
    simpa [UVecChart, chartInvVec4] using hy

lemma isOpen_UVecChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) :
    IsOpen (UVecChart S k b) :=
  S.isOpen_exteriorDomain.preimage (chartInvVec4 k b).continuous

lemma contDiffOn_gVecChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool)
    (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => gVecChart S k b z μ ν) (UVecChart S k b) := by
  have hfn : (fun z => gVecChart S k b z μ ν) =
      fun z => ∑ τ : Fin 4, ∑ σ : Fin 4,
        chartInvMat4 k b σ μ * S.g (chartInvVec4 k b z) σ τ * chartInvMat4 k b τ ν := by
    funext z
    dsimp [gVecChart, pullbackSym2_4]
    rw [jacobianMat4_chartInvVec4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hfn]
  refine ContDiffOn.sum fun τ _ => ContDiffOn.sum fun σ _ => ?_
  refine (ContDiffOn.mul contDiffOn_const ?_).mul contDiffOn_const
  exact (S.vacuum.smooth σ τ).comp (chartInvVec4 k b).contDiff.contDiffOn fun x hx => hx

lemma satisfiesEinsteinVacuum4_gVecChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) :
    SatisfiesEinsteinVacuum4 (gVecChart S k b) (UVecChart S k b) where
  isOpen_domain := isOpen_UVecChart S k b
  smooth := contDiffOn_gVecChart S k b
  lorentzian := fun x hx => by
    dsimp [gVecChart, pullbackSym2_4]
    rw [jacobianMat4_chartInvVec4]
    exact isLorentzianMatrix4_congruence (S.vacuum.lorentzian _ hx)
      (isUnit_iff_ne_zero.mp (isUnit_det_chartInvMat4 k b))
  ricci_zero := fun x hx i j => by
    dsimp [gVecChart]
    have hJ : IsUnit (jacobianMat4 (chartInvVec4 k b) x).det := by
      rw [jacobianMat4_chartInvVec4]; exact isUnit_det_chartInvMat4 k b
    have hG : IsUnit (S.g (chartInvVec4 k b x)).det :=
      isUnit_iff_ne_zero.mpr (S.vacuum.lorentzian _ hx).det_neg.ne
    rw [ricci4_pullback_on_e4 (isOpen_UVecChart S k b) S.isOpen_exteriorDomain
      (fun z hz => hz) (chartInvVec4 k b).contDiff.contDiffOn S.vacuum.smooth
      (fun z hz => (S.vacuum.lorentzian z hz).isSymm) hx hJ hG i j]
    simp_rw [S.vacuum.ricci_zero _ hx, zero_mul, Finset.sum_const_zero]

lemma gVecChart_stationaryFlow_eq (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool)
    (s : ℝ) {x : Vec4} (hx : x ∈ UVecChart S k b) :
    gVecChart S k b (stationaryFlow4 s x) = gVecChart S k b x := by
  dsimp [gVecChart, pullbackSym2_4]
  rw [jacobianMat4_chartInvVec4, jacobianMat4_chartInvVec4,
      chartInvVec4_stationaryFlow, S.g_exterior_stationaryFlow_eq hx]

lemma isKillingField4_gVecChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) :
    IsKillingField4 stationaryVec4 (gVecChart S k b) (UVecChart S k b) := by
  intro x hx μ ν
  have hp0 : pderiv4 0 (fun z => gVecChart S k b z μ ν) x = 0 := by
    unfold pderiv4
    have hd : DifferentiableAt ℝ (fun z => gVecChart S k b z μ ν) x :=
      (((contDiffOn_gVecChart S k b μ ν).contDiffAt
        ((isOpen_UVecChart S k b).mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ => x + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
    have hc1 := (show HasFDerivAt (fun z => gVecChart S k b z μ ν)
        (fderiv ℝ (fun z => gVecChart S k b z μ ν) x) (x + (0 : ℝ) • basisVec4 0) by
      simpa using hd.hasFDerivAt).comp_hasDerivAt 0 hline
    have hfn : (fun s : ℝ => gVecChart S k b (x + s • basisVec4 0) μ ν) =
        fun _ : ℝ => gVecChart S k b x μ ν := by
      funext s; exact gVecChart_stationaryFlow_eq S k b s hx ▸ rfl
    change HasDerivAt (fun s : ℝ => gVecChart S k b (x + s • basisVec4 0) μ ν) _ 0 at hc1
    rw [hfn] at hc1
    exact hc1.unique (hasDerivAt_const (0 : ℝ) (gVecChart S k b x μ ν))
  unfold lieDerivMetric4
  have hp_T : ∀ α σ : Fin 4, pderiv4 α (fun z : Vec4 => stationaryVec4 z σ) x = 0 :=
    fun _ _ => by unfold pderiv4 stationaryVec4; simp
  have hb0 : ∀ σ : Fin 4, stationaryVec4 x σ = if σ = 0 then 1 else 0 := by
    intro σ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) σ = _; simp [Pi.single_apply]
  simp only [hp_T, mul_zero, add_zero, hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_mul, hp0]

lemma sekuVacuum_gChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) :
    TruthMines.Results.SmoothExtremalKerrUniqueness.SatisfiesEinsteinVacuum4
      (gChart S k b) (UChart S k b) := by
  have h := toLeg_satisfiesEinsteinVacuum4 (satisfiesEinsteinVacuum4_gVecChart S k b)
  exact
    { open_domain := h.open_domain
      smooth := h.smooth
      lorentzian := fun y hy =>
        { symm := (h.lorentzian y hy).symm
          det_neg := (h.lorentzian y hy).det_neg
          timelike_split := (h.lorentzian y hy).timelike_split }
      ricci_zero := h.ricci_zero }

lemma sekuKilling_gChart (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) :
    TruthMines.Results.SmoothExtremalKerrUniqueness.IsKillingField4
      TruthMines.Results.StationaryPrehorizonClosure.timeField
      (gChart S k b) (UChart S k b) := by
  have h := toLeg_isKillingField4 (X := stationaryVec4) contDiffOn_const
    (isKillingField4_gVecChart S k b)
  have htf : toLegVecField4 stationaryVec4 =
      TruthMines.Results.StationaryPrehorizonClosure.timeField := by
    funext y; ext μ
    change (stationaryVec4 (toLeg4.symm y)) μ = if μ = 0 then 1 else 0
    unfold stationaryVec4; rw [basisVec4_coord_ite]
  exact ⟨htf ▸ h.smooth, htf ▸ h.killing⟩

lemma gChart_apply_eq_bilinForm4 (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool)
    (y : LegVec4) (μ ν : Fin 4) :
    gChart S k b y μ ν =
      bilinForm4 (S.g (chartInv4 k b y))
        (chartInv4 k b (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 μ))
        (chartInv4 k b (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 ν)) := by
  have hbas : ∀ α : Fin 4,
      chartInvVec4 k b (basisVec4 α) =
        chartInv4 k b (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 α) := by
    intro α
    have h1 : toLeg4 (basisVec4 α) =
        TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 α := by
      ext ρ; rw [toLeg4_apply, basisVec4_coord_ite]; rfl
    change chartInv4 k b (toLeg4 (basisVec4 α)) = _
    rw [h1]
  dsimp [gChart, toLegMetric4, gVecChart, pullbackSym2_4]
  rw [jacobianMat4_chartInvVec4]
  have hxy : chartInvVec4 k b (toLeg4.symm y) = chartInv4 k b y := by
    change chartInv4 k b (toLeg4 (toLeg4.symm y)) = chartInv4 k b y
    rw [toLeg4.apply_symm_apply]
  rw [hxy]
  unfold bilinForm4 chartInvMat4
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hbas, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  ring

lemma gChart_zero_zero (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) (y : LegVec4) :
    gChart S k b y 0 0 = S.g (chartInv4 k b y) 0 0 := by
  rw [gChart_apply_eq_bilinForm4, chartInv4_seku_basis0]
  unfold bilinForm4
  simp only [basisVec4_coord_ite, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

lemma gChart_zero_three (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) (y : LegVec4) :
    gChart S k b y 0 3 = signOfBool b * S.g (chartInv4 k b y) 0 k.succ := by
  rw [gChart_apply_eq_bilinForm4, chartInv4_seku_basis0, chartInv4_seku_basis3]
  unfold bilinForm4
  fin_cases k <;>
    simp [PiLp.smul_apply, smul_eq_mul, basisVec4_coord_ite] <;>
    ring

lemma gChart_row0_dot (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool)
    (y wL : LegVec4) :
    (∑ ν : Fin 4, gChart S k b y 0 ν * wL ν) =
      bilinForm4 (S.g (chartInv4 k b y)) (basisVec4 0) (chartInv4 k b wL) := by
  have hwL : wL = ∑ ν : Fin 4, wL ν •
      TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 ν := by
    ext ρ
    fin_cases ρ <;>
      simp [TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4]
  have hinv_sum : ∀ τ : Fin 4,
      chartInv4 k b wL τ =
        ∑ ν : Fin 4, wL ν * chartInv4 k b
          (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 ν) τ := by
    intro τ
    conv_lhs => rw [hwL, map_sum]
    simp [Fin.sum_univ_four]
  simp_rw [gChart_apply_eq_bilinForm4, chartInv4_seku_basis0]
  unfold bilinForm4
  simp_rw [hinv_sum]
  simp only [Fin.sum_univ_four]
  ring

lemma gChart_time_shift_eq (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool)
    {y : LegVec4} (hy : y ∈ UChart S k b) (t : ℝ) :
    gChart S k b (Fin.cases t (fun i : Fin 3 => y i.succ)) = gChart S k b y := by
  have hx : chartInv4 k b y ∈ S.exteriorDomain := (mem_UChart_iff S k b y).mp hy
  have hdiff : Fin.cases t (fun i : Fin 3 => y i.succ) =
      y + (t - y 0) • TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 0 := by
    ext μ
    cases μ using Fin.cases <;>
      simp [TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4]
  ext μ ν
  rw [gChart_apply_eq_bilinForm4, gChart_apply_eq_bilinForm4, hdiff,
      map_add, map_smul, chartInv4_seku_basis0]
  change bilinForm4 (S.g (stationaryFlow4 (t - y 0) (chartInv4 k b y))) _ _ = _
  rw [S.g_exterior_stationaryFlow_eq hx]

lemma xy_chartFwd4_spacetimePoint4 (k : Fin 3) (b : Bool) (x : Vec4) :
    TruthMines.Results.StationaryPrehorizonClosure.xy
      (chartFwd4 k b (spacetimePoint4 0 (spatialProj4 x))) =
    TruthMines.Results.StationaryPrehorizonClosure.xy (chartFwd4 k b x) := by
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h0k : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have hsw_ne0 : ∀ μ : Fin 4, μ ≠ 0 → Equiv.swap k.succ 3 μ ≠ 0 := by
    intro μ hμ h0
    apply hμ
    have := congrArg (Equiv.swap k.succ 3) h0
    simpa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne h0k h03] using this
  have hcoord : ∀ μ : Fin 4, μ ≠ 0 →
      spacetimePoint4 0 (spatialProj4 x) μ = x μ := by
    intro μ hμ
    cases μ using Fin.cases with
    | zero => exact False.elim (hμ rfl)
    | succ i => simp [spacetimePoint4, spatialProj4]
  unfold TruthMines.Results.StationaryPrehorizonClosure.xy
  ext
  · change chartFwdRaw4 k b (toLeg4 (spacetimePoint4 0 (spatialProj4 x))) 1 =
      chartFwdRaw4 k b (toLeg4 x) 1
    simp only [chartFwdRaw4_apply, toLeg4_apply]
    rw [hcoord _ (hsw_ne0 1 h1)]
  · change chartFwdRaw4 k b (toLeg4 (spacetimePoint4 0 (spatialProj4 x))) 2 =
      chartFwdRaw4 k b (toLeg4 x) 2
    simp only [chartFwdRaw4_apply, toLeg4_apply]
    rw [hcoord _ (hsw_ne0 2 h2)]

lemma three_chartFwd4_spacetimePoint4 (k : Fin 3) (b : Bool) (x : Vec4) :
    chartFwd4 k b (spacetimePoint4 0 (spatialProj4 x)) 3 = chartFwd4 k b x 3 := by
  rw [chartFwd4_three_coord, chartFwd4_three_coord]
  simp [spacetimePoint4, spatialProj4]

/-- Explicit `2 × 2` Cramer-rule upgrade of an injective continuous linear endomorphism of `ℝ × ℝ`
to a `ContinuousLinearEquiv`. -/
def cramerEquiv2 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hinj : Function.Injective L) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let u : ℝ × ℝ := L (1, 0)
  let v : ℝ × ℝ := L (0, 1)
  let det2 : ℝ := u.1 * v.2 - v.1 * u.2
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((v.2 / det2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (v.1 / det2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-u.2 / det2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (u.1 / det2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_decomp : ∀ p : ℝ × ℝ,
      L p = (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2) := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul]
    dsimp [u, v]; ext <;> simp
  have hdet : det2 ≠ 0 := by
    intro h0
    have hu_ne : u ≠ (0, 0) := by
      intro hu0
      have h10 : L (1, 0) = L (0, 0) := hu0.trans (map_zero L).symm
      have := congrArg Prod.fst (hinj h10)
      norm_num at this
    have hker1 : L (-v.1, u.1) = (0, 0) := by
      rw [hL_decomp]
      ext
      · dsimp; ring
      · dsimp; linarith [show u.1 * v.2 - v.1 * u.2 = 0 from h0]
    have hker2 : L (-v.2, u.2) = (0, 0) := by
      rw [hL_decomp]
      ext
      · dsimp; linarith [show u.1 * v.2 - v.1 * u.2 = 0 from h0]
      · dsimp; ring
    have hz1 : (-v.1, u.1) = (0, 0) := hinj (hker1.trans (map_zero L).symm)
    have hz2 : (-v.2, u.2) = (0, 0) := hinj (hker2.trans (map_zero L).symm)
    apply hu_ne
    ext
    · exact (Prod.mk.inj hz1).2
    · exact (Prod.mk.inj hz2).2
  have hLinv : ∀ x : ℝ × ℝ,
      Linv x = ((v.2 / det2) * x.1 - (v.1 / det2) * x.2,
        (-u.2 / det2) * x.1 + (u.1 / det2) * x.2) := fun _ => rfl
  exact ContinuousLinearEquiv.equivOfInverse L Linv
    (fun p => by
      rw [hL_decomp p, hLinv]
      ext
      · change (v.2 / det2) * (p.1 * u.1 + p.2 * v.1) -
            (v.1 / det2) * (p.1 * u.2 + p.2 * v.2) = p.1
        field_simp [hdet]; dsimp [det2]; ring
      · change (-u.2 / det2) * (p.1 * u.1 + p.2 * v.1) +
            (u.1 / det2) * (p.1 * u.2 + p.2 * v.2) = p.2
        field_simp [hdet]; dsimp [det2]; ring)
    (fun q => by
      rw [hLinv q, hL_decomp]
      ext
      · change ((v.2 / det2) * q.1 - (v.1 / det2) * q.2) * u.1 +
            ((-u.2 / det2) * q.1 + (u.1 / det2) * q.2) * v.1 = q.1
        field_simp [hdet]; dsimp [det2]; ring
      · change ((v.2 / det2) * q.1 - (v.1 / det2) * q.2) * u.2 +
            ((-u.2 / det2) * q.1 + (u.1 / det2) * q.2) * v.2 = q.2
        field_simp [hdet]; dsimp [det2]; ring)

@[simp] lemma cramerEquiv2_toCLM (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hinj : Function.Injective L) :
    (cramerEquiv2 L hinj : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L :=
  rfl

/-- Master `2`D spatial immersion-to-graph reduction: any smooth `2`-parameter null-orthogonal
immersion `φ : ℝ × ℝ → E` with injective spatial differential at `a₀` produces a
`StationaryPrehorizonClosure.PrehorizonAt` germ at `chartFwd4 k b (0, spatialProj4 (φ a₀))` in
every transverse orientation `(k, b)` where `0 < gChart S k b (...) 0 3`. -/
lemma prehorizonAt_of_null_spatial_immersion2
    (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool)
    {φ : ℝ × ℝ → Vec4} {a₀ : ℝ × ℝ}
    (hp₀_mem : φ a₀ ∈ S.exteriorDomain)
    (htrans : 0 < gChart S k b (chartFwd4 k b (spacetimePoint4 0 (spatialProj4 (φ a₀)))) 0 3)
    (hev : ∀ᶠ a in 𝓝 a₀,
      ContDiffAt ℝ (⊤ : ℕ∞) φ a ∧
      φ a ∈ S.exteriorDomain ∧
      S.g (φ a) 0 0 = 0 ∧
      bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (1, 0)) = 0 ∧
      bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (0, 1)) = 0)
    (hinj_sp : ∀ v : ℝ × ℝ, spatialProj4 (fderiv ℝ φ a₀ v) = 0 → v = 0) :
    TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt
      (gChart S k b) (UChart S k b)
      (chartFwd4 k b (spacetimePoint4 0 (spatialProj4 (φ a₀)))) := by
  let xyCLM : LegVec4 →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2)
  let φL : ℝ × ℝ → LegVec4 := fun a => chartFwd4 k b (φ a)
  let F : ℝ × ℝ → ℝ × ℝ := fun a => xyCLM (φL a)
  let p₀ : Vec4 := φ a₀
  let q₀ : Vec3 := spatialProj4 p₀
  let pL₀ : LegVec4 := chartFwd4 k b (spacetimePoint4 0 q₀)
  have hFa₀ : F a₀ = TruthMines.Results.StationaryPrehorizonClosure.xy pL₀ :=
    (xy_chartFwd4_spacetimePoint4 k b p₀).symm
  have ha₀_now := hev.self_of_nhds
  have hφ_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) φ a₀ := ha₀_now.1
  have hφL_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) φL a₀ :=
    (chartFwd4 k b).contDiff.contDiffAt.comp a₀ hφ_cd₀
  have hF_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) F a₀ :=
    xyCLM.contDiff.contDiffAt.comp a₀ hφL_cd₀
  have horth_at : ∀ {a : ℝ × ℝ},
      bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (1, 0)) = 0 →
      bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (0, 1)) = 0 →
      ∀ v : ℝ × ℝ, bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a v) = 0 := by
    intro a h10 h01 v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    unfold bilinForm4
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin : ∀ μ ν : Fin 4,
        S.g (φ a) μ ν * basisVec4 0 μ *
          (v.1 * fderiv ℝ φ a (1, 0) ν + v.2 * fderiv ℝ φ a (0, 1) ν) =
        v.1 * (S.g (φ a) μ ν * basisVec4 0 μ * fderiv ℝ φ a (1, 0) ν) +
        v.2 * (S.g (φ a) μ ν * basisVec4 0 μ * fderiv ℝ φ a (0, 1) ν) := by
      intro μ ν; ring
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
    change v.1 * bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (1, 0)) +
      v.2 * bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (0, 1)) = 0
    rw [h10, h01]; ring
  have hLF_inj₀ : Function.Injective (fderiv ℝ F a₀) := by
    intro v₁ v₂ hv_eq
    have hv0 : fderiv ℝ F a₀ (v₁ - v₂) = 0 := by rw [map_sub, hv_eq, sub_self]
    let v : ℝ × ℝ := v₁ - v₂
    have hF_fd : fderiv ℝ F a₀ = xyCLM.comp ((chartFwd4 k b).comp (fderiv ℝ φ a₀)) := by
      have h1 := (xyCLM.hasFDerivAt.comp a₀
        ((chartFwd4 k b).hasFDerivAt.comp a₀ (hφ_cd₀.differentiableAt (by simp)).hasFDerivAt)).fderiv
      exact h1
    let w : Vec4 := fderiv ℝ φ a₀ v
    let wL : LegVec4 := chartFwd4 k b w
    have hwL12 : (wL 1, wL 2) = (0, 0) := by
      have happ := congrArg (fun M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => M v) hF_fd
      rw [hv0] at happ
      exact happ.symm
    have hwL1 : wL 1 = 0 := (Prod.mk.inj hwL12).1
    have hwL2 : wL 2 = 0 := (Prod.mk.inj hwL12).2
    have horth_w : bilinForm4 (S.g p₀) (basisVec4 0) w = 0 :=
      horth_at ha₀_now.2.2.2.1 ha₀_now.2.2.2.2 v
    have hdot0 : ∑ ν : Fin 4, gChart S k b (φL a₀) 0 ν * wL ν = 0 := by
      rw [gChart_row0_dot]
      dsimp [φL, wL]
      rw [chartInv4_chartFwd4, chartInv4_chartFwd4]
      exact horth_w
    have hg_eq : gChart S k b (φL a₀) = gChart S k b pL₀ := by
      have hpL_eq : φL a₀ = Fin.cases (φL a₀ 0) (fun i : Fin 3 => pL₀ i.succ) := by
        ext μ
        cases μ using Fin.cases with
        | zero => rfl
        | succ i =>
          fin_cases i
          · exact (congrArg Prod.fst (xy_chartFwd4_spacetimePoint4 k b p₀)).symm
          · exact (congrArg Prod.snd (xy_chartFwd4_spacetimePoint4 k b p₀)).symm
          · exact (three_chartFwd4_spacetimePoint4 k b p₀).symm
      have hpL₀_mem : pL₀ ∈ UChart S k b := by
        rw [mem_UChart_iff, chartInv4_chartFwd4]
        simpa [SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hp₀_mem
      rw [hpL_eq, gChart_time_shift_eq S k b hpL₀_mem]
    rw [hg_eq, Fin.sum_univ_four] at hdot0
    have hg00 : gChart S k b pL₀ 0 0 = 0 := by
      rw [← hg_eq, gChart_zero_zero]; dsimp [φL]; rw [chartInv4_chartFwd4]; exact ha₀_now.2.2.1
    rw [hg00, hwL1, hwL2] at hdot0
    have hwL3 : wL 3 = 0 := by nlinarith [htrans, hdot0]
    have hsp_w : spatialProj4 w = 0 := by
      have hw_inv : w = chartInv4 k b wL := (chartInv4_chartFwd4 k b w).symm
      ext i
      change w i.succ = 0
      rw [hw_inv]
      change (if i.succ = k.succ then signOfBool b else 1) * wL (Equiv.swap k.succ 3 i.succ) = 0
      have h0k : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
      have h03 : (0 : Fin 4) ≠ 3 := by decide
      have hne0 : Equiv.swap k.succ 3 i.succ ≠ 0 := by
        intro h0
        have := congrArg (Equiv.swap k.succ 3) h0
        simp [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne h0k h03] at this
      have hval0 : wL (Equiv.swap k.succ 3 i.succ) = 0 := by
        generalize hidx : Equiv.swap k.succ 3 i.succ = idx
        rw [hidx] at hne0
        fin_cases idx
        · exact False.elim (hne0 rfl)
        · exact hwL1
        · exact hwL2
        · exact hwL3
      rw [hval0, mul_zero]
    have hv_zero : v = 0 := hinj_sp v hsp_w
    dsimp [v] at hv_zero
    exact sub_eq_zero.mp hv_zero
  let e_lin₀ := cramerEquiv2 (fderiv ℝ F a₀) hLF_inj₀
  have hfderiv₀ : HasFDerivAt F (e_lin₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a₀ := by
    rw [cramerEquiv2_toCLM]; exact (hF_cd₀.differentiableAt (by simp)).hasFDerivAt
  let detFn : (ℝ × ℝ) → ℝ := fun a =>
    (fderiv ℝ F a (1, 0)).1 * (fderiv ℝ F a (0, 1)).2 -
      (fderiv ℝ F a (0, 1)).1 * (fderiv ℝ F a (1, 0)).2
  have hdetFn_cont : ContinuousAt detFn a₀ := by
    have hfd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F) a₀ :=
      hF_cd₀.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
    have hc10 : ContinuousAt (fun a => fderiv ℝ F a (1, 0)) a₀ :=
      (hfd_cd.clm_apply contDiffAt_const).continuousAt
    have hc01 : ContinuousAt (fun a => fderiv ℝ F a (0, 1)) a₀ :=
      (hfd_cd.clm_apply contDiffAt_const).continuousAt
    exact ((hc10.fst.mul hc01.snd).sub (hc01.fst.mul hc10.snd))
  have hdetFn_ne₀ : detFn a₀ ≠ 0 := by
    intro h0
    let u := fderiv ℝ F a₀ (1, 0)
    let v := fderiv ℝ F a₀ (0, 1)
    have hL_dec : ∀ p : ℝ × ℝ,
        fderiv ℝ F a₀ p = (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2) := by
      intro p
      have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hp, map_add, map_smul, map_smul]
      dsimp [u, v]; ext <;> simp
    have hu_ne : u ≠ (0, 0) := by
      intro hu0
      have := congrArg Prod.fst (hLF_inj₀ (hu0.trans (map_zero (fderiv ℝ F a₀)).symm))
      norm_num at this
    have hz1 : (-v.1, u.1) = (0, 0) := by
      apply hLF_inj₀
      rw [hL_dec, show fderiv ℝ F a₀ (0, 0) = (0, 0) from map_zero _]
      ext
      · dsimp; ring
      · dsimp; linarith [show u.1 * v.2 - v.1 * u.2 = 0 from h0]
    have hz2 : (-v.2, u.2) = (0, 0) := by
      apply hLF_inj₀
      rw [hL_dec, show fderiv ℝ F a₀ (0, 0) = (0, 0) from map_zero _]
      ext
      · dsimp; linarith [show u.1 * v.2 - v.1 * u.2 = 0 from h0]
      · dsimp; ring
    exact hu_ne (Prod.ext (Prod.mk.inj hz1).2 (Prod.mk.inj hz2).2)
  let e_loc := hF_cd₀.toOpenPartialHomeomorph F hfderiv₀ (by simp)
  have hcoe : (e_loc : (ℝ × ℝ) → (ℝ × ℝ)) = F :=
    hF_cd₀.toOpenPartialHomeomorph_coe hfderiv₀ (by simp)
  have ha₀_src : a₀ ∈ e_loc.source :=
    hF_cd₀.mem_toOpenPartialHomeomorph_source hfderiv₀ (by simp)
  have hFa₀_tgt : F a₀ ∈ e_loc.target :=
    hF_cd₀.image_mem_toOpenPartialHomeomorph_target hfderiv₀ (by simp)
  have hsymm_a₀ : e_loc.symm (F a₀) = a₀ := by
    have := e_loc.left_inv ha₀_src
    rwa [hcoe] at this
  let h : (ℝ × ℝ) → ℝ := fun y => φL (e_loc.symm y) 3
  refine ⟨h, ?_, ?_⟩
  · rw [← hFa₀]
    dsimp [h]
    rw [hsymm_a₀]
    exact (three_chartFwd4_spacetimePoint4 k b p₀).symm
  · have hcont_symm₀ : ContinuousAt e_loc.symm (TruthMines.Results.StationaryPrehorizonClosure.xy pL₀) := by
      rw [← hFa₀]; exact e_loc.continuousAt_symm hFa₀_tgt
    have hev_a : ∀ᶠ a in 𝓝 a₀,
        ContDiffAt ℝ (⊤ : ℕ∞) φ a ∧
        φ a ∈ S.exteriorDomain ∧
        S.g (φ a) 0 0 = 0 ∧
        bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (1, 0)) = 0 ∧
        bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (0, 1)) = 0 ∧
        detFn a ≠ 0 := by
      filter_upwards [hev, hdetFn_cont.eventually_ne hdetFn_ne₀] with a h1 h2
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2⟩
    have htgt_nhds : e_loc.target ∈ 𝓝 (TruthMines.Results.StationaryPrehorizonClosure.xy pL₀) := by
      rw [← hFa₀]; exact e_loc.open_target.mem_nhds hFa₀_tgt
    have hev_pull : ∀ᶠ y in 𝓝 (TruthMines.Results.StationaryPrehorizonClosure.xy pL₀),
        ContDiffAt ℝ (⊤ : ℕ∞) φ (e_loc.symm y) ∧
        φ (e_loc.symm y) ∈ S.exteriorDomain ∧
        S.g (φ (e_loc.symm y)) 0 0 = 0 ∧
        bilinForm4 (S.g (φ (e_loc.symm y))) (basisVec4 0) (fderiv ℝ φ (e_loc.symm y) (1, 0)) = 0 ∧
        bilinForm4 (S.g (φ (e_loc.symm y))) (basisVec4 0) (fderiv ℝ φ (e_loc.symm y) (0, 1)) = 0 ∧
        detFn (e_loc.symm y) ≠ 0 := by
      have hlim : Tendsto e_loc.symm
          (𝓝 (TruthMines.Results.StationaryPrehorizonClosure.xy pL₀)) (𝓝 a₀) := by
        have h1 := hcont_symm₀.tendsto
        have hval : e_loc.symm (TruthMines.Results.StationaryPrehorizonClosure.xy pL₀) = a₀ := by
          rw [← hFa₀]; exact hsymm_a₀
        rwa [hval] at h1
      exact hlim.eventually hev_a
    filter_upwards [htgt_nhds, hev_pull] with y hy_tgt hy_a
    let z : ℝ × ℝ := e_loc.symm y
    have hFz : F z = y := by rw [← hcoe]; exact e_loc.right_inv hy_tgt
    have hφ_cd_z : ContDiffAt ℝ (⊤ : ℕ∞) φ z := hy_a.1
    have hF_cd_z : ContDiffAt ℝ (⊤ : ℕ∞) F z :=
      xyCLM.contDiff.contDiffAt.comp z ((chartFwd4 k b).contDiff.contDiffAt.comp z hφ_cd_z)
    have hLF_inj_z : Function.Injective (fderiv ℝ F z) := by
      intro v₁ v₂ hv_eq
      have hv0 : fderiv ℝ F z (v₁ - v₂) = 0 := by rw [map_sub, hv_eq, sub_self]
      let p : ℝ × ℝ := v₁ - v₂
      let u := fderiv ℝ F z (1, 0)
      let v := fderiv ℝ F z (0, 1)
      have hp_dec : fderiv ℝ F z p = (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2) := by
        have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hp, map_add, map_smul, map_smul]
        dsimp [u, v]; ext <;> simp
      rw [hp_dec] at hv0
      have h1 : p.1 * u.1 + p.2 * v.1 = 0 := (Prod.mk.inj hv0).1
      have h2 : p.1 * u.2 + p.2 * v.2 = 0 := (Prod.mk.inj hv0).2
      have hd_ne : u.1 * v.2 - v.1 * u.2 ≠ 0 := hy_a.2.2.2.2.2
      have hp1 : p.1 = 0 := by
        have : p.1 * (u.1 * v.2 - v.1 * u.2) = 0 := by linear_combination v.2 * h1 - v.1 * h2
        exact (mul_eq_zero.mp this).resolve_right hd_ne
      have hp2 : p.2 = 0 := by
        have : p.2 * (u.1 * v.2 - v.1 * u.2) = 0 := by linear_combination u.1 * h2 - u.2 * h1
        exact (mul_eq_zero.mp this).resolve_right hd_ne
      exact sub_eq_zero.mp (Prod.ext hp1 hp2)
    let e_lin_z := cramerEquiv2 (fderiv ℝ F z) hLF_inj_z
    have hfderiv_z : HasFDerivAt F (e_lin_z : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := by
      rw [cramerEquiv2_toCLM]; exact (hF_cd_z.differentiableAt (by simp)).hasFDerivAt
    have hcd_inv_z : ContDiffAt ℝ (⊤ : ℕ∞) (hF_cd_z.localInverse hfderiv_z (by simp)) y := by
      rw [← hFz]; exact hF_cd_z.to_localInverse hfderiv_z (by simp)
    have hstrict_z : HasStrictFDerivAt F (e_lin_z : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z :=
      hF_cd_z.hasStrictFDerivAt' hfderiv_z (by simp)
    have hev_symm_eq : e_loc.symm =ᶠ[𝓝 y] hF_cd_z.localInverse hfderiv_z (by simp) := by
      have hcont_y : ContinuousAt e_loc.symm y := e_loc.continuousAt_symm hy_tgt
      filter_upwards [e_loc.open_target.mem_nhds hy_tgt,
        hcont_y.eventually hstrict_z.eventually_left_inverse] with y' hy'_t hy'_eq
      have hFy' : F (e_loc.symm y') = y' := by rw [← hcoe]; exact e_loc.right_inv hy'_t
      rw [hFy'] at hy'_eq
      exact hy'_eq.symm
    have hsymm_cd_y : ContDiffAt ℝ (⊤ : ℕ∞) e_loc.symm y :=
      hcd_inv_z.congr_of_eventuallyEq hev_symm_eq
    have hφL_symm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y' => φL (e_loc.symm y')) y :=
      (chartFwd4 k b).contDiff.contDiffAt.comp y (hφ_cd_z.comp y hsymm_cd_y)
    have hh_cd_y : ContDiffAt ℝ (⊤ : ℕ∞) h y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff.contDiffAt.comp y
        hφL_symm_cd
    have hgraph_eq_shift :
        TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y =
          Fin.cases (pL₀ 0) (fun i : Fin 3 => φL z i.succ) := by
      have hxy_z : (φL z 1, φL z 2) = y := hFz
      ext μ
      fin_cases μ
      · rfl
      · exact (Prod.mk.inj hxy_z).1.symm
      · exact (Prod.mk.inj hxy_z).2.symm
      · rfl
    have hφLz_mem : φL z ∈ UChart S k b := by
      rw [mem_UChart_iff]; dsimp [φL]; rw [chartInv4_chartFwd4]; exact hy_a.2.1
    have hgraph_mem :
        TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y ∈ UChart S k b := by
      rw [mem_UChart_iff, hgraph_eq_shift]
      have hdiff : Fin.cases (pL₀ 0) (fun i : Fin 3 => φL z i.succ) =
          φL z + (pL₀ 0 - φL z 0) •
            TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 0 := by
        ext μ; cases μ using Fin.cases <;>
          simp [TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4]
      rw [hdiff, map_add, map_smul, chartInv4_seku_basis0]
      dsimp [φL]; rw [chartInv4_chartFwd4]
      change spatialProj4 (stationaryFlow4 (pL₀ 0 - φL z 0) (φ z)) ∈ S.Q
      rw [spatialProj4_stationaryFlow4_e4]
      exact hy_a.2.1
    have hg_graph :
        gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) =
          gChart S k b (φL z) := by
      rw [hgraph_eq_shift, gChart_time_shift_eq S k b hφLz_mem]
    have hg00_y :
        gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 0 = 0 := by
      rw [hg_graph, gChart_zero_zero]; dsimp [φL]; rw [chartInv4_chartFwd4]; exact hy_a.2.2.1
    have hF_right_ev : (fun y' => F (e_loc.symm y')) =ᶠ[𝓝 y] id := by
      filter_upwards [e_loc.open_target.mem_nhds hy_tgt] with y' hy'_t
      rw [← hcoe]; exact e_loc.right_inv hy'_t
    have hxy_fderiv : ∀ w : ℝ × ℝ,
        xyCLM (fderiv ℝ (fun y' => φL (e_loc.symm y')) y w) = w := by
      intro w
      have hcomp_fd := (xyCLM.hasFDerivAt.comp y
        (hφL_symm_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      change (xyCLM.comp (fderiv ℝ (fun y' => φL (e_loc.symm y')) y)) w = w
      rw [← hcomp_fd]
      change fderiv ℝ (fun y' => F (e_loc.symm y')) y w = w
      rw [hF_right_ev.fderiv_eq]; simp
    have h3_fderiv : ∀ w : ℝ × ℝ,
        (fderiv ℝ (fun y' => φL (e_loc.symm y')) y w) 3 = fderiv ℝ h y w := by
      intro w
      let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
      have hcomp_fd := (p3.hasFDerivAt.comp y
        (hφL_symm_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      change (p3.comp (fderiv ℝ (fun y' => φL (e_loc.symm y')) y)) w = fderiv ℝ h y w
      rw [← hcomp_fd]; rfl
    have hrow_orth : ∀ w : ℝ × ℝ,
        ∑ ν : Fin 4, gChart S k b (φL z) 0 ν *
          (fderiv ℝ (fun y' => φL (e_loc.symm y')) y w) ν = 0 := by
      intro w
      rw [gChart_row0_dot]
      have hφ_symm_fd :
          fderiv ℝ (fun y' => φL (e_loc.symm y')) y w =
            chartFwd4 k b (fderiv ℝ φ z (fderiv ℝ e_loc.symm y w)) := by
        have h1 := (((chartFwd4 k b).hasFDerivAt.comp z
          (hφ_cd_z.differentiableAt (by simp)).hasFDerivAt).comp y
          (hsymm_cd_y.differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ ((chartFwd4 k b ∘ φ) ∘ e_loc.symm) y w = _
        rw [h1]; rfl
      have hz_inv : chartInv4 k b (φL z) = φ z := chartInv4_chartFwd4 k b (φ z)
      rw [hz_inv, hφ_symm_fd, chartInv4_chartFwd4]
      exact horth_at hy_a.2.2.2.1 hy_a.2.2.2.2.1 (fderiv ℝ e_loc.symm y w)
    have hsl1 :
        gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 1 +
          gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 3 *
            fderiv ℝ h y (1, 0) = 0 := by
      have hr := hrow_orth (1, 0)
      rw [Fin.sum_univ_four] at hr
      have h1_10 : (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (1, 0)) 1 = 1 :=
        (Prod.mk.inj (hxy_fderiv (1, 0))).1
      have h2_10 : (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (1, 0)) 2 = 0 :=
        (Prod.mk.inj (hxy_fderiv (1, 0))).2
      have h3_10 : (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (1, 0)) 3 = fderiv ℝ h y (1, 0) :=
        h3_fderiv (1, 0)
      have hg00_z : gChart S k b (φL z) 0 0 = 0 := hg_graph ▸ hg00_y
      have hg00_mul :
          gChart S k b (φL z) 0 0 * (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (1, 0)) 0 = 0 := by
        rw [hg00_z, zero_mul]
      have hg01_z :
          gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 1 =
            gChart S k b (φL z) 0 1 := by rw [hg_graph]
      have hg03_z :
          gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 3 =
            gChart S k b (φL z) 0 3 := by rw [hg_graph]
      rw [h1_10, h2_10, h3_10] at hr
      linear_combination hr - hg00_mul + hg01_z + fderiv ℝ h y (1, 0) * hg03_z
    have hsl2 :
        gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 2 +
          gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 3 *
            fderiv ℝ h y (0, 1) = 0 := by
      have hr := hrow_orth (0, 1)
      rw [Fin.sum_univ_four] at hr
      have h1_01 : (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (0, 1)) 1 = 0 :=
        (Prod.mk.inj (hxy_fderiv (0, 1))).1
      have h2_01 : (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (0, 1)) 2 = 1 :=
        (Prod.mk.inj (hxy_fderiv (0, 1))).2
      have h3_01 : (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (0, 1)) 3 = fderiv ℝ h y (0, 1) :=
        h3_fderiv (0, 1)
      have hg00_z : gChart S k b (φL z) 0 0 = 0 := hg_graph ▸ hg00_y
      have hg00_mul :
          gChart S k b (φL z) 0 0 * (fderiv ℝ (fun y' => φL (e_loc.symm y')) y (0, 1)) 0 = 0 := by
        rw [hg00_z, zero_mul]
      have hg02_z :
          gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 2 =
            gChart S k b (φL z) 0 2 := by rw [hg_graph]
      have hg03_z :
          gChart S k b (TruthMines.Results.StationaryPrehorizonClosure.graph pL₀ h y) 0 3 =
            gChart S k b (φL z) 0 3 := by rw [hg_graph]
      rw [h1_01, h2_01, h3_01] at hr
      linear_combination hr - hg00_mul + hg02_z + fderiv ℝ h y (0, 1) * hg03_z
    exact ⟨hh_cd_y, hgraph_mem, hg00_y, hsl1, hsl2⟩

/-! ### 3. Relative Closedness of `prehorizonSpatialSet3`, Maximal `T`-Orbit Generators, and Claim 1 -/

/-- A spatial point `q ∈ S.Q` admits a local stationary prehorizon graph at `(0, q)` in the
transverse orientation `(k, b)`. -/
def HasChartPrehorizon3
    (S : SmoothStationaryVacuumDOC4) (k : Fin 3) (b : Bool) (q : Vec3) : Prop :=
  q ∈ S.Q ∧
  0 < gChart S k b (chartFwd4 k b (spacetimePoint4 0 q)) 0 3 ∧
  TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt
    (gChart S k b) (UChart S k b) (chartFwd4 k b (spacetimePoint4 0 q))

/-- Spatial union `K₀ ⊆ S.Q` of all local stationary Killing prehorizon germs across all six
transverse coordinate orientations `(k, b) ∈ Fin 3 × Bool`. -/
def prehorizonSpatialSet3 (S : SmoothStationaryVacuumDOC4) : Set Vec3 :=
  {q ∈ S.Q | ∃ (k : Fin 3) (b : Bool), HasChartPrehorizon3 S k b q}

lemma hasChartPrehorizon3_g00_zero
    {S : SmoothStationaryVacuumDOC4} {k : Fin 3} {b : Bool} {q : Vec3}
    (h : HasChartPrehorizon3 S k b q) :
    S.g (spacetimePoint4 0 q) 0 0 = 0 := by
  have hnull : gChart S k b (chartFwd4 k b (spacetimePoint4 0 q)) 0 0 = 0 :=
    TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt.null h.2.2
  rwa [gChart_zero_zero, chartInv4_chartFwd4] at hnull

lemma exists_transverse_chart_of_g00_zero
    (S : SmoothStationaryVacuumDOC4) {q : Vec3} (hq : q ∈ S.Q)
    (h00 : S.g (spacetimePoint4 0 q) 0 0 = 0) :
    ∃ (k : Fin 3) (b : Bool),
      0 < gChart S k b (chartFwd4 k b (spacetimePoint4 0 q)) 0 3 := by
  let x₀ : Vec4 := spacetimePoint4 0 q
  have hx₀ : x₀ ∈ S.exteriorDomain := by
    change spatialProj4 x₀ ∈ S.Q; dsimp [x₀]; rwa [spatialProj4_spacetimePoint4_e4]
  have hdet_neg := (S.vacuum.lorentzian x₀ hx₀).det_neg
  have hex : ∃ k : Fin 3, S.g x₀ 0 k.succ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hrow0 : ∀ ν : Fin 4, S.g x₀ 0 ν = 0 := by
      intro ν
      cases ν using Fin.cases with
      | zero => exact h00
      | succ i => exact hnot i
    have hdet0 : (S.g x₀).det = 0 := by
      rw [TruthMines.DegenerateErgoregionKillingExtension.det_fin4_expand]
      simp [hrow0]
    linarith
  obtain ⟨k, hk⟩ := hex
  by_cases hpos : 0 < S.g x₀ 0 k.succ
  · refine ⟨k, true, ?_⟩
    rw [gChart_zero_three, chartInv4_chartFwd4]
    simpa [signOfBool, x₀] using hpos
  · have hneg : S.g x₀ 0 k.succ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
    refine ⟨k, false, ?_⟩
    rw [gChart_zero_three, chartInv4_chartFwd4]
    dsimp [signOfBool, x₀]; linarith

lemma contDiffAt_graph_spc (pL : LegVec4) {h : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (TruthMines.Results.StationaryPrehorizonClosure.graph pL h) a := by
  rw [contDiffAt_pi]
  intro μ
  fin_cases μ
  · exact contDiffAt_const
  · exact contDiffAt_fst
  · exact contDiffAt_snd
  · exact hh

lemma fderiv_graph_spc (pL : LegVec4) {h : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h a) (v : ℝ × ℝ) :
    fderiv ℝ (TruthMines.Results.StationaryPrehorizonClosure.graph pL h) a v =
      ![0, v.1, v.2, fderiv ℝ h a v] := by
  have hd_h : DifferentiableAt ℝ h a := hh.differentiableAt (by simp)
  have hd_g : DifferentiableAt ℝ (TruthMines.Results.StationaryPrehorizonClosure.graph pL h) a :=
    (contDiffAt_graph_spc pL hh).differentiableAt (by simp)
  ext μ
  have hproj : (fderiv ℝ (TruthMines.Results.StationaryPrehorizonClosure.graph pL h) a v) μ =
      fderiv ℝ (fun z : ℝ × ℝ =>
        TruthMines.Results.StationaryPrehorizonClosure.graph pL h z μ) a v := by
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ
    have := (pr.hasFDerivAt.comp a hd_g.hasFDerivAt).fderiv
    change (pr.comp (fderiv ℝ (TruthMines.Results.StationaryPrehorizonClosure.graph pL h) a)) v = _
    rw [← this]; rfl
  rw [hproj]
  fin_cases μ
  · change fderiv ℝ (fun _ : ℝ × ℝ => pL 0) a v = 0
    simp
  · change fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) a v = v.1
    rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := a)).fderiv]; rfl
  · change fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) a v = v.2
    rw [(hasFDerivAt_snd (𝕜 := ℝ) (p := a)).fderiv]; rfl
  · change fderiv ℝ h a v = fderiv ℝ h a v; rfl

lemma chart_transfer_prehorizon3
    (S : SmoothStationaryVacuumDOC4) {k₁ k₂ : Fin 3} {b₁ b₂ : Bool} {q : Vec3}
    (h₁ : HasChartPrehorizon3 S k₁ b₁ q)
    (htrans₂ : 0 < gChart S k₂ b₂ (chartFwd4 k₂ b₂ (spacetimePoint4 0 q)) 0 3) :
    HasChartPrehorizon3 S k₂ b₂ q := by
  let pL₁ : LegVec4 := chartFwd4 k₁ b₁ (spacetimePoint4 0 q)
  obtain ⟨h, hh₀, hev⟩ := h₁.2.2
  let a₀ : ℝ × ℝ := TruthMines.Results.StationaryPrehorizonClosure.xy pL₁
  let φ : ℝ × ℝ → Vec4 := fun a =>
    chartInv4 k₁ b₁ (TruthMines.Results.StationaryPrehorizonClosure.graph pL₁ h a)
  have hgraph_a₀ : TruthMines.Results.StationaryPrehorizonClosure.graph pL₁ h a₀ = pL₁ := by
    ext μ; fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact hh₀
  have hφ_a₀ : φ a₀ = spacetimePoint4 0 q := by
    dsimp [φ]; rw [hgraph_a₀, chartInv4_chartFwd4]
  have hsp_φa₀ : spatialProj4 (φ a₀) = q := by rw [hφ_a₀, spatialProj4_spacetimePoint4_e4]
  have hp₀_mem : φ a₀ ∈ S.exteriorDomain := by
    rw [hφ_a₀]; simpa [SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using h₁.1
  refine ⟨h₁.1, htrans₂, ?_⟩
  rw [← hsp_φa₀]
  refine prehorizonAt_of_null_spatial_immersion2 S k₂ b₂ hp₀_mem
    (by rwa [hsp_φa₀]) ?_ ?_
  · filter_upwards [hev] with a ha
    obtain ⟨hh_cd, hgr_mem, hg00, hsl1, hsl2⟩ := ha
    have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ a :=
      (chartInv4 k₁ b₁).contDiff.contDiffAt.comp a (contDiffAt_graph_spc pL₁ hh_cd)
    have hφ_mem : φ a ∈ S.exteriorDomain := (mem_UChart_iff S k₁ b₁ _).mp hgr_mem
    have hφ_g00 : S.g (φ a) 0 0 = 0 := by
      dsimp [φ]; rw [← gChart_zero_zero]; exact hg00
    have hφ_fd : ∀ v : ℝ × ℝ,
        fderiv ℝ φ a v = chartInv4 k₁ b₁ ![0, v.1, v.2, fderiv ℝ h a v] := by
      intro v
      have hc := ((chartInv4 k₁ b₁).hasFDerivAt.comp a
        ((contDiffAt_graph_spc pL₁ hh_cd).differentiableAt (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ (chartInv4 k₁ b₁ ∘
        TruthMines.Results.StationaryPrehorizonClosure.graph pL₁ h) a v = _
      rw [hc, ContinuousLinearMap.comp_apply, fderiv_graph_spc pL₁ hh_cd v]
    have horth10 : bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (1, 0)) = 0 := by
      rw [hφ_fd (1, 0)]
      dsimp [φ]
      rw [← gChart_row0_dot, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one,
        zero_add]
      linarith
    have horth01 : bilinForm4 (S.g (φ a)) (basisVec4 0) (fderiv ℝ φ a (0, 1)) = 0 := by
      rw [hφ_fd (0, 1)]
      dsimp [φ]
      rw [← gChart_row0_dot, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one,
        zero_add]
      linarith
    exact ⟨hφ_cd, hφ_mem, hφ_g00, horth10, horth01⟩
  · intro v hv
    have hh_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) h a₀ := hev.self_of_nhds.1
    have hfd₀ : fderiv ℝ φ a₀ v = chartInv4 k₁ b₁ ![0, v.1, v.2, fderiv ℝ h a₀ v] := by
      have hc := ((chartInv4 k₁ b₁).hasFDerivAt.comp a₀
        ((contDiffAt_graph_spc pL₁ hh_cd₀).differentiableAt (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ (chartInv4 k₁ b₁ ∘
        TruthMines.Results.StationaryPrehorizonClosure.graph pL₁ h) a₀ v = _
      rw [hc, ContinuousLinearMap.comp_apply, fderiv_graph_spc pL₁ hh_cd₀ v]
    have hw0 : (fderiv ℝ φ a₀ v) 0 = 0 := by
      rw [hfd₀, chartInv4_zero_coord]; rfl
    have hw_zero : fderiv ℝ φ a₀ v = 0 := by
      ext μ
      cases μ using Fin.cases with
      | zero => exact hw0
      | succ i =>
        have := congrArg (fun u : Vec3 => u i) hv
        simpa [spatialProj4] using this
    have hvec0 : (![0, v.1, v.2, fderiv ℝ h a₀ v] : LegVec4) = 0 := by
      have := congrArg (chartFwd4 k₁ b₁) (hfd₀.symm.trans hw_zero)
      rwa [chartFwd4_chartInv4, map_zero] at this
    ext
    · simpa using congrFun hvec0 1
    · simpa using congrFun hvec0 2

lemma prehorizonSpatialSet3_closed_in_Q
    (S : SmoothStationaryVacuumDOC4) :
    ∀ q ∈ S.Q, q ∈ closure (prehorizonSpatialSet3 S) → q ∈ prehorizonSpatialSet3 S := by
  intro q_star hq_star hcl
  have hfreq : ∃ᶠ q in 𝓝 q_star, q ∈ prehorizonSpatialSet3 S :=
    mem_closure_iff_frequently.mp hcl
  have hg00_cont : ContinuousAt (fun q : Vec3 => S.g (spacetimePoint4 0 q) 0 0) q_star := by
    have hx_star : spacetimePoint4 0 q_star ∈ S.exteriorDomain := by
      simpa [SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq_star
    have hg_c : ContinuousAt (fun x : Vec4 => S.g x 0 0) (spacetimePoint4 0 q_star) :=
      ((S.vacuum.smooth 0 0).contDiffAt (S.isOpen_exteriorDomain.mem_nhds hx_star)).continuousAt
    exact hg_c.comp (continuous_spacetimePoint4_e4.comp
      (continuous_const.prodMk continuous_id)).continuousAt
  have hg00_zero : S.g (spacetimePoint4 0 q_star) 0 0 = 0 := by
    by_contra hne
    refine (hfreq.mono fun q hq => ?_) (hg00_cont.eventually_ne hne)
    rcases hq.2 with ⟨k, b, hkb⟩
    exact hasChartPrehorizon3_g00_zero hkb
  obtain ⟨k₂, b₂, htrans₂⟩ := exists_transverse_chart_of_g00_zero S hq_star hg00_zero
  have hg03_cont : ContinuousAt
      (fun q : Vec3 => gChart S k₂ b₂ (chartFwd4 k₂ b₂ (spacetimePoint4 0 q)) 0 3) q_star := by
    have hfn : (fun q : Vec3 => gChart S k₂ b₂ (chartFwd4 k₂ b₂ (spacetimePoint4 0 q)) 0 3) =
        fun q : Vec3 => signOfBool b₂ * S.g (spacetimePoint4 0 q) 0 k₂.succ := by
      funext q; rw [gChart_zero_three, chartInv4_chartFwd4]
    rw [hfn]
    have hx_star : spacetimePoint4 0 q_star ∈ S.exteriorDomain := by
      simpa [SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq_star
    have hg_c : ContinuousAt (fun x : Vec4 => S.g x 0 k₂.succ) (spacetimePoint4 0 q_star) :=
      ((S.vacuum.smooth 0 k₂.succ).contDiffAt
        (S.isOpen_exteriorDomain.mem_nhds hx_star)).continuousAt
    exact continuousAt_const.mul (hg_c.comp (continuous_spacetimePoint4_e4.comp
      (continuous_const.prodMk continuous_id)).continuousAt)
  have hev_pos : ∀ᶠ q in 𝓝 q_star,
      0 < gChart S k₂ b₂ (chartFwd4 k₂ b₂ (spacetimePoint4 0 q)) 0 3 :=
    hg03_cont.eventually (lt_mem_nhds htrans₂)
  have hfreq_k₂ : ∃ᶠ q in 𝓝 q_star,
      TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt
        (gChart S k₂ b₂) (UChart S k₂ b₂) (chartFwd4 k₂ b₂ (spacetimePoint4 0 q)) := by
    refine (hfreq.and_eventually hev_pos).mono fun q ⟨hq, hpos_q⟩ => ?_
    rcases hq.2 with ⟨k₁, b₁, h₁⟩
    exact (chart_transfer_prehorizon3 S h₁ hpos_q).2.2
  let pL_star : LegVec4 := chartFwd4 k₂ b₂ (spacetimePoint4 0 q_star)
  have hpL_mem : pL_star ∈ UChart S k₂ b₂ := by
    rw [mem_UChart_iff, chartInv4_chartFwd4]
    simpa [SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq_star
  have hpL_cl : pL_star ∈ closure
      {pL | TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt
        (gChart S k₂ b₂) (UChart S k₂ b₂) pL} := by
    rw [mem_closure_iff_frequently]
    have hmap_cont : Continuous (fun q : Vec3 => chartFwd4 k₂ b₂ (spacetimePoint4 0 q)) :=
      (chartFwd4 k₂ b₂).continuous.comp
        (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id))
    intro hev_compl
    exact hfreq_k₂ (hmap_cont.continuousAt.eventually hev_compl)
  have hpre_star : TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt
      (gChart S k₂ b₂) (UChart S k₂ b₂) pL_star :=
    TruthMines.Results.StationaryPrehorizonClosure.local_prehorizon_closed
      (gChart S k₂ b₂) (UChart S k₂ b₂)
      (sekuVacuum_gChart S k₂ b₂) (sekuKilling_gChart S k₂ b₂)
      pL_star hpL_mem htrans₂ hpL_cl
  exact ⟨hq_star, k₂, b₂, hq_star, htrans₂, hpre_star⟩

/-- Maximal affine-parameter domain `{s ∈ ℝ | 0 < 1 + κ s}` of a stationary orbit with surface
gravity `κ ∈ ℝ` (covering `κ = 0`, `κ > 0`, and `κ < 0` uniformly without case splits). -/
def genInterval (κ : ℝ) : Set ℝ :=
  {s : ℝ | 0 < 1 + κ * s}

/-- Stationary coordinate time `t(s)` along the affinely parameterized stationary null generator
with surface gravity `κ`: `s` when `κ = 0`, and `log(1 + κ s) / κ` when `κ ≠ 0`. -/
def genTime (κ : ℝ) (s : ℝ) : ℝ :=
  if κ = 0 then s else Real.log (1 + κ * s) / κ

lemma isOpen_genInterval (κ : ℝ) : IsOpen (genInterval κ) :=
  isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))

lemma convex_genInterval (κ : ℝ) : Convex ℝ (genInterval κ) := by
  intro x hx y hy a b ha hb hab
  change 0 < 1 + κ * (a * x + b * y)
  have hx' : 0 < 1 + κ * x := hx
  have hy' : 0 < 1 + κ * y := hy
  have hlin : 1 + κ * (a * x + b * y) = a * (1 + κ * x) + b * (1 + κ * y) := by
    calc 1 + κ * (a * x + b * y)
        = (a + b) + κ * (a * x + b * y) := by rw [hab]
      _ = a * (1 + κ * x) + b * (1 + κ * y) := by ring
  rw [hlin]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [zero_mul, zero_add, hb1, one_mul]; exact hy'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx') (mul_nonneg hb hy'.le)

lemma zero_mem_genInterval (κ : ℝ) : (0 : ℝ) ∈ genInterval κ := by
  change 0 < 1 + κ * 0; norm_num

@[simp] lemma genTime_zero (κ : ℝ) : genTime κ 0 = 0 := by
  by_cases h : κ = 0 <;> simp [genTime, h]

lemma hasDerivAt_genTime {κ s : ℝ} (hs : s ∈ genInterval κ) :
    HasDerivAt (genTime κ) ((1 + κ * s)⁻¹) s := by
  have hs_pos : 0 < 1 + κ * s := hs
  by_cases hκ : κ = 0
  · subst hκ
    have hfn : genTime 0 = id := by funext u; simp [genTime]
    rw [hfn]
    simpa using hasDerivAt_id s
  · have hfn : genTime κ = fun u => Real.log (1 + κ * u) / κ := by
      funext u; simp [genTime, hκ]
    rw [hfn]
    have haff : HasDerivAt (fun u : ℝ => 1 + κ * u) κ s := by
      simpa using ((hasDerivAt_id s).const_mul κ).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + κ * u)) (κ / (1 + κ * s)) s :=
      haff.log hs_pos.ne'
    have hdiv := hlog.div_const κ
    convert hdiv using 1
    field_simp [hκ, hs_pos.ne']

lemma contDiffOn_genTime (κ : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (genTime κ) (genInterval κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfn : genTime 0 = id := by funext s; simp [genTime]
    rw [hfn]; exact contDiff_id.contDiffOn
  · have hfn : genTime κ = fun u => Real.log (1 + κ * u) / κ := by
      funext u; simp [genTime, hκ]
    rw [hfn]
    refine ContDiffOn.div_const ?_ κ
    intro s hs
    have hne : 1 + κ * s ≠ 0 := (hs : 0 < 1 + κ * s).ne'
    exact ((Real.contDiffAt_log.mpr hne).comp s
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt).contDiffWithinAt

lemma isMaximalNullGeneratorIn4_genOrbit
    (S : SmoothStationaryVacuumDOC4) {q_star : Vec3} (hq_star : q_star ∈ S.Q)
    (hg00 : S.g (spacetimePoint4 0 q_star) 0 0 = 0)
    {κ : ℝ}
    (hΓ00 : ∀ σ : Fin 4,
      christoffel4 S.g (spacetimePoint4 0 q_star) σ 0 0 = if σ = 0 then κ else 0) :
    IsMaximalNullGeneratorIn4 S.g S.exteriorDomain (genInterval κ)
      (fun s => spacetimePoint4 (genTime κ s) q_star) := by
  let β : ℝ → Vec4 := fun s => spacetimePoint4 (genTime κ s) q_star
  have hβ_eq : β = fun s => spacetimePoint4 0 q_star + genTime κ s • basisVec4 0 := by
    funext s
    rw [← stationaryFlow4, stationaryFlow4_spacetimePoint4_e4, zero_add]
  have hderiv_β : ∀ s ∈ genInterval κ, deriv β s = (1 + κ * s)⁻¹ • basisVec4 0 := by
    intro s hs
    have hhd : HasDerivAt β ((1 + κ * s)⁻¹ • basisVec4 0) s := by
      rw [hβ_eq]
      simpa using ((hasDerivAt_genTime hs).smul_const (basisVec4 0)).const_add
        (spacetimePoint4 0 q_star)
    exact hhd.deriv
  refine
    { isOpen_I := isOpen_genInterval κ
      convex_I := convex_genInterval κ
      zero_mem_I := zero_mem_genInterval κ
      maps_E := fun s _ => by
        simpa [β, SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq_star
      smooth_β := by
        change ContDiffOn ℝ (⊤ : ℕ∞) β (genInterval κ)
        rw [hβ_eq]
        exact contDiffOn_const.add ((contDiffOn_genTime κ).smul contDiffOn_const)
      deriv_zero_ne := by
        rw [hderiv_β 0 (zero_mem_genInterval κ)]
        simp only [mul_zero, add_zero, inv_one, one_smul]
        intro h0
        have := congrArg (fun v : Vec4 => v 0) h0
        simp [basisVec4_coord_ite] at this
      null_tangent := fun s hs => by
        rw [hderiv_β s hs]
        rw [S.g_spacetimePoint4_eq hq_star (genTime κ s)]
        unfold quadForm4 bilinForm4
        simp only [PiLp.smul_apply, smul_eq_mul, basisVec4_coord_ite, Fin.sum_univ_four,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, hg00]
        ring
      geodesic_ode := fun s hs σ => by
        have hOpen := isOpen_genInterval κ
        have hev_d : (fun u => deriv β u σ) =ᶠ[𝓝 s]
            fun u => (1 + κ * u)⁻¹ * (basisVec4 0 σ) := by
          filter_upwards [hOpen.mem_nhds hs] with u hu
          rw [hderiv_β u hu]; simp
        have hs_pos : 0 < 1 + κ * s := hs
        have haff : HasDerivAt (fun u : ℝ => 1 + κ * u) κ s := by
          simpa using ((hasDerivAt_id s).const_mul κ).const_add (1 : ℝ)
        have hinv : HasDerivAt (fun u : ℝ => (1 + κ * u)⁻¹) (-κ / (1 + κ * s) ^ 2) s :=
          haff.inv hs_pos.ne'
        have hhd_lhs : HasDerivAt (fun u : ℝ => (1 + κ * u)⁻¹ * (basisVec4 0 σ))
            ((-κ / (1 + κ * s) ^ 2) * (basisVec4 0 σ)) s :=
          hinv.mul_const (basisVec4 0 σ)
        have hchr_shift : ∀ α ν : Fin 4,
            christoffel4 S.g (β s) σ α ν = christoffel4 S.g (spacetimePoint4 0 q_star) σ α ν := by
          intro α ν
          have hx0 : spacetimePoint4 0 q_star ∈ S.exteriorDomain := by
            simpa [SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq_star
          unfold christoffel4
          have hβs : β s = stationaryFlow4 (genTime κ s) (spacetimePoint4 0 q_star) := by
            dsimp [β]; rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
          rw [hβs, S.g_exterior_stationaryFlow_eq hx0]
          congr 1
          refine Finset.sum_congr rfl fun ρ _ => ?_
          have hp_eq : ∀ (c a b : Fin 4),
              pderiv4 c (fun z => S.g z a b)
                (stationaryFlow4 (genTime κ s) (spacetimePoint4 0 q_star)) =
              pderiv4 c (fun z => S.g z a b) (spacetimePoint4 0 q_star) := by
            intro c a b
            let g_ab : Vec4 → ℝ := fun z => S.g z a b
            have hev_g : (g_ab ∘ stationaryFlow4 (genTime κ s)) =ᶠ[𝓝 (spacetimePoint4 0 q_star)]
                g_ab := by
              filter_upwards [S.isOpen_exteriorDomain.mem_nhds hx0] with z hz
              change S.g (stationaryFlow4 (genTime κ s) z) a b = S.g z a b
              rw [S.g_exterior_stationaryFlow_eq hz]
            change fderiv ℝ g_ab (stationaryFlow4 (genTime κ s) (spacetimePoint4 0 q_star))
                (basisVec4 c) =
              fderiv ℝ g_ab (spacetimePoint4 0 q_star) (basisVec4 c)
            rw [← hev_g.fderiv_eq]
            have hxs : stationaryFlow4 (genTime κ s) (spacetimePoint4 0 q_star) ∈ S.exteriorDomain := by
              rw [← hβs]; simpa [β, SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq_star
            have hdg : DifferentiableAt ℝ g_ab
                (stationaryFlow4 (genTime κ s) (spacetimePoint4 0 q_star)) :=
              (((S.vacuum.smooth a b).contDiffAt (S.isOpen_exteriorDomain.mem_nhds hxs)).of_le
                (by simp)).differentiableAt one_ne_zero
            have hd_fl : HasFDerivAt (stationaryFlow4 (genTime κ s))
                (ContinuousLinearMap.id ℝ Vec4) (spacetimePoint4 0 q_star) :=
              (hasFDerivAt_id _).add_const _
            rw [(hdg.hasFDerivAt.comp (spacetimePoint4 0 q_star) hd_fl).fderiv,
              ContinuousLinearMap.comp_id]
          rw [hp_eq α ν ρ, hp_eq ν α ρ, hp_eq ρ α ν]
        have hrhs : (-∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (β s) σ α ν * deriv β s α * deriv β s ν) =
            (-κ / (1 + κ * s) ^ 2) * (basisVec4 0 σ) := by
          simp_rw [hchr_shift, hderiv_β s hs, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_ite]
          simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
            add_zero, hΓ00 σ]
          by_cases hσ : σ = 0
          · subst hσ; simp only [↓reduceIte]; field_simp [hs_pos.ne']; ring
          · simp [hσ]
        rw [hrhs]
        exact hhd_lhs.congr_of_eventuallyEq hev_d
      no_frontier_limit_in_E := fun s_lim hs_fr => by
        rintro ⟨x_lim, _, hlim⟩
        have hcl_mem : s_lim ∈ closure (genInterval κ) := hs_fr.1
        have hnot_int : s_lim ∉ genInterval κ := by
          rw [← (isOpen_genInterval κ).interior_eq]; exact hs_fr.2
        have hge0 : 0 ≤ 1 + κ * s_lim := by
          have hclosed : IsClosed {u : ℝ | 0 ≤ 1 + κ * u} :=
            isClosed_le continuous_const (continuous_const.add (continuous_const.mul continuous_id))
          exact (closure_minimal (fun u (hu : 0 < 1 + κ * u) => hu.le) hclosed) hcl_mem
        have hle0 : 1 + κ * s_lim ≤ 0 := not_lt.mp hnot_int
        have heq0 : 1 + κ * s_lim = 0 := le_antisymm hle0 hge0
        have hκ_ne : κ ≠ 0 := by
          intro h0; rw [h0, zero_mul, add_zero] at heq0; norm_num at heq0
        have : (nhdsWithin s_lim (genInterval κ)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp hcl_mem
        have ht_lim : Tendsto (genTime κ) (nhdsWithin s_lim (genInterval κ)) (nhds (x_lim 0)) := by
          have := ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous.tendsto x_lim).comp hlim
          exact this
        have hexp_lim : Tendsto (fun u => Real.exp (κ * genTime κ u))
            (nhdsWithin s_lim (genInterval κ)) (nhds (Real.exp (κ * x_lim 0))) :=
          (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ht_lim)
        have hexp_congr : (fun u => Real.exp (κ * genTime κ u)) =ᶠ[nhdsWithin s_lim (genInterval κ)]
            fun u => 1 + κ * u := by
          filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < 1 + κ * u)
          dsimp [genTime]
          simp only [hκ_ne, ↓reduceIte]
          rw [mul_div_cancel₀ _ hκ_ne, Real.exp_log hu]
        have hlin_lim : Tendsto (fun u : ℝ => 1 + κ * u)
            (nhdsWithin s_lim (genInterval κ)) (nhds 0) := by
          rw [← heq0]
          exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto s_lim).mono_left
            nhdsWithin_le_nhds
        have hexp0 : Real.exp (κ * x_lim 0) = 0 :=
          tendsto_nhds_unique (hexp_lim.congr' hexp_congr) hlin_lim
        exact (Real.exp_pos (κ * x_lim 0)).ne' hexp0 }

lemma local_leaf_and_generator_of_hasChartPrehorizon3
    (S : SmoothStationaryVacuumDOC4) {k : Fin 3} {b : Bool} {q_star : Vec3}
    (hpre : HasChartPrehorizon3 S k b q_star) :
    ∃ (V_q : Set Vec3) (ψ : Vec3 → ℝ) (I : Set ℝ) (β : ℝ → Vec4),
      IsOpen V_q ∧ q_star ∈ V_q ∧ V_q ⊆ S.Q ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ V_q ∧
      ψ q_star = 0 ∧
      (∃ i : Fin 3, fderiv ℝ ψ q_star (EuclideanSpace.single i (1 : ℝ)) ≠ 0) ∧
      (∀ q ∈ V_q, ψ q = 0 → q ∈ prehorizonSpatialSet3 S) ∧
      gradNormSq4 S.g (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) = 0 ∧
      IsMaximalNullGeneratorIn4 S.g S.exteriorDomain I β ∧
      β 0 = spacetimePoint4 0 q_star ∧
      dirDeriv4 (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) (deriv β 0) = 0 ∧
      (∀ s ∈ I, spatialProj4 (β s) ∈ prehorizonSpatialSet3 S) := by
  let x_star : Vec4 := spacetimePoint4 0 q_star
  let pL_star : LegVec4 := chartFwd4 k b x_star
  let a_star : ℝ × ℝ := TruthMines.Results.StationaryPrehorizonClosure.xy pL_star
  obtain ⟨h, hh₀, hev⟩ := hpre.2.2
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let B : Set (ℝ × ℝ) := Metric.ball a_star δ
  let xyCLM : LegVec4 →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2)
  let pt0 : Vec3 → Vec4 := fun q => spacetimePoint4 0 q
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) pt0 :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)
  let xy_q : Vec3 → ℝ × ℝ := fun q => xyCLM (chartFwd4 k b (pt0 q))
  have hxy_q_cd : ContDiff ℝ (⊤ : ℕ∞) xy_q :=
    xyCLM.contDiff.comp ((chartFwd4 k b).contDiff.comp hpt0_cd)
  let g03_q : Vec3 → ℝ := fun q => gChart S k b (chartFwd4 k b (pt0 q)) 0 3
  have hg03_cont_Q : ContinuousOn g03_q S.Q := by
    have hfn : g03_q = fun q => signOfBool b * S.g (pt0 q) 0 k.succ := by
      funext q; dsimp [g03_q]; rw [gChart_zero_three, chartInv4_chartFwd4]
    rw [hfn]
    refine continuousOn_const.mul ((S.vacuum.smooth 0 k.succ).continuousOn.comp
      hpt0_cd.continuous.continuousOn ?_)
    intro q hq; simpa [pt0, SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq
  let V_q : Set Vec3 := {q ∈ S.Q | xy_q q ∈ B ∧ 0 < g03_q q}
  have hVq_open : IsOpen V_q := by
    have h1 : IsOpen (S.Q ∩ (xy_q ⁻¹' B)) :=
      S.Q_open.inter (Metric.isOpen_ball.preimage hxy_q_cd.continuous)
    have h2 : IsOpen {q ∈ S.Q | 0 < g03_q q} :=
      hg03_cont_Q.isOpen_inter_preimage S.Q_open (isOpen_Ioi)
    have heq : V_q = (S.Q ∩ (xy_q ⁻¹' B)) ∩ {q ∈ S.Q | 0 < g03_q q} := by
      ext q; simp [V_q]
    rw [heq]; exact h1.inter h2
  have hq_star_Vq : q_star ∈ V_q :=
    ⟨hpre.1, Metric.mem_ball_self hδ_pos, hpre.2.1⟩
  have ha_star_dist :
      dist a_star (TruthMines.Results.StationaryPrehorizonClosure.xy
        (chartFwd4 k b (spacetimePoint4 0 q_star))) < δ := by
    change dist a_star a_star < δ
    simpa using hδ_pos
  let ψ : Vec3 → ℝ := fun q => chartFwd4 k b (pt0 q) 3 - h (xy_q q)
  have hh_cdOn_B : ContDiffOn ℝ (⊤ : ℕ∞) h B :=
    fun a ha => (hball (Metric.mem_ball.mp ha)).1.contDiffWithinAt
  have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ V_q := by
    have hp3_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => chartFwd4 k b (pt0 q) 3) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).contDiff.comp
        ((chartFwd4 k b).contDiff.comp hpt0_cd)
    exact hp3_cd.contDiffOn.sub (hh_cdOn_B.comp hxy_q_cd.contDiffOn fun q hq => hq.2.1)
  have hψ_star : ψ q_star = 0 := by
    dsimp [ψ, xy_q, pt0]; change pL_star 3 - h a_star = 0; linarith [hh₀]
  have hψ_deriv_k : fderiv ℝ ψ q_star (EuclideanSpace.single k (1 : ℝ)) = signOfBool b := by
    let ek : Vec3 := EuclideanSpace.single k (1 : ℝ)
    have hpt0_fd : HasFDerivAt (fun q : Vec3 => chartFwd4 k b (pt0 q))
        ((chartFwd4 k b).comp (fderiv ℝ pt0 q_star)) q_star :=
      (chartFwd4 k b).hasFDerivAt.comp q_star (hpt0_cd.differentiable (by simp) q_star).hasFDerivAt
    have hpt0_ek : fderiv ℝ pt0 q_star ek = basisVec4 k.succ := by
      have hlin : ∀ q : Vec3, pt0 q = pt0 q_star +
          (((q 0 - q_star 0) • basisVec4 1 + (q 1 - q_star 1) • basisVec4 2) +
            (q 2 - q_star 2) • basisVec4 3) := by
        intro q; ext μ
        cases μ using Fin.cases with
        | zero => simp [pt0, spacetimePoint4, basisVec4_coord_ite]
        | succ j =>
          change q j = q_star j +
            ((q 0 - q_star 0) * (basisVec4 1) j.succ +
             (q 1 - q_star 1) * (basisVec4 2) j.succ +
             (q 2 - q_star 2) * (basisVec4 3) j.succ)
          fin_cases j <;> simp [basisVec4_coord_ite]
      have hhd_lin : HasFDerivAt pt0
          (((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight (basisVec4 1) +
            (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight (basisVec4 2)) +
            (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight (basisVec4 3))
          q_star := by
        have h0 := (((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
          (x := q_star)).sub_const (q_star 0)).smul_const (basisVec4 1)
        have h1 := (((EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
          (x := q_star)).sub_const (q_star 1)).smul_const (basisVec4 2)
        have h2 := (((EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
          (x := q_star)).sub_const (q_star 2)).smul_const (basisVec4 3)
        convert ((h0.add h1).add h2).const_add (pt0 q_star) using 1
        funext q
        exact hlin q
      rw [hhd_lin.fderiv]
      have hek_coord : ∀ i : Fin 3, ek i = if i = k then 1 else 0 := by
        intro i; change (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i = _; simp [Pi.single_apply]
      ext μ
      change (ek 0 * (basisVec4 1) μ + ek 1 * (basisVec4 2) μ + ek 2 * (basisVec4 3) μ) =
        (basisVec4 k.succ) μ
      fin_cases k <;> simp [hek_coord]
    have hfwd_ek : chartFwd4 k b (basisVec4 k.succ) =
        signOfBool b • TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 3 := by
      ext μ
      change (if μ = 3 then signOfBool b else 1) *
          (basisVec4 k.succ) (Equiv.swap k.succ 3 μ) =
        signOfBool b * (if μ = 3 then 1 else 0)
      rw [basisVec4_coord_ite]
      by_cases hμ : μ = 3
      · subst hμ; simp [Equiv.swap_apply_right]
      · have hsw : Equiv.swap k.succ 3 μ ≠ k.succ := by
          intro hk
          apply hμ
          have := congrArg (Equiv.swap k.succ 3) hk
          simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using this
        simp [hμ, hsw]
    have h3_hd : HasFDerivAt (fun q : Vec3 => chartFwd4 k b (pt0 q) 3)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp
          ((chartFwd4 k b).comp (fderiv ℝ pt0 q_star))) q_star :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt.comp q_star hpt0_fd
    have hh_hd : HasFDerivAt (fun q : Vec3 => h (xy_q q))
        ((fderiv ℝ h a_star).comp (xyCLM.comp ((chartFwd4 k b).comp (fderiv ℝ pt0 q_star))))
        q_star :=
      ((hball ha_star_dist).1.differentiableAt (by simp)).hasFDerivAt.comp
        q_star (xyCLM.hasFDerivAt.comp q_star hpt0_fd)
    have hψ_hd : HasFDerivAt ψ
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp
          ((chartFwd4 k b).comp (fderiv ℝ pt0 q_star))) -
        ((fderiv ℝ h a_star).comp (xyCLM.comp ((chartFwd4 k b).comp (fderiv ℝ pt0 q_star)))))
        q_star := h3_hd.sub hh_hd
    rw [hψ_hd.fderiv]
    change (chartFwd4 k b (fderiv ℝ pt0 q_star ek)) 3 -
      fderiv ℝ h a_star (xyCLM (chartFwd4 k b (fderiv ℝ pt0 q_star ek))) = signOfBool b
    rw [hpt0_ek, hfwd_ek]
    have hxy0 : xyCLM (signOfBool b •
        TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 3) = (0, 0) := by
      ext <;> simp [xyCLM, TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4]
    rw [hxy0, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, sub_zero]
    simp [TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4]
  have hzero_in_K₀ : ∀ q ∈ V_q, ψ q = 0 → q ∈ prehorizonSpatialSet3 S := by
    intro q hq hψq
    refine ⟨hq.1, k, b, hq.1, hq.2.2, h, ?_, ?_⟩
    · change h (xy_q q) = chartFwd4 k b (pt0 q) 3
      dsimp [ψ] at hψq; linarith
    · have ha_q : TruthMines.Results.StationaryPrehorizonClosure.xy
          (chartFwd4 k b (pt0 q)) ∈ B := hq.2.1
      filter_upwards [Metric.isOpen_ball.mem_nhds ha_q] with a ha_B
      have hgr_eq : TruthMines.Results.StationaryPrehorizonClosure.graph
          (chartFwd4 k b (pt0 q)) h a =
          TruthMines.Results.StationaryPrehorizonClosure.graph pL_star h a := by
        have h0_eq : chartFwd4 k b (pt0 q) 0 = pL_star 0 := by
          dsimp [pL_star, pt0, x_star]
          rw [chartFwd4_zero_coord, chartFwd4_zero_coord]
          simp [spacetimePoint4]
        ext μ; fin_cases μ <;>
          simp [TruthMines.Results.StationaryPrehorizonClosure.graph,
            TruthMines.Results.SmoothExtremalKerrUniqueness.mkVec4, h0_eq]
      rw [hgr_eq]
      exact hball (Metric.mem_ball.mp ha_B)
  -- Covector proportionality at x_star: S.g x_star 0 ν = c_star * pderiv4 ν (ψ ∘ spatialProj4) x_star
  let Ψ₄ : Vec4 → ℝ := fun x => ψ (spatialProj4 x)
  let c_star : ℝ := gChart S k b pL_star 0 3
  have hc_star_pos : 0 < c_star := hpre.2.1
  have hΨ₄_eq : Ψ₄ =ᶠ[𝓝 x_star]
      fun x => chartFwd4 k b x 3 - h (xyCLM (chartFwd4 k b x)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp [Ψ₄, ψ, xy_q, pt0]
    rw [three_chartFwd4_spacetimePoint4,
      show xyCLM (chartFwd4 k b (spacetimePoint4 0 (spatialProj4 x))) =
        xyCLM (chartFwd4 k b x) from xy_chartFwd4_spacetimePoint4 k b x]
  have hgraph_star : TruthMines.Results.StationaryPrehorizonClosure.graph pL_star h a_star =
      pL_star := by
    ext μ; fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact hh₀
  have hstar_ball := hball ha_star_dist
  rw [hgraph_star] at hstar_ball
  have hpderiv_Ψ₄ : ∀ ν : Fin 4, S.g x_star 0 ν = c_star * pderiv4 ν Ψ₄ x_star := by
    intro ν
    have hhd_Ψ : HasFDerivAt (fun x : Vec4 => chartFwd4 k b x 3 - h (xyCLM (chartFwd4 k b x)))
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp (chartFwd4 k b)) -
          ((fderiv ℝ h a_star).comp (xyCLM.comp (chartFwd4 k b)))) x_star := by
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt.comp
        x_star (chartFwd4 k b).hasFDerivAt
      have h2 := (hstar_ball.1.differentiableAt (by simp)).hasFDerivAt.comp x_star
        (xyCLM.hasFDerivAt.comp x_star (chartFwd4 k b).hasFDerivAt)
      exact h1.sub h2
    have hpd_val : pderiv4 ν Ψ₄ x_star =
        chartFwd4 k b (basisVec4 ν) 3 -
          chartFwd4 k b (basisVec4 ν) 1 * fderiv ℝ h a_star (1, 0) -
          chartFwd4 k b (basisVec4 ν) 2 * fderiv ℝ h a_star (0, 1) := by
      unfold pderiv4
      rw [hΨ₄_eq.fderiv_eq, hhd_Ψ.fderiv]
      let uL := chartFwd4 k b (basisVec4 ν)
      have hu12 : xyCLM uL = uL 1 • ((1 : ℝ), (0 : ℝ)) + uL 2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [xyCLM]
      change uL 3 - fderiv ℝ h a_star (xyCLM uL) =
        uL 3 - uL 1 * fderiv ℝ h a_star (1, 0) - uL 2 * fderiv ℝ h a_star (0, 1)
      rw [hu12, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]; ring
    let uL := chartFwd4 k b (basisVec4 ν)
    have hdot := gChart_row0_dot S k b pL_star uL
    dsimp [pL_star, uL] at hdot
    rw [chartInv4_chartFwd4, chartInv4_chartFwd4] at hdot
    have hbilin_ν : bilinForm4 (S.g x_star) (basisVec4 0) (basisVec4 ν) = S.g x_star 0 ν := by
      unfold bilinForm4
      simp [basisVec4_coord_ite]
    rw [hbilin_ν, Fin.sum_univ_four] at hdot
    rw [hpd_val]
    dsimp [c_star]
    linear_combination -hdot + (uL 0) * hstar_ball.2.2.1 +
      (uL 1) * hstar_ball.2.2.2.1 + (uL 2) * hstar_ball.2.2.2.2
  -- dX proportionality at x_star: pderiv4 ν (S.g · 0 0) x_star = a3 * pderiv4 ν Ψ₄ x_star
  have hx_star_mem : x_star ∈ S.exteriorDomain := by
    simpa [x_star, SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hpre.1
  let X_chart : LegVec4 → ℝ := fun y => gChart S k b y 0 0
  have hX_chart_cd : ContDiffAt ℝ (⊤ : ℕ∞) X_chart pL_star := by
    have hfn : X_chart = fun y => S.g (chartInv4 k b y) 0 0 := by
      funext y; exact gChart_zero_zero S k b y
    rw [hfn]
    refine ((S.vacuum.smooth 0 0).contDiffAt (S.isOpen_exteriorDomain.mem_nhds ?_)).comp
      pL_star (chartInv4 k b).contDiff.contDiffAt
    dsimp [pL_star]; rw [chartInv4_chartFwd4]; exact hx_star_mem
  have hX_chart_e0 : fderiv ℝ X_chart pL_star
      (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 0) = 0 := by
    have hp : chartInv4 k b pL_star = x_star := chartInv4_chartFwd4 k b x_star
    have hx_inv_mem : chartInv4 k b pL_star ∈ S.exteriorDomain := hp.symm ▸ hx_star_mem
    have hcomp := ((S.vacuum.smooth 0 0).contDiffAt
      (S.isOpen_exteriorDomain.mem_nhds hx_inv_mem)).differentiableAt (by simp)
    have hhd_X : HasFDerivAt X_chart
        ((fderiv ℝ (fun x => S.g x 0 0) (chartInv4 k b pL_star)).comp (chartInv4 k b))
        pL_star := by
      have hfn : X_chart = (fun x => S.g x 0 0) ∘ (chartInv4 k b) := by
        funext y; exact gChart_zero_zero S k b y
      rw [hfn]
      exact hcomp.hasFDerivAt.comp pL_star (chartInv4 k b).hasFDerivAt
    rw [hhd_X.fderiv, ContinuousLinearMap.comp_apply, chartInv4_seku_basis0, hp]
    exact S.pderiv4_zero_metric hx_star_mem 0 0
  have hX_graph_zero : ∀ᶠ a in 𝓝 a_star,
      X_chart (TruthMines.Results.StationaryPrehorizonClosure.graph pL_star h a) = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with a ha
    exact (hball (Metric.mem_ball.mp ha)).2.2.1
  let a3 : ℝ := fderiv ℝ X_chart pL_star
    (TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 3)
  have hX_graph_fd : ∀ v : ℝ × ℝ,
      fderiv ℝ X_chart pL_star ![0, v.1, v.2, fderiv ℝ h a_star v] = 0 := by
    intro v
    have hX_hd_gr : HasFDerivAt X_chart (fderiv ℝ X_chart pL_star)
        (TruthMines.Results.StationaryPrehorizonClosure.graph pL_star h a_star) := by
      rw [hgraph_star]; exact (hX_chart_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hX_hd_gr.comp a_star
      ((contDiffAt_graph_spc pL_star hstar_ball.1).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    have h0 : fderiv ℝ (X_chart ∘
        TruthMines.Results.StationaryPrehorizonClosure.graph pL_star h) a_star v = 0 := by
      have hev0 : (X_chart ∘ TruthMines.Results.StationaryPrehorizonClosure.graph pL_star h) =ᶠ[𝓝 a_star]
          fun _ => 0 := hX_graph_zero
      rw [hev0.fderiv_eq]; simp
    rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_graph_spc pL_star hstar_ball.1 v] at h0
    exact h0
  have hpderiv_X : ∀ ν : Fin 4,
      pderiv4 ν (fun x => S.g x 0 0) x_star = (a3 / c_star) * S.g x_star 0 ν := by
    intro ν
    have hd_X : pderiv4 ν (fun x => S.g x 0 0) x_star =
        fderiv ℝ X_chart pL_star (chartFwd4 k b (basisVec4 ν)) := by
      have hhd : HasFDerivAt (fun x => S.g x 0 0)
          ((fderiv ℝ X_chart pL_star).comp (chartFwd4 k b)) x_star := by
        have hfn : (fun x => S.g x 0 0) = X_chart ∘ (chartFwd4 k b) := by
          funext x
          change S.g x 0 0 = gChart S k b (chartFwd4 k b x) 0 0
          rw [gChart_zero_zero, chartInv4_chartFwd4]
        rw [hfn]
        exact (hX_chart_cd.differentiableAt (by simp)).hasFDerivAt.comp x_star
          (chartFwd4 k b).hasFDerivAt
      unfold pderiv4
      rw [hhd.fderiv, ContinuousLinearMap.comp_apply]
    let uL := chartFwd4 k b (basisVec4 ν)
    have huL_decomp : uL =
        uL 0 • TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 0 +
        uL 1 • (![0, 1, 0, fderiv ℝ h a_star (1, 0)] : LegVec4) +
        uL 2 • (![0, 0, 1, fderiv ℝ h a_star (0, 1)] : LegVec4) +
        (uL 3 - uL 1 * fderiv ℝ h a_star (1, 0) - uL 2 * fderiv ℝ h a_star (0, 1)) •
          TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4 3 := by
      ext μ
      fin_cases μ <;>
        dsimp [TruthMines.Results.SmoothExtremalKerrUniqueness.basisVec4] <;>
        ring
    have hval1 : fderiv ℝ X_chart pL_star (chartFwd4 k b (basisVec4 ν)) =
        a3 * (uL 3 - uL 1 * fderiv ℝ h a_star (1, 0) - uL 2 * fderiv ℝ h a_star (0, 1)) := by
      change fderiv ℝ X_chart pL_star uL = _
      conv_lhs => rw [huL_decomp]
      simp only [map_add, map_smul, smul_eq_mul, hX_chart_e0,
        hX_graph_fd (1, 0), hX_graph_fd (0, 1), mul_zero, zero_add]
      dsimp [a3]; ring
    have hpd_Ψ : uL 3 - uL 1 * fderiv ℝ h a_star (1, 0) - uL 2 * fderiv ℝ h a_star (0, 1) =
        S.g x_star 0 ν / c_star := by
      rw [eq_div_iff hc_star_pos.ne']
      have hdot := gChart_row0_dot S k b pL_star uL
      dsimp [pL_star, uL] at hdot
      rw [chartInv4_chartFwd4, chartInv4_chartFwd4] at hdot
      have hbilin_ν : bilinForm4 (S.g x_star) (basisVec4 0) (basisVec4 ν) = S.g x_star 0 ν := by
        unfold bilinForm4; simp [basisVec4_coord_ite]
      rw [hbilin_ν, Fin.sum_univ_four] at hdot
      dsimp [c_star]
      linear_combination hdot - (uL 0) * hstar_ball.2.2.1 -
        (uL 1) * hstar_ball.2.2.2.1 - (uL 2) * hstar_ball.2.2.2.2
    rw [hd_X, hval1, hpd_Ψ]
    ring
  have hlor_star := S.vacuum.lorentzian x_star hx_star_mem
  have hug_star : IsUnit (S.g x_star).det := isUnit_iff_ne_zero.mpr hlor_star.det_neg.ne
  have hginv_row0 : ∀ σ : Fin 4,
      (∑ ρ : Fin 4, (S.g x_star)⁻¹ σ ρ * S.g x_star 0 ρ) = if σ = 0 then 1 else 0 := by
    intro σ
    have hsym : ∀ ρ : Fin 4, S.g x_star 0 ρ = S.g x_star ρ 0 := fun ρ =>
      (by simpa [Matrix.transpose_apply] using congrFun (congrFun hlor_star.isSymm 0) ρ :
        S.g x_star ρ 0 = S.g x_star 0 ρ).symm
    simp_rw [hsym]
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul (S.g x_star) hug_star) σ) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hg00_star : S.g x_star 0 0 = 0 := hasChartPrehorizon3_g00_zero hpre
  have hgrad_Ψ₄ : gradNormSq4 S.g Ψ₄ x_star = 0 := by
    have hpd_inv : ∀ μ : Fin 4, pderiv4 μ Ψ₄ x_star = S.g x_star 0 μ / c_star := by
      intro μ; rw [eq_div_iff hc_star_pos.ne', mul_comm, ← hpderiv_Ψ₄]
    unfold gradNormSq4
    simp_rw [hpd_inv]
    calc ∑ μ : Fin 4, ∑ ν : Fin 4,
          (S.g x_star)⁻¹ μ ν * (S.g x_star 0 μ / c_star) * (S.g x_star 0 ν / c_star)
        = (c_star⁻¹ ^ 2) * ∑ μ : Fin 4, S.g x_star 0 μ *
            (∑ ν : Fin 4, (S.g x_star)⁻¹ μ ν * S.g x_star 0 ν) := by
          simp only [div_eq_mul_inv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      _ = (c_star⁻¹ ^ 2) * S.g x_star 0 0 := by simp_rw [hginv_row0]; simp
      _ = 0 := by rw [hg00_star, mul_zero]
  let κ : ℝ := -a3 / (2 * c_star)
  have hΓ00 : ∀ σ : Fin 4,
      christoffel4 S.g x_star σ 0 0 = if σ = 0 then κ else 0 := by
    intro σ
    unfold christoffel4
    have hp0 : ∀ ρ : Fin 4, pderiv4 0 (fun z => S.g z 0 ρ) x_star = 0 :=
      fun ρ => S.pderiv4_zero_metric hx_star_mem 0 ρ
    simp_rw [hp0, zero_add, zero_sub, hpderiv_X]
    have hpull : (1 / 2 : ℝ) * (∑ ρ : Fin 4, (S.g x_star)⁻¹ σ ρ * (-(a3 / c_star * S.g x_star 0 ρ))) =
        κ * (∑ ρ : Fin 4, (S.g x_star)⁻¹ σ ρ * S.g x_star 0 ρ) := by
      dsimp [κ]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hpull, hginv_row0]
    by_cases hσ : σ = 0 <;> simp [hσ]
  let β : ℝ → Vec4 := fun s => spacetimePoint4 (genTime κ s) q_star
  have hgen := isMaximalNullGeneratorIn4_genOrbit S hpre.1 hg00_star hΓ00
  have hβ0 : β 0 = x_star := by dsimp [β, x_star]; rw [genTime_zero]
  have hderiv_β0 : deriv β 0 = basisVec4 0 := by
    have hhd : HasDerivAt β ((1 + κ * 0)⁻¹ • basisVec4 0) 0 := by
      have hfn : β = fun s => x_star + genTime κ s • basisVec4 0 := by
        funext s; dsimp [β, x_star]
        rw [← stationaryFlow4, stationaryFlow4_spacetimePoint4_e4, zero_add]
      rw [hfn]
      simpa using ((hasDerivAt_genTime (zero_mem_genInterval κ)).smul_const
        (basisVec4 0)).const_add x_star
    simpa using hhd.deriv
  have hdir0 : dirDeriv4 Ψ₄ x_star (deriv β 0) = 0 := by
    rw [hderiv_β0]
    unfold dirDeriv4
    simp only [basisVec4_coord_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have h0 := hpderiv_Ψ₄ 0
    rw [hg00_star] at h0
    nlinarith [hc_star_pos, h0]
  refine ⟨V_q, ψ, genInterval κ, β, hVq_open, hq_star_Vq, fun q hq => hq.1,
    hψ_cd, hψ_star, ⟨k, hψ_deriv_k.symm ▸ signOfBool_ne_zero b⟩, hzero_in_K₀,
    hgrad_Ψ₄, hgen, hβ0, hdir0, fun s _ => ?_⟩
  dsimp [β]
  rw [spatialProj4_spacetimePoint4_e4]
  exact ⟨hpre.1, k, b, hpre⟩

def complIdx1 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

def complIdx2 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

lemma complIdx_disj (j : Fin 3) :
    j ≠ complIdx1 j ∧ j ≠ complIdx2 j ∧ complIdx1 j ≠ complIdx2 j := by
  fin_cases j <;> decide

lemma exists_prehorizonSpatialSet3_of_immersion
    {S : SmoothStationaryVacuumDOC4} {W : Set Vec3} {f : Vec3 → Vec4}
    (hP : IsLocalStationaryKillingPrehorizon4 S W f) :
    (prehorizonSpatialSet3 S).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hP.W_nonempty
  let p₀ : Vec4 := f u₀
  have hp₀_mem : p₀ ∈ S.exteriorDomain := hP.f_maps hu₀
  let q₀ : Vec3 := spatialProj4 p₀
  have hq₀ : q₀ ∈ S.Q := hp₀_mem
  have hg00_p₀ : S.g p₀ 0 0 = 0 := by
    have := hP.stationary_null u₀ hu₀
    rwa [S.killingNorm_stationary_eq_g00] at this
  have hg00_q₀ : S.g (spacetimePoint4 0 q₀) 0 0 = 0 := by
    have hp₀_eq : p₀ = spacetimePoint4 (p₀ 0) q₀ := (spacetimePoint4_spatialProj4_e4 p₀).symm
    rw [← S.g_spacetimePoint4_eq hq₀ (p₀ 0), ← hp₀_eq]
    exact hg00_p₀
  obtain ⟨k, b, htrans⟩ := exists_transverse_chart_of_g00_zero S hq₀ hg00_q₀
  let L : Vec3 →L[ℝ] Vec4 := fderiv ℝ f u₀
  have hL_inj : Function.Injective L := hP.f_immersion u₀ hu₀
  obtain ⟨v₀, hv₀⟩ := LinearMap.mem_range.mp (hP.stationary_tangent u₀ hu₀)
  change L v₀ = basisVec4 0 at hv₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv₀
    have := congrArg (fun z : Vec4 => z 0) hv₀.symm
    simp [basisVec4_coord_ite] at this
  have hex_j : ∃ j : Fin 3, v₀ j ≠ 0 := by
    by_contra hnot; push Not at hnot; apply hv₀_ne; ext j; exact hnot j
  obtain ⟨j, hj_ne⟩ := hex_j
  let j₁ : Fin 3 := complIdx1 j
  let j₂ : Fin 3 := complIdx2 j
  have hj_disj : j ≠ j₁ ∧ j ≠ j₂ ∧ j₁ ≠ j₂ := complIdx_disj j
  let v₁ : Vec3 := EuclideanSpace.single j₁ (1 : ℝ)
  let v₂ : Vec3 := EuclideanSpace.single j₂ (1 : ℝ)
  let slice : ℝ × ℝ → Vec3 := fun a => u₀ + a.1 • v₁ + a.2 • v₂
  have hslice_cd : ContDiff ℝ (⊤ : ℕ∞) slice :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  let φ : ℝ × ℝ → Vec4 := fun a => f (slice a)
  have hslice0 : slice (0, 0) = u₀ := by simp [slice]
  have hφ0 : φ (0, 0) = p₀ := by simp [φ, hslice0, p₀]
  have horth_f : ∀ u ∈ W, ∀ w : Vec3,
      bilinForm4 (S.g (f u)) (basisVec4 0) (fderiv ℝ f u w) = 0 := by
    intro u hu w
    obtain ⟨n_u, hn_range, hn_ne, hn_orth⟩ := hP.induced_metric_degenerate u hu
    have hT_range : basisVec4 0 ∈ LinearMap.range (fderiv ℝ f u).toLinearMap :=
      hP.stationary_tangent u hu
    have hT_ne : (basisVec4 0 : Vec4) ≠ 0 := by
      intro h0; have := congrArg (fun z : Vec4 => z 0) h0; simp [basisVec4_coord_ite] at this
    have hT_null : quadForm4 (S.g (f u)) (basisVec4 0) = 0 := hP.stationary_null u hu
    have hn_null : quadForm4 (S.g (f u)) n_u = 0 := hn_orth n_u hn_range
    have hn_T : bilinForm4 (S.g (f u)) n_u (basisVec4 0) = 0 := hn_orth (basisVec4 0) hT_range
    obtain ⟨α, _, hα_eq⟩ := null_collinear_of_orth_null4
      (S.vacuum.lorentzian (f u) (hP.f_maps hu)) hn_ne hn_null hT_ne hT_null hn_T
    rw [hα_eq, bilinForm4_smul_left_qh,
        hn_orth (fderiv ℝ f u w) (LinearMap.mem_range_self _ w), mul_zero]
  have hpre : TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt
      (gChart S k b) (UChart S k b) (chartFwd4 k b (spacetimePoint4 0 q₀)) := by
    have hsp_φ0 : spatialProj4 (φ (0, 0)) = q₀ := by rw [hφ0]
    rw [← hsp_φ0]
    refine prehorizonAt_of_null_spatial_immersion2 S k b (by rwa [hφ0]) (by rwa [hsp_φ0]) ?_ ?_
    · have hev_W : ∀ᶠ a in 𝓝 ((0 : ℝ), (0 : ℝ)), slice a ∈ W :=
        hslice_cd.continuous.continuousAt.eventually (by rw [hslice0]; exact hP.W_open.mem_nhds hu₀)
      filter_upwards [hev_W] with a ha_W
      have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f (slice a) :=
        hP.f_smooth.contDiffAt (hP.W_open.mem_nhds ha_W)
      have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ a := hf_cd.comp a hslice_cd.contDiffAt
      have hφ_fd : ∀ d : ℝ × ℝ,
          fderiv ℝ φ a d = fderiv ℝ f (slice a) (d.1 • v₁ + d.2 • v₂) := by
        intro d
        have hsl_hd : HasFDerivAt slice
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂) a := by
          have h12 : HasFDerivAt (fun x : ℝ × ℝ => x.1 • v₁ + x.2 • v₂)
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
                (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂) a :=
            ((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).smul_const v₁).add
              ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).smul_const v₂)
          have h0 := h12.const_add u₀
          have hfn_sl : (fun x : ℝ × ℝ => u₀ + (x.1 • v₁ + x.2 • v₂)) = slice := by
            funext x; simp [slice, add_assoc]
          rwa [hfn_sl] at h0
        have hcomp_hd : HasFDerivAt φ
            ((fderiv ℝ f (slice a)).comp
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
                (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂)) a :=
          (hf_cd.differentiableAt (by simp)).hasFDerivAt.comp a hsl_hd
        rw [hcomp_hd.fderiv]
        rfl
      have hg00_a : S.g (φ a) 0 0 = 0 := by
        have := hP.stationary_null (slice a) ha_W
        rwa [S.killingNorm_stationary_eq_g00] at this
      exact ⟨hφ_cd, hP.f_maps ha_W, hg00_a,
        (hφ_fd (1, 0)).symm ▸ horth_f (slice a) ha_W _,
        (hφ_fd (0, 1)).symm ▸ horth_f (slice a) ha_W _⟩
    · intro d hd_sp
      have hf_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) f (slice (0, 0)) := by
        rw [hslice0]; exact hP.f_smooth.contDiffAt (hP.W_open.mem_nhds hu₀)
      have hsl_hd₀ : HasFDerivAt slice
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂) (0, 0) := by
        have h12 : HasFDerivAt (fun x : ℝ × ℝ => x.1 • v₁ + x.2 • v₂)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂) (0, 0) :=
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const v₁).add
            ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const v₂)
        have h0 := h12.const_add u₀
        have hfn_sl : (fun x : ℝ × ℝ => u₀ + (x.1 • v₁ + x.2 • v₂)) = slice := by
          funext x; simp [slice, add_assoc]
        rwa [hfn_sl] at h0
      have hfd₀ : fderiv ℝ φ (0, 0) d = L (d.1 • v₁ + d.2 • v₂) := by
        have hcomp_hd : HasFDerivAt φ
            ((fderiv ℝ f (slice (0, 0))).comp
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ +
                (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂)) (0, 0) :=
          (hf_cd₀.differentiableAt (by simp)).hasFDerivAt.comp (0, 0) hsl_hd₀
        rw [hcomp_hd.fderiv]
        change (fderiv ℝ f (slice (0, 0))) (d.1 • v₁ + d.2 • v₂) = L (d.1 • v₁ + d.2 • v₂)
        rw [hslice0]
      let w : Vec3 := d.1 • v₁ + d.2 • v₂
      have hsp_w : spatialProj4 (L w) = 0 := by
        change spatialProj4 (L (d.1 • v₁ + d.2 • v₂)) = 0
        rwa [← hfd₀]
      have hLw : L w = ((L w) 0) • basisVec4 0 := by
        ext μ
        cases μ using Fin.cases with
        | zero => simp [basisVec4_coord_ite]
        | succ i =>
          have hi : (L w) i.succ = 0 := congrArg (fun z : Vec3 => z i) hsp_w
          simp only [PiLp.smul_apply, smul_eq_mul, basisVec4_coord_ite,
            Fin.succ_ne_zero, ↓reduceIte, mul_zero]
          exact hi
      rw [← hv₀, ← map_smul] at hLw
      have hw_eq : w = ((L w) 0) • v₀ := hL_inj hLw
      have hsingle_coord : ∀ (a b' : Fin 3),
          (EuclideanSpace.single a (1 : ℝ) : Vec3) b' = if b' = a then 1 else 0 := by
        intro a b'; change (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b' = _; simp [Pi.single_apply]
      have hc0 : (L w) 0 = 0 := by
        have hcj : (d.1 • v₁ + d.2 • v₂) j = (((L w) 0) • v₀) j :=
          congrArg (fun z : Vec3 => z j) hw_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, hsingle_coord,
          hj_disj.1, hj_disj.2.1, ↓reduceIte, mul_zero, add_zero] at hcj
        exact (mul_eq_zero.mp hcj.symm).resolve_right hj_ne
      rw [hc0, zero_smul] at hw_eq
      have hd1 : d.1 = 0 := by
        have hc1 : (d.1 • v₁ + d.2 • v₂) j₁ = (0 : Vec3) j₁ :=
          congrArg (fun z : Vec3 => z j₁) hw_eq
        simpa [v₁, v₂, hsingle_coord, hj_disj.2.2] using hc1
      have hd2 : d.2 = 0 := by
        have hc2 : (d.1 • v₁ + d.2 • v₂) j₂ = (0 : Vec3) j₂ :=
          congrArg (fun z : Vec3 => z j₂) hw_eq
        simpa [v₁, v₂, hsingle_coord, Ne.symm hj_disj.2.2] using hc2
      exact Prod.ext hd1 hd2
  exact ⟨q₀, hq₀, k, b, hq₀, htrans, hpre⟩

/-- **Proof of Headline Claim 1 (`Claim.no_local_stationary_killing_prehorizon`)**:
No smooth (`C^∞`) four-dimensional globally hyperbolic `O₂(r⁻¹)` asymptotically flat stationary
pure-vacuum domain of outer communications admits a local immersed Killing prehorizon for `T`. -/
public theorem no_local_stationary_killing_prehorizon_thm :
    Claim.no_local_stationary_killing_prehorizon := by
  intro S W f hP
  have hQH : IsClosedInvariantQuasiHorizon3 S (prehorizonSpatialSet3 S) :=
    { K₀_closed_in_Q := prehorizonSpatialSet3_closed_in_Q S
      K₀_nonempty := exists_prehorizonSpatialSet3_of_immersion hP
      K₀_sub_Q := fun _ hq => hq.1
      local_leaf_and_generator := fun _ hq => by
        rcases hq.2 with ⟨k, b, hkb⟩
        exact local_leaf_and_generator_of_hasChartPrehorizon3 S hkb }
  exact S.no_closed_invariant_quasi_horizon hQH

end TruthMines.Results.StationaryKillingPrehorizonExclusion
