/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.BlackHoleUniqueness.IntrinsicVacuumRealization
public import TruthMines.BlackHoleUniqueness.ManifoldKilling
public import TruthMines.DegenerateErgoregionKillingExtension.KerrSchildVacuum4
public import TruthMines.Results.BlackHoleUniqueness.Bridges

/-!
# Kernel-Verified Manifold Vacuum Realization and Schwarzschild Inhabitant

Certifies non-vacuity and specification fidelity of every hypothesis of
`SmoothStationaryVacuumBlackHole4` and `IsStationaryKerrExteriorIsometry4` in
`TruthMines.Results.BlackHoleUniqueness.Statement` directly inside the Lean kernel (zero proof
placeholders):

1. **General 4D Kerr–Schild Manifold `LorentzianMetric` & `IsVacuum` Realization (`M > 0, ∀ a`)**:
   * Bridges `Statement.kerrSchildMetricMat4 M a` on `Vec4 = EuclideanSpace ℝ (Fin 4)` to
     `DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M (-a)` on `Fin 4 → ℝ` via
     `EuclideanSpace.equiv (Fin 4) ℝ`, transferring `Ric(g) = 0` and lifting via
     `coordinateVacuum_iff_intrinsicVacuum` to an intrinsic `LorentzianMetric 𝓘(ℝ, Vec4) U`
     satisfying `g.IsVacuum` on every open domain `U ⊆ {x ∈ ℝ⁴ | 0 < kerrSchildRadius a x}`.
2. **Complete `SmoothStationaryVacuumBlackHole4` + `IsStationaryKerrExteriorIsometry4` Inhabitant**:
   * On the connected 4-manifold collar `U = schwarzschildOpen4 M = {x ∈ ℝ⁴ | M < ‖spatialProj4 x‖}`
     (`M > 0`, `a = 0`), constructs the intrinsic vacuum Lorentzian metric `schwarzschildMetric M`,
     future time orientation `schwarzschildTimeOrientation M`, stationary Killing vector field
     `schwarzschildKillingT M`, stationary isometric flow `schwarzschildFlow M`, `O_3(r⁻¹)`
     asymptotically flat outer end `M_ext = {p ∈ U | 2 M < r(p)}`, exact causal identifications
     `⟨⟨M_ext⟩⟩ = {p ∈ U | 2 M < r(p)}` and `ℰ⁺ = {p ∈ U | r(p) = 2 M}`, Bernal–Sánchez Cauchy
     temporal function `τ(p) = p₀ - 2 M log(r(p) - 2 M)` on `⟨⟨M_ext⟩⟩`, `I⁺`-regular slice
     `𝒮 = {p ∈ U | p₀ = 0 ∧ 2 M < r(p)}` with explicit affine horizon null generators, and global
     `Φ_T`-equivariant time-orientation-preserving Kerr exterior isometry onto
     `kerrExteriorDomain4 M 0`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Function Set TopologicalSpace
open TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Manifold Topology

namespace TruthMines.Results.BlackHoleUniqueness

/-! ## 1. General Kerr–Schild Manifold `LorentzianMetric` + `IsVacuum` Bridge (`M > 0, ∀ a`) -/

/-- Continuous linear equivalence `Vec4 ≃L[ℝ] (Fin 4 → ℝ)`. -/
def vec4EquivPi : Vec4 ≃L[ℝ] (Fin 4 → ℝ) :=
  EuclideanSpace.equiv (Fin 4) ℝ

/-- Continuous linear equivalence `Vec3 ≃L[ℝ] (Fin 3 → ℝ)`. -/
def vec3EquivPi : Vec3 ≃L[ℝ] (Fin 3 → ℝ) :=
  EuclideanSpace.equiv (Fin 3) ℝ

theorem vec4EquivPi_apply (x : Vec4) (μ : Fin 4) : vec4EquivPi x μ = x μ := rfl

theorem vec4EquivPi_basisVec4 (μ : Fin 4) :
    vec4EquivPi (basisVec4 μ) =
      TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ := by
  ext ν
  simp [vec4EquivPi_apply, basisVec4_apply,
    TruthMines.DegenerateErgoregionKillingExtension.basisVec4]

/-- Exact agreement between `Statement.kerrSchildRadiusSq` and
`DegenerateErgoregionKillingExtension.kerrSchildRadiusSq4 (-a_spin)`. -/
theorem kerrSchildRadiusSq_eq_legacy_neg (a_spin : ℝ) (x : Vec4) :
    kerrSchildRadiusSq a_spin x =
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRadiusSq4 (-a_spin)
        (vec4EquivPi x) := by
  unfold kerrSchildRadiusSq TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRadiusSq4
  simp only [vec4EquivPi_apply]
  ring_nf

/-- Exact agreement between `Statement.kerrSchildRadius` and
`DegenerateErgoregionKillingExtension.kerrSchildRadius4 (-a_spin)`. -/
theorem kerrSchildRadius_eq_legacy_neg (a_spin : ℝ) (x : Vec4) :
    kerrSchildRadius a_spin x =
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRadius4 (-a_spin)
        (vec4EquivPi x) := by
  unfold kerrSchildRadius TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRadius4
  rw [kerrSchildRadiusSq_eq_legacy_neg]

/-- Exact agreement between `Statement.kerrSchildProfileH` and
`DegenerateErgoregionKillingExtension.kerrSchildProfile4 M_mass (-a_spin)`. -/
theorem kerrSchildProfileH_eq_legacy_neg (M_mass a_spin : ℝ) (x : Vec4) :
    kerrSchildProfileH M_mass a_spin x =
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildProfile4 M_mass (-a_spin)
        (vec4EquivPi x) := by
  unfold kerrSchildProfileH TruthMines.DegenerateErgoregionKillingExtension.kerrSchildProfile4
  rw [kerrSchildRadius_eq_legacy_neg]
  simp only [vec4EquivPi_apply]
  ring_nf

/-- Exact agreement between `Statement.kerrSchildNullCovec4` and
`DegenerateErgoregionKillingExtension.kerrSchildNullCov4 (-a_spin)`. -/
theorem kerrSchildNullCovec4_eq_legacy_neg (a_spin : ℝ) (x : Vec4) (μ : Fin 4) :
    kerrSchildNullCovec4 a_spin x μ =
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildNullCov4 (-a_spin)
        (vec4EquivPi x) μ := by
  (fin_cases μ <;>
    simp [kerrSchildNullCovec4,
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildNullCov4,
      kerrSchildRadius_eq_legacy_neg, vec4EquivPi_apply]);
  all_goals ring

/-- Exact componentwise agreement between `Statement.kerrSchildMetricMat4 M_mass a_spin x` and
`DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin) (vec4EquivPi x)`. -/
theorem kerrSchildMetricMat4_eq_legacy_neg (M_mass a_spin : ℝ) (x : Vec4) (μ ν : Fin 4) :
    kerrSchildMetricMat4 M_mass a_spin x μ ν =
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4
        M_mass (-a_spin) (vec4EquivPi x) μ ν := by
  have hmink : minkowskiMat4 μ ν =
      TruthMines.DegenerateErgoregionKillingExtension.minkowskiMat4 μ ν := by
    fin_cases μ <;> fin_cases ν <;>
      simp [minkowskiMat4, TruthMines.DegenerateErgoregionKillingExtension.minkowskiMat4,
        Matrix.diagonal]
  unfold kerrSchildMetricMat4
    TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4
  simp only [Matrix.of_apply, hmink, kerrSchildProfileH_eq_legacy_neg,
    kerrSchildNullCovec4_eq_legacy_neg]

/-- Every point `x : Vec4` with `0 < kerrSchildRadius a_spin x` maps under `vec4EquivPi` into
`kerrSchildRegDomain4 (-a_spin)`. -/
theorem mem_legacy_regDomain_of_kerrSchildRadius_pos {a_spin : ℝ} {x : Vec4}
    (hr : 0 < kerrSchildRadius a_spin x) :
    vec4EquivPi x ∈
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRegDomain4 (-a_spin) := by
  rw [kerrSchildRadius_eq_legacy_neg] at hr
  unfold TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRadius4 at hr
  have hsq : 0 <
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRadiusSq4 (-a_spin)
        (vec4EquivPi x) := by
    by_contra hle
    push Not at hle
    have hz := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  refine ⟨?_, hsq⟩
  unfold TruthMines.DegenerateErgoregionKillingExtension.kerrSchildDisc4
  set ρ2 : ℝ := (vec4EquivPi x 1) ^ 2 + (vec4EquivPi x 2) ^ 2 +
    (vec4EquivPi x 3) ^ 2 - (-a_spin) ^ 2
  have hnn : 0 ≤ ρ2 ^ 2 + 4 * (-a_spin) ^ 2 * (vec4EquivPi x 3) ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hzero : ρ2 ^ 2 + 4 * (-a_spin) ^ 2 * (vec4EquivPi x 3) ^ 2 = 0 :=
    le_antisymm hle hnn
  have hρ0 : ρ2 = 0 := by
    nlinarith [sq_nonneg ρ2, show 0 ≤ 4 * (-a_spin) ^ 2 * (vec4EquivPi x 3) ^ 2 by positivity]
  unfold TruthMines.DegenerateErgoregionKillingExtension.kerrSchildRadiusSq4 at hsq
  change 0 < (ρ2 + Real.sqrt (ρ2 ^ 2 + 4 * (-a_spin) ^ 2 * (vec4EquivPi x 3) ^ 2)) / 2 at hsq
  rw [hzero, hρ0, Real.sqrt_zero] at hsq
  norm_num at hsq

/-- Symmetric `4 × 4` matrix field `x ↦ Matrix.of (kerrSchildMetricMat4 M_mass a_spin x)`. -/
def kerrSchildSym2Field4 (M_mass a_spin : ℝ) : TruthMines.BlackHoleUniqueness.Sym2Field4 :=
  fun x => Matrix.of (kerrSchildMetricMat4 M_mass a_spin x)

theorem kerrSchildSym2Field4_eq_legacy_comp (M_mass a_spin : ℝ) (x : Vec4) :
    kerrSchildSym2Field4 M_mass a_spin x =
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4
        M_mass (-a_spin) (vec4EquivPi x) := by
  ext μ ν
  exact kerrSchildMetricMat4_eq_legacy_neg M_mass a_spin x μ ν

private theorem pderiv4_comp_vec4EquivPi (μ : Fin 4)
    (f : TruthMines.DegenerateErgoregionKillingExtension.Vec4 → ℝ) (x : Vec4) :
    TruthMines.BlackHoleUniqueness.pderiv4 μ (fun z : Vec4 => f (vec4EquivPi z)) x =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ f (vec4EquivPi x) := by
  unfold TruthMines.BlackHoleUniqueness.pderiv4
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4
  change fderiv ℝ (f ∘ vec4EquivPi) x (basisVec4 μ) =
    fderiv ℝ f (vec4EquivPi x)
      (TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ)
  rw [vec4EquivPi.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, vec4EquivPi_basisVec4]

private theorem christoffel4_kerrSchildSym2Field4 (M_mass a_spin : ℝ) (x : Vec4)
    (σ μ ν : Fin 4) :
    TruthMines.BlackHoleUniqueness.christoffel4 (kerrSchildSym2Field4 M_mass a_spin) x σ μ ν =
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4
        (TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin))
        (vec4EquivPi x) σ μ ν := by
  unfold TruthMines.BlackHoleUniqueness.christoffel4
    TruthMines.DegenerateErgoregionKillingExtension.christoffel4
  simp only [kerrSchildSym2Field4_eq_legacy_comp]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_comp_vec4EquivPi μ (fun y =>
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin) y ν ρ),
    pderiv4_comp_vec4EquivPi ν (fun y =>
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin) y μ ρ),
    pderiv4_comp_vec4EquivPi ρ (fun y =>
      TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin) y μ ν)]

private theorem riemann4_kerrSchildSym2Field4 (M_mass a_spin : ℝ) (x : Vec4)
    (σ ρ μ ν : Fin 4) :
    TruthMines.BlackHoleUniqueness.riemann4 (kerrSchildSym2Field4 M_mass a_spin) x σ ρ μ ν =
      TruthMines.DegenerateErgoregionKillingExtension.riemann4
        (TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin))
        (vec4EquivPi x) σ ρ μ ν := by
  unfold TruthMines.BlackHoleUniqueness.riemann4
    TruthMines.DegenerateErgoregionKillingExtension.riemann4
  simp only [christoffel4_kerrSchildSym2Field4]
  rw [pderiv4_comp_vec4EquivPi μ (fun y =>
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4
        (TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin))
        y σ ν ρ),
    pderiv4_comp_vec4EquivPi ν (fun y =>
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4
        (TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin))
        y σ μ ρ)]

private theorem ricci4_kerrSchildSym2Field4 (M_mass a_spin : ℝ) (x : Vec4)
    (μ ν : Fin 4) :
    TruthMines.BlackHoleUniqueness.ricci4 (kerrSchildSym2Field4 M_mass a_spin) x μ ν =
      TruthMines.DegenerateErgoregionKillingExtension.ricci4
        (TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4 M_mass (-a_spin))
        (vec4EquivPi x) μ ν := by
  unfold TruthMines.BlackHoleUniqueness.ricci4
    TruthMines.DegenerateErgoregionKillingExtension.ricci4
  simp only [riemann4_kerrSchildSym2Field4]

/-- Exact `IsLorentzianMatrix4` certificate for `kerrSchildSym2Field4 M_mass a_spin x` whenever
`0 < M_mass` and `0 < kerrSchildRadius a_spin x`. -/
theorem isLorentzianMatrix4_kerrSchildSym2Field4 {M_mass a_spin : ℝ} {x : Vec4}
    (hM : 0 < M_mass) (hr : 0 < kerrSchildRadius a_spin x) :
    TruthMines.BlackHoleUniqueness.IsLorentzianMatrix4
      (kerrSchildSym2Field4 M_mass a_spin x) := by
  have hreg := mem_legacy_regDomain_of_kerrSchildRadius_pos hr
  refine
    { isSymm := by
        rw [kerrSchildSym2Field4_eq_legacy_comp]
        exact TruthMines.DegenerateErgoregionKillingExtension.isSymm_kerrSchildKerrMetric4
          M_mass (-a_spin) (vec4EquivPi x)
      det_neg := by
        rw [kerrSchildSym2Field4_eq_legacy_comp,
          TruthMines.DegenerateErgoregionKillingExtension.det_kerrSchildKerrMetric4 hreg]
        norm_num
      timelike_exists := ⟨kerrFutureObserver4 M_mass a_spin x,
        kerrFutureObserver4_timelike hM hr⟩
      spacelike3_exists := ⟨basisVec4 1, basisVec4 2, basisVec4 3, ?_⟩ }
  intro c₁ c₂ c₃ hne
  let u : Vec4 := c₁ • basisVec4 1 + c₂ • basisVec4 2 + c₃ • basisVec4 3
  have hu0 : u 0 = 0 := by simp [u, basisVec4_apply]
  have hnorm : ‖spatialProj4 u‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
    rw [spatialProj4_norm_sq]
    simp [u, basisVec4_apply]
  have hpos : 0 < ‖spatialProj4 u‖ ^ 2 := by
    rw [hnorm]
    rcases hne with h1 | h2 | h3
    · have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg c₂, sq_nonneg c₃]
    · have : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg c₁, sq_nonneg c₃]
    · have : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3
      nlinarith [sq_nonneg c₁, sq_nonneg c₂]
  have hcoerc := kerrSchildBilin4_spatial_coercive (M_mass := M_mass) hM hr hu0
  change 0 < kerrSchildBilin4 M_mass a_spin x u u
  linarith

/-- Coordinate Einstein pure-vacuum satisfaction (`Ric(g) = 0`) for `kerrSchildSym2Field4 M_mass a_spin`
on any open domain `U ⊆ {x ∈ ℝ⁴ | 0 < kerrSchildRadius a_spin x}` (`0 < M_mass`). -/
theorem satisfiesEinsteinVacuum4_kerrSchildSym2Field4 {M_mass : ℝ} (hM : 0 < M_mass)
    (a_spin : ℝ) (U : TopologicalSpace.Opens Vec4)
    (hU : (U : Set Vec4) ⊆ {x : Vec4 | 0 < kerrSchildRadius a_spin x}) :
    TruthMines.BlackHoleUniqueness.SatisfiesEinsteinVacuum4
      (kerrSchildSym2Field4 M_mass a_spin) U := by
  have hvac :=
    TruthMines.DegenerateErgoregionKillingExtension.satisfiesEinsteinVacuum4_kerrSchildKerrMetric4
      M_mass (-a_spin)
  refine
    { isOpen_domain := U.isOpen
      smooth := fun μ ν => ?_
      lorentzian := fun x hx => isLorentzianMatrix4_kerrSchildSym2Field4 hM (hU hx)
      ricci_zero := fun x hx μ ν => ?_ }
  · have hcomp : (fun z : Vec4 => kerrSchildSym2Field4 M_mass a_spin z μ ν) =
        (fun w => TruthMines.DegenerateErgoregionKillingExtension.kerrSchildKerrMetric4
          M_mass (-a_spin) w μ ν) ∘ vec4EquivPi :=
      funext fun z => kerrSchildMetricMat4_eq_legacy_neg M_mass a_spin z μ ν
    rw [hcomp]
    exact (hvac.smooth μ ν).comp vec4EquivPi.contDiff.contDiffOn
      (fun x hx => mem_legacy_regDomain_of_kerrSchildRadius_pos (hU hx))
  · rw [ricci4_kerrSchildSym2Field4]
    exact hvac.ricci_zero (vec4EquivPi x)
      (mem_legacy_regDomain_of_kerrSchildRadius_pos (hU hx)) μ ν

/-- Genuine manifold `LorentzianMetric 𝓘(ℝ, Vec4) U` realizing the 4D Kerr–Schild metric for
`0 < M_mass` and arbitrary `a_spin` on any open `U ⊆ {x ∈ ℝ⁴ | 0 < kerrSchildRadius a_spin x}`. -/
def kerrSchildLorentzianMetric {M_mass : ℝ} (hM : 0 < M_mass) (a_spin : ℝ)
    (U : TopologicalSpace.Opens Vec4)
    (hU : (U : Set Vec4) ⊆ {x : Vec4 | 0 < kerrSchildRadius a_spin x}) :
    LorentzianMetric 𝓘(ℝ, Vec4) U :=
  let hv := satisfiesEinsteinVacuum4_kerrSchildSym2Field4 hM a_spin U hU
  TruthMines.BlackHoleUniqueness.ManifoldVacuum.lorentzianOfComponents
    U (kerrSchildSym2Field4 M_mass a_spin) hv.smooth hv.lorentzian

/-- **Kernel-Verified Vacuum Theorem for 4D Kerr–Schild (`M_mass > 0, ∀ a_spin`)**:
`kerrSchildLorentzianMetric hM a_spin U hU` satisfies `TruthMines.Core`'s intrinsic vacuum
Einstein equation `(kerrSchildLorentzianMetric hM a_spin U hU).IsVacuum`. -/
theorem kerrSchildLorentzianMetric_isVacuum {M_mass : ℝ} (hM : 0 < M_mass) (a_spin : ℝ)
    (U : TopologicalSpace.Opens Vec4)
    (hU : (U : Set Vec4) ⊆ {x : Vec4 | 0 < kerrSchildRadius a_spin x}) :
    (kerrSchildLorentzianMetric hM a_spin U hU).IsVacuum := by
  let hv := satisfiesEinsteinVacuum4_kerrSchildSym2Field4 hM a_spin U hU
  exact (TruthMines.BlackHoleUniqueness.ManifoldVacuum.coordinateVacuum_iff_intrinsicVacuum
    U (kerrSchildSym2Field4 M_mass a_spin) hv.smooth hv.lorentzian).mp hv

/-- Exact bilinear evaluation of `kerrSchildLorentzianMetric` on tangent fibres (`TangentSpace = Vec4`). -/
theorem kerrSchildLorentzianMetric_form_eq {M_mass : ℝ} (hM : 0 < M_mass) (a_spin : ℝ)
    (U : TopologicalSpace.Opens Vec4)
    (hU : (U : Set Vec4) ⊆ {x : Vec4 | 0 < kerrSchildRadius a_spin x})
    (p : U) (u v : TangentSpace 𝓘(ℝ, Vec4) p) :
    (kerrSchildLorentzianMetric hM a_spin U hU).form p u v =
      kerrSchildBilin4 M_mass a_spin p.val u v :=
  TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair4_eq_bilinForm4
    (kerrSchildSym2Field4 M_mass a_spin p.val) u v

/-! ## 2. Schwarzschild Collar `U = {r > M}`, Connectedness, Killing Flow, and `O_3(r⁻¹)` End -/

private theorem continuous_coord4 (μ : Fin 4) : Continuous (fun x : Vec4 => x μ) :=
  (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous

private theorem continuous_coord3 (i : Fin 3) : Continuous (fun u : Vec3 => u i) :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous

private theorem continuous_spatialProj4' : Continuous spatialProj4 := by
  have h1 : Continuous (fun x : Vec4 => fun i : Fin 3 => x i.succ) :=
    continuous_pi fun i => continuous_coord4 i.succ
  exact vec3EquivPi.symm.continuous.comp h1

private theorem continuous_spacetimePoint4 :
    Continuous (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × Vec3 => (Fin.cases p.1 (fun i : Fin 3 => p.2 i) : Fin 4 → ℝ)) := by
    refine continuous_pi fun μ => ?_
    fin_cases μ
    · exact continuous_fst
    · exact (continuous_coord3 0).comp continuous_snd
    · exact (continuous_coord3 1).comp continuous_snd
    · exact (continuous_coord3 2).comp continuous_snd
  exact vec4EquivPi.symm.continuous.comp h1

private theorem contDiff_coord4' (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => x μ) :=
  (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff

private theorem contDiff_spatialProj4 : ContDiff ℝ (⊤ : ℕ∞) spatialProj4 := by
  let L : Vec4 →ₗ[ℝ] Vec3 :=
    { toFun := spatialProj4
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  exact L.toContinuousLinearMap.contDiff

/-- Open 4-manifold domain `U_M = {x ∈ ℝ⁴ | M < ‖spatialProj4 x‖}` for the ingoing Kerr–Schild
Schwarzschild collar (`r > M > 0`, containing both `ℰ⁺ = {r = 2 M}` and `DOC = {r > 2 M}`). -/
def schwarzschildOpen4 (M_mass : ℝ) : TopologicalSpace.Opens Vec4 :=
  ⟨outerEndCylinder4 M_mass, isOpen_outerEndCylinder4 M_mass⟩

theorem schwarzschildOpen4_sub_posRadius {M_mass : ℝ} (hM : 0 < M_mass) :
    (schwarzschildOpen4 M_mass : Set Vec4) ⊆ {x : Vec4 | 0 < kerrSchildRadius 0 x} := by
  intro x hx
  change 0 < kerrSchildRadius 0 x
  rw [kerrSchildRadius_zero_spin]
  exact lt_trans hM hx

/-- Intrinsic vacuum Lorentzian metric on `schwarzschildOpen4 M_mass` (`M_mass > 0`). -/
def schwarzschildMetric (M_mass : ℝ) (hM : 0 < M_mass) :
    LorentzianMetric 𝓘(ℝ, Vec4) (schwarzschildOpen4 M_mass) :=
  kerrSchildLorentzianMetric hM 0 (schwarzschildOpen4 M_mass)
    (schwarzschildOpen4_sub_posRadius hM)

theorem schwarzschildMetric_isVacuum {M_mass : ℝ} (hM : 0 < M_mass) :
    (schwarzschildMetric M_mass hM).IsVacuum :=
  kerrSchildLorentzianMetric_isVacuum hM 0 (schwarzschildOpen4 M_mass)
    (schwarzschildOpen4_sub_posRadius hM)

theorem schwarzschildMetric_form_eq {M_mass : ℝ} (hM : 0 < M_mass)
    (p : schwarzschildOpen4 M_mass)
    (u v : TangentSpace 𝓘(ℝ, Vec4) p) :
    (schwarzschildMetric M_mass hM).form p u v = kerrSchildBilin4 M_mass 0 p.val u v :=
  kerrSchildLorentzianMetric_form_eq hM 0 (schwarzschildOpen4 M_mass)
    (schwarzschildOpen4_sub_posRadius hM) p u v

/-! ### Path-connectedness of 3D exterior domains `{u ∈ ℝ³ | R < ‖u‖}` (`R ≥ 0`) and `U_M` -/

/-- Explicit 3-vector constructor `(a, b, c) ∈ Vec3`. -/
def mkVec3 (a b c : ℝ) : Vec3 :=
  vec3EquivPi.symm ![a, b, c]

theorem mkVec3_norm_sq (a b c : ℝ) :
    ‖mkVec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [mkVec3, vec3EquivPi, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Every vector `u ∈ ℝ³` admits a unit vector `w ∈ ℝ³` orthogonal to `u` (`⟪u, w⟫ = 0`, `‖w‖ = 1`). -/
private theorem exists_unit_ortho_vec3 (u : Vec3) :
    ∃ w : Vec3, ‖w‖ = 1 ∧ inner ℝ u w = 0 := by
  by_cases h01 : (u 0) ^ 2 + (u 1) ^ 2 = 0
  · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    refine ⟨mkVec3 1 0 0, ?_, ?_⟩
    · have hsq : ‖mkVec3 1 0 0‖ ^ 2 = 1 := by rw [mkVec3_norm_sq]; ring
      nlinarith [norm_nonneg (mkVec3 1 0 0)]
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [mkVec3, vec3EquivPi, dotProduct, Fin.sum_univ_three, hu0]
  · have hpos : 0 < (u 0) ^ 2 + (u 1) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let s := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨mkVec3 (-(u 1) / s) ((u 0) / s) 0, ?_, ?_⟩
    · have hsq : ‖mkVec3 (-(u 1) / s) ((u 0) / s) 0‖ ^ 2 = 1 := by
        rw [mkVec3_norm_sq]
        field_simp [ne_of_gt hs_pos]
        linarith [hs_sq]
      nlinarith [norm_nonneg (mkVec3 (-(u 1) / s) ((u 0) / s) 0)]
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [mkVec3, vec3EquivPi, dotProduct, Fin.sum_univ_three]
      ring

/-- Connectedness of `{u ∈ ℝ³ | R < ‖u‖}` for every `R ≥ 0`. -/
theorem isConnected_exterior3 {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {u : Vec3 | R < ‖u‖} := by
  suffices hpath : IsPathConnected {u : Vec3 | R < ‖u‖} from hpath.isConnected
  have hanchor : mkVec3 (R + 1) 0 0 ∈ {u : Vec3 | R < ‖u‖} := by
    change R < ‖mkVec3 (R + 1) 0 0‖
    have hsq : ‖mkVec3 (R + 1) 0 0‖ ^ 2 = (R + 1) ^ 2 := by rw [mkVec3_norm_sq]; ring
    have hn : ‖mkVec3 (R + 1) 0 0‖ = R + 1 := by
      nlinarith [norm_nonneg (mkVec3 (R + 1) 0 0)]
    linarith
  refine ⟨mkVec3 (R + 1) 0 0, hanchor, ?_⟩
  intro z hz
  suffices hrev : JoinedIn {w : Vec3 | R < ‖w‖} z (mkVec3 (R + 1) 0 0) from hrev.symm
  change R < ‖z‖ at hz
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR hz
  let e_z : Vec3 := (‖z‖⁻¹) • z
  have he_z_norm : ‖e_z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz_pos,
      inv_mul_cancel₀ (ne_of_gt hz_pos)]
  let z₁ : Vec3 := (R + 1) • e_z
  have hstep1 : JoinedIn {w : Vec3 | R < ‖w‖} z z₁ := by
    let γ₁ : C(unitInterval, Vec3) :=
      ⟨fun t => ((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * (R + 1)) • e_z,
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const⟩
    refine ⟨{ toContinuousMap := γ₁
              source' := by
                show γ₁ 0 = z
                change ((1 - (0 : ℝ)) * ‖z‖ + (0 : ℝ) * (R + 1)) • ((‖z‖⁻¹) • z) = z
                simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hz_pos)]
              target' := by
                show γ₁ 1 = z₁
                change ((1 - (1 : ℝ)) * ‖z‖ + (1 : ℝ) * (R + 1)) • e_z = (R + 1) • e_z
                simp }, ?_⟩
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
    have hrad : R < (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * (R + 1) := by
      have hmul1 : (1 - (t : ℝ)) * R ≤ (1 - (t : ℝ)) * ‖z‖ :=
        mul_le_mul_of_nonneg_left hz.le h1t
      rcases eq_or_lt_of_le h1t with hEq | hpos
      · have ht_one : (t : ℝ) = 1 := by linarith
        rw [ht_one]; linarith
      · have hmul_strict : (1 - (t : ℝ)) * R < (1 - (t : ℝ)) * ‖z‖ :=
          mul_lt_mul_of_pos_left hz hpos
        linarith [mul_nonneg ht0 (show (0 : ℝ) ≤ 1 by norm_num)]
    change R < ‖((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * (R + 1)) • e_z‖
    rw [norm_smul, he_z_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (lt_of_le_of_lt hR hrad)]
    exact hrad
  let e₀ : Vec3 := mkVec3 1 0 0
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [mkVec3_norm_sq]; ring
    nlinarith [norm_nonneg e₀]
  have hp_eq : mkVec3 (R + 1) 0 0 = (R + 1) • e₀ := by
    ext i; fin_cases i <;> simp [e₀, mkVec3, vec3EquivPi]
  rw [hp_eq]
  refine hstep1.trans ?_
  by_cases hanti : e_z + e₀ = 0
  · rcases exists_unit_ortho_vec3 e₀ with ⟨w, hw_norm, hw_orth⟩
    have hez_neg : e_z = -e₀ := eq_neg_of_add_eq_zero_left hanti
    have hγ₂_cont : Continuous (fun t : unitInterval =>
        (R + 1) • (-Real.cos (Real.pi * (t : ℝ)) • e₀ +
          Real.sin (Real.pi * (t : ℝ)) • w)) := by
      have hc1 : Continuous (fun t : unitInterval => -Real.cos (Real.pi * (t : ℝ))) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).neg
      have hc2 : Continuous (fun t : unitInterval => Real.sin (Real.pi * (t : ℝ))) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
      have hv1 : Continuous (fun t : unitInterval => -Real.cos (Real.pi * (t : ℝ)) • e₀) :=
        hc1.smul continuous_const
      have hv2 : Continuous (fun t : unitInterval => Real.sin (Real.pi * (t : ℝ)) • w) :=
        hc2.smul continuous_const
      exact (continuous_const (y := R + 1)).smul (hv1.add hv2)
    let γ₂ : C(unitInterval, Vec3) :=
      ⟨fun t => (R + 1) • (-Real.cos (Real.pi * (t : ℝ)) • e₀ +
          Real.sin (Real.pi * (t : ℝ)) • w), hγ₂_cont⟩
    let P₂ : Path z₁ ((R + 1) • e₀) :=
      { toContinuousMap := γ₂
        source' := by show γ₂ 0 = z₁; simp [γ₂, z₁, hez_neg]
        target' := by show γ₂ 1 = (R + 1) • e₀; simp [γ₂] }
    refine ⟨P₂, ?_⟩
    intro t
    let v_t : Vec3 := -Real.cos (Real.pi * (t : ℝ)) • e₀ + Real.sin (Real.pi * (t : ℝ)) • w
    have hv_norm : ‖v_t‖ = 1 := by
      have hsq : ‖v_t‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, he₀_norm, hw_norm,
          mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          inner_smul_left, inner_smul_right, hw_orth]
        simp [abs_neg, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg v_t]
    change R < ‖(R + 1) • v_t‖
    rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  · have hchord_ne : ∀ t : unitInterval, (1 - (t : ℝ)) • e_z + (t : ℝ) • e₀ ≠ 0 := by
      intro t hzero
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      by_cases h1 : (t : ℝ) = 1
      · simp [h1] at hzero
        rw [hzero] at he₀_norm
        norm_num at he₀_norm
      · have h1_pos : 0 < 1 - (t : ℝ) := by
          rcases lt_or_eq_of_le ht1 with hlt | heq
          · linarith
          · exact False.elim (h1 heq)
        have hez_eq : (1 - (t : ℝ)) • e_z = -((t : ℝ) • e₀) :=
          eq_neg_of_add_eq_zero_left hzero
        have hnorm_eq := congrArg norm hez_eq
        have hnorm_lhs : ‖(1 - (t : ℝ)) • e_z‖ = 1 - (t : ℝ) := by
          change ‖(1 - (t : ℝ)) • (‖z‖⁻¹ • z)‖ = 1 - (t : ℝ)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos h1_pos,
            Real.norm_eq_abs, abs_inv, abs_of_pos hz_pos,
            inv_mul_cancel₀ (ne_of_gt hz_pos), mul_one]
        have hnorm_rhs : ‖-((t : ℝ) • e₀)‖ = (t : ℝ) := by
          rw [norm_neg, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
        have hnorm_eq' : 1 - (t : ℝ) = (t : ℝ) := by
          calc 1 - (t : ℝ) = ‖(1 - (t : ℝ)) • e_z‖ := hnorm_lhs.symm
            _ = ‖-((t : ℝ) • e₀)‖ := hnorm_eq
            _ = (t : ℝ) := hnorm_rhs
        have ht_half : (t : ℝ) = 1 / 2 := by linarith
        have hzero' : (1 - (1 / 2 : ℝ)) • e_z + (1 / 2 : ℝ) • e₀ = 0 := by
          simpa only [ht_half] using hzero
        have hhalf : (1 / 2 : ℝ) • (e_z + e₀) = 0 := by
          rw [smul_add, ← hzero']
          congr 2
          norm_num
        exact hanti ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
    let chord : unitInterval → Vec3 := fun t => (1 - (t : ℝ)) • e_z + (t : ℝ) • e₀
    have hchord_cont : Continuous chord :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    let γ₂ : C(unitInterval, Vec3) :=
      ⟨fun t => ((R + 1) / ‖chord t‖) • chord t,
        (continuous_const.div (continuous_norm.comp hchord_cont)
          fun t => norm_ne_zero_iff.mpr (hchord_ne t)).smul hchord_cont⟩
    let P₂ : Path z₁ ((R + 1) • e₀) :=
      { toContinuousMap := γ₂
        source' := by show γ₂ 0 = z₁; simp [γ₂, chord, z₁, he_z_norm]
        target' := by show γ₂ 1 = (R + 1) • e₀; simp [γ₂, chord, he₀_norm] }
    refine ⟨P₂, ?_⟩
    intro t
    have hc_pos : 0 < ‖chord t‖ := norm_pos_iff.mpr (hchord_ne t)
    change R < ‖((R + 1) / ‖chord t‖) • chord t‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hc_pos),
      div_mul_cancel₀ _ (ne_of_gt hc_pos)]
    linarith

/-- `schwarzschildOpen4 M_mass` is a connected topological 4-manifold for every `M_mass > 0`. -/
theorem schwarzschild_connectedSpace {M_mass : ℝ} (hM : 0 < M_mass) :
    ConnectedSpace (schwarzschildOpen4 M_mass) := by
  apply isConnected_iff_connectedSpace.mp
  have : ConnectedSpace {u : Vec3 | M_mass < ‖u‖} :=
    isConnected_iff_connectedSpace.mp (isConnected_exterior3 hM.le)
  have heq : (schwarzschildOpen4 M_mass : Set Vec4) =
      (fun p : ℝ × {u : Vec3 | M_mass < ‖u‖} => spacetimePoint4 p.1 p.2.1) '' Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨(x 0, ⟨spatialProj4 x, hx⟩), ?_⟩
      ext μ; fin_cases μ <;> rfl
    · rintro ⟨⟨t, ⟨u, hu⟩⟩, rfl⟩
      change M_mass < ‖spatialProj4 (spacetimePoint4 t u)‖
      rw [spacetimePoint4_spatialProj4]
      exact hu
  rw [heq]
  have hcont : Continuous (fun p : ℝ × {u : Vec3 | M_mass < ‖u‖} => spacetimePoint4 p.1 p.2.1) :=
    continuous_spacetimePoint4.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact isConnected_univ.image _ hcont.continuousOn

/-! ### Open-Subtype Calculus Helpers, Time Orientation, Killing Flow, and `O_3(r⁻¹)` Decay -/

private def posRadSet4 : Set Vec4 := {x : Vec4 | 0 < ‖spatialProj4 x‖}

private theorem isOpen_posRadSet4 : IsOpen posRadSet4 :=
  isOpen_Ioi.preimage (continuous_norm.comp continuous_spatialProj4')

private def rad4 (x : Vec4) : ℝ := ‖spatialProj4 x‖
private def invRad4 (x : Vec4) : ℝ := (rad4 x)⁻¹
private def unitDir4 (a : Fin 3) (x : Vec4) : ℝ := x a.succ * invRad4 x

private theorem contDiffOn_rad4 : ContDiffOn ℝ (⊤ : ℕ∞) rad4 posRadSet4 := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) :=
    (((contDiff_coord4' 1).pow 2).add ((contDiff_coord4' 2).pow 2)).add
      ((contDiff_coord4' 3).pow 2)
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) posRadSet4 := by
    intro x hx
    have hpos : 0 < (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
      rw [← spatialProj4_norm_sq]
      exact pow_pos hx 2
    exact ((ContDiffAt.sqrt hsq.contDiffAt (ne_of_gt hpos))).contDiffWithinAt
  refine hsqrt.congr fun x _ => ?_
  rw [rad4, ← spatialProj4_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem contDiffOn_invRad4 : ContDiffOn ℝ (⊤ : ℕ∞) invRad4 posRadSet4 :=
  contDiffOn_rad4.inv fun _ hx => ne_of_gt hx

private theorem contDiffOn_unitDir4 (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (unitDir4 a) posRadSet4 :=
  (contDiff_coord4' a.succ).contDiffOn.mul contDiffOn_invRad4

/-- Smoothness into an open Euclidean domain `U : Opens Vec4` follows from smoothness into `Vec4`. -/
private theorem contMDiff_codRestrict_opens {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [ChartedSpace H M]
    (U : TopologicalSpace.Opens Vec4) {f : M → Vec4}
    (hf : ContMDiff IM 𝓘(ℝ, Vec4) ∞ f) (hmem : ∀ x, f x ∈ U) :
    ContMDiff IM 𝓘(ℝ, Vec4) ∞ (fun x : M => (⟨f x, hmem x⟩ : U)) := by
  intro x
  let y : U := ⟨f x, hmem x⟩
  have hy_tgt : f x ∈ (chartAt Vec4 y).target :=
    (chartAt Vec4 y).map_source (mem_chart_source Vec4 y)
  have hsymm : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (chartAt Vec4 y).symm (f x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hy_tgt
  have hcomp : ContMDiffAt IM 𝓘(ℝ, Vec4) ∞ ((chartAt Vec4 y).symm ∘ f) x :=
    hsymm.comp x (hf x)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(hf x).continuousAt.preimage_mem_nhds
    ((chartAt Vec4 y).open_target.mem_nhds hy_tgt)] with x' hx'
  exact Subtype.ext ((chartAt Vec4 y).right_inv hx').symm

/-- Smoothness of a vector-valued section on an open-subtype manifold `U ⊆ ℝ⁴` reduces to
ordinary `ContMDiff U Vec4` of its fibre coordinates. -/
private theorem open_smooth_vectorField (U : TopologicalSpace.Opens Vec4)
    {V : (p : U) → TangentSpace 𝓘(ℝ, Vec4) p}
    (hV : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (fun p : U => (V p : Vec4))) :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4)) ∞
      (fun p : U => Bundle.TotalSpace.mk' Vec4 p (V p)) := by
  intro p
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source Vec4 p
  let W : Vec4 → Vec4 := fun z => (V (c.symm z) : Vec4)
  have hW_mdiff : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ W (c p) :=
    (hV (c.symm (c p))).comp (c p)
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp))
  have hW_diff : ContDiffAt ℝ ∞ W (c p) := hW_mdiff.contDiffAt
  have hpull : ContMDiffAt 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4)).tangent ∞
      (fun q : U => Bundle.TotalSpace.mk' Vec4 q
        (VectorField.mpullback 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c W q)) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hW_diff).mpullback_vectorField_preimage
      (contMDiffAt_of_mem_maximalAtlas hc hp)
      (AtlasChart.deriv_invertible c hc hp) (by simp)
  refine hpull.congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  congr 1
  symm
  change AtlasChart.field c (W (c q)) q = V q
  have hsymm_q : c.symm (c q) = q := c.left_inv hq
  have hWq : W (c q) = (V q : Vec4) := congrArg (fun r : U => (V r : Vec4)) hsymm_q
  rw [hWq]
  exact TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel.open_frame U (V q)

/-- `mfderiv` of `Subtype.val : U → Vec4` on an open-subtype manifold acts as the identity on `Vec4`. -/
private theorem mfderiv_subtypeVal_open_apply (U : TopologicalSpace.Opens Vec4) (p : U)
    (v : TangentSpace 𝓘(ℝ, Vec4) p) :
    mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) p v = (v : Vec4) := by
  have hid : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) p =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, Vec4)) (x := p)
  exact DFunLike.congr_fun hid v

/-- `curveVelocity` of a curve `γ : ℝ → U` DifferentiableAt `t` equals `deriv (Subtype.val ∘ γ) t`. -/
private theorem curveVelocity_open_eq_deriv (U : TopologicalSpace.Opens Vec4)
    {γ : ℝ → U} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) γ t) :
    (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t : Vec4) =
      deriv (fun s => (γ s).val) t := by
  have hval : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) (γ t) :=
    ((contMDiff_subtype_val (U := U) (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  have hcomp := DFunLike.congr_fun (mfderiv_comp t hval hγ) (1 : ℝ)
  have hcomp' :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((Subtype.val : U → Vec4) ∘ γ) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) γ t (1 : ℝ)) := hcomp
  rw [mfderiv_subtypeVal_open_apply] at hcomp'
  have hfderiv :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((Subtype.val : U → Vec4) ∘ γ) t (1 : ℝ) =
        fderiv ℝ (fun s => (γ s).val) t (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]; rfl
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) γ t (1 : ℝ) : Vec4) = deriv (fun s => (γ s).val) t
  rw [← hcomp', hfderiv]
  rfl

/-- `mvfderiv` of `q ↦ F q.val` on `U : Opens Vec4` equals `fderiv ℝ F p.val`. -/
private theorem mvfderiv_open_comp_val (U : TopologicalSpace.Opens Vec4)
    {F : Vec4 → ℝ} {p : U} (hF : DifferentiableAt ℝ F p.val) :
    mvfderiv 𝓘(ℝ, Vec4) (fun q : U => F q.val) p = fderiv ℝ F p.val := by
  have hval : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) p :=
    ((contMDiff_subtype_val (U := U) (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  ext v
  have hcomp :
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) (F ∘ (Subtype.val : U → Vec4)) p v =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) F p.val
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) p v) :=
    DFunLike.congr_fun (mfderiv_comp p hF.mdifferentiableAt hval) v
  change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) (F ∘ (Subtype.val : U → Vec4)) p v = fderiv ℝ F p.val v
  rw [hcomp, mfderiv_subtypeVal_open_apply, mfderiv_eq_fderiv]
  rfl

/-- Smoothness of `kerrFutureObserver4 M_mass 0` on `schwarzschildOpen4 M_mass`. -/
private theorem contDiffOn_schwarzschildFutureObserver {M_mass : ℝ} (hM : 0 < M_mass) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kerrFutureObserver4 M_mass 0) (schwarzschildOpen4 M_mass) := by
  have hsub : (schwarzschildOpen4 M_mass : Set Vec4) ⊆ posRadSet4 :=
    fun _ hx => lt_trans hM hx
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) rad4 (schwarzschildOpen4 M_mass) :=
    contDiffOn_rad4.mono hsub
  have hr_ne : ∀ x ∈ (schwarzschildOpen4 M_mass : Set Vec4), rad4 x ≠ 0 :=
    fun _ hx => ne_of_gt (lt_trans hM hx)
  have hH_eq : ∀ x ∈ (schwarzschildOpen4 M_mass : Set Vec4),
      kerrSchildProfileH M_mass 0 x = 2 * M_mass / rad4 x := by
    intro x hx
    have hrp : 0 < rad4 x := lt_trans hM hx
    unfold kerrSchildProfileH rad4
    rw [kerrSchildRadius_zero_spin]
    dsimp only
    have hden : ‖spatialProj4 x‖ ^ 4 + 0 ^ 2 * (x 3) ^ 2 = ‖spatialProj4 x‖ ^ 4 := by ring
    rw [hden]
    field_simp [ne_of_gt hrp]
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildProfileH M_mass 0)
      (schwarzschildOpen4 M_mass) :=
    (contDiffOn_const.div hr hr_ne).congr hH_eq
  have h1H_ne : ∀ x ∈ (schwarzschildOpen4 M_mass : Set Vec4),
      1 + kerrSchildProfileH M_mass 0 x ≠ 0 := by
    intro x hx
    have hrp : 0 < kerrSchildRadius 0 x := by
      rw [kerrSchildRadius_zero_spin]; exact lt_trans hM hx
    have hH0 : 0 < kerrSchildProfileH M_mass 0 x := kerrSchildProfileH_pos hM hrp
    linarith
  have hl : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => -kerrSchildNullCovec4 0 x i.succ) (schwarzschildOpen4 M_mass) := by
    intro i
    have hcov_eq : ∀ x ∈ (schwarzschildOpen4 M_mass : Set Vec4),
        -kerrSchildNullCovec4 0 x i.succ = -(x i.succ / rad4 x) := by
      intro x hx
      have hrp : 0 < ‖spatialProj4 x‖ := lt_trans hM hx
      fin_cases i <;>
        (simp [kerrSchildNullCovec4, kerrSchildRadius_zero_spin, rad4];
         try field_simp [ne_of_gt hrp])
    exact (((contDiff_coord4' i.succ).contDiffOn.div hr hr_ne).neg).congr hcov_eq
  have hvec : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => (![1 + 1 / (1 + kerrSchildProfileH M_mass 0 x),
        -kerrSchildNullCovec4 0 x 1, -kerrSchildNullCovec4 0 x 2,
        -kerrSchildNullCovec4 0 x 3] : Fin 4 → ℝ))
      (schwarzschildOpen4 M_mass) := by
    rw [contDiffOn_pi]
    intro μ
    fin_cases μ
    · exact contDiffOn_const.add (contDiffOn_const.div (contDiffOn_const.add hH) h1H_ne)
    · exact hl 0
    · exact hl 1
    · exact hl 2
  exact vec4EquivPi.symm.contDiff.comp_contDiffOn hvec

/-- Global future time orientation on `schwarzschildOpen4 M_mass` defined by `kerrFutureObserver4`. -/
def schwarzschildTimeOrientation (M_mass : ℝ) (hM : 0 < M_mass) :
    TimeOrientation (schwarzschildMetric M_mass hM) where
  field := fun p => kerrFutureObserver4 M_mass 0 p.val
  continuous := by
    refine (open_smooth_vectorField (schwarzschildOpen4 M_mass) ?_).continuous
    intro p
    exact (((contDiffOn_schwarzschildFutureObserver hM).contDiffAt
      ((schwarzschildOpen4 M_mass).isOpen.mem_nhds p.2)).contMDiffAt).comp p
      (contMDiff_subtype_val.contMDiffAt)
  timelike := by
    intro p
    rw [schwarzschildMetric_form_eq]
    have hrp : 0 < kerrSchildRadius 0 p.val := by
      rw [kerrSchildRadius_zero_spin]; exact lt_trans hM p.2
    exact kerrFutureObserver4_timelike hM hrp

/-- Stationary Killing vector field `T(p) = e_0` on `schwarzschildOpen4 M_mass`. -/
def schwarzschildKillingT (M_mass : ℝ) :
    PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) (schwarzschildOpen4 M_mass) :=
  fun _ => basisVec4 0

/-- Stationary flow `Φ_T(s, p) = p + s • e_0` on `schwarzschildOpen4 M_mass`. -/
def schwarzschildFlow (M_mass : ℝ) (s : ℝ) (p : schwarzschildOpen4 M_mass) :
    schwarzschildOpen4 M_mass :=
  ⟨p.val + s • basisVec4 0, by
    have hsp : spatialProj4 (p.val + s • basisVec4 0) = spatialProj4 p.val := by
      ext i
      simp [spatialProj4, basisVec4_apply]
    change M_mass < ‖spatialProj4 (p.val + s • basisVec4 0)‖
    rw [hsp]
    exact p.2⟩

theorem schwarzschildKillingT_smooth (M_mass : ℝ) :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4)) ∞
      (fun p : schwarzschildOpen4 M_mass =>
        Bundle.TotalSpace.mk' Vec4 p (schwarzschildKillingT M_mass p)) :=
  open_smooth_vectorField (schwarzschildOpen4 M_mass) contMDiff_const

/-- `kerrSchildMetricMat4` is independent of time coordinate `x 0`. -/
theorem kerrSchildMetricMat4_shift_time (M_mass a_spin s : ℝ) (x : Vec4) (μ ν : Fin 4) :
    kerrSchildMetricMat4 M_mass a_spin (x + s • basisVec4 0) μ ν =
      kerrSchildMetricMat4 M_mass a_spin x μ ν := by
  have hx1 : (x + s • basisVec4 0) 1 = x 1 := by simp [basisVec4_apply]
  have hx2 : (x + s • basisVec4 0) 2 = x 2 := by simp [basisVec4_apply]
  have hx3 : (x + s • basisVec4 0) 3 = x 3 := by simp [basisVec4_apply]
  have hr : kerrSchildRadius a_spin (x + s • basisVec4 0) = kerrSchildRadius a_spin x := by
    unfold kerrSchildRadius kerrSchildRadiusSq
    simp [hx1, hx2, hx3]
  have hH : kerrSchildProfileH M_mass a_spin (x + s • basisVec4 0) =
      kerrSchildProfileH M_mass a_spin x := by
    unfold kerrSchildProfileH
    simp [hr, hx3]
  have hl : ∀ α : Fin 4,
      kerrSchildNullCovec4 a_spin (x + s • basisVec4 0) α =
        kerrSchildNullCovec4 a_spin x α := by
    intro α
    fin_cases α <;> simp [kerrSchildNullCovec4, hr, hx1, hx2, hx3]
  unfold kerrSchildMetricMat4
  simp [hH, hl]

/-- `schwarzschildKillingT` satisfies the intrinsic Killing equation on all of `schwarzschildOpen4`. -/
theorem schwarzschildKillingT_isKilling {M_mass : ℝ} (hM : 0 < M_mass) :
    (schwarzschildMetric M_mass hM).toPseudoRiemannianMetric.IsIntrinsicKillingOn
      (schwarzschildKillingT M_mass) Set.univ := by
  let U := schwarzschildOpen4 M_mass
  let g := (schwarzschildMetric M_mass hM).toPseudoRiemannianMetric
  have hne : Nonempty U := (schwarzschild_connectedSpace hM).toNonempty
  obtain ⟨p₀⟩ := hne
  let c := chartAt Vec4 p₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U :=
    IsManifold.chart_mem_maximalAtlas p₀
  have hsrc : (Set.univ : Set U) ⊆ c.source := fun q _ => mem_chart_source Vec4 q
  rw [TruthMines.BlackHoleUniqueness.ManifoldKilling.intrinsicKilling_iff_chartKilling4
    g c hc Set.univ hsrc (schwarzschildKillingT M_mass)
    (fun q _ => ((schwarzschildKillingT_smooth M_mass).contMDiffAt).mdifferentiableAt (by simp))]
  intro z hz μ ν
  rcases hz with ⟨q, _, rfl⟩
  have hc_val : ∀ y : U, c y = y.val := fun _ => rfl
  have hfield_eq : ∀ y ∈ (U : Set Vec4),
      TruthMines.BlackHoleUniqueness.ManifoldKilling.fieldInChart4 c
        (schwarzschildKillingT M_mass) y =
      TruthMines.BlackHoleUniqueness.basisVec4 0 := by
    intro y hy
    let qy : U := ⟨y, hy⟩
    have hqy_eq : c.symm y = qy := c.left_inv (mem_chart_source Vec4 qy)
    change mvfderiv 𝓘(ℝ, Vec4) c (c.symm y) (schwarzschildKillingT M_mass (c.symm y)) =
      TruthMines.BlackHoleUniqueness.basisVec4 0
    rw [hqy_eq]
    change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) qy (basisVec4 0) =
      TruthMines.BlackHoleUniqueness.basisVec4 0
    rw [mfderiv_subtypeVal_open_apply]
    rfl
  have hfield_ev :
      TruthMines.BlackHoleUniqueness.ManifoldKilling.fieldInChart4 c
        (schwarzschildKillingT M_mass) =ᶠ[𝓝 q.val]
      fun _ => TruthMines.BlackHoleUniqueness.basisVec4 0 :=
    Filter.mem_of_superset (U.isOpen.mem_nhds q.2) hfield_eq
  have hF_deriv : ∀ (α σ : Fin 4),
      TruthMines.BlackHoleUniqueness.pderiv4 α
        (fun y => TruthMines.BlackHoleUniqueness.ManifoldKilling.fieldInChart4 c
          (schwarzschildKillingT M_mass) y σ) q.val = 0 := by
    intro α σ
    have hev : (fun y => TruthMines.BlackHoleUniqueness.ManifoldKilling.fieldInChart4 c
        (schwarzschildKillingT M_mass) y σ) =ᶠ[𝓝 q.val]
        fun _ => TruthMines.BlackHoleUniqueness.basisVec4 0 σ :=
      hfield_ev.mono fun _ hy => congrArg (fun v : Vec4 => v σ) hy
    unfold TruthMines.BlackHoleUniqueness.pderiv4
    rw [hev.fderiv_eq]
    simp
  have hv := satisfiesEinsteinVacuum4_kerrSchildSym2Field4 hM 0 U
    (schwarzschildOpen4_sub_posRadius hM)
  have hmet_eq : ∀ y ∈ (U : Set Vec4),
      TruthMines.BlackHoleUniqueness.ManifoldConnection.metricInChart4 g c y =
        kerrSchildSym2Field4 M_mass 0 y :=
    fun y hy => TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel.metricOfComponents_chart
      U (kerrSchildSym2Field4 M_mass 0) hv.smooth
      (fun w hw => (hv.lorentzian w hw).isSymm)
      (fun w hw => ne_of_lt (hv.lorentzian w hw).det_neg) p₀ hy
  have hmet_ev : (fun y => TruthMines.BlackHoleUniqueness.ManifoldConnection.metricInChart4 g c y μ ν)
      =ᶠ[𝓝 q.val] (fun y => kerrSchildMetricMat4 M_mass 0 y μ ν) :=
    Filter.mem_of_superset (U.isOpen.mem_nhds q.2) fun y hy =>
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A μ ν) (hmet_eq y hy)
  have hp0_zero :
      TruthMines.BlackHoleUniqueness.pderiv4 0
        (fun y => TruthMines.BlackHoleUniqueness.ManifoldConnection.metricInChart4 g c y μ ν)
        q.val = 0 := by
    unfold TruthMines.BlackHoleUniqueness.pderiv4
    rw [hmet_ev.fderiv_eq]
    have hconst : HasDerivAt
        (fun s : ℝ => kerrSchildMetricMat4 M_mass 0 (q.val + s • basisVec4 0) μ ν) 0 0 := by
      have hfun : (fun s : ℝ => kerrSchildMetricMat4 M_mass 0 (q.val + s • basisVec4 0) μ ν) =
          fun _ => kerrSchildMetricMat4 M_mass 0 q.val μ ν :=
        funext fun s => kerrSchildMetricMat4_shift_time M_mass 0 s q.val μ ν
      rw [hfun]
      exact hasDerivAt_const 0 _
    have hdiff : DifferentiableAt ℝ (fun y => kerrSchildMetricMat4 M_mass 0 y μ ν) q.val :=
      ((hv.smooth μ ν).contDiffAt (U.isOpen.mem_nhds q.2)).differentiableAt (by simp)
    have hchain : HasDerivAt
        (fun s : ℝ => kerrSchildMetricMat4 M_mass 0 (q.val + s • basisVec4 0) μ ν)
        (fderiv ℝ (fun y => kerrSchildMetricMat4 M_mass 0 y μ ν) q.val (basisVec4 0)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => q.val + s • basisVec4 0) (basisVec4 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add q.val
      have hdiff0 : DifferentiableAt ℝ (fun y => kerrSchildMetricMat4 M_mass 0 y μ ν)
          (q.val + (0 : ℝ) • basisVec4 0) := by
        simpa using hdiff
      have hc := hdiff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
      simpa only [Function.comp_def, zero_smul, add_zero] using hc
    have hbe : TruthMines.BlackHoleUniqueness.basisVec4 0 = basisVec4 0 := rfl
    rw [hbe]
    exact hchain.unique hconst
  rw [hc_val q]
  unfold TruthMines.BlackHoleUniqueness.lieDerivMetric4
  rw [hfield_eq q.val q.2]
  simp [hF_deriv, TruthMines.BlackHoleUniqueness.basisVec4, hp0_zero]

theorem schwarzschildFlow_smooth (M_mass : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, Vec4) ∞
      (Function.uncurry (schwarzschildFlow M_mass)) := by
  let U := schwarzschildOpen4 M_mass
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, ℝ) ∞
      (fun sp : ℝ × U => sp.1) := contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, Vec4) ∞
      (fun sp : ℝ × U => sp.2.val) := contMDiff_subtype_val.comp contMDiff_snd
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, Vec4) ∞
      (fun sp : ℝ × U => sp.2.val + sp.1 • basisVec4 0) :=
    h2.add (h1.smul contMDiff_const)
  have hmem : ∀ sp : ℝ × U, sp.2.val + sp.1 • basisVec4 0 ∈ U :=
    fun sp => (schwarzschildFlow M_mass sp.1 sp.2).2
  exact contMDiff_codRestrict_opens U hf hmem

theorem schwarzschildFlow_zero (M_mass : ℝ) (p : schwarzschildOpen4 M_mass) :
    schwarzschildFlow M_mass 0 p = p := by
  apply Subtype.ext
  simp [schwarzschildFlow]

theorem schwarzschildFlow_add (M_mass : ℝ) (s₁ s₂ : ℝ) (p : schwarzschildOpen4 M_mass) :
    schwarzschildFlow M_mass (s₁ + s₂) p =
      schwarzschildFlow M_mass s₁ (schwarzschildFlow M_mass s₂ p) := by
  apply Subtype.ext
  change p.val + (s₁ + s₂) • basisVec4 0 = (p.val + s₂ • basisVec4 0) + s₁ • basisVec4 0
  rw [add_smul]
  abel

theorem schwarzschildFlow_velocity (M_mass : ℝ) (p : schwarzschildOpen4 M_mass) :
    curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => schwarzschildFlow M_mass s p) 0 =
      schwarzschildKillingT M_mass p := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ (fun s => schwarzschildFlow M_mass s p) :=
    (schwarzschildFlow_smooth M_mass).comp (contMDiff_id.prodMk contMDiff_const)
  rw [curveVelocity_open_eq_deriv (schwarzschildOpen4 M_mass)
    ((hsm (0 : ℝ)).mdifferentiableAt (by simp))]
  have hd : HasDerivAt (fun s : ℝ => p.val + s • basisVec4 0) (basisVec4 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add p.val
  exact hd.deriv

theorem mfderiv_schwarzschildFlow (M_mass s : ℝ) (p : schwarzschildOpen4 M_mass) :
    mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildFlow M_mass s) p =
      ContinuousLinearMap.id ℝ Vec4 := by
  let U := schwarzschildOpen4 M_mass
  have hsm : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (schwarzschildFlow M_mass s) :=
    (schwarzschildFlow_smooth M_mass).comp (contMDiff_const.prodMk contMDiff_id)
  have hval_md : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4)
      (schwarzschildFlow M_mass s p) :=
    ((contMDiff_subtype_val (U := U) (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  have hval_md_p : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) p :=
    ((contMDiff_subtype_val (U := U) (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  ext v
  have hcomp :
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((Subtype.val : U → Vec4) ∘ schwarzschildFlow M_mass s) p v =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) (schwarzschildFlow M_mass s p)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildFlow M_mass s) p v) :=
    DFunLike.congr_fun (mfderiv_comp p hval_md ((hsm p).mdifferentiableAt (by simp))) v
  rw [mfderiv_subtypeVal_open_apply] at hcomp
  have hfn : ((Subtype.val : U → Vec4) ∘ schwarzschildFlow M_mass s) =
      ((fun x : Vec4 => x + s • basisVec4 0) ∘ (Subtype.val : U → Vec4)) := rfl
  have hf : HasFDerivAt (fun x : Vec4 => x + s • basisVec4 0)
      (ContinuousLinearMap.id ℝ Vec4) p.val := by
    simpa using (hasFDerivAt_id p.val).add_const (s • basisVec4 0)
  have hcomp2 :
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4)
          ((fun x : Vec4 => x + s • basisVec4 0) ∘ (Subtype.val : U → Vec4)) p v =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (fun x : Vec4 => x + s • basisVec4 0) p.val
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) p v) :=
    DFunLike.congr_fun (mfderiv_comp p hf.differentiableAt.mdifferentiableAt hval_md_p) v
  rw [mfderiv_subtypeVal_open_apply, mfderiv_eq_fderiv, hf.fderiv] at hcomp2
  rw [hfn] at hcomp
  exact hcomp.symm.trans hcomp2

theorem schwarzschildFlow_isometry {M_mass : ℝ} (hM : 0 < M_mass)
    (s : ℝ) (p : schwarzschildOpen4 M_mass)
    (u v : TangentSpace 𝓘(ℝ, Vec4) p) :
    (schwarzschildMetric M_mass hM).form (schwarzschildFlow M_mass s p)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildFlow M_mass s) p u)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildFlow M_mass s) p v) =
    (schwarzschildMetric M_mass hM).form p u v := by
  rw [schwarzschildMetric_form_eq, schwarzschildMetric_form_eq, mfderiv_schwarzschildFlow]
  change kerrSchildBilin4 M_mass 0 (p.val + s • basisVec4 0) u v =
    kerrSchildBilin4 M_mass 0 p.val u v
  unfold kerrSchildBilin4
  simp only [kerrSchildMetricMat4_shift_time]

/-! ### Outer Asymptotic End `M_ext = {p ∈ U_M | 2 M < r(p)}` and `O_3(r⁻¹)` Decay Jet Algebra -/

/-- Outer asymptotic end `M_ext = {p ∈ U_M | 2 M < ‖spatialProj4 p.val‖}` (`R_end = 2 M`). -/
def schwarzschildEnd (M_mass : ℝ) : Set (schwarzschildOpen4 M_mass) :=
  {p : schwarzschildOpen4 M_mass | 2 * M_mass < ‖spatialProj4 p.val‖}

theorem isOpen_schwarzschildEnd (M_mass : ℝ) : IsOpen (schwarzschildEnd M_mass) :=
  isOpen_Ioi.preimage (continuous_norm.comp (continuous_spatialProj4'.comp continuous_subtype_val))

/-- Chart map `Φ_end : ℝ⁴ → U_M` clamping points outside `outerEndCylinder4 M` to a fixed witness
while acting as the literal inclusion `x ↦ ⟨x, ...⟩` on `outerEndCylinder4 (2 M)` (and all `{r > M}`). -/
def schwarzschildEndChart {M_mass : ℝ} (hM : 0 < M_mass) (x : Vec4) :
    schwarzschildOpen4 M_mass :=
  if hx : M_mass < ‖spatialProj4 x‖ then ⟨x, hx⟩
  else ⟨spacetimePoint4 0 (mkVec3 (2 * M_mass) 0 0), by
    change M_mass < ‖spatialProj4 (spacetimePoint4 0 (mkVec3 (2 * M_mass) 0 0))‖
    rw [spacetimePoint4_spatialProj4]
    have hsq : ‖mkVec3 (2 * M_mass) 0 0‖ ^ 2 = (2 * M_mass) ^ 2 := by
      rw [mkVec3_norm_sq]; ring
    have hn : ‖mkVec3 (2 * M_mass) 0 0‖ = 2 * M_mass := by
      nlinarith [norm_nonneg (mkVec3 (2 * M_mass) 0 0)]
    linarith⟩

theorem schwarzschildEndChart_val {M_mass : ℝ} (hM : 0 < M_mass) {x : Vec4}
    (hx : M_mass < ‖spatialProj4 x‖) :
    (schwarzschildEndChart hM x).val = x := by
  simp [schwarzschildEndChart, hx]

theorem outerEnd2M_sub_outerEndM {M_mass : ℝ} (hM : 0 < M_mass) :
    outerEndCylinder4 (2 * M_mass) ⊆ outerEndCylinder4 M_mass := by
  intro x hx
  change M_mass < ‖spatialProj4 x‖
  change 2 * M_mass < ‖spatialProj4 x‖ at hx
  linarith

theorem schwarzschildEndChart_smooth {M_mass : ℝ} (hM : 0 < M_mass) :
    ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (schwarzschildEndChart hM)
      (outerEndCylinder4 (2 * M_mass)) := by
  intro x hx
  let U := schwarzschildOpen4 M_mass
  have hxM : M_mass < ‖spatialProj4 x‖ := outerEnd2M_sub_outerEndM hM hx
  let y : U := ⟨x, hxM⟩
  have hy_tgt : x ∈ (chartAt Vec4 y).target :=
    (chartAt Vec4 y).map_source (mem_chart_source Vec4 y)
  have hsymm : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (chartAt Vec4 y).symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hy_tgt
  have hev : schwarzschildEndChart hM =ᶠ[𝓝 x] (chartAt Vec4 y).symm := by
    filter_upwards [(isOpen_outerEndCylinder4 M_mass).mem_nhds hxM,
      (chartAt Vec4 y).open_target.mem_nhds hy_tgt] with z hzM hz_tgt
    apply Subtype.ext
    rw [schwarzschildEndChart_val hM hzM]
    exact ((chartAt Vec4 y).right_inv hz_tgt).symm
  exact (hsymm.congr_of_eventuallyEq hev).contMDiffWithinAt

theorem mfderiv_schwarzschildEndChart {M_mass : ℝ} (hM : 0 < M_mass)
    {x : Vec4} (hx : x ∈ outerEndCylinder4 (2 * M_mass)) :
    mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildEndChart hM) x =
      ContinuousLinearMap.id ℝ Vec4 := by
  let U := schwarzschildOpen4 M_mass
  have hxM : M_mass < ‖spatialProj4 x‖ := outerEnd2M_sub_outerEndM hM hx
  have hsm_at : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (schwarzschildEndChart hM) x :=
    (schwarzschildEndChart_smooth hM).contMDiffAt
      ((isOpen_outerEndCylinder4 (2 * M_mass)).mem_nhds hx)
  have hval_md : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4)
      (schwarzschildEndChart hM x) :=
    ((contMDiff_subtype_val (U := U) (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  ext v
  have hcomp :
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((Subtype.val : U → Vec4) ∘ schwarzschildEndChart hM) x v =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Subtype.val : U → Vec4) (schwarzschildEndChart hM x)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildEndChart hM) x v) :=
    DFunLike.congr_fun (mfderiv_comp x hval_md (hsm_at.mdifferentiableAt (by simp))) v
  rw [mfderiv_subtypeVal_open_apply] at hcomp
  have hev : ((Subtype.val : U → Vec4) ∘ schwarzschildEndChart hM) =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset ((isOpen_outerEndCylinder4 M_mass).mem_nhds hxM)
      fun z hz => schwarzschildEndChart_val hM hz
  have hf_id : HasFDerivAt ((Subtype.val : U → Vec4) ∘ schwarzschildEndChart hM)
      (ContinuousLinearMap.id ℝ Vec4) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hev
  have hlhs :
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4)
        ((Subtype.val : U → Vec4) ∘ schwarzschildEndChart hM) x v : Vec4) = (v : Vec4) := by
    rw [mfderiv_eq_fderiv, hf_id.fderiv]
    rfl
  exact hcomp.symm.trans hlhs

private theorem abs_coord_le_rad4 (a : Fin 3) (x : Vec4) : |x a.succ| ≤ rad4 x := by
  have hsq : (x a.succ) ^ 2 ≤ (rad4 x) ^ 2 := by
    unfold rad4
    rw [spatialProj4_norm_sq]
    fin_cases a <;> dsimp <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have habs : |x a.succ| ≤ |rad4 x| := sq_le_sq.mp hsq
  simpa [rad4, abs_of_nonneg (norm_nonneg _)] using habs

private theorem abs_unitDir4_le_one (a : Fin 3) {x : Vec4} (hx : x ∈ posRadSet4) :
    |unitDir4 a x| ≤ 1 := by
  have hr : 0 < rad4 x := hx
  unfold unitDir4 invRad4
  rw [abs_mul, abs_inv, abs_of_pos hr]
  exact (div_le_one hr).mpr (abs_coord_le_rad4 a x)

private theorem pderiv4_rad4 (k : Fin 3) {x : Vec4} (hx : x ∈ posRadSet4) :
    pderiv4 k.succ rad4 x = unitDir4 k x := by
  have hr_pos : 0 < rad4 x := hx
  have hdiff_r : DifferentiableAt ℝ rad4 x :=
    (contDiffOn_rad4.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp)
  have hsq_eq : (fun z : Vec4 => (rad4 z) ^ 2) =
      fun z : Vec4 => (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
    funext z
    rw [rad4, spatialProj4_norm_sq]
  have hp_lhs : pderiv4 k.succ (fun z : Vec4 => (rad4 z) ^ 2) x =
      2 * rad4 x * pderiv4 k.succ rad4 x := by
    have hmul : (fun z : Vec4 => (rad4 z) ^ 2) = fun z => rad4 z * rad4 z :=
      funext fun z => sq (rad4 z)
    rw [hmul]
    change TruthMines.BlackHoleUniqueness.pderiv4 k.succ (fun z => rad4 z * rad4 z) x = _
    rw [TruthMines.BlackHoleUniqueness.pderiv4_mul hdiff_r hdiff_r]
    change pderiv4 k.succ rad4 x * rad4 x + rad4 x * pderiv4 k.succ rad4 x = _
    ring
  have hp_rhs : pderiv4 k.succ (fun z : Vec4 => (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2) x =
      2 * x k.succ := by
    have hc : ∀ μ : Fin 4,
        TruthMines.BlackHoleUniqueness.pderiv4 k.succ (fun z : Vec4 => (z μ) ^ 2) x =
          2 * x μ * (if μ = k.succ then 1 else 0) := by
      intro μ
      have hsq' : (fun z : Vec4 => (z μ) ^ 2) = fun z => z μ * z μ := funext fun z => sq (z μ)
      rw [hsq', TruthMines.BlackHoleUniqueness.pderiv4_mul
        (TruthMines.BlackHoleUniqueness.differentiableAt_coord4 μ x)
        (TruthMines.BlackHoleUniqueness.differentiableAt_coord4 μ x),
        TruthMines.BlackHoleUniqueness.pderiv4_coord]
      ring
    change TruthMines.BlackHoleUniqueness.pderiv4 k.succ
      (fun z : Vec4 => (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2) x = 2 * x k.succ
    have hdsq : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => (z μ) ^ 2) x := fun μ =>
      (((contDiff_coord4' μ).pow 2).contDiffAt).differentiableAt (by simp)
    have hd12 : DifferentiableAt ℝ (fun z : Vec4 => (z 1) ^ 2 + (z 2) ^ 2) x :=
      (hdsq 1).add (hdsq 2)
    rw [TruthMines.BlackHoleUniqueness.pderiv4_add hd12 (hdsq 3),
      TruthMines.BlackHoleUniqueness.pderiv4_add (hdsq 1) (hdsq 2),
      hc 1, hc 2, hc 3]
    fin_cases k <;> simp
  have hEq : 2 * rad4 x * pderiv4 k.succ rad4 x = 2 * x k.succ := by
    rw [← hp_lhs, hsq_eq, hp_rhs]
  unfold unitDir4 invRad4
  have hne : 2 * rad4 x ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc (2 * rad4 x) * pderiv4 k.succ rad4 x
      = 2 * x k.succ := hEq
    _ = (2 * rad4 x) * (x k.succ * (rad4 x)⁻¹) := by field_simp [ne_of_gt hr_pos]

private theorem pderiv4_invRad4 (k : Fin 3) {x : Vec4} (hx : x ∈ posRadSet4) :
    pderiv4 k.succ invRad4 x = -(invRad4 x * invRad4 x * unitDir4 k x) := by
  have hr_pos : 0 < rad4 x := hx
  have hdiff_r : DifferentiableAt ℝ rad4 x :=
    (contDiffOn_rad4.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_inv : DifferentiableAt ℝ invRad4 x :=
    (contDiffOn_invRad4.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp)
  have hprod : ∀ z ∈ posRadSet4, rad4 z * invRad4 z = 1 :=
    fun z hz => mul_inv_cancel₀ (ne_of_gt hz)
  have hp1 : TruthMines.BlackHoleUniqueness.pderiv4 k.succ (fun z => rad4 z * invRad4 z) x = 0 := by
    have hev : (fun z => rad4 z * invRad4 z) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_posRadSet4.mem_nhds hx) hprod
    rw [TruthMines.BlackHoleUniqueness.pderiv4_eq_of_eventuallyEq hev,
      TruthMines.BlackHoleUniqueness.pderiv4_const]
  rw [TruthMines.BlackHoleUniqueness.pderiv4_mul hdiff_r hdiff_inv] at hp1
  change pderiv4 k.succ rad4 x * invRad4 x + rad4 x * pderiv4 k.succ invRad4 x = 0 at hp1
  rw [pderiv4_rad4 k hx] at hp1
  have hne : rad4 x ≠ 0 := ne_of_gt hr_pos
  apply mul_left_cancel₀ hne
  have hri : rad4 x * invRad4 x = 1 := mul_inv_cancel₀ hne
  calc rad4 x * pderiv4 k.succ invRad4 x
      = -(unitDir4 k x * invRad4 x) := by linarith
    _ = -(1 * (unitDir4 k x * invRad4 x)) := by ring
    _ = -((rad4 x * invRad4 x) * (unitDir4 k x * invRad4 x)) := by rw [hri]
    _ = rad4 x * -(invRad4 x * invRad4 x * unitDir4 k x) := by ring

private theorem pderiv4_unitDir4 (a k : Fin 3) {x : Vec4} (hx : x ∈ posRadSet4) :
    pderiv4 k.succ (unitDir4 a) x =
      invRad4 x * ((if a = k then (1 : ℝ) else 0) - unitDir4 a x * unitDir4 k x) := by
  have hdiff_inv : DifferentiableAt ℝ invRad4 x :=
    (contDiffOn_invRad4.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_c : DifferentiableAt ℝ (fun z : Vec4 => z a.succ) x :=
    TruthMines.BlackHoleUniqueness.differentiableAt_coord4 a.succ x
  change TruthMines.BlackHoleUniqueness.pderiv4 k.succ
    (fun z => z a.succ * invRad4 z) x = _
  rw [TruthMines.BlackHoleUniqueness.pderiv4_mul hdiff_c hdiff_inv,
    TruthMines.BlackHoleUniqueness.pderiv4_coord]
  change (if a.succ = k.succ then (1 : ℝ) else 0) * invRad4 x +
    x a.succ * pderiv4 k.succ invRad4 x = _
  rw [pderiv4_invRad4 k hx]
  have hiff : (if a.succ = k.succ then (1 : ℝ) else 0) = if a = k then 1 else 0 := by
    by_cases hak : a = k
    · subst hak; simp
    · have hne : a.succ ≠ k.succ := fun h => hak (Fin.succ_injective _ h)
      simp [hak, hne]
  rw [hiff]
  unfold unitDir4
  ring

private theorem pderiv4_add_on (μ : Fin 4) {f g : Vec4 → ℝ} {x : Vec4} (hx : x ∈ posRadSet4)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f posRadSet4)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g posRadSet4) :
    pderiv4 μ (fun z => f z + g z) x = pderiv4 μ f x + pderiv4 μ g x :=
  TruthMines.BlackHoleUniqueness.pderiv4_add
    ((hf.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp)) μ

private theorem pderiv4_neg_on (μ : Fin 4) {f : Vec4 → ℝ} {x : Vec4} (_hx : x ∈ posRadSet4)
    (_hf : ContDiffOn ℝ (⊤ : ℕ∞) f posRadSet4) :
    pderiv4 μ (fun z => -f z) x = -pderiv4 μ f x :=
  TruthMines.BlackHoleUniqueness.pderiv4_neg μ

private theorem pderiv4_mul_on (μ : Fin 4) {f g : Vec4 → ℝ} {x : Vec4} (hx : x ∈ posRadSet4)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f posRadSet4)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g posRadSet4) :
    pderiv4 μ (fun z => f z * g z) x = pderiv4 μ f x * g x + f x * pderiv4 μ g x :=
  TruthMines.BlackHoleUniqueness.pderiv4_mul
    ((hf.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (isOpen_posRadSet4.mem_nhds hx)).differentiableAt (by simp)) μ

/-- `n`-th order spatial-derivative radial decay predicate on `{r > 0}`:
`HasDecayJet n s C f` means `f` is `C^∞` on `{r > 0}` and all spatial partial derivatives of order
`m ≤ n` satisfy `|∂^m f(x)| ≤ C / r(x)^{s + m}` (with `C ≥ 0`). -/
private def HasDecayJet : ℕ → ℕ → ℝ → (Vec4 → ℝ) → Prop
  | 0, s, C, f =>
      0 ≤ C ∧ ContDiffOn ℝ (⊤ : ℕ∞) f posRadSet4 ∧
      ∀ x ∈ posRadSet4, |f x| ≤ C / (rad4 x) ^ s
  | n + 1, s, C, f =>
      HasDecayJet n s C f ∧
      ∀ k : Fin 3, HasDecayJet n (s + 1) C (pderiv4 k.succ f)

private theorem HasDecayJet.nonneg {n s : ℕ} {C : ℝ} {f : Vec4 → ℝ}
    (h : HasDecayJet n s C f) : 0 ≤ C := by
  induction n generalizing s f with
  | zero => exact h.1
  | succ _ ih => exact ih h.1

private theorem HasDecayJet.smooth {n s : ℕ} {C : ℝ} {f : Vec4 → ℝ}
    (h : HasDecayJet n s C f) : ContDiffOn ℝ (⊤ : ℕ∞) f posRadSet4 := by
  induction n generalizing s f with
  | zero => exact h.2.1
  | succ _ ih => exact ih h.1

private theorem HasDecayJet.bound0 {n s : ℕ} {C : ℝ} {f : Vec4 → ℝ}
    (h : HasDecayJet n s C f) {x : Vec4} (hx : x ∈ posRadSet4) :
    |f x| ≤ C / (rad4 x) ^ s := by
  induction n generalizing s f with
  | zero => exact h.2.2 x hx
  | succ _ ih => exact ih h.1

private theorem HasDecayJet.mono_const {n s : ℕ} {C C' : ℝ} {f : Vec4 → ℝ}
    (h : HasDecayJet n s C f) (hCC' : C ≤ C') : HasDecayJet n s C' f := by
  induction n generalizing s f with
  | zero =>
      refine ⟨le_trans h.1 hCC', h.2.1, fun x hx => ?_⟩
      have hr : 0 < (rad4 x) ^ s := pow_pos hx s
      exact le_trans (h.2.2 x hx) (div_le_div_of_nonneg_right hCC' hr.le)
  | succ _ ih =>
      exact ⟨ih h.1, fun k => ih (h.2 k)⟩

private theorem HasDecayJet.congr {n s : ℕ} {C : ℝ} {f g : Vec4 → ℝ}
    (h : HasDecayJet n s C f) (hfg : ∀ x ∈ posRadSet4, f x = g x) :
    HasDecayJet n s C g := by
  induction n generalizing s f g with
  | zero =>
      refine ⟨h.1, h.2.1.congr fun x hx => (hfg x hx).symm, fun x hx => ?_⟩
      rw [← hfg x hx]
      exact h.2.2 x hx
  | succ _ ih =>
      refine ⟨ih h.1 hfg, fun k => ih (h.2 k) fun x hx => ?_⟩
      have hev : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (isOpen_posRadSet4.mem_nhds hx) hfg
      unfold pderiv4
      rw [hev.fderiv_eq]

private theorem HasDecayJet.zero_fn (n s : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    HasDecayJet n s C (fun _ => (0 : ℝ)) := by
  induction n generalizing s with
  | zero =>
      refine ⟨hC, contDiffOn_const, fun x hx => ?_⟩
      have hr : 0 < (rad4 x) ^ s := pow_pos hx s
      simp [div_nonneg hC hr.le]
  | succ m ih =>
      refine ⟨ih s, fun k => (ih (s + 1)).congr fun x _ => ?_⟩
      unfold pderiv4
      simp

private theorem HasDecayJet.const (n : ℕ) (c : ℝ) :
    HasDecayJet n 0 |c| (fun _ => c) := by
  induction n with
  | zero =>
      refine ⟨abs_nonneg c, contDiffOn_const, fun _ _ => ?_⟩
      simp
  | succ m ih =>
      refine ⟨ih, fun k => (HasDecayJet.zero_fn m 1 (abs_nonneg c)).congr fun x _ => ?_⟩
      unfold pderiv4
      simp

private theorem HasDecayJet.neg {n s : ℕ} {C : ℝ} {f : Vec4 → ℝ}
    (hf : HasDecayJet n s C f) : HasDecayJet n s C (fun x => -f x) := by
  induction n generalizing s f with
  | zero =>
      refine ⟨hf.1, hf.2.1.neg, fun x hx => ?_⟩
      simpa using hf.2.2 x hx
  | succ _ ih =>
      refine ⟨ih hf.1, fun k => ?_⟩
      exact (ih (hf.2 k)).congr fun x hx => (pderiv4_neg_on k.succ hx hf.smooth).symm

private theorem HasDecayJet.add {n s : ℕ} {CA CB : ℝ} {f g : Vec4 → ℝ}
    (hf : HasDecayJet n s CA f) (hg : HasDecayJet n s CB g) :
    HasDecayJet n s (CA + CB) (fun x => f x + g x) := by
  induction n generalizing s f g with
  | zero =>
      refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun x hx => ?_⟩
      calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
        _ ≤ CA / (rad4 x) ^ s + CB / (rad4 x) ^ s := add_le_add (hf.2.2 x hx) (hg.2.2 x hx)
        _ = (CA + CB) / (rad4 x) ^ s := by ring
  | succ _ ih =>
      refine ⟨ih hf.1 hg.1, fun k => ?_⟩
      exact (ih (hf.2 k) (hg.2 k)).congr fun x hx =>
        (pderiv4_add_on k.succ hx hf.smooth hg.smooth).symm

private theorem HasDecayJet.sub {n s : ℕ} {CA CB : ℝ} {f g : Vec4 → ℝ}
    (hf : HasDecayJet n s CA f) (hg : HasDecayJet n s CB g) :
    HasDecayJet n s (CA + CB) (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private theorem HasDecayJet.mul :
    ∀ {n sA sB : ℕ} {CA CB : ℝ} {f g : Vec4 → ℝ},
      HasDecayJet n sA CA f → HasDecayJet n sB CB g →
      HasDecayJet n (sA + sB) ((2 : ℝ) ^ n * CA * CB) (fun x => f x * g x)
  | 0, sA, sB, CA, CB, f, g, hf, hg => by
      refine ⟨by have := hf.1; have := hg.1; positivity, hf.2.1.mul hg.2.1, fun x hx => ?_⟩
      rw [pow_zero, one_mul, abs_mul, pow_add]
      calc |f x| * |g x|
          ≤ (CA / (rad4 x) ^ sA) * (CB / (rad4 x) ^ sB) :=
            mul_le_mul (hf.2.2 x hx) (hg.2.2 x hx) (abs_nonneg _)
              (div_nonneg hf.1 (pow_pos hx sA).le)
        _ = CA * CB / ((rad4 x) ^ sA * (rad4 x) ^ sB) := by ring
  | n + 1, sA, sB, CA, CB, f, g, hf, hg => by
      have h0 : HasDecayJet n (sA + sB) ((2 : ℝ) ^ n * CA * CB) (fun x => f x * g x) :=
        HasDecayJet.mul hf.1 hg.1
      have hCA : 0 ≤ CA := hf.nonneg
      have hCB : 0 ≤ CB := hg.nonneg
      have hle0 : (2 : ℝ) ^ n * CA * CB ≤ (2 : ℝ) ^ (n + 1) * CA * CB := by
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCA) hCB
      refine ⟨h0.mono_const hle0, fun k => ?_⟩
      have hterm1 : HasDecayJet n ((sA + 1) + sB) ((2 : ℝ) ^ n * CA * CB)
          (fun x => pderiv4 k.succ f x * g x) :=
        HasDecayJet.mul (hf.2 k) hg.1
      have hterm2 : HasDecayJet n (sA + (sB + 1)) ((2 : ℝ) ^ n * CA * CB)
          (fun x => f x * pderiv4 k.succ g x) :=
        HasDecayJet.mul hf.1 (hg.2 k)
      have hEq1 : (sA + 1) + sB = (sA + sB) + 1 := by omega
      have hEq2 : sA + (sB + 1) = (sA + sB) + 1 := by omega
      rw [hEq1] at hterm1
      rw [hEq2] at hterm2
      have hsum := hterm1.add hterm2
      have hsum_c : (2 : ℝ) ^ n * CA * CB + (2 : ℝ) ^ n * CA * CB =
          (2 : ℝ) ^ (n + 1) * CA * CB := by
        rw [pow_succ]; ring
      rw [hsum_c] at hsum
      exact hsum.congr fun x hx => (pderiv4_mul_on k.succ hx hf.smooth hg.smooth).symm

/-- Bootstrap step `n ↦ n + 1` for `invRad4` and `unitDir4 a`: at every order `n : ℕ`, there exists
a constant `C_n ≥ 1` simultaneously bounding `invRad4` (`s = 1`) and `unitDir4 a` (`s = 0`). -/
private theorem exists_decayJet_invRad_and_unitDir :
    ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧ HasDecayJet n 1 C invRad4 ∧
      ∀ a : Fin 3, HasDecayJet n 0 C (unitDir4 a)
  | 0 => by
      refine ⟨1, le_rfl, ?_, ?_⟩
      · refine ⟨by norm_num, contDiffOn_invRad4, fun x hx => ?_⟩
        have hr : 0 < rad4 x := hx
        simp [invRad4, abs_of_pos hr]
      · intro a
        refine ⟨by norm_num, contDiffOn_unitDir4 a, fun x hx => ?_⟩
        simpa using abs_unitDir4_le_one a hx
  | n + 1 => by
      rcases exists_decayJet_invRad_and_unitDir n with ⟨C, hC1, hinv_n, hdir_n⟩
      let C' : ℝ := (2 : ℝ) ^ (2 * n + 1) * C ^ 3 + (2 : ℝ) ^ n * C ^ 2
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
      have hC_le : C ≤ C' := by
        have h1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have h2 : C ≤ C ^ 2 := by nlinarith
        have h3 : (1 : ℝ) * C ≤ (2 : ℝ) ^ n * C ^ 2 :=
          mul_le_mul h1 h2 hC_pos.le (by positivity)
        have h4 : 0 ≤ (2 : ℝ) ^ (2 * n + 1) * C ^ 3 := by positivity
        linarith
      refine ⟨C', le_trans hC1 hC_le, ?_, ?_⟩
      · refine ⟨hinv_n.mono_const hC_le, fun k => ?_⟩
        have h12 : HasDecayJet n (1 + 1) ((2 : ℝ) ^ n * C * C)
            (fun x => invRad4 x * invRad4 x) := hinv_n.mul hinv_n
        have h123 : HasDecayJet n ((1 + 1) + 0)
            ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * C * C) * C)
            (fun x => (invRad4 x * invRad4 x) * unitDir4 k x) := h12.mul (hdir_n k)
        have hneg := h123.neg
        have hle_c : (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C * C) * C ≤ C' := by
          dsimp [C']
          have hrew : (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C * C) * C = (2 : ℝ) ^ (2 * n) * C ^ 3 := by
            have hEq : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
              rw [← pow_add, show n + n = 2 * n by omega]
            calc (2 : ℝ) ^ n * ((2 : ℝ) ^ n * C * C) * C
                = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * C ^ 3 := by ring
              _ = (2 : ℝ) ^ (2 * n) * C ^ 3 := by rw [hEq]
          rw [hrew]
          have hpow : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n + 1) := by
            rw [pow_succ]; linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n))]
          have hm1 : (2 : ℝ) ^ (2 * n) * C ^ 3 ≤ (2 : ℝ) ^ (2 * n + 1) * C ^ 3 :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          have hm2 : 0 ≤ (2 : ℝ) ^ n * C ^ 2 := by positivity
          linarith
        exact (hneg.mono_const hle_c).congr fun x hx => (pderiv4_invRad4 k hx).symm
      · intro a
        refine ⟨(hdir_n a).mono_const hC_le, fun k => ?_⟩
        let δ : ℝ := if a = k then (1 : ℝ) else 0
        have hδ_le : |δ| ≤ C := by
          dsimp [δ]
          split_ifs <;> simp [le_trans zero_le_one hC1, hC1]
        have hconst : HasDecayJet n 0 C (fun _ => δ) :=
          (HasDecayJet.const n δ).mono_const hδ_le
        have hprod_dir : HasDecayJet n (0 + 0) ((2 : ℝ) ^ n * C * C)
            (fun x => unitDir4 a x * unitDir4 k x) := (hdir_n a).mul (hdir_n k)
        have hsub : HasDecayJet n 0 (C + (2 : ℝ) ^ n * C * C)
            (fun x => δ - unitDir4 a x * unitDir4 k x) := hconst.sub hprod_dir
        have hfull : HasDecayJet n (1 + 0)
            ((2 : ℝ) ^ n * C * (C + (2 : ℝ) ^ n * C * C))
            (fun x => invRad4 x * (δ - unitDir4 a x * unitDir4 k x)) := hinv_n.mul hsub
        have hle_c : (2 : ℝ) ^ n * C * (C + (2 : ℝ) ^ n * C * C) ≤ C' := by
          dsimp [C']
          have hrew : (2 : ℝ) ^ n * C * (C + (2 : ℝ) ^ n * C * C) =
              (2 : ℝ) ^ (2 * n) * C ^ 3 + (2 : ℝ) ^ n * C ^ 2 := by
            have hEq : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
              rw [← pow_add, show n + n = 2 * n by omega]
            calc (2 : ℝ) ^ n * C * (C + (2 : ℝ) ^ n * C * C)
                = ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * C ^ 3 + (2 : ℝ) ^ n * C ^ 2 := by ring
              _ = (2 : ℝ) ^ (2 * n) * C ^ 3 + (2 : ℝ) ^ n * C ^ 2 := by rw [hEq]
          rw [hrew]
          have hpow : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n + 1) := by
            rw [pow_succ]; linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n))]
          have hm1 : (2 : ℝ) ^ (2 * n) * C ^ 3 ≤ (2 : ℝ) ^ (2 * n + 1) * C ^ 3 :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          linarith
        exact (hfull.mono_const hle_c).congr fun x hx => (pderiv4_unitDir4 a k hx).symm

/-- `O_3(r⁻¹)` asymptotic flatness decay of `schwarzschildMetric M_mass hM` on `outerEndCylinder4 (2 M)`. -/
theorem schwarzschild_asymptotic_flatness_decay {M_mass : ℝ} (hM : 0 < M_mass) :
    ∃ C_af : ℝ, 0 < C_af ∧
      let g_end : Vec4 → Fin 4 → Fin 4 → ℝ := fun z μ ν =>
        (schwarzschildMetric M_mass hM).form (schwarzschildEndChart hM z)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildEndChart hM) z (basisVec4 μ))
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (schwarzschildEndChart hM) z (basisVec4 ν))
      ∀ x ∈ outerEndCylinder4 (2 * M_mass),
        let r : ℝ := ‖spatialProj4 x‖
        (∀ μ ν : Fin 4, |g_end x μ ν - minkowskiMat4 μ ν| ≤ C_af / r) ∧
        (∀ (k : Fin 3) (μ ν : Fin 4),
          |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
        (∀ (j k : Fin 3) (μ ν : Fin 4),
          |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3) ∧
        (∀ (i j k : Fin 3) (μ ν : Fin 4),
          |pderiv4 i.succ (pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν))) x| ≤
            C_af / r ^ 4) := by
  rcases exists_decayJet_invRad_and_unitDir 3 with ⟨C₃, hC₃_1, hinv3, hdir3⟩
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le zero_lt_one hC₃_1
  let C_af : ℝ := 1024 * M_mass * C₃ ^ 3 + 1
  have hCaf_pos : 0 < C_af := by positivity
  refine ⟨C_af, hCaf_pos, ?_⟩
  intro g_end
  have hgend_eq : ∀ z ∈ outerEndCylinder4 (2 * M_mass), ∀ μ ν : Fin 4,
      g_end z μ ν = minkowskiMat4 μ ν +
        (2 * M_mass * invRad4 z) * kerrSchildNullCovec4 0 z μ * kerrSchildNullCovec4 0 z ν := by
    intro z hz μ ν
    dsimp [g_end]
    rw [mfderiv_schwarzschildEndChart hM hz, schwarzschildMetric_form_eq,
      schwarzschildEndChart_val hM (outerEnd2M_sub_outerEndM hM hz)]
    have hrp : 0 < ‖spatialProj4 z‖ := lt_trans (by positivity) hz
    have hbilin : kerrSchildBilin4 M_mass 0 z (basisVec4 μ) (basisVec4 ν) =
        kerrSchildMetricMat4 M_mass 0 z μ ν := by
      unfold kerrSchildBilin4
      rw [Finset.sum_eq_single μ]
      · rw [Finset.sum_eq_single ν]
        · simp [basisVec4_apply]
        · intro β _ hβ; simp [basisVec4_apply, hβ]
        · intro hν; exact False.elim (hν (Finset.mem_univ ν))
      · intro α _ hα
        apply Finset.sum_eq_zero
        intro β _; simp [basisVec4_apply, hα]
      · intro hμ; exact False.elim (hμ (Finset.mem_univ μ))
    change kerrSchildBilin4 M_mass 0 z (basisVec4 μ) (basisVec4 ν) = _
    rw [hbilin]
    unfold kerrSchildMetricMat4 kerrSchildProfileH invRad4 rad4
    dsimp only
    rw [kerrSchildRadius_zero_spin]
    have hH : 2 * M_mass * ‖spatialProj4 z‖ ^ 3 / (‖spatialProj4 z‖ ^ 4 + 0 ^ 2 * z 3 ^ 2) =
        2 * M_mass * ‖spatialProj4 z‖⁻¹ := by
      field_simp [ne_of_gt hrp]
      ring
    rw [hH]
  have hl_jet : ∀ α : Fin 4, HasDecayJet 3 0 C₃ (fun z => kerrSchildNullCovec4 0 z α) := by
    intro α
    fin_cases α
    · exact ((HasDecayJet.const 3 (1 : ℝ)).mono_const (by simpa using hC₃_1)).congr
        fun _ _ => rfl
    · exact (hdir3 0).congr fun z hz => by
        have hrp : 0 < ‖spatialProj4 z‖ := hz
        simp [kerrSchildNullCovec4, kerrSchildRadius_zero_spin, unitDir4, invRad4, rad4]
        field_simp [ne_of_gt hrp]
    · exact (hdir3 1).congr fun z hz => by
        have hrp : 0 < ‖spatialProj4 z‖ := hz
        simp [kerrSchildNullCovec4, kerrSchildRadius_zero_spin, unitDir4, invRad4, rad4]
        field_simp [ne_of_gt hrp]
    · exact (hdir3 2).congr fun z _ => by
        simp [kerrSchildNullCovec4, kerrSchildRadius_zero_spin, unitDir4, invRad4, rad4,
          div_eq_mul_inv]
  have hpert_jet : ∀ μ ν : Fin 4, HasDecayJet 3 1 C_af
      (fun z => (2 * M_mass * invRad4 z) * kerrSchildNullCovec4 0 z μ *
        kerrSchildNullCovec4 0 z ν) := by
    intro μ ν
    have hc2M : HasDecayJet 3 0 (2 * M_mass) (fun _ => 2 * M_mass) := by
      simpa [abs_of_pos (by positivity : 0 < 2 * M_mass)] using HasDecayJet.const 3 (2 * M_mass)
    have h1 := hc2M.mul hinv3
    rw [zero_add] at h1
    have h2 := h1.mul (hl_jet μ)
    rw [add_zero] at h2
    have h3 := h2.mul (hl_jet ν)
    rw [add_zero] at h3
    have hle : (2 : ℝ) ^ 3 * ((2 : ℝ) ^ 3 * ((2 : ℝ) ^ 3 * (2 * M_mass) * C₃) * C₃) * C₃ ≤ C_af := by
      dsimp [C_af]
      linarith
    exact h3.mono_const hle
  intro x hx
  have hx_pos : x ∈ posRadSet4 := lt_trans (by positivity : 0 < 2 * M_mass) hx
  let pert : Fin 4 → Fin 4 → Vec4 → ℝ := fun μ ν z =>
    (2 * M_mass * invRad4 z) * kerrSchildNullCovec4 0 z μ * kerrSchildNullCovec4 0 z ν
  have hp1_eq : ∀ (μ ν : Fin 4) (k : Fin 3),
      ∀ y ∈ outerEndCylinder4 (2 * M_mass),
        pderiv4 k.succ (fun z => g_end z μ ν) y = pderiv4 k.succ (pert μ ν) y := by
    intro μ ν k y hy
    have hev : (fun z => g_end z μ ν) =ᶠ[𝓝 y] (fun z => minkowskiMat4 μ ν + pert μ ν z) :=
      Filter.mem_of_superset ((isOpen_outerEndCylinder4 (2 * M_mass)).mem_nhds hy)
        fun z hz => hgend_eq z hz μ ν
    have hy_pos : y ∈ posRadSet4 := lt_trans (by positivity : 0 < 2 * M_mass) hy
    change fderiv ℝ (fun z => g_end z μ ν) y (basisVec4 k.succ) =
      pderiv4 k.succ (pert μ ν) y
    rw [hev.fderiv_eq]
    change pderiv4 k.succ (fun z => minkowskiMat4 μ ν + pert μ ν z) y = _
    rw [pderiv4_add_on k.succ hy_pos contDiffOn_const (hpert_jet μ ν).smooth]
    have hc0 : pderiv4 k.succ (fun _ : Vec4 => minkowskiMat4 μ ν) y = 0 := by
      unfold pderiv4; simp
    rw [hc0, zero_add]
  have hp2_eq : ∀ (μ ν : Fin 4) (j k : Fin 3),
      ∀ y ∈ outerEndCylinder4 (2 * M_mass),
        pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) y =
          pderiv4 j.succ (pderiv4 k.succ (pert μ ν)) y := by
    intro μ ν j k y hy
    have hev : pderiv4 k.succ (fun z => g_end z μ ν) =ᶠ[𝓝 y] pderiv4 k.succ (pert μ ν) :=
      Filter.mem_of_superset ((isOpen_outerEndCylinder4 (2 * M_mass)).mem_nhds hy)
        (hp1_eq μ ν k)
    change fderiv ℝ (pderiv4 k.succ (fun z => g_end z μ ν)) y (basisVec4 j.succ) =
      fderiv ℝ (pderiv4 k.succ (pert μ ν)) y (basisVec4 j.succ)
    rw [hev.fderiv_eq]
  have hp3_eq : ∀ (μ ν : Fin 4) (i j k : Fin 3),
      ∀ y ∈ outerEndCylinder4 (2 * M_mass),
        pderiv4 i.succ (pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν))) y =
          pderiv4 i.succ (pderiv4 j.succ (pderiv4 k.succ (pert μ ν))) y := by
    intro μ ν i j k y hy
    have hev : pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) =ᶠ[𝓝 y]
        pderiv4 j.succ (pderiv4 k.succ (pert μ ν)) :=
      Filter.mem_of_superset ((isOpen_outerEndCylinder4 (2 * M_mass)).mem_nhds hy)
        (hp2_eq μ ν j k)
    change fderiv ℝ (pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν))) y (basisVec4 i.succ) =
      fderiv ℝ (pderiv4 j.succ (pderiv4 k.succ (pert μ ν))) y (basisVec4 i.succ)
    rw [hev.fderiv_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ ν
    rw [hgend_eq x hx μ ν, add_sub_cancel_left]
    simpa [rad4] using (hpert_jet μ ν).bound0 hx_pos
  · intro k μ ν
    rw [hp1_eq μ ν k x hx]
    simpa [rad4] using ((hpert_jet μ ν).2 k).bound0 hx_pos
  · intro j k μ ν
    rw [hp2_eq μ ν j k x hx]
    simpa [rad4] using (((hpert_jet μ ν).2 k).2 j).bound0 hx_pos
  · intro i j k μ ν
    rw [hp3_eq μ ν i j k x hx]
    simpa [rad4] using ((((hpert_jet μ ν).2 k).2 j).2 i).bound0 hx_pos

end TruthMines.Results.BlackHoleUniqueness
