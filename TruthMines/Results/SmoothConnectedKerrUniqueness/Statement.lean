/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SmoothConnectedKerrUniqueness.Statement.KerrModel
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global Kerr uniqueness for smooth 4D stationary vacuum connected black holes

Formalizes the unconditional smooth (`C^∞`) 4D asymptotically flat stationary
vacuum (`Ric(G) = 0`) connected-horizon black hole uniqueness theorem natively
on `TruthMines.Core.Geometry.Lorentzian`, without real analyticity (`C^ω`),
without a bifurcation two-sphere (`SBS`) or positive surface gravity (`κ > 0`),
without orthogonal non-trapping (`NT`), without pre-assuming absence of
ergobubbles, and without assuming a local Hawking Killing collar (`Z`) near the
event horizon.

## Model boundary (`REVIEW.md` Item 3)
The domain of outer communications `ℰ` together with an interior collar across
the connected future event horizon `ℋ` is represented in the global stationary
product chart `Ambient4 δ_collar = ℝ × {q ∈ ℝ³ | 1 - δ_collar < ‖q‖}`
(`Exterior4 = ℝ × {q ∈ ℝ³ | 1 < ‖q‖}`, `ℋ = ℝ × S²`, cross-section
`C = {0} × S²`) in which `T = ∂_{x₀} = e0_4` generates the stationary action,
`{x₀ = 0}` is a smooth spacelike Cauchy hypersurface of `(Exterior4, G)`, and
the outer region `{R_end < ‖q‖}` carries harmonic Schwarzschild-monopole `C⁵`
falloff of mass `M_adm > 0`. In the classical abstract formulation
(Chruściel–Costa, *Class. Quantum Grav.* 25 (2008), 235013, Definition 1.1 and
Theorem 4.11; Beig–Chruściel 1996; Lee–Lesourd–Unger 2022), reducing an
abstract `I⁺`-regular connected-horizon spacetime to this global collared
stationary product chart with `M_adm > 0` and vanishing horizon null second
fundamental form is the standard preliminary topological-censorship / harmonic
end-improvement reduction summarized in `README.md`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle TopologicalSpace ContinuousLinearMap
open scoped ContDiff Manifold Topology InnerProductSpace BigOperators

namespace TruthMines.Results.SmoothConnectedKerrUniqueness

open TruthMines.Core.Geometry.Lorentzian

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-- Harmonic Schwarzschild-monopole reference bilinear form
`-(1 - 2 M / ‖q‖) dx₀² + (1 + 2 M / ‖q‖)(dx₁² + dx₂² + dx₃²)` on `SpacetimeModel`. -/
def schwMonopoleForm (M : ℝ) (x : SpacetimeModel) :
    SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ :=
  let r := ‖spatialProj x‖
  ∑ i : Fin 4,
    (if i = 0 then -(1 - 2 * M / r) else (1 + 2 * M / r)) •
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- Extension of `G.form` by zero outside `Ambient4 δ` for `iteratedFDeriv` evaluation
on the open asymptotic end `{R_end < ‖spatialProj x‖} ⊂ Ambient4 δ`. -/
def ambientForm {δ : ℝ} (G : LorentzianMetric I₀ (Ambient4 δ)) (x : SpacetimeModel) :
    SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ :=
  open scoped Classical in
  if hx : x ∈ Ambient4 δ then G.form ⟨x, hx⟩ else 0

/-- Cylindrical-polar parametrization `(√(1 - y²) cos φ, √(1 - y²) sin φ, y)` of the
unit two-sphere `S² ⊂ ℝ³` (`y ∈ [-1, 1]`, `φ ∈ [0, 2π]`, area Jacobian `1`). -/
def sphereParam (y φ : ℝ) : SpaceModel :=
  WithLp.toLp 2 fun i : Fin 3 =>
    if i = 0 then Real.sqrt (1 - y ^ 2) * Real.cos φ
    else if i = 1 then Real.sqrt (1 - y ^ 2) * Real.sin φ
    else y

/-- Point `(0, sphereParam y φ)` on `Ambient4 δ` (`0 < δ`), lying on the horizon
cross-section `C = {0} × S²` whenever `y ∈ [-1, 1]`. -/
def horizonSectionPoint {δ : ℝ} (hδ : 0 < δ) (y φ : ℝ) : Ambient4 δ :=
  ⟨embedSpace4 (sphereParam y φ), by
    change 1 - δ < ‖spatialProj (embedSpace4 (sphereParam y φ))‖
    have hproj : spatialProj (embedSpace4 (sphereParam y φ)) = sphereParam y φ := by
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [spatialProj, embedSpace4, sphereParam]
    rw [hproj]
    have hnorm_sq : 1 ≤ ‖sphereParam y φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp only [Fin.sum_univ_three, sphereParam, WithLp.ofLp_toLp,
        Real.norm_eq_abs, sq_abs]
      norm_num
      by_cases hy : 0 ≤ 1 - y ^ 2
      · have htrig : (Real.sqrt (1 - y ^ 2) * Real.cos φ) ^ 2 +
            (Real.sqrt (1 - y ^ 2) * Real.sin φ) ^ 2 + y ^ 2 =
            (Real.sqrt (1 - y ^ 2)) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) + y ^ 2 := by ring
        rw [htrig, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hy]
        linarith
      · have hy' : 1 - y ^ 2 ≤ 0 := le_of_not_ge hy
        rw [Real.sqrt_eq_zero_of_nonpos hy']
        nlinarith
    have hge1 : 1 ≤ ‖sphereParam y φ‖ := by
      nlinarith [norm_nonneg (sphereParam y φ)]
    linarith⟩

/-- A smooth (`C^∞`) 4D asymptotically flat stationary vacuum black hole exterior
with a single connected non-expanding future event horizon `ℋ = ℝ × S²`.
Neither real analyticity, axisymmetry, circularity, positive surface gravity,
a bifurcation sphere, orthogonal non-trapping, nor a local Hawking Killing collar
is assumed. -/
structure SmoothConnectedVacuumBlackHole4 where
  /-- Interior horizon-collar thickness `0 < δ_collar < 1`. -/
  δ_collar : ℝ
  hδ_pos : 0 < δ_collar
  hδ_lt_one : δ_collar < 1
  /-- Smooth Lorentzian metric on `Ambient4 δ_collar` (signature `−, +, +, +`). -/
  G : LorentzianMetric I₀ (Ambient4 δ_collar)
  /-- Global continuous time orientation on `Ambient4 δ_collar`. -/
  O : TimeOrientation G
  /-- Intrinsic Ricci-flat Einstein vacuum condition `Ric(G) = 0` on `Ambient4 δ_collar`. -/
  vacuum : G.IsVacuum
  /-- `T = ∂_{x₀} = e0_4` is an intrinsic Killing field on `Ambient4 δ_collar`. -/
  stationary_killing :
    G.toPseudoRiemannianMetric.IsIntrinsicKillingOn (fun _ => e0_4) Set.univ
  /-- `{x₀ = 0}` is a genuine smooth Cauchy hypersurface of `(Exterior4, G|_{Exterior4})`. -/
  cauchy_slice :
    (restrictExteriorOrientation4 hδ_pos O).IsCauchyOn
      {p : Exterior4 | p.1.ofLp 0 = 0} Set.univ
  /-- `{x₀ = 0}` is strictly spacelike across `Ambient4 δ_collar` (including `C = {0} × S²`). -/
  slice_spacelike :
    ∀ p : Ambient4 δ_collar, p.1.ofLp 0 = 0 →
      ∀ w : SpacetimeModel, w.ofLp 0 = 0 → w ≠ 0 → 0 < G.form p w w
  /-- Positive ADM mass `M_adm > 0` and harmonic Schwarzschild-monopole `C⁵` end parameters. -/
  M_adm : ℝ
  hM_pos : 0 < M_adm
  ν_decay : ℝ
  hν_pos : 0 < ν_decay
  hν_lt_one : ν_decay < 1
  R_end : ℝ
  hR_end : 1 < R_end
  C_end : ℝ
  hC_end : 0 < C_end
  /-- `C⁵` harmonic Schwarzschild-monopole falloff `G - g_Schw(M_adm) = O₅(r^{-1-ν})`
  on the asymptotic end `{R_end < ‖spatialProj x‖}`. -/
  asymptotic_end :
    ∀ x : SpacetimeModel, R_end < ‖spatialProj x‖ →
      ∀ k : ℕ, k ≤ 5 →
        ‖iteratedFDeriv ℝ k (fun z => ambientForm G z - schwMonopoleForm M_adm z) x‖ ≤
          C_end * ‖spatialProj x‖ ^ (-1 - ν_decay - (k : ℝ))
  /-- `T = e0_4` is future-directed timelike on the asymptotic end `{R_end < ‖q‖}`. -/
  future_at_end :
    ∀ p : Ambient4 δ_collar, R_end < ‖spatialProj p.1‖ →
      G.form p e0_4 e0_4 < 0 ∧ G.form p (O.field p) e0_4 < 0
  /-- Domain-of-outer-communications two-way chronological access between every
  exterior event `p ∈ Exterior4` and the asymptotic end `{R_end < ‖q‖}`. -/
  doc_access :
    ∀ p : Exterior4, ∃ q_past q_fut : Exterior4,
      R_end < ‖spatialProj q_past.1‖ ∧ R_end < ‖spatialProj q_fut.1‖ ∧
      (restrictExteriorOrientation4 hδ_pos O).Chronological q_past p ∧
      (restrictExteriorOrientation4 hδ_pos O).Chronological p q_fut
  /-- Smooth `T`-independent tangential slide field `Y_H` along `C = S²` defining
  the horizon null generator `V = T - Y_H` on `ℋ = {‖q‖ = 1}` (not assumed Killing on `ℰ`). -/
  Y_H : SpaceModel → SpaceModel
  smooth_Y_H : ContDiff ℝ ∞ Y_H
  tangent_Y_H : ∀ q : SpaceModel, ‖q‖ = 1 → ⟪q, Y_H q⟫_ℝ = 0
  /-- `V = e0_4 - Y_H` is null and `G`-orthogonal to `T_p ℋ = {w | ⟪q, spatialProj w⟫ = 0}`. -/
  horizon_null_orthogonal :
    ∀ p : Ambient4 δ_collar, ‖spatialProj p.1‖ = 1 →
      ∀ w : SpacetimeModel, ⟪spatialProj p.1, spatialProj w⟫_ℝ = 0 →
        G.form p (e0_4 - embedSpace4 (Y_H (spatialProj p.1))) w = 0
  /-- `V` is future-directed and positively paired with the outward normal `embedSpace4 q`
  (`ℋ` is a future event horizon). -/
  horizon_future_outward :
    ∀ p : Ambient4 δ_collar, ‖spatialProj p.1‖ = 1 →
      G.form p (O.field p) (e0_4 - embedSpace4 (Y_H (spatialProj p.1))) < 0 ∧
      0 < G.form p (e0_4 - embedSpace4 (Y_H (spatialProj p.1))) (embedSpace4 (spatialProj p.1))
  /-- Vanishing null second fundamental form `G(∇_u V, w) = 0` on `T_p ℋ × T_p ℋ`
  with respect to the intrinsic Levi-Civita connection of `G`. -/
  horizon_nonexpanding :
    ∀ p : Ambient4 δ_collar, ‖spatialProj p.1‖ = 1 →
      ∀ u w : SpacetimeModel,
        ⟪spatialProj p.1, spatialProj u⟫_ℝ = 0 →
        ⟪spatialProj p.1, spatialProj w⟫_ℝ = 0 →
        G.form p
          ((G.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat)
            (fun r : Ambient4 δ_collar => e0_4 - embedSpace4 (Y_H (spatialProj r.1))) p u)
          w = 0

namespace SmoothConnectedVacuumBlackHole4

/-- Restricted Lorentzian metric on the open exterior `Exterior4`. -/
def exteriorMetric (B : SmoothConnectedVacuumBlackHole4) :
    LorentzianMetric I₀ Exterior4 :=
  restrictExteriorMetric4 B.hδ_pos B.G

/-- Restricted time orientation on the open exterior `Exterior4`. -/
def exteriorOrientation (B : SmoothConnectedVacuumBlackHole4) :
    TimeOrientation B.exteriorMetric :=
  restrictExteriorOrientation4 B.hδ_pos B.O

/-- Pole-free `3 × 3` augmented Gram matrix `q ⊗ q + G|_{T_q C}` on `SpaceModel` whose
determinant equals the intrinsic `2 × 2` Riemannian determinant `det(G|_{T_q C})`. -/
def sectionMatrix (B : SmoothConnectedVacuumBlackHole4) (y φ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let q := sphereParam y φ
  let p := horizonSectionPoint B.hδ_pos y φ
  let projTan (u : SpaceModel) : SpaceModel := u - ⟪q, u⟫_ℝ • q
  Matrix.of fun i j : Fin 3 =>
    q.ofLp i * q.ofLp j +
      B.G.form p (embedSpace4 (projTan (EuclideanSpace.single i (1 : ℝ))))
        (embedSpace4 (projTan (EuclideanSpace.single j (1 : ℝ))))

/-- Intrinsic Riemannian area `𝒜` of the horizon cross-section `C = {0} × S²`. -/
def horizonArea (B : SmoothConnectedVacuumBlackHole4) : ℝ :=
  ∫ y in (-1 : ℝ)..1,
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt ((B.sectionMatrix y φ).det)

/-- Extended horizon generator field `V(r) = e0_4 - Y_H(spatialProj r)`. -/
def horizonGeneratorField (B : SmoothConnectedVacuumBlackHole4) :
    PseudoRiemannianMetric.TangentField I₀ (Ambient4 B.δ_collar) :=
  fun r => e0_4 - embedSpace4 (B.Y_H (spatialProj r.1))

/-- Intrinsic pointwise surface gravity `κ(y, φ)` defined by `∇_V V = κ V` on `ℋ`
under the stationary slicing normalization `V(x₀) = 1`. -/
def surfaceGravityAt (B : SmoothConnectedVacuumBlackHole4) (y φ : ℝ) : ℝ :=
  let q := sphereParam y φ
  let p := horizonSectionPoint B.hδ_pos y φ
  let D := B.G.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat
  let V := B.horizonGeneratorField
  B.G.form p (D V p (V p)) (embedSpace4 q) / B.G.form p (V p) (embedSpace4 q)

/-- Area-averaged mean surface gravity `⟨κ⟩ = (1 / 𝒜) ∫_C κ dA_C`. -/
def meanSurfaceGravity (B : SmoothConnectedVacuumBlackHole4) : ℝ :=
  (∫ y in (-1 : ℝ)..1,
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      B.surfaceGravityAt y φ * Real.sqrt ((B.sectionMatrix y φ).det)) /
    B.horizonArea

end SmoothConnectedVacuumBlackHole4

/-- Global stationary time-orientation-preserving isometry from `(Exterior4, B.exteriorMetric)`
onto a Kerr exterior `(KerrExterior4 M a, kerrMetric4 hM a)` with `0 < M = B.M_adm`,
`0 ≤ a ≤ M`, and exact Kerr horizon area and mean surface gravity. -/
def GlobalKerrClassification4 (B : SmoothConnectedVacuumBlackHole4) : Prop :=
  ∃ (M a : ℝ) (hM : 0 < M),
    0 ≤ a ∧ a ≤ M ∧ M = B.M_adm ∧
    B.horizonArea = 8 * Real.pi * M * (M + Real.sqrt (M ^ 2 - a ^ 2)) ∧
    B.meanSurfaceGravity =
      Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * (M + Real.sqrt (M ^ 2 - a ^ 2))) ∧
    ∃ F : OpenPartialHomeomorph Exterior4 (KerrExterior4 M a),
      F.source = Set.univ ∧ F.target = Set.univ ∧
      LorentzianMetric.IsLocalIsometry B.exteriorMetric (kerrMetric4 hM a) F ∧
      (∀ p : Exterior4,
        mfderiv I₀ I₀ (F : Exterior4 → KerrExterior4 M a) p e0_4 = e0_4) ∧
      (∀ p : Exterior4,
        (kerrMetric4 hM a).form (F p) ((kerrTimeOrientation4 hM a).field (F p))
          (mfderiv I₀ I₀ (F : Exterior4 → KerrExterior4 M a) p
            (B.exteriorOrientation.field p)) < 0)

/-- Flagship smooth connected-horizon black hole uniqueness theorem:
every smooth (`C^∞`) 4D asymptotically flat stationary vacuum connected-horizon
black hole exterior is globally stationary and time-orientation-preservingly
isometric to a Kerr exterior of mass `M > 0` and spin `0 ≤ a ≤ M` (covering
Schwarzschild `a = 0`, sub-extremal Kerr `0 < a < M`, and extremal rotating
Kerr `a = M` when `⟨κ⟩ = 0`), with exact Kerr horizon area and mean surface gravity. -/
def Claim.smooth_connected_stationary_vacuum_kerr_uniqueness : Prop :=
  ∀ B : SmoothConnectedVacuumBlackHole4, GlobalKerrClassification4 B

end TruthMines.Results.SmoothConnectedKerrUniqueness
