module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylErnstReduction
public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateCovariance
public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodComparison

/-!
# Native single-rod Robinson–Carter–Mazur boundary-value uniqueness

Connects `WeylNative.NativeWeylVacuumChartOn` directly to
`Prolate.vacuum_ernst_boundary_unique` and `Prolate.prolate_laplacian_covariance`
for any common rod half-length `rod ≥ 0` (covering both non-degenerate
`rod > 0` and extremal `rod = 0`), over two possibly distinct smooth 4D
Ricci-flat circular Weyl charts.

Both prolate meridional charts (`domain rod`) and spherical meridional charts
(`domain 0`, pulled back via `Prolate.toSpherical`) are supported.

As with `Prolate.vacuum_ernst_boundary_unique`, global spacetime circularity,
production of a Killing action, and derivation of the rod-endpoint estimates
from global spacetime regularity are not claimed here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative

noncomputable section

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-- Uniqueness of the axial norm and normalized twist across the full prolate
exterior `domain rod` for any two smooth 4D Ricci-flat circular Weyl charts
sharing a common single rod of half-length `rod ≥ 0` and matching rod/asymptotic
data (`Prolate.MatchedRodData`). -/
theorem native_weyl_prolate_boundary_unique
    {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace SpacetimeModel M₁] [IsManifold I₀ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace SpacetimeModel M₂] [IsManifold I₀ ∞ M₂]
    {g₁ : PseudoRiemannianMetric I₀ M₁}
    {D₁ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₁ → Type _)}
    {hgm₁ : g₁.Compatible D₁} {ht₁ : D₁.torsion = 0}
    {c₁ : OpenPartialHomeomorph M₁ SpacetimeModel}
    {g₂ : PseudoRiemannianMetric I₀ M₂}
    {D₂ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₂ → Type _)}
    {hgm₂ : g₂.Compatible D₂} {ht₂ : D₂.torsion = 0}
    {c₂ : OpenPartialHomeomorph M₂ SpacetimeModel}
    {rod : ℝ} {t₁ φ₁ t₂ φ₂ : ℝ}
    {Ω₁ X₁ w₁ Y₁ Ω₂ X₂ w₂ Y₂ : OrbitPlane → ℝ}
    (h₁ : NativeWeylVacuumChartOn g₁ D₁ hgm₁ ht₁ c₁ rod (domain rod) t₁ φ₁ Ω₁ X₁ w₁ Y₁)
    (h₂ : NativeWeylVacuumChartOn g₂ D₂ hgm₂ ht₂ c₂ rod (domain rod) t₂ φ₂ Ω₂ X₂ w₂ Y₂)
    (hrodData : MatchedRodData rod X₁ Y₁ X₂ Y₂) :
    EqOn X₁ X₂ (domain rod) ∧ EqOn Y₁ Y₂ (domain rod) :=
  vacuum_ernst_boundary_unique h₁.rod_nonneg
    h₁.smooth_X h₁.smooth_Y h₂.smooth_X h₂.smooth_Y h₁.pos_X h₂.pos_X
    (fun _ hp => h₁.current_conservation hp)
    (fun _ hp => h₂.current_conservation hp)
    hrodData

/-- Variant of `native_weyl_prolate_boundary_unique` for comparing a single
native 4D Ricci-flat circular Weyl chart against any `C²` Ernst current
solution `(X₂, Y₂)` (such as the explicit Kerr family). -/
theorem native_weyl_eq_ernst_solution
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
    {g : PseudoRiemannianMetric I₀ M}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _)}
    {hgm : g.Compatible D} {ht : D.torsion = 0}
    {c : OpenPartialHomeomorph M SpacetimeModel}
    {rod : ℝ} {t₀ φ₀ : ℝ}
    {Ω X w Y X₂ Y₂ : OrbitPlane → ℝ}
    (h : NativeWeylVacuumChartOn g D hgm ht c rod (domain rod) t₀ φ₀ Ω X w Y)
    (hX₂ : ContDiffOn ℝ 2 X₂ (domain rod)) (hY₂ : ContDiffOn ℝ 2 Y₂ (domain rod))
    (hpos₂ : ∀ p ∈ domain rod, 0 < X₂ p)
    (hC₂ : ∀ p ∈ domain rod, weightedDivergence directions (weights rod) (current directions X₂ Y₂) p = 0)
    (hrodData : MatchedRodData rod X Y X₂ Y₂) :
    EqOn X X₂ (domain rod) ∧ EqOn Y Y₂ (domain rod) :=
  vacuum_ernst_boundary_unique h.rod_nonneg
    h.smooth_X h.smooth_Y hX₂ hY₂ h.pos_X hpos₂
    (fun _ hp => h.current_conservation hp) hC₂ hrodData

/-- Uniqueness for two smooth 4D Ricci-flat circular Weyl charts presented in
spherical meridional coordinates (`domain 0`), pulled back to a common prolate
rod of any half-length `rod ≥ 0` via `Prolate.toSpherical` and
`Prolate.prolate_laplacian_covariance`. -/
theorem native_weyl_spherical_boundary_unique
    {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace SpacetimeModel M₁] [IsManifold I₀ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace SpacetimeModel M₂] [IsManifold I₀ ∞ M₂]
    {g₁ : PseudoRiemannianMetric I₀ M₁}
    {D₁ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₁ → Type _)}
    {hgm₁ : g₁.Compatible D₁} {ht₁ : D₁.torsion = 0}
    {c₁ : OpenPartialHomeomorph M₁ SpacetimeModel}
    {g₂ : PseudoRiemannianMetric I₀ M₂}
    {D₂ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₂ → Type _)}
    {hgm₂ : g₂.Compatible D₂} {ht₂ : D₂.torsion = 0}
    {c₂ : OpenPartialHomeomorph M₂ SpacetimeModel}
    {rod : ℝ} (hrod : 0 ≤ rod) {t₁ φ₁ t₂ φ₂ : ℝ}
    {Ω₁ X₁ w₁ Y₁ Ω₂ X₂ w₂ Y₂ : OrbitPlane → ℝ}
    (h₁ : NativeWeylVacuumChartOn g₁ D₁ hgm₁ ht₁ c₁ 0 (domain 0) t₁ φ₁ Ω₁ X₁ w₁ Y₁)
    (h₂ : NativeWeylVacuumChartOn g₂ D₂ hgm₂ ht₂ c₂ 0 (domain 0) t₂ φ₂ Ω₂ X₂ w₂ Y₂)
    (hrodData : MatchedRodData rod
      (X₁ ∘ toSpherical rod) (Y₁ ∘ toSpherical rod)
      (X₂ ∘ toSpherical rod) (Y₂ ∘ toSpherical rod)) :
    EqOn X₁ X₂ (domain 0) ∧ EqOn Y₁ Y₂ (domain 0) := by
  let σ₀ := deviation X₁ Y₁ X₂ Y₂
  let σ := σ₀ ∘ toSpherical rod
  have hO0 : IsOpen (domain 0) := isOpen_domain 0
  have hσ₀ (p : OrbitPoint) (hp : p ∈ domain 0) : ContDiffAt ℝ 2 σ₀ p :=
    deviation_contDiffAt_of_pos
      (h₁.smooth_X.contDiffAt (hO0.mem_nhds hp)) (h₁.smooth_Y.contDiffAt (hO0.mem_nhds hp))
      (h₂.smooth_X.contDiffAt (hO0.mem_nhds hp)) (h₂.smooth_Y.contDiffAt (hO0.mem_nhds hp))
      (h₁.pos_X p hp) (h₂.pos_X p hp)
  have hsub₀ (p : OrbitPoint) (hp : p ∈ domain 0) :
      0 ≤ weightedLaplacian directions (weights 0) σ₀ p :=
    (native_weyl_mazur_comparison h₁ h₂ hp).2.1
  have hpos₁ (p : OrbitPoint) (hp : p ∈ domain rod) : 0 < (X₁ ∘ toSpherical rod) p :=
    h₁.pos_X _ (toSpherical_mem hrod hp)
  have hpos₂ (p : OrbitPoint) (hp : p ∈ domain rod) : 0 < (X₂ ∘ toSpherical rod) p :=
    h₂.pos_X _ (toSpherical_mem hrod hp)
  have hσ (p : OrbitPoint) (hp : p ∈ domain rod) : ContDiffAt ℝ 2 σ p :=
    (hσ₀ _ (toSpherical_mem hrod hp)).comp p (toSpherical_contDiffAt hrod hp)
  have hsub (p : OrbitPoint) (hp : p ∈ domain rod) :
      0 ≤ weightedLaplacian directions (weights rod) σ p := by
    change 0 ≤ weightedLaplacian directions (weights rod) (σ₀ ∘ toSpherical rod) p
    rw [prolate_laplacian_covariance hrod hp (hσ₀ _ (toSpherical_mem hrod hp))]
    exact mul_nonneg (div_nonneg (prolateVolume_pos hrod hp).le (sq_nonneg _))
      (hsub₀ _ (toSpherical_mem hrod hp))
  have hEq := matchedRod_eq_of_subharmonic_deviation hrod hpos₁ hpos₂ hσ hsub hrodData
  have hpt (p : OrbitPoint) (hp : p ∈ domain 0) : X₁ p = X₂ p ∧ Y₁ p = Y₂ p := by
    obtain ⟨q, hq, hqp⟩ := toSpherical_surjectiveOn_zero hrod hp
    exact ⟨by simpa only [Function.comp_apply, hqp] using hEq.1 hq,
      by simpa only [Function.comp_apply, hqp] using hEq.2 hq⟩
  exact ⟨fun p hp => (hpt p hp).1, fun p hp => (hpt p hp).2⟩

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative
