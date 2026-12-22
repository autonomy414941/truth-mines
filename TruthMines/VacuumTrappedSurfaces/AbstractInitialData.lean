module

public import TruthMines.Core.Geometry.Lorentzian.SmoothTensorPairing
public import TruthMines.VacuumTrappedSurfaces.EmbeddedInitialForms
public import TruthMines.VacuumTrappedSurfaces.LocalVacuumDevelopment

/-!
# Local spacetime charts from abstract smooth vacuum data

The input consists of the intrinsic positive metric and symmetric second
form on a three-manifold, subject to the vacuum Hamiltonian and momentum
equations on an open chart about each point. No local spacetime, chartwise
development, or selected metric outside the initial manifold is assumed.
-/
@[expose] public section
noncomputable section
open Set Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment (formCoordinates)
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

/-- The ordinary smooth vacuum data constraint on an abstract initial
manifold, in actual smooth coordinates available near each point. -/
structure SmoothVacuumData (h : PseudoRiemannianMetric I₃ S)
    (k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ) : Prop where
  positive : ∀ s (v : TangentSpace I₃ s), v ≠ 0 → 0 < h.form s v v
  symmetric : ∀ s (v w : TangentSpace I₃ s), k s v w = k s w v
  smooth : ContMDiff I₃ ((I₃).prod 𝓘(ℝ,Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)) ∞
    (fun s => TotalSpace.mk' (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) s (k s))
  constraint : ∀ p : S, ∃ (u : OpenPartialHomeomorph S Vec3) (D : Set Vec3),
    u ∈ IsManifold.maximalAtlas I₃ ∞ S ∧ p ∈ u.source ∧ IsOpen D ∧ u p ∈ D ∧ D ⊆ u.target ∧
      SatisfiesVacuumConstraints3 (formCoordinates u h.form) (formCoordinates u k) D

/-- Coordinate solution patches; all metric germs and both fundamental forms
are realized by the actual Einstein Cauchy solver, not postulated by the data. -/
structure LocalDevelopment (h : PseudoRiemannianMetric I₃ S)
    (k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ) (p : S) where
  spatial : OpenPartialHomeomorph S Vec3
  atlas : spatial ∈ IsManifold.maximalAtlas I₃ ∞ S
  center : p ∈ spatial.source
  domain : TopologicalSpace.Opens Vec3
  belongs : spatial p ∈ domain
  target : (domain : Set Vec3) ⊆ spatial.target
  U : TopologicalSpace.Opens Vec4
  metric : LorentzianMetric I₄ U
  contains : initialSlice (spatial p) ∈ U
  vacuum : metric.IsVacuum
  forms : ∀ y ∈ domain, ∀ membership : initialSlice y ∈ U,
    GaussianData.HasInitialFormsAt metric ⟨initialSlice y, membership⟩
      (formCoordinates spatial h.form y) (formCoordinates spatial k y)

theorem SmoothVacuumData.local_development {h : PseudoRiemannianMetric I₃ S}
    {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ}
    (data : SmoothVacuumData h k) (p : S) : Nonempty (LocalDevelopment h k p) := by
  obtain ⟨u,D,hu,pu,oD,pD,dt,constraint⟩ := data.constraint p
  obtain ⟨U,_,G,inU,vac,_,_,_,forms⟩ :=
    GaussianData.local_vacuum_development oD
      (fun i j z hz => (AtlasChart.smooth_bilinear_coordinates h.smooth_form u hu
        (basisVec3 i) (basisVec3 j) (dt hz)).contDiffWithinAt)
      (fun i j z hz => (AtlasChart.smooth_bilinear_coordinates data.smooth u hu
        (basisVec3 i) (basisVec3 j) (dt hz)).contDiffWithinAt) constraint pD
  exact ⟨⟨u,hu,pu,⟨D,oD⟩,pD,dt,U,G,inU,vac,fun y hy hz => (forms y hy hz).2⟩⟩

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
