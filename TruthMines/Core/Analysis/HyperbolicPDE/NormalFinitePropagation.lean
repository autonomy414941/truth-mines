module

public import TruthMines.Core.Analysis.HyperbolicPDE.NormalAction
public import TruthMines.Core.Analysis.HyperbolicPDE.FinitePropagation
import Mathlib.Tactic.FieldSimp

/-!
# Domain of dependence in a normal Lorentzian slicing

The speed condition uses the actual induced metric and its inverse. The physical source is
unrestricted outside the domain swept out by the moving sublevel set.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Core.Analysis.HyperbolicPDE.NormalSpacelikeSlices

variable {E H M F K S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace S] [ChartedSpace K S] [IsManifold J ∞ S] [FiniteDimensional ℝ F]
  {g : LorentzianMetric I M} (Q : NormalSpacelikeSlices I J (S := S) g)

/-- The squared lapse times the spatial dual-metric length of the front covector.
The relative determinant density does not appear in a characteristic speed. -/
def frontSpeedSq (ψ : S → ℝ) (r : ℝ) (x : S) : ℝ :=
  Q.lapse r x ^ 2 * spatialD J ψ x
    ((spacelikeFlatEquiv I J g (Q.slice r) x (Q.spacelike r x)).symm (spatialD J ψ x))

variable [MeasurableSpace S] [CompactSpace S] [BorelSpace S]

/-- A regular stationary scalar wave on a compact normal slicing with zero data on an
initial open sublevel has zero displacement and velocity on the shrinking sublevel. The
speed bound is independent of the reference time and density. No condition on the forcing
outside the intervening open sublevels, or on the level boundary, is imposed. -/
def StationaryWaveDomainOfDependence (ref : ℝ) (μ : Measure S) : Prop :=
  ∀ (T : Set ℝ), IsOpen T → ∀ (K₀ R c : ℝ), 0 ≤ c →
    GrowthControlledOn (Q.waveCoefficients ref) T K₀ →
    ∀ (ψ : S → ℝ), ContMDiff J 𝓘(ℝ, ℝ) 1 ψ →
    (∀ r ∈ T, ∀ x, Q.frontSpeedSq ψ r x ≤ c ^ 2) →
    ∀ (u v b F₀ : ℝ → S → ℝ),
    VariationalRegularityOn (Q.waveCoefficients ref) T u v b (Q.weightedSource ref F₀) →
    Q.IsStationaryWaveOn ref μ T u v F₀ →
    ∀ (s t : ℝ), s ≤ t → Icc s t ⊆ T →
    EqOn (u s) (fun _ => 0) {x | ψ x < R} →
    EqOn (v s) (fun _ => 0) {x | ψ x < R} →
    (∀ r ∈ Icc s t, EqOn (F₀ r) (fun _ => 0) {x | ψ x < R - c * (r-s)}) →
    EqOn (u t) (fun _ => 0) {x | ψ x < R - c * (t-s)} ∧
      EqOn (v t) (fun _ => 0) {x | ψ x < R - c * (t-s)}

omit [MeasurableSpace S] [CompactSpace S] [BorelSpace S] in
/-- All positive lapse and density factors cancel in the front-speed comparison.
In particular the choice of a reference slice volume does not change the cone. -/
private theorem coefficient_front_speed (ref r : ℝ) (x : S) (ψ : S → ℝ) (c : ℝ)
    (h : Q.frontSpeedSq ψ r x ≤ c ^ 2) :
    (Q.waveCoefficients ref).form r x (spatialD J ψ x) (spatialD J ψ x) ≤
      c ^ 2 * (Q.waveCoefficients ref).mass r x := by
  let ξ := spatialD J ψ x
  let L := spacelikeFlatEquiv I J g (Q.slice r) x (Q.spacelike r x)
  let N := Q.lapse r x
  let ν := Q.relativeVolumeDensity ref r x
  have hN : 0 < N := Q.lapse_pos r x
  have hν : 0 < ν := Q.relativeVolumeDensity_pos ref r x
  have hξ : g.sliceFlat J (Q.slice r) x (L.symm ξ) = ξ := by
    rw [← spacelikeFlatEquiv_apply I J g (Q.slice r) x (Q.spacelike r x)]
    exact L.apply_symm_apply ξ
  have hform := Q.waveCoefficients_flat ref r x (L.symm ξ) ξ
  rw [hξ] at hform
  change (Q.waveCoefficients ref).form r x ξ ξ ≤ c ^ 2 * (ν / N)
  rw [hform]
  change N * ν * ξ (L.symm ξ) ≤ c ^ 2 * (ν/N)
  calc
    N * ν * ξ (L.symm ξ) = (ν/N) * (N^2 * ξ (L.symm ξ)) := by field_simp [hN.ne']
    _ ≤ (ν/N) * c^2 := mul_le_mul_of_nonneg_left h (div_pos hν hN).le
    _ = _ := mul_comm _ _

/-- Finite propagation from the first variation of the true Lorentzian scalar-wave action.
Both initial data vanish on the initial open sublevel, but the physical forcing need only
vanish **inside** the swept-out domain and may be arbitrary elsewhere. -/
theorem stationary_wave_domain_of_dependence (ref : ℝ) (μ : Measure S)
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] :
    Q.StationaryWaveDomainOfDependence ref μ := by
  intro T hT K₀ R c hc hg ψ hψ speed u v b F₀ hr hw s t hst hin u₀ v₀ localSource
  have hsp := Q.spacetimeWeak_of_stationary ref μ hT hr hw
  have hs := weakWaveOn_of_spacetime (Q.waveCoefficients ref) μ hT hr hsp
  apply waveFiniteSpeedOfPropagation (Q.waveCoefficients ref) μ hT hr.toWaveRegularityOn hs
    K₀ R c hc hg ψ hψ (fun r hrT x => Q.coefficient_front_speed ref r x ψ c (speed r hrT x))
    s t hst hin _ u₀ v₀
  intro r hrI x hx
  simp [weightedSource, localSource r hrI hx]

end TruthMines.Core.Analysis.HyperbolicPDE.NormalSpacelikeSlices
