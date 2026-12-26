module

public import TruthMines.Core.Geometry.Lorentzian.Horizon.KomarSlice
public import TruthMines.Core.Geometry.Lorentzian.Horizon.DomainPullback
public import TruthMines.Core.Geometry.Lorentzian.Horizon.HorizonZerothLaw

/-! # Komar's integral identity, with the intrinsic Ricci source

Integrate the genuine Komar flux on an actual compact smooth domain of a
spacelike slice. Its actual induced metric determines the outward unit
normal, volume measure and boundary measure. The native divergence theorem
and the pointwise Komar divergence prove the complete source identity.
There is no assumed cancellation of the cosmological-constant source.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle MeasureTheory ManifoldDivergence
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
open CurvatureOperator
variable {n : ℕ} {E S M B : Type*}
local notation "Euc" => EuclideanSpace ℝ (Fin (n+1))
local notation "Iₛ" => 𝓘(ℝ,Euc)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "J" => 𝓡∂ (n+1)
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold Iₘ ∞ M]
  [TopologicalSpace S] [ChartedSpace Euc S] [IsManifold Iₛ ∞ S] [T2Space S]
  [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (n+1)) B] [IsManifold J ∞ B]
  [T2Space B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {G : LorentzianMetric Iₘ M}
local notation "Fld" => PseudoRiemannianMetric.TangentField Iₘ M
local notation "Conn" => CovariantDerivative Iₘ E (TangentSpace Iₘ : M → Type _)
local notation "ConnS" => CovariantDerivative Iₛ Euc (TangentSpace Iₛ : S → Type _)
variable (m : SpacelikeMarking G Euc S) (A : SmoothSliceDomain (m := n) B S)
variable (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
  (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
variable (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
local notation "g" => G.toPseudoRiemannianMetric
local notation "hB" => A.inducedMetric m.inducedMetric

/-- The directed Komar flux over the actual manifold boundary of the compact
slice domain. The domain and hypersurface differentials both enter the
actual flux, and the direction convention is `F(di ν,n)`. -/
def komarFluxIntegral (K : Fld) : ℝ :=
  ∫ q : B, komarBilin g D K (m.map (A.map q))
    (mfderiv Iₛ Iₘ m.map (A.map q)
      (mfderiv J Iₛ A.map q (outwardUnitNormal hB q))) (m.normal (A.map q))
      ∂(boundaryMeasure hB)

/-- The complete Komar integral identity on a genuine compact spacelike
domain. `F = ∇K♭ = ½dK♭` and the sign of the source are the fixed native
conventions. Arbitrary smooth metric-compatible torsion-free connections,
all finite dimensions with a positive-dimensional domain, all compact
smooth domains, and all smooth Killing fields are allowed. -/
theorem komarFluxIntegral_eq_neg_ricci (L : (ℝ × Euc) ≃L[ℝ] E) (C : ConnS)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff Iₘ Iₘ.tangent ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K Set.univ) :
    m.komarFluxIntegral A D K = ∫ q : B,
      -ricciTensor D hs ht (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q)))
        ∂(metricVolumeMeasure hB) := by
  let Y := m.komarFluxVector D K
  let Z := A.pullbackVector Y
  have hY := m.komarFluxVector_smooth D hs K hK
  have hZ := A.pullbackVector_smooth Y hY
  have hR := A.inducedMetric_riemannian m.inducedMetric m.inducedForm_positive
  have div := riemannian_divergence_theorem hB hR (hZ.of_le (by simp))
  have eqBoundary : (∫ q : B, hB.form q (Z q) (outwardUnitNormal hB q) ∂(boundaryMeasure hB)) =
      m.komarFluxIntegral A D K := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      rw [A.inducedMetric_pair_pullback m.inducedMetric Y q,m.komarFluxVector_pair D K]
      rfl
  rw [← eqBoundary,← div]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq,ae_iff]
  refine measure_mono_null (fun q hq => ?_) (metricVolumeMeasure_boundary_eq_zero hB)
  by_contra hnb
  have hqint : J.IsInteriorPoint q := by
    change q ∈ J.interior B
    rw [← ModelWithCorners.compl_boundary]
    exact hnb
  have hdiv := A.metricDivergence_pullback m.inducedMetric Y hY q hqint
  rw [metricDivergence_eq_covDivergence admissibleModel_boundaryless m.inducedMetric C sc st
    (hY.of_le (by simp)) BoundarylessManifold.isInteriorPoint] at hdiv
  rw [m.komarFlux_divergence D hs L C hc ht sc st K hK hk (A.map q)] at hdiv
  exact hq hdiv

/-- In an Einstein spacetime the source is the cosmological Ricci term
rather than zero in general. -/
theorem komarFluxIntegral_eq_einstein_source (L : (ℝ × Euc) ≃L[ℝ] E) (C : ConnS)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff Iₘ Iₘ.tangent ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K Set.univ)
    (λ : ℝ) (hEin : ∀ p : M, ricciTensor D hs ht p = λ • G.form p) :
    m.komarFluxIntegral A D K = -λ * ∫ q : B,
      G.form (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q)))
        ∂(metricVolumeMeasure hB) := by
  rw [m.komarFluxIntegral_eq_neg_ricci A D hs hc ht L C sc st K hK hk,← integral_mul_left]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    rw [hEin]
    simp [neg_mul,smul_eq_mul]

/-- In vacuum with arbitrary cosmological constant and dimension other than
2, the exact Komar source is `−2Λ/(dim−2)` times the normal contraction of
the true Killing field. In particular it vanishes at Λ=0, not at arbitrary Λ. -/
theorem komarFluxIntegral_eq_cosmological_vacuum (L : (ℝ × Euc) ≃L[ℝ] E) (C : ConnS)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff Iₘ Iₘ.tangent ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K Set.univ)
    (Λ κ : ℝ) (hn : Module.finrank ℝ E ≠ 2)
    (hEin : G.EinsteinEquation D hs ht Λ κ (fun _ => 0)) :
    m.komarFluxIntegral A D K = -(2*Λ/((Module.finrank ℝ E : ℝ)-2)) * ∫ q : B,
      G.form (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q)))
        ∂(metricVolumeMeasure hB) := by
  have hRic : ∀ p : M, ricciTensor D hs ht p = (2*Λ/((Module.finrank ℝ E : ℝ)-2)) • G.form p := by
    simpa using (G.einsteinEquation_iff_traceReversed D hs ht Λ κ (fun _ => 0) hn).1 hEin
  exact m.komarFluxIntegral_eq_einstein_source A D hs hc ht L C sc st K hK hk _ hRic

end TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
