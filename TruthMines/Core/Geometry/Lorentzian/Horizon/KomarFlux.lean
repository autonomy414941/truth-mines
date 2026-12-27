module

public import TruthMines.Core.Geometry.Lorentzian.Horizon.KomarSlice
public import TruthMines.Core.Geometry.Lorentzian.Horizon.DomainPullback
public import TruthMines.Core.Geometry.Lorentzian.Horizon.HorizonZerothLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Komar's integral identity, with the intrinsic Ricci source

Integrate the genuine Komar flux on an actual compact smooth domain of a
spacelike slice. Its actual induced metric determines the outward unit
normal, volume measure and boundary measure. The native divergence theorem
and the pointwise Komar divergence prove the complete source identity.
There is no assumed cancellation of the cosmological-constant source.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle MeasureTheory
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
open CurvatureOperator ManifoldDivergence
variable {n : ℕ} {E S M B : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) S] [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin (n+1)))) ∞ S] [T2Space S]
  [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (n+1)) B] [IsManifold (𝓡∂ (n+1)) ∞ B]
  [T2Space B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {G : LorentzianMetric (𝓘(ℝ,E)) M}
local notation "Fld" => PseudoRiemannianMetric.TangentField (𝓘(ℝ,E)) M
local notation "Conn" => CovariantDerivative (𝓘(ℝ,E)) E (TangentSpace (𝓘(ℝ,E)) : M → Type _)
local notation "ConnS" => CovariantDerivative (𝓘(ℝ,EuclideanSpace ℝ (Fin (n+1)))) (EuclideanSpace ℝ (Fin (n+1))) (TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (n+1)))) : S → Type _)
variable (m : SpacelikeMarking G (EuclideanSpace ℝ (Fin (n+1))) S) (A : SmoothSliceDomain (m := n) B S)
variable (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := (𝓘(ℝ,E)))
  (V := (TangentSpace (𝓘(ℝ,E)) : M → Type _)) E ∞ D.toFun U)
variable (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)

/-- The directed Komar flux over the actual manifold boundary of the compact
slice domain. The domain and hypersurface differentials both enter the
actual flux, and the direction convention is `F(di ν,n)`. -/
def komarFluxIntegral (m : SpacelikeMarking G (EuclideanSpace ℝ (Fin (n+1))) S) (A : SmoothSliceDomain (m := n) B S) (D : Conn) (K : Fld) : ℝ :=
  ∫ q : B, komarBilin G.toPseudoRiemannianMetric D K (m.map (A.map q))
    (mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin (n+1)))) (𝓘(ℝ,E)) m.map (A.map q)
      (mfderiv (𝓡∂ (n+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (n+1)))) A.map q (outwardUnitNormal (A.inducedMetric m.inducedMetric) q))) (m.normal (A.map q))
      ∂(boundaryMeasure (A.inducedMetric m.inducedMetric))

/-- The complete Komar integral identity on a genuine compact spacelike
domain. `F = ∇K♭ = ½dK♭` and the sign of the source are the fixed native
conventions. Arbitrary smooth metric-compatible torsion-free connections,
all finite dimensions with a positive-dimensional domain, all compact
smooth domains, and all smooth Killing fields are allowed. -/
theorem komarFluxIntegral_eq_neg_ricci (m : SpacelikeMarking G (EuclideanSpace ℝ (Fin (n+1))) S) (A : SmoothSliceDomain (m := n) B S) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := 𝓘(ℝ,E))
      (V := (TangentSpace 𝓘(ℝ,E) : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (L : (ℝ × (EuclideanSpace ℝ (Fin (n+1)))) ≃L[ℝ] E) (C : ConnS)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff (𝓘(ℝ,E)) ((𝓘(ℝ,E))).tangent ∞ (T% K)) (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn K Set.univ) :
    m.komarFluxIntegral A D K = ∫ q : B,
      -ricciTensor D hs ht (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q)))
        ∂(metricVolumeMeasure (A.inducedMetric m.inducedMetric)) := by
  let Y := m.komarFluxVector D K
  let Z := A.pullbackVector Y
  have hY := m.komarFluxVector_smooth D hs K hK
  have hZ := A.pullbackVector_smooth Y hY
  have hR := A.inducedMetric_riemannian m.inducedMetric m.inducedForm_positive
  have div := riemannian_divergence_theorem (A.inducedMetric m.inducedMetric) hR (hZ.of_le (by simp))
  have eqBoundary : (∫ q : B, (A.inducedMetric m.inducedMetric).form q (Z q) (outwardUnitNormal (A.inducedMetric m.inducedMetric) q) ∂(boundaryMeasure (A.inducedMetric m.inducedMetric))) =
      m.komarFluxIntegral A D K := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      change (A.inducedMetric m.inducedMetric).form q (A.pullbackVector Y q)
        (outwardUnitNormal (A.inducedMetric m.inducedMetric) q) = _
      rw [A.inducedMetric_pair_pullback m.inducedMetric Y q]
      exact m.komarFluxVector_pair D K (A.map q) _
  rw [← eqBoundary,← div]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq,ae_iff]
  refine measure_mono_null (fun q hq => ?_) (metricVolumeMeasure_boundary_eq_zero (A.inducedMetric m.inducedMetric))
  by_contra hnb
  have hqint : (𝓡∂ (n+1)).IsInteriorPoint q := by
    change q ∈ (𝓡∂ (n+1)).interior B
    rw [← ModelWithCorners.compl_boundary]
    exact hnb
  have hdiv := A.metricDivergence_pullback m.inducedMetric Y hY q hqint
  rw [metricDivergence_eq_covDivergence admissibleModel_boundaryless m.inducedMetric C sc st
    (hY.of_le (by simp)) BoundarylessManifold.isInteriorPoint] at hdiv
  rw [m.komarFlux_divergence D hs L C hc ht sc st K hK hk (A.map q)] at hdiv
  exact hq hdiv

/-- In an Einstein spacetime the source is the cosmological Ricci term
rather than zero in general. -/
theorem komarFluxIntegral_eq_einstein_source (m : SpacelikeMarking G (EuclideanSpace ℝ (Fin (n+1))) S) (A : SmoothSliceDomain (m := n) B S) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := 𝓘(ℝ,E))
      (V := (TangentSpace 𝓘(ℝ,E) : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (L : (ℝ × (EuclideanSpace ℝ (Fin (n+1)))) ≃L[ℝ] E) (C : ConnS)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff (𝓘(ℝ,E)) ((𝓘(ℝ,E))).tangent ∞ (T% K)) (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn K Set.univ)
    (lam : ℝ) (hEin : ∀ p : M, ricciTensor D hs ht p = lam • G.form p) :
    m.komarFluxIntegral A D K = -lam * ∫ q : B,
      G.form (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q)))
        ∂(metricVolumeMeasure (A.inducedMetric m.inducedMetric)) := by
  rw [m.komarFluxIntegral_eq_neg_ricci A D hs hc ht L C sc st K hK hk,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    dsimp only
    rw [hEin]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,neg_mul]

/-- The exact volume source for the actual Einstein equation with matter
and arbitrary cosmological constant, without a traceless-source assumption. -/
theorem komarFluxIntegral_eq_matter_source (m : SpacelikeMarking G (EuclideanSpace ℝ (Fin (n+1))) S) (A : SmoothSliceDomain (m := n) B S) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := 𝓘(ℝ,E))
      (V := (TangentSpace 𝓘(ℝ,E) : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (L : (ℝ × (EuclideanSpace ℝ (Fin (n+1)))) ≃L[ℝ] E) (C : ConnS)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff (𝓘(ℝ,E)) ((𝓘(ℝ,E))).tangent ∞ (T% K)) (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn K Set.univ)
    (Λ κ : ℝ) (hn : Module.finrank ℝ E ≠ 2)
    (T : ∀ p : M, TangentSpace (𝓘(ℝ,E)) p →L[ℝ] TangentSpace (𝓘(ℝ,E)) p →L[ℝ] ℝ)
    (hEin : G.EinsteinEquation D hs ht Λ κ T) :
    m.komarFluxIntegral A D K = ∫ q : B,
      -(κ * T (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q))) +
        ((2*Λ - κ * G.toPseudoRiemannianMetric.metricTrace (m.map (A.map q)) (T (m.map (A.map q)))) /
          ((Module.finrank ℝ E : ℝ)-2)) *
            G.form (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q))))
        ∂(metricVolumeMeasure (A.inducedMetric m.inducedMetric)) := by
  have hRic := (G.einsteinEquation_iff_traceReversed D hs ht Λ κ T hn).1 hEin
  rw [m.komarFluxIntegral_eq_neg_ricci A D hs hc ht L C sc st K hK hk]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    dsimp only
    rw [hRic]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- In vacuum with arbitrary cosmological constant and dimension other than
2, the exact Komar source is `−2Λ/(dim−2)` times the normal contraction of
the true Killing field. In particular it vanishes at Λ=0, not at arbitrary Λ. -/
theorem komarFluxIntegral_eq_cosmological_vacuum (m : SpacelikeMarking G (EuclideanSpace ℝ (Fin (n+1))) S) (A : SmoothSliceDomain (m := n) B S) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := 𝓘(ℝ,E))
      (V := (TangentSpace 𝓘(ℝ,E) : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (L : (ℝ × (EuclideanSpace ℝ (Fin (n+1)))) ≃L[ℝ] E) (C : ConnS)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff (𝓘(ℝ,E)) ((𝓘(ℝ,E))).tangent ∞ (T% K)) (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn K Set.univ)
    (Λ κ : ℝ) (hn : Module.finrank ℝ E ≠ 2)
    (hEin : G.EinsteinEquation D hs ht Λ κ (fun _ => 0)) :
    m.komarFluxIntegral A D K = -(2*Λ/((Module.finrank ℝ E : ℝ)-2)) * ∫ q : B,
      G.form (m.map (A.map q)) (m.normal (A.map q)) (K (m.map (A.map q)))
        ∂(metricVolumeMeasure (A.inducedMetric m.inducedMetric)) := by
  have hRic : ∀ p : M, ricciTensor D hs ht p = (2*Λ/((Module.finrank ℝ E : ℝ)-2)) • G.form p := by
    intro p
    have er := ((G.einsteinEquation_iff_traceReversed D hs ht Λ κ (fun _ => 0) hn).1 hEin) p
    rw [er]
    ext u v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,
      smul_eq_mul,map_zero,mul_zero,zero_mul,sub_zero,zero_add]
  exact m.komarFluxIntegral_eq_einstein_source A D hs hc ht L C sc st K hK hk _ hRic

end TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
