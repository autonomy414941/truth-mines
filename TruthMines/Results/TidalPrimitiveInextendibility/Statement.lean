module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement

/-!
# A single null hypersurface test for weak null singularities

Sbierski (arXiv:2409.18838, Remark 3.38) suggests testing a second integral of the
square of a curvature primitive at Christodoulou regularity. We use a generatorwise
version on one incoming-shift optical collar. This differs from the spatially averaged
condition (4.39) of Luk–Sbierski (arXiv:2604.04877). No transfer from (4.39) is assumed
or claimed. Compare also Li (hexagon:2612.01346v1, Corollary 4.4 and Remark 6.4).

The curvature is evaluated along actual generators. The two explicit factors of
the affine null field inside Riemann and the single affine integration density
outside it are important. The screen frame is Gram–Schmidt in the indicated chart.
Only the auxiliary reference sphere is round. The physical metric, shift and lapse
may depend on all four coordinates.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

namespace TruthMines.Results.TidalPrimitiveInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
  {h_S2 : PseudoRiemannianMetric I₂ S2}

/-- Complex trace-free tidal curvature times the affine integration density. -/
def tidalDensity (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    (u v : ℝ) (ϑ : S2) : ℂ :=
  let q := H.Φ u v ϑ
  let dv_vec := curveVelocity (I := I₄) (fun s => H.Φ u s ϑ) v
  let ι_tan := mfderiv I₂ I₄ (fun z => H.Φ u v z) ϑ
  let L_vec := dv_vec + ι_tan (H.b_v u v ϑ)
  let E₄ := (H.Ω_sq u v ϑ)⁻¹ • L_vec
  let gs := gramSchmidtScreenBasis2 (H.γ_screen u v) (H.e_chart i) ϑ
  let E₁ := ι_tan gs.1
  let E₂ := ι_tan gs.2
  let R_eval := (CurvatureOperator.loweredRiemann g.toPseudoRiemannianMetric
    H.C_LC H.hreg_LC H.htorsion_LC q).eval
  let R₁₁ : ℝ := R_eval E₄ E₁ E₄ E₁
  let R₂₂ : ℝ := R_eval E₄ E₂ E₄ E₂
  let R₁₂ : ℝ := R_eval E₄ E₁ E₄ E₂
  let psi_tf : ℂ := ((-(1 / 2 : ℝ) * (R₁₁ - R₂₂) : ℝ) : ℂ) - Complex.I * (R₁₂ : ℂ)
  (H.Ω_sq u v ϑ : ℂ) * (-psi_tf)

/-- No square-integrable primitive on the generator. Equivalently, integrating the
smooth density from any interior point gives a function of infinite square integral.
The additive constant is immaterial on the finite interval. -/
def PrimitiveDiverges (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    (u a : ℝ) (θ : S2) : Prop :=
  ¬ ∃ P : ℝ → ℂ, ContinuousOn P (Ico a 0) ∧ (∀ v ∈ Ioo a 0,
    HasDerivAt P (tidalDensity H i u v (H.flow_bv u a v θ)) v) ∧
    MemLp P 2 (volume.restrict (Ico a 0))

/-- On a single cut in the longitudinal variable, almost every terminal label
is reached by a divergent generator in a compact chart ball at speed O(|v|)
in distance to the label. -/
def HasTidalBlowup (H : SphericalOpticalCollar4 g T h_S2) : Prop :=
  ∃ u ∈ Ioo H.u_min H.u_f,
    ∀ᵐ ξ ∂(ManifoldDivergence.metricVolumeMeasure h_S2),
      ∃ (i : Fin H.k_charts) (a r C : ℝ) (θ : S2),
        ξ ∈ (H.e_chart i).source ∧ a ∈ Ioo (-H.δ₀) 0 ∧ 0 < r ∧ 0 < C ∧
        Metric.closedBall (H.e_chart i ξ) r ⊆ (H.e_chart i).target ∧
        (∀ v ∈ Ico a 0,
          let η := H.flow_bv u a v θ
          η ∈ (H.e_chart i).source ∧
          H.e_chart i η ∈ Metric.closedBall (H.e_chart i ξ) r ∧
          ‖H.e_chart i η - H.e_chart i ξ‖ ≤ C * |v|) ∧
        PrimitiveDiverges H i u a θ

/-- A divergent tidal primitive on a single null hypersurface excludes positive
exit measure and, under global hyperbolicity, component-confined future crossings
in arbitrary continuous extensions with locally square-integrable weak derivatives.
The second part gives a nonvacuous globally hyperbolic example with a continuous Sobolev crossing
at exponent one. No field equation is imposed on the example or on extensions. -/
def Claim.single_slice_tidal_primitive_inextendibility : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (S2 : Type) [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2)
    (H : SphericalOpticalCollar4 g T h_S2),
    HasTidalBlowup H →
      ∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
        [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
        (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
        IsProperC0W1pLocExtension4 2 g g_ext ι →
        (∀ B : UnderGraphBoundaryChart4 g T g_ext ι,
          volume (opticalHorizonExitSet4 B H) = 0) ∧
        (IsGloballyHyperbolicSpacetime4 g T →
          opticalComponentFutureBoundary4 g T H g_ext ι = ∅)) ∧
  (∃ (M : Type) (tsM : TopologicalSpace M),
    letI : TopologicalSpace M := tsM
    ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
      letI : ChartedSpace Vec4 M := csM
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
        (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
        (S2 : Type) (tsS : TopologicalSpace S2),
        letI : TopologicalSpace S2 := tsS
        ∃ (_ : T2Space S2) (_ : SecondCountableTopology S2)
          (_ : ConnectedSpace S2) (_ : CompactSpace S2)
          (csS : ChartedSpace Vec2 S2),
          letI : ChartedSpace Vec2 S2 := csS
          ∃ (_ : IsManifold 𝓘(ℝ, Vec2) ∞ S2)
            (msS : MeasurableSpace S2),
            letI : MeasurableSpace S2 := msS
            ∃ (_ : BorelSpace S2)
              (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2)
              (H : SphericalOpticalCollar4 g T h_S2)
              (M_ext : Type) (tsE : TopologicalSpace M_ext),
              letI : TopologicalSpace M_ext := tsE
              ∃ (_ : T2Space M_ext) (csE : ChartedSpace Vec4 M_ext),
                letI : ChartedSpace Vec4 M_ext := csE
                ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
                  (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
                  HasTidalBlowup H ∧ IsGloballyHyperbolicSpacetime4 g T ∧
                  IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) g g_ext ι ∧
                  (opticalComponentFutureBoundary4 g T H g_ext ι).Nonempty)

end TruthMines.Results.TidalPrimitiveInextendibility
