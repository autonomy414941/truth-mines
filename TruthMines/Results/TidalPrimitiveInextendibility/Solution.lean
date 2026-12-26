module

public import TruthMines.Results.TidalPrimitiveInextendibility.Statement
import TruthMines.Results.TidalPrimitiveInextendibility.Transport
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2Witness

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

namespace TruthMines.Results.TidalPrimitiveInextendibility

/-- The reverse primitive estimate verifies the new hypothesis on the five-mode
family. This implication is used only to produce the exponent-one witness. -/
private theorem tidal_of_spin
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) :
    HasTidalBlowup H.toSphericalOpticalCollar4 := by
  obtain ⟨u, h₁, h₂⟩ := exists_between H.hu_lt
  have hu : u ∈ Ioo H.u_min H.u_f := ⟨h₁, h₂⟩
  obtain ⟨q, hq, hw⟩ := ae_pointwise_weyl_blowup H
  refine ⟨u, hu, ?_⟩
  filter_upwards [hw u hu] with ξ hξ
  have hmem : ξ ∈ (⋃ i : Fin H.k_charts, (H.e_chart i).source) := by
    rw [H.he_chart_cover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  obtain ⟨a, r, C, θ, ha, hr, hC, hK, hg, hψ⟩ :=
    exists_divergent_generator_of_weyl_blowup H i hq.1 hu hi (hξ i hi) 2 one_lt_two le_rfl
  exact ⟨i, a, r, C, θ, hi, ha, hr, hC, hK, hg,
    (primitive_iff_shear H.toSphericalOpticalCollar4 i (θ := θ) hu ha
      (isCompact_closedBall _ _) hK (fun v hv => ⟨(hg v hv).1, (hg v hv).2.1⟩)).mpr hψ⟩

public theorem single_slice_tidal_primitive_inextendibility :
    Claim.single_slice_tidal_primitive_inextendibility := by
  constructor
  · intro M _ _ _ _ g T S2 _ _ _ _ _ _ _ _ _ hS H h M_ext _ _ _ _ _ g_ext ι he
    have hz := tidal_exit_null H h he
    exact ⟨hz, fun hgh => opticalComponentFutureBoundary4_eq_empty_of_exitSet_zero
      hgh H he.toProperC0 hz⟩
  · obtain ⟨M, t, t₂, c, m, g, T, S, ts, s₂, sc, cn, cp, cs, ms, μ, br, hS, H,
      N, tn, n₂, nc, nm, nn, g', ι, hg, he, hb⟩ := exists_sphericalSpin2_w11_witness
    exact ⟨M, t, t₂, c, m, g, T, S, ts, s₂, sc, cn, cp, cs, ms, μ, br, hS,
      H.toSphericalOpticalCollar4, N, tn, n₂, nc, nm, nn, g', ι, tidal_of_spin H, hg, he, hb⟩

end TruthMines.Results.TidalPrimitiveInextendibility
