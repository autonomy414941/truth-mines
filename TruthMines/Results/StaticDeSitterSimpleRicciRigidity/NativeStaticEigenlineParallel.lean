/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticHalfSpaceReference
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineMetric
public import TruthMines.Core.Geometry.Lorentzian.MetricIsometryNaturality

/-! # Genuine global parallel conformal unit line on the compact cover -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "P" => proj S hgap
local notation "DP" => mfderiv I3 I3 (proj S hgap)

/-- Construct the actual compatible, torsion-free connection of the
cover conformal metric. The reference connection is not assumed
smooth and no regularity conclusion relies on its arbitrary chart choice. -/
def conformalCov : CovariantDerivative I3 Euc3 (TangentSpace I3 : C→Type _) :=
  (conformalMetric S hgap).adjusted (halfSpaceChosenFlat (M:=C))

theorem conformalCov_compatible :
    (conformalMetric S hgap).Compatible (conformalCov S hgap) :=
  (conformalMetric S hgap).adjusted_compatible _

theorem conformalCov_torsionFree : (conformalCov S hgap).torsion=0 :=
  (conformalMetric S hgap).adjusted_torsion_free _ halfSpaceChosenFlat_torsion

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Parallelism of the actual global oriented eigenline, by genuine
local smooth unit eigenvectors and the native Levi-Civita naturality
theorem at the actual covering metric. -/
theorem conformalLine_parallel (z : C) (u : TangentSpace I3 z) :
    conformalCov S hgap (conformalLine S hgap) z u=0 := by
  obtain ⟨U,ν,e,hU,hze,_,hν,hn,he,hm,hvec⟩ := exists_local_smooth_sheet S hgap z
  let W := staticConformalUnitLine S hgap ν
  let pull := VectorField.mpullback I3 I3 P W
  have hr := staticWeylScale_smooth S hgap (P z)
  have hW : ContMDiffAt I3 I3.tangent ∞ (T% W) (P z) :=
    (hr.inv₀ (staticWeylScale_pos S hgap (P z)).ne').smul_section
      ((hν _ (hm hze)).contMDiffAt (hU.mem_nhds (hm hze)))
  have hpull := hW.mpullback_vectorField_preimage (proj_smooth S hgap z)
    (proj_deriv_invertible S hgap z) (by simp)
  have hev : conformalLine S hgap =ᶠ[𝓝 z] pull := by
    filter_upwards [e.open_source.mem_nhds hze] with q hq
    change (staticWeylScale S hgap (P q))⁻¹ • (DP q).inverse (vec S hgap q) =
      (DP q).inverse ((staticWeylScale S hgap (P q))⁻¹ • ν (P q))
    rw [hvec q hq,map_smul]
  have hcov := (conformalCov S hgap).isCovariantDerivativeOn.congr_of_eventuallyEq
    ((conformalLine_smooth S hgap z).mdifferentiableAt (by simp))
    (hpull.mdifferentiableAt (by simp)) Filter.univ_mem hev
  rw [hcov]
  apply (proj_deriv_bijective S hgap z).1
  rw [map_zero]
  have htrans := (conformalMetric S hgap).covariantDerivative_mpullback_of_metric_isometry
    (staticConformalMetric S hgap) P rfl
    (fun q v w=>pullbackMetric_pair S hgap (staticConformalMetric S hgap) q v w)
    (proj_smooth S hgap) (conformalCov S hgap) (staticConformalCov S hgap)
    (conformalCov_compatible S hgap) (conformalCov_torsionFree S hgap)
    (staticConformalCov_compatible S hgap) (staticConformalCov_torsionFree S hgap)
    z W (hW.mdifferentiableAt (by simp)) u
  exact htrans.trans (staticConformalUnitLine_parallel S hgap hU ν hν
    (fun q hq=>⟨hn q hq,he q hq⟩) (hm hze) (DP z u))

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
