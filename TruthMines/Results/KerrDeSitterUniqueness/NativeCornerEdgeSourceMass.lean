/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeDiskBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawCompactBandMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs

/-! # Actual reflected edge source mass on the fixed observation disk -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem edgeSource_actual_compact_subset (upper:Bool):
    closedBall (microscopicEuclidean (0,cornerNormalOffset upper)) (3*(Real.pi/64))⊆
      if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
      else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12):=by
  intro z hz
  let c:=microscopicEuclidean (0,cornerNormalOffset upper)
  have hn:‖z-c‖≤3*(Real.pi/64):=by simpa [c,mem_closedBall,dist_eq_norm] using hz
  have h1:=abs_le.mp ((microscopic_coordinate_abs_le (z-c) 1).trans hn)
  change -(3*(Real.pi/64))≤z 1-c 1 ∧ z 1-c 1≤3*(Real.pi/64) at h1
  cases upper <;> simp [nativeCornerStrip,cornerNormalOffset,c,microscopicEuclidean] at h1 ⊢ <;>
    constructor <;> linarith [Real.pi_pos]

/-- A common finite true source mass for the two evenly reflected edge
potentials; it is the existing compact raw mass transported to the edge. -/
theorem nativeCornerMatchedEdge_source_mass_bound {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
      IntegrableOn (fun z=>-Δ q z) (ball 0 (3*(Real.pi/64))) ∧
      (∀z∈ball 0 (3*(Real.pi/64)),0≤-Δ q z)∧
      (∫z in ball 0 (3*(Real.pi/64)),-Δ q z)≤N:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  have hball (upper:Bool):
      closedBall (microscopicEuclidean (0,cornerNormalOffset upper)) (3*R)⊆
        if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
        else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12):=by
    exact edgeSource_actual_compact_subset upper
  obtain ⟨t0,ht0,N0,hN0,H0⟩:=nativeCorner_raw_compact_moments hr hry hrδ hδ hδπ hB hd hMmax
    (upper:=false) (isCompact_closedBall _ _) (hball false)
  obtain ⟨t1,ht1,N1,hN1,H1⟩:=nativeCorner_raw_compact_moments hr hry hrδ hδ hδπ hB hd hMmax
    (upper:=true) (isCompact_closedBall _ _) (hball true)
  obtain ⟨t2,ht2,N2,hN2,H2⟩:=nativeCornerMatchedEdge_disk_bounds hΛ hr hry hrδ hδ hδπ hB hd hMmax
  let tmin:=max t2 (max t0 t1)
  refine ⟨tmin,ht2.trans (le_max_left _ _),max N0 N1,hN0.trans (le_max_left _ _),?_⟩
  intro S T left north upper t ht hS hrx hb hM q
  obtain ⟨hq,hp,hneg,_,_,_⟩:=H2 S T left north upper t ((le_max_left _ _).trans ht) hS hrx hb hM
  let W:=cornerRetainedOrbitW S T left north upper r0 B
  let u:=cornerNormalizedPull 1 t W
  let c:=microscopicEuclidean (0,cornerNormalOffset upper)
  let A:=horizonAffineEquiv 0 (cornerNormalOffset upper) false
  let K:=closedBall c (3*R)
  have hA (z:E₂):A z=c+z:=by
    change horizonAffine (c 0) (c 1) false z=c+z
    exact center_affine_eq_add c z
  have hpre:A⁻¹' ball c (3*R)=ball 0 (3*R):=by
    ext z
    change dist (A z) c<3*R↔dist z 0<3*R
    rw [hA,dist_eq_norm,dist_zero_right,show c+z-c=z by abel]
  have hraw:IntegrableOn (fun z=>|Δ u z|) K∧(∫z in K,|Δ u z|)≤max N0 N1:=by
    cases upper
    · have J:=(H0 S T left north t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) hrx hb hM).1
      exact ⟨J.1,J.2.trans (le_max_left _ _)⟩
    · have J:=(H1 S T left north t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) hrx hb hM).1
      exact ⟨J.1,J.2.trans (le_max_right _ _)⟩
  have hW (z:E₂)(hz:z∈ball 0 (3*R)):
      ContDiffAt ℝ ∞ W (cornerMatchedEdgeEquiv upper t z):=by
    have hc:=cornerMatchedEdge_coords (R:=3*R) (by dsimp [R];linarith [Real.pi_pos])
      (ht2.trans ((le_max_left _ _).trans ht)) (ball_subset_closedBall hz) upper
    have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
    have hy:r0<Real.pi:=by linarith [Real.pi_pos]
    cases upper
    · exact logCornerW_reflected_smoothAt S T left north hr hx hy _ hc.1 hc.2
    · exact logCornerw_reflected_smoothAt S T left north hr hx hy hc.1 hc.2
  have hEq (z:E₂)(hz:z∈ball 0 (3*R)):-Δ q z=|Δ u (A z)|:=by
    have hWz:=hW z hz
    have hU:ContDiffAt ℝ ∞ u (A z):=cornerNormalizedPull_smoothAt 1 t hWz
    have heq:q=(u∘horizonAffine 0 (cornerNormalOffset upper) false)-
      (fun _=>nativeCornerRetainedReference S T left north r0 t):=by
      unfold q nativeCornerMatchedEdgeQ
      rw [cornerMatchedEdgePull_eq]
      rfl
    rw [heq,((hU.comp z (horizonAffine_smooth 0 (cornerNormalOffset upper) false).contDiffAt).of_le (by simp)).laplacian_sub
      contDiffAt_const,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero,
      horizonAffine_laplacian _ _ _ hU]
    rw [abs_of_nonpos]
    · rfl
    · have hn:=hneg z hz
      rwa [heq,((hU.comp z (horizonAffine_smooth 0 (cornerNormalOffset upper) false).contDiffAt).of_le (by simp)).laplacian_sub
        contDiffAt_const,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero,
        horizonAffine_laplacian _ _ _ hU] at hn
  have hpres:MeasurePreserving A volume volume:=horizonAffine_preserving _ _ _
  have hi:IntegrableOn (fun z=>|Δ u (A z)|) (ball 0 (3*R)):=by
    rw [←hpre]
    exact (hpres.integrableOn_comp_preimage A.measurableEmbedding).mpr (hraw.1.mono_set ball_subset_closedBall)
  have hcv:(∫z in ball 0 (3*R),|Δ u (A z)|)=∫z in ball c (3*R),|Δ u z|:=by
    rw [←hpre]
    conv_rhs=>rw [←hpres.map_eq,setIntegral_map_equiv]
  have hn(z:E₂)(hz:z∈ball 0 (3*R)):0≤-Δ q z:=neg_nonneg.mpr (hneg z hz)
  refine ⟨hi.congr_fun (fun z hz=>(hEq z hz).symm) measurableSet_ball,hn,?_⟩
  rw [setIntegral_congr_fun measurableSet_ball hEq,hcv]
  exact (setIntegral_mono_set hraw.1 (Eventually.of_forall (fun _=>abs_nonneg _))
    (Eventually.of_forall ball_subset_closedBall)).trans hraw.2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
