/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeSourceMass
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSymmetricEndpointSelection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeDiskBounds
import Mathlib.Tactic

/-! # Simultaneous actual small-source endpoint disks for the matched fields

The local superharmonic source is extended by zero only for the
ordinary measurable disk selection theorem. Both selected
moving disks are inside the original source-mass domain; thus
their source integrals are exactly the genuine -Δq integrals,
not those of an unrelated auxiliary source.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem endpoint_disk_in_source_ball {R h s:ℝ}(hR:0<R)
    (hh:h≤R/32)(hs:|s|≤7*R/4):
    ball (microscopicEuclidean (s,0)) (4*h)⊆ball (0:E₂) (3*R):=by
  have hn:‖microscopicEuclidean (s,0)‖=|s|:=by
    rw [←Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
    simp [microscopicEuclidean,Fin.sum_univ_two,Real.sqrt_sq_eq_abs]
  intro z hz
  have H:=mem_ball.mp hz
  have htri:=dist_triangle z (microscopicEuclidean (s,0)) (0:E₂)
  simp only [dist_zero_right,hn] at htri
  rw [mem_ball,dist_zero_right]; linarith

/-- For every prescribed source threshold, a common radius is chosen
before all admissible matched fields. A single positive diameter
parameter then gives both actual small-source endpoint disks. -/
theorem nativeCornerMatchedEdge_select_endpoint_small_mass {Λ r0 δ B d Mmax ε:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hε:0<ε):
    ∃tmin≥2,∃h>0,h≤(Real.pi/64)/32∧
      ∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let R:=Real.pi/64
      let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
      ∃s∈Icc (5*R/4) (7*R/4),
        (IntegrableOn (fun z=>-Δ q z) (ball (microscopicEuclidean (s,0)) (4*h)) volume ∧
          (∫z in ball (microscopicEuclidean (s,0)) (4*h),-Δ q z)≤ε) ∧
        (IntegrableOn (fun z=>-Δ q z) (ball (microscopicEuclidean (-s,0)) (4*h)) volume ∧
          (∫z in ball (microscopicEuclidean (-s,0)) (4*h),-Δ q z)≤ε):=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  obtain ⟨t0,ht0,N,hN,H0⟩:=nativeCornerMatchedEdge_source_mass_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t1,ht1,C,hC,H1⟩:=nativeCornerMatchedEdge_disk_bounds hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨h,hh,hhR,_,Hh⟩:=exists_symmetric_endpoint_small_mass_radius hR hN hε
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),h,hh,hhR,?_⟩
  intro S T left north upper t ht hS hrx hb hM
  let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
  let U:=ball (0:E₂) (3*R)
  let F:=U.indicator (fun z=>-Δ q z)
  obtain ⟨hi,hn,hm⟩:=H0 S T left north upper t ((le_max_left _ _).trans ht) hS hrx hb hM
  have hq:ContDiffOn ℝ ∞ q (ball 0 (4*R)):=
    (H1 S T left north upper t ((le_max_right _ _).trans ht) hS hrx hb hM).1
  obtain ⟨v,hv,_,hlap⟩:=exists_smooth_disk_extension (show 0<3*R by positivity)
    (show 3*R<4*R by linarith) hq
  have hF_eq:F=U.indicator (fun z=>-Δ v z):=by
    funext z
    by_cases hz:z∈U
    · unfold F
      rw [indicator_of_mem hz,indicator_of_mem hz,hlap hz]
    · unfold F
      rw [indicator_of_notMem hz,indicator_of_notMem hz]
  have hF:Measurable F:=by
    rw [hF_eq]
    exact (laplacian_continuous hv).neg.measurable.indicator measurableSet_ball
  have hF0:∀z,0≤F z:=by
    intro z
    by_cases hz:z∈U
    · unfold F
      rw [indicator_of_mem hz]
      exact hn z hz
    · unfold F
      rw [indicator_of_notMem hz]
  have hEq:∀z∈U,F z= -Δ q z:=fun z hz=>indicator_of_mem hz _
  have hFI:IntegrableOn F U volume:=hi.congr_fun (fun z hz=>(hEq z hz).symm) measurableSet_ball
  have hFM:(∫z in U,F z)≤N:=(setIntegral_congr_fun measurableSet_ball hEq).trans_le hm
  obtain ⟨s,hs,hp,hmn⟩:=Hh F hF hF0 hFI hFM
  have hsp:|s|≤7*R/4:=abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
  have hsn:|-s|≤7*R/4:=by rw [abs_neg];exact hsp
  have transfer (x:ℝ)(hx:|x|≤7*R/4)
      (H:IntegrableOn F (ball (microscopicEuclidean (x,0)) (4*h)) volume∧
        (∫z in ball (microscopicEuclidean (x,0)) (4*h),F z)≤ε):
      IntegrableOn (fun z=>-Δ q z) (ball (microscopicEuclidean (x,0)) (4*h)) volume∧
        (∫z in ball (microscopicEuclidean (x,0)) (4*h),-Δ q z)≤ε:=by
    have hsub:=endpoint_disk_in_source_ball hR hhR hx
    have hE:∀z∈ball (microscopicEuclidean (x,0)) (4*h),F z= -Δ q z:=
      fun z hz=>hEq z (hsub hz)
    exact ⟨H.1.congr_fun hE measurableSet_ball,
      (setIntegral_congr_fun measurableSet_ball fun z hz=>(hE z hz).symm).trans_le H.2⟩
  exact ⟨s,hs,transfer s hsp hp,transfer (-s) hsn hmn⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
