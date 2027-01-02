/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferenceH1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAnnularDifferenceBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerSourceSmallBall
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import Mathlib.Tactic

/-! # Actual interior pointwise difference and small source balls

The common matched value and derivative moments bound a true annulus
around each point in a fixed interior strip. Translation preserves
the ordinary flat energy. The actual drift comparison gives a local
pointwise bound for the difference, so the already verified nested
capacity estimate makes both actual sources small on a common
smaller ball. No limiting measure is needed for this local estimate.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem planarGradient_sq_eq_gradSq (f:E₂ → ℝ)(z:E₂):
    ‖planarGradient f z‖^2=gradSq f z:=by
  rw [EuclideanSpace.norm_sq_eq]
  unfold gradSq
  apply Finset.sum_congr rfl
  intro i _
  simp [planarGradient,Real.norm_eq_abs,sq_abs]

theorem cornerInterior_time_translate (t:ℝ)(z:E₂):
    horizonAffine t 0 false z=microscopicEuclidean (t,0)+z:=by
  have h:=horizonAffine_coords t 0 false z
  ext i
  fin_cases i
  · simpa [microscopicEuclidean] using h.1
  · simpa [microscopicEuclidean] using h.2

theorem cornerInterior_time_translate_dist (t:ℝ)(z c:E₂):
    dist (horizonAffine t 0 false z) (horizonAffine t 0 false c)=dist z c:=by
  rw [cornerInterior_time_translate,cornerInterior_time_translate,dist_eq_norm,dist_eq_norm]
  congr 1
  abel

/-- Uniform interior control of the actual difference on a common
smaller disk, with the actual domain and bounded twist also supplied. -/
theorem nativeCorner_interior_difference_pointwise_uniform {Λ r0 δ B d Mmax η:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hη:0<η)(hη':η<Real.pi/4):
    ∃tmin≥2,∃R>0,∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 → 
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B)  → 
      nativePolarNormalization S T r0 δ B d≤Mmax  → 
      ∀c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
      let c':=horizonAffine t 0 false c
      closedBall c' R⊆logCornerDifferenceDomain S left north r0∧
      (∀z∈closedBall c' R,|logCornerTwistPlane S T left north r0 z|≤B)∧
      (∀z∈closedBall c' R,|logCornerDifferencePlane S T left north r0 z|≤C):=by
  let l:=min (η/2) (Real.pi/10)
  let u:=max (Real.pi/2-η/2) (Real.pi/3)
  have hl:0<l:=lt_min (by positivity) (by positivity)
  have hlu:l<u:=lt_of_le_of_lt (min_le_right _ _) ((by linarith [Real.pi_pos] : Real.pi/10<Real.pi/3).trans_le (le_max_right _ _))
  have hu:u<Real.pi/2:=max_lt (by linarith) (by linarith [Real.pi_pos])
  have hlD:l≤Real.pi/8-Real.pi/512:=(min_le_right _ _).trans (by linarith [Real.pi_pos])
  have huD:Real.pi/8+Real.pi/512≤u:=(by linarith [Real.pi_pos] : Real.pi/8+Real.pi/512≤Real.pi/3).trans (le_max_right _ _)
  obtain ⟨tmin,htmin,N,hN,H⟩:=nativeCorner_interior_difference_H1_on_subset hΛ hr hry hrδ hδ hδπ hB hd hMmax hl hlu hu hlD huD
  let R:=min (η/8) (min (1/16) (Real.pi/96))
  have hR:0<R:=lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hRη:R≤η/8:=min_le_left _ _
  have hR1:R≤1/16:=(min_le_right _ _).trans (min_le_left _ _)
  have hRπ:R≤Real.pi/96:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,hC,HC⟩:=logCorner_interior_difference_disk_uniform_bound hR hN hB
  refine ⟨tmin,htmin,R,hR,C,hC,?_⟩
  intro S T left north t ht hS hrx hb hM c hc c'
  let A:=horizonAffineEquiv t 0 false
  let zc:=A c
  let h:=cornerNormalizedPull 1 t (logCornerDifference S T left north r0)
  let g:=logCornerDifferencePlane S T left north r0
  let K:=ball c (2*R)\closedBall c R
  let K':=ball zc (2*R)\closedBall zc R
  let upper:=decide (Real.pi/4<c 1)
  have ht2:2≤t:=htmin.trans ht
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hc0:c 0∈Icc (-1/2:ℝ) (1/2):=hc.1
  have hc1:c 1∈Icc η (Real.pi/2-η):=hc.2
  have hbounds(z:E₂)(hz:z∈closedBall c (4*R)):
      z 0∈Icc (-1:ℝ) 1∧z 1∈Icc (η/2) (Real.pi/2-η/2)∧
      z 1∈Icc (c 1-4*R) (c 1+4*R):=by
    have hd':‖z-c‖≤4*R:=by simpa [mem_closedBall,dist_eq_norm] using hz
    have h0:=abs_le.mp ((microscopic_coordinate_abs_le (z-c) 0).trans hd')
    have h1:=abs_le.mp ((microscopic_coordinate_abs_le (z-c) 1).trans hd')
    change -(4*R)≤z 0-c 0 ∧ z 0-c 0≤4*R at h0
    change -(4*R)≤z 1-c 1 ∧ z 1-c 1≤4*R at h1
    exact ⟨⟨by linarith [hc0.1,h0.1],by linarith [hc0.2,h0.2]⟩,
      ⟨by linarith [hc1.1,h1.1],by linarith [hc1.2,h1.2]⟩,⟨by linarith [h1.1],by linarith [h1.2]⟩⟩
  have hKB:K⊆closedBall c (4*R):=fun z hz=>
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz.1)
  have hKF:K⊆cornerPackedRect (-1) 1 l u:=by
    intro z hz
    have HZ:=hbounds z (hKB hz)
    exact ⟨HZ.1,⟨(min_le_left _ _).trans HZ.2.1.1,HZ.2.1.2.trans (le_max_left _ _)⟩⟩
  have hKA:K⊆cornerPackedRect (-1) 1 (cornerAnchorLower upper)
      (cornerAnchorLower upper+cornerAnchorWidth upper):=by
    intro z hz
    have HZ:=hbounds z (hKB hz)
    by_cases hc':Real.pi/4<c 1
    · have e:upper=true:=by simp [upper,hc']
      rw [e]
      exact ⟨HZ.1,⟨by simp [cornerAnchorLower];linarith [HZ.2.2.1,Real.pi_pos],
        by simp [cornerAnchorLower,cornerAnchorWidth];linarith [HZ.2.1.2]⟩⟩
    · have e:upper=false:=by simp [upper,hc']
      rw [e]
      exact ⟨HZ.1,⟨by simp [cornerAnchorLower];linarith [HZ.2.1.1],
        by simp [cornerAnchorLower,cornerAnchorWidth];linarith [HZ.2.2.2,le_of_not_gt hc',Real.pi_pos]⟩⟩
  have hK:MeasurableSet K:=measurableSet_ball.diff measurableSet_closedBall
  obtain ⟨hiV,hiG,hMass⟩:=H S T left north upper t ht hS hrx hb hM K hK hKF hKA
  have hGeom(z:E₂)(hz:z∈closedBall c (4*R)):
      A z∈logCornerDifferenceDomain S left north r0∧
      |logCornerTwistPlane S T left north r0 (A z)|≤B:=by
    have HZ:=hbounds z hz
    have ht':0≤t+z 0:=by linarith [HZ.1.1]
    have hθ:z 1∈Ioo 0 (Real.pi/2):=⟨by linarith [HZ.2.1.1],by linarith [HZ.2.1.2]⟩
    have hcoord:euclideanPlane (A z)=(t+z 0,z 1):=cornerShiftEquiv_apply t z
    constructor
    · change logCornerMap S.μ left north r0 (euclideanPlane (A z))∈Exterior
      rw [hcoord]
      exact logCornerMap_interior S.μ_pos hr hx hy left north ht' hθ
    · change |nativeAxisNormalizedTwist S T north (logCornerMap S.μ left north r0 (euclideanPlane (A z)))|≤B
      rw [hcoord]
      have hp:=logCornerMap_mem_collar S left north hr hx hy (z:=(t+z 0,z 1)) ht' hθ
      apply hb north _
      cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at hp ⊢
      · exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
      · exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  have hdist(z:E₂):dist (A z) zc=dist z c:=cornerInterior_time_translate_dist t z c
  have hdom(y:E₂)(hy:y∈closedBall zc (4*R)):
      y∈logCornerDifferenceDomain S left north r0∧|logCornerTwistPlane S T left north r0 y|≤B:=by
    let z:=A.symm y
    have eq:A z=y:=A.apply_symm_apply y
    have hz:z∈closedBall c (4*R):=by
      rw [mem_closedBall,←hdist z,eq]
      exact hy
    simpa only [eq] using hGeom z hz
  have hpre:A⁻¹' K'=K:=by
    ext z
    change (A z∈ball zc (2*R)\closedBall zc R)↔z∈ball c (2*R)\closedBall c R
    simp only [Set.mem_sdiff,mem_ball,mem_closedBall,hdist]
  have heq:h=g∘horizonAffine t 0 false:=by
    funext z
    simp [h,g,logCornerDifferencePlane,cornerNormalizedPull]
    rfl
  have hEnergy(z:E₂)(hz:z∈K):
      g (A z)^2+‖planarGradient g (A z)‖^2=h z^2+‖planarGradient h z‖^2:=by
    have hs:ContDiffAt ℝ ∞ g (A z):=
      (corner_difference_smooth S T left north r0 (hGeom z (hKB hz)).1).comp _ euclideanPlane.contDiff.contDiffAt
    have hG:=horizonAffine_gradSq t 0 false (hs.differentiableAt (by simp))
    rw [←heq] at hG
    change gradSq h z=gradSq g (A z) at hG
    have hv:h z=g (A z):=congrFun heq z
    rw [planarGradient_sq_eq_gradSq,planarGradient_sq_eq_gradSq,←hG,hv]
  have hI:(∫z in K',g z^2+‖planarGradient g z‖^2)≤N:=by
    have hcv:(∫z in K',g z^2+‖planarGradient g z‖^2)=
        ∫z in A⁻¹' K',g (A z)^2+‖planarGradient g (A z)‖^2:=by
      have hp:MeasurePreserving A volume volume:=horizonAffine_preserving t 0 false
      conv_lhs=>rw [←hp.map_eq,setIntegral_map_equiv]
    rw [hcv,hpre,setIntegral_congr_fun hK hEnergy,integral_add hiV hiG]
    exact hMass
  have hsub:closedBall zc R⊆closedBall zc (4*R):=closedBall_subset_closedBall (by linarith)
  exact ⟨fun y hy=>(hdom y (hsub hy)).1,fun y hy=>(hdom y (hsub hy)).2,
    HC S T left north hr zc (fun y hy=>(hdom y hy).1) (fun y hy=>(hdom y hy).2) hI⟩

/-- Both actual corner source masses tend uniformly to zero with the
small radius at centers in a fixed interior strip. -/
theorem nativeCorner_interior_source_smallBall_uniform {Λ r0 δ B d Mmax η:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hη:0<η)(hη':η<Real.pi/4):
    ∃tmin≥2,∀ε>0,∃r>0,
      ∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 → 
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B)  → 
      nativePolarNormalization S T r0 δ B d≤Mmax  → 
      ∀c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
      let K:=closedBall (horizonAffine t 0 false c) r
      let H:=logCornerAxisSourcePlane S T left north r0 B
      let G:=logCornerHorizonSourcePlane S T left north r0
      (IntegrableOn H K∧(0≤ᵐ[volume.restrict K] H)∧(∫z in K,H z)≤ε)∧
      (IntegrableOn G K∧(0≤ᵐ[volume.restrict K] G)∧(∫z in K,G z)≤ε):=by
  obtain ⟨tmin,htmin,R,hR,C,hC,H⟩:=
    nativeCorner_interior_difference_pointwise_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
  refine ⟨tmin,htmin,?_⟩
  intro ε hε
  obtain ⟨r,hr',_,Hε⟩:=logCorner_interior_source_smallBall_uniform hR hC hB ε hε
  refine ⟨r,hr',?_⟩
  intro S T left north t ht hS hrx hb hM c hc
  obtain ⟨hdom,hb',hh⟩:=H S T left north t ht hS hrx hb hM c hc
  exact Hε S T left north hr (horizonAffine t 0 false c) hdom hh hb'

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
