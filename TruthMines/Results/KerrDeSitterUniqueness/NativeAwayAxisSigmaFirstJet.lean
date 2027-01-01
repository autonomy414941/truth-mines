/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisFirstJet
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskBoundedSourceGradient
import Mathlib.Tactic

/-! The signed Poisson first-derivative estimate applies to the
actual conformal logarithm on fixed physical disks away from the
axes, including true reflected disks at either open horizon. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem actualQ_abs_le {S:Space}{T:GlobalTwist S}{p:OrbitPlane}{L U:ℝ}
    (hv:0<S.V p)(hs:|S.a p|≤L)(hl:-U≤Real.log (S.V p))(hu:S.V p≤U):
    |(actualTargetBackground S T).q p|≤L+U:=by
  have he:(actualTargetBackground S T).q p=S.a p+Real.log (S.V p):=
    congrFun (nativeRegularFields_conformalLogField S T) p
  have hp:|Real.log (S.V p)|≤U:=abs_le.mpr
    ⟨hl,by linarith [Real.log_le_sub_one_of_pos hv]⟩
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hs hp)

private theorem reflectedHorizon_band (S:Space)(right:Bool){c:ℝ}{w:E₂}
    {R δ:ℝ}(hR:0<R)(_hδ:0<δ)(hsmall:4*R<δ/2)
    (hwidth:4*R<S.μ*Real.pi)(hc:c∈Icc δ (Real.pi-δ))(hw:w∈ball (0:E₂) (3*R)):
    horizonOrbit S right (|w 0|,c+w 1)∈
        Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2):=by
  have hn:=mem_ball_zero_iff.mp hw
  have hx:|w 0|<3*R:=(microscopic_coordinate_abs_le w 0).trans_lt hn
  have hy:=abs_lt.mp ((microscopic_coordinate_abs_le w 1).trans_lt hn)
  have hY:c+w 1∈Icc (δ/2) (Real.pi-δ/2):=⟨by linarith [hc.1,hy.1],by linarith [hc.2,hy.2]⟩
  have hC:=horizonOrbit_closed S right (p:=(|w 0|,c+w 1))
    ⟨abs_nonneg _,by linarith⟩ ⟨by linarith [hY.1],by linarith [hY.2]⟩
  exact ⟨hC.1,hY⟩

private theorem reflectedHorizon_sigma_value (S:Space)(right:Bool)(c:ℝ)(w:E₂):
    nativeOpenHorizonPull S right c S.a w=S.a (horizonOrbit S right (|w 0|,c+w 1)):=by
  change S.a (horizonOrbit S right (w 0,c+w 1))=_
  by_cases h:0≤w 0
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),horizonOrbit_even S right S.a_reflected]

private theorem reflectedHorizon_Q_value (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)(w:E₂):
    nativeOpenHorizonQ S T right c w=(actualTargetBackground S T).q
      (horizonOrbit S right (|w 0|,c+w 1)):=by
  change (actualTargetBackground S T).q (horizonOrbit S right (w 0,c+w 1))=_
  by_cases h:0≤w 0
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),show (actualTargetBackground S T).q=fun w=>S.a w+Real.log (S.V w) from
      nativeRegularFields_conformalLogField S T]
    beta_reduce
    rw [horizonOrbit_even S right S.a_reflected]
    change S.a (horizonOrbit S right (w 0,c+w 1))+
      Real.log (horizonAxialProfile S right (w 0,c+w 1))=
      S.a (horizonOrbit S right (w 0,c+w 1))+
      Real.log (horizonAxialProfile S right (-w 0,c+w 1))
    rw [horizonAxialProfile_even]

private theorem physicalHorizon_point_eq (S:Space)(right:Bool)(p:OrbitPlane):
    nativeOpenHorizonPoint S right p.2
      (microscopicEuclidean (nativeOpenHorizonInwardDistance S right p.1,0))=
        physicalPointOfOrbit S p:=by
  let z:=microscopicEuclidean (nativeOpenHorizonInwardDistance S right p.1,0)
  have H:=horizonAffine_coords (if right then S.μ*Real.pi else 0) p.2 right z
  ext i
  fin_cases i
  · change horizonAffine (if right then S.μ*Real.pi else 0) p.2 right z 0=S.μ*p.1
    rw [H.1]
    cases right <;> simp [z,microscopicEuclidean,nativeOpenHorizonInwardDistance]
    ring
  · change horizonAffine (if right then S.μ*Real.pi else 0) p.2 right z 1=p.2
    rw [H.2]
    change p.2+0=p.2
    ring

/-- A uniform bound for the true physical Euclidean derivative of
q at all normalized points on the fixed closed angular band. -/
theorem fixedSpin_awayAxis_physical_Q_gradient_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),
      ‖fderiv ℝ (physicalCoord S T 2) (physicalPointOfOrbit S p)‖≤C:=by
  have hδ2:0<δ/2:=by positivity
  have hδ2':δ/2<Real.pi/2:=by linarith
  obtain ⟨L,hL,HL⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hδ2 hδ2'
  obtain ⟨U,hU,HU⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hδ2 hδ2'
  obtain ⟨m,hm,HM⟩:=fixedSpin_awayAxis_X_floor (A:=A) hΛ hJ hδ2 hδ2'
  obtain ⟨ε,hε,hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  let R:=min (δ/16) (ε/8)
  have hR:0<R:=lt_min (by positivity) (by positivity)
  have hRδ:R≤δ/16:=min_le_left _ _
  have hRε:R≤ε/8:=min_le_right _ _
  let b:=min δ (R/2)
  have hb:0<b:=lt_min hδ (by positivity)
  have hbδ:b≤δ:=min_le_left _ _
  have hbR:b≤R/2:=min_le_right _ _
  let r:=b/4
  have hr:0<r:=by dsimp [r];positivity
  let N:=(16/m+Λ)*Real.exp (2*L)
  have hN:0≤N:=by dsimp [N];positivity
  obtain ⟨C,hC,HC⟩:=signed_poisson_bounded_source_gradient hr (add_nonneg hL hU) hN
  refine ⟨C,hC,?_⟩
  intro S T hS hT hLe hRi p hp
  have hJ':T.J≠0:=by rwa [hT]
  have hSpin:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hwidth:4*R<S.μ*Real.pi:=(show 4*R<ε by linarith).trans_le
    (hfloor S hS (hSpin.trans hT))
  let z:=physicalPointOfOrbit S p
  let right:=nativeNearestHorizonRight p.1
  let d:=nativeOpenHorizonInwardDistance S right p.1
  have hd:0≤d:=nativeOpenHorizonInwardDistance_nonneg S right hp.1
  have hvalue(w:OrbitPlane)(hw:w∈Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2)):
      |(actualTargetBackground S T).q w|≤L+U:=by
    have hv:0<S.V w:=mul_pos (Real.sin_pos_of_pos_of_lt_pi
      (hδ2.trans_le hw.2.1) (by linarith [hw.2.2])) (vProfile_pos S _)
    exact actualQ_abs_le hv (HL S T hS hT hLe hRi w hw)
      (HU S T hS hT hLe hRi w hw).1 (HU S T hS hT hLe hRi w hw).2
  by_cases h:b≤d
  · have hdist:=nativeNearestHorizonInward_le S p.1
    have hx:z 0∈Icc b (S.μ*Real.pi-b):=by
      change S.μ*p.1∈_
      exact ⟨h.trans hdist.1,by dsimp [d,right] at h;nlinarith only [h,hdist.2]⟩
    have hy:z 1∈Icc δ (Real.pi-δ):=hp.2
    have hband(w:E₂)(hw:w∈ball z (2*r)):
        w∈interiorDomain2 S ∧ physicalTargetPoint S w∈
          Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2):=by
      have hn:‖w-z‖<2*r:=by simpa [mem_ball,dist_eq_norm] using hw
      have H(i:Fin 2):|w i-z i|<2*r:=
        (microscopic_coordinate_abs_le (w-z) i).trans_lt hn
      have H0:=abs_lt.mp (H 0)
      have H1:=abs_lt.mp (H 1)
      have hw0:w 0∈Ioo 0 (S.μ*Real.pi):=
        ⟨by dsimp [r] at *;linarith [hx.1,H0.1],by dsimp [r] at *;linarith [hx.2,H0.2]⟩
      have hw1:w 1∈Icc (δ/2) (Real.pi-δ/2):=
        ⟨by dsimp [r] at *;linarith [hy.1,H1.1],by dsimp [r] at *;linarith [hy.2,H1.2]⟩
      have hwI:w∈interiorDomain2 S:=by
        change (w 0,w 1)∈Ioo 0 (S.μ*Real.pi)×ˢIoo 0 Real.pi
        exact ⟨hw0,⟨by change 0<w 1;linarith [hw1.1],by change w 1<Real.pi;linarith [hw1.2]⟩⟩
      exact ⟨hwI,Ioo_subset_Icc_self (physicalTargetPoint_mem_exterior S hwI).1,hw1⟩
    have hqs:ContDiffOn ℝ ∞ (physicalCoord S T 2) (ball z (2*r)):=
      (physicalCoord_smoothOn S T 2).mono (fun w hw=>(hband w hw).1)
    have hsup(w:E₂)(hw:w∈closedBall z r):|physicalCoord S T 2 w|≤L+U:=
      hvalue _ (hband w (closedBall_subset_ball (by linarith) hw)).2
    have hsrc(w:E₂)(hw:w∈ball z r):|Δ (physicalCoord S T 2) w|≤N:=by
      obtain ⟨hwI,hwB⟩:=hband w (ball_subset_ball (by linarith) hw)
      have H:=physicalQ_laplacian_bound S T hJ' hwI hm (HM S T hS hT hLe hRi _ hwB)
      have hσ:S.a (physicalTargetPoint S w)≤L:=(le_abs_self _).trans
        (HL S T hS hT hLe hRi _ hwB)
      rw [abs_of_nonpos (neg_nonneg.mp H.1)]
      exact H.2.trans (by
        rw [hS]
        change (16/m+Λ)*Real.exp (2*S.a (physicalTargetPoint S w))≤N
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    exact HC z (physicalCoord S T 2) hqs hsup hsrc
  · let w:=microscopicEuclidean (d,0)
    let q:=nativeOpenHorizonQ S T right p.2
    have hw:‖w‖≤b:=by
      have H:=microscopicEuclidean_norm_le (d,0)
      simp only [abs_zero,add_zero,abs_of_nonneg hd] at H
      exact H.trans (le_of_lt (lt_of_not_ge h))
    have hB(y:E₂)(hy:y∈ball (0:E₂) (3*R)):
        |q y|≤L+U ∧ nativeOpenHorizonPull S right p.2 S.a y≤L:=by
      have E:=reflectedHorizon_band S right hR hδ (by linarith) hwidth hp.2 hy
      constructor
      · rw [show q y=nativeOpenHorizonQ S T right p.2 y from rfl,reflectedHorizon_Q_value]
        exact hvalue _ E
      · rw [reflectedHorizon_sigma_value]
        exact (le_abs_self _).trans (HL S T hS hT hLe hRi _ E)
    have hsub:ball w (2*r)⊆ball (0:E₂) (3*R):=by
      intro y hy
      rw [mem_ball,dist_zero_right]
      have H:=dist_triangle y w (0:E₂)
      rw [dist_zero_right,dist_zero_right] at H
      have H' := mem_ball.mp hy
      dsimp [r] at *
      linarith
    have hqs:ContDiffOn ℝ ∞ q (ball w (2*r)):=
      (nativeOpenHorizon_disk_smooth S T right p.2 hR hδ (by linarith) hp.2).2.mono
        (hsub.trans (ball_subset_ball (by linarith)))
    have hsup(y:E₂)(hy:y∈closedBall w r):|q y|≤L+U:=
      (hB y (hsub (closedBall_subset_ball (by linarith) hy))).1
    have hsrc(y:E₂)(hy:y∈ball w r):|Δ q y|≤N:=by
      have hy':y∈ball (0:E₂) (3*R):=hsub (ball_subset_ball (by linarith) hy)
      have H:=nativeOpenHorizon_Q_laplacian_bound S T right p.2 hJ' hR hδ (by linarith)
        hwidth hp.2 hm (HM S T hS hT hLe hRi) y hy'
      change 0≤-Δ q y ∧ -Δ q y≤_ at H
      rw [abs_of_nonpos (neg_nonneg.mp H.1)]
      exact H.2.trans (by
        rw [hS]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hB y hy').2])) (by positivity))
    have H:=HC w q hqs hsup hsrc
    have hpoint:nativeOpenHorizonPoint S right p.2 w=z:=physicalHorizon_point_eq S right p
    have hzY:z 1∈Ioo 0 Real.pi:=⟨hδ.trans_le hp.2.1,by change p.2<Real.pi;linarith [hp.2.2]⟩
    have hzD:DifferentiableAt ℝ (physicalCoord S T 2) z:=
      (nativePhysicalPQ_smoothAt S T hzY).2.differentiableAt (by simp)
    have hgrad:=horizonAffine_gradSq (if right then S.μ*Real.pi else 0) p.2 right
      (f:=physicalCoord S T 2) (z:=w) (by change DifferentiableAt ℝ _ (nativeOpenHorizonPoint S right p.2 w);rwa [hpoint])
    have Eq:q=physicalCoord S T 2∘horizonAffine (if right then S.μ*Real.pi else 0) p.2 right:=
      nativeOpenHorizonPull_eq S right p.2 (actualTargetBackground S T).q
    rw [←Eq] at hgrad
    change gradSq q w=gradSq (physicalCoord S T 2) (nativeOpenHorizonPoint S right p.2 w) at hgrad
    rw [hpoint] at hgrad
    have E1:‖fderiv ℝ q w‖^2=gradSq q w:=gradientMagnitude_sq_eq_gradSq q w
    have E2:‖fderiv ℝ (physicalCoord S T 2) z‖^2=gradSq (physicalCoord S T 2) z:=
      gradientMagnitude_sq_eq_gradSq _ _
    have E:‖fderiv ℝ q w‖=‖fderiv ℝ (physicalCoord S T 2) z‖:=by
      nlinarith [norm_nonneg (fderiv ℝ q w),norm_nonneg (fderiv ℝ (physicalCoord S T 2) z)]
    rwa [E] at H

/-- Both the conformal logarithm and the original conformal factor
have uniformly bounded true physical first derivatives on the
closed angular bands, including the open horizon sides. -/
theorem fixedSpin_awayAxis_physical_sigma_gradient_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),
      ‖fderiv ℝ (physicalCoord S T 2) (physicalPointOfOrbit S p)‖≤C ∧
      ‖fderiv ℝ (physicalTargetScalar S S.a) (physicalPointOfOrbit S p)‖≤C:=by
  obtain ⟨K,hK,HK⟩:=fixedSpin_awayAxis_physical_Q_gradient_bound (A:=A) hΛ hJ hδ hδ'
  obtain ⟨L,hL,HL⟩:=fixedSpin_awayAxis_physical_firstJet_bounds (A:=A) hΛ hJ hδ hδ'
  refine ⟨K+Real.sqrt L,add_nonneg hK (Real.sqrt_nonneg _),?_⟩
  intro S T hS hT hLe hRi p hp
  let z:=physicalPointOfOrbit S p
  let a:=physicalTargetScalar S S.a
  let l:=physicalTargetScalar S (fun w=>Real.log (S.V w))
  let q:=physicalCoord S T 2
  have hx:z 0∈Icc 0 (S.μ*Real.pi):=⟨mul_nonneg S.μ_pos.le hp.1.1,
    mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le⟩
  have hq:‖fderiv ℝ q z‖≤K:=HK S T hS hT hLe hRi p hp
  have H:‖fderiv ℝ l z‖^2+
      (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i (physicalTargetPoint S z))^2)≤L:=
    (HL S T hS hT hLe hRi z hx hp.2).1
  have hl:‖fderiv ℝ l z‖≤Real.sqrt L:=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)).trans H)
  have hy:p.2∈Ioo 0 Real.pi:=⟨hδ.trans_le hp.2.1,by linarith [hp.2.2]⟩
  have hv:0<S.V (physicalTargetPoint S z):=by
    rw [show physicalTargetPoint S z=p from physicalTargetPoint_ofOrbit S p]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have hA:DifferentiableAt ℝ a z:=(S.a_smooth.comp (physicalTargetPoint_smooth S)).differentiable (by simp) _
  have hL':DifferentiableAt ℝ l z:=(((V_smooth S).comp (physicalTargetPoint_smooth S)).differentiable
    (by simp) z).hasFDerivAt.log hv.ne' |>.differentiableAt
  have Eq:q=fun w=>a w+l w:=by
    funext w
    exact congrFun (nativeRegularFields_conformalLogField S T) (physicalTargetPoint S w)
  have E:fderiv ℝ q z=fderiv ℝ a z+fderiv ℝ l z:=by
    rw [Eq]
    exact (hA.hasFDerivAt.add hL'.hasFDerivAt).fderiv
  have E':fderiv ℝ a z=fderiv ℝ q z-fderiv ℝ l z:=by rw [E,add_sub_cancel_right]
  refine ⟨hq.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)),?_⟩
  change ‖fderiv ℝ a z‖≤K+Real.sqrt L
  rw [E']
  exact (norm_sub_le _ _).trans (add_le_add hq hl)


end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
