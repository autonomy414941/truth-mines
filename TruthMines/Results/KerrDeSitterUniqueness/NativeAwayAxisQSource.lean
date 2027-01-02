/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisAxialBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintJets
import Mathlib.Tactic

/-! The uniform positive axial floor and the exact Busemann bound
now control the actual negative Laplacian of the conformal logarithm
by the physical area density. The same inequality extends to the
true reflected open-horizon chart, including its normal axis. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem physicalQ_laplacian_bound (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {z:E₂}(hz:z∈interiorDomain2 S){m:ℝ}(hm:0<m)
    (hFloor:m≤(S.V (physicalTargetPoint S z))^2):
    0≤ -Δ (physicalCoord S T 2) z ∧
      -Δ (physicalCoord S T 2) z≤(16/m+S.Λ)*Real.exp (2*physicalTargetScalar S S.a z):=by
  let w:=physicalTargetPoint S z
  let A:=actualTargetBackground S T
  let p:=physicalCoord S T 1
  let q:=physicalCoord S T 2
  let Y:=physicalCoord S T 3
  let P:=physicalGradientDot p p z
  let N:=∑i:Fin 2,(hyperbolicZ p Y i z)^2
  have hw:w∈Exterior:=physicalTargetPoint_mem_exterior S hz
  have hv:0<S.V w:=V_pos S hw
  have hD(i:Fin 2):orbD i A.p w=orbD i S.V w/S.V w:=by
    rw [show A.p=fun z=>Real.log (S.V z) from nativeOpenHorizon_target_p_eq S T]
    exact orbD_log_at ((V_smooth S).differentiable (by simp) w) hv.ne' i
  have hP:P=conformalDot S.μ S.V S.V w/(S.V w)^2:=by
    rw [show P=physicalGradientDot (physicalCoord S T 1) (physicalCoord S T 1) z from rfl,
      physicalGradientDot_eq S T hz 1 1]
    change targetGradientDot S.μ A.p A.p w=_
    unfold targetGradientDot conformalDot
    simp only [Fin.sum_univ_two,d0,d1,show dxConformal=orbD 0 from rfl,
      show dyConformal=orbD 1 from rfl,hD]
    field_simp [hv.ne']
  have hN:N=∑i:Fin 2,(nativeCurrentTwist S T i w)^2:=by
    unfold N
    apply Finset.sum_congr rfl
    intro i _
    rw [physicalHyperbolicZ_eq S T hz i,←nativeCurrentTwist_eq_target S T i hv]
  have hPN:0≤P+N:=add_nonneg (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have H:=nativeBusemann_axial_gradient_energy S T hJ (Ioo_subset_Icc_self hw.1) hw.2
  have hscaled:(S.V w)^2*(P+N)≤16*Real.exp (2*S.a w):=by
    rw [hP,hN]
    have he:(S.V w)^2*(conformalDot S.μ S.V S.V w/(S.V w)^2+
        ∑i:Fin 2,(nativeCurrentTwist S T i w)^2)=
        conformalDot S.μ S.V S.V w+(S.V w)^2*(∑i:Fin 2,(nativeCurrentTwist S T i w)^2):=by
      field_simp [hv.ne']
    rwa [he]
  have hM:m*(P+N)≤16*Real.exp (2*S.a w):=
    (mul_le_mul_of_nonneg_right hFloor hPN).trans hscaled
  have hPNB:P+N≤(16/m)*Real.exp (2*S.a w):=by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).2
    linarith
  have hEq:Δ q z= -P-N-S.Λ*Real.exp (2*S.a w):=by
    have E:=(physicalCoord_equations S T hz).2.2.1
    rw [physicalCoord_sigma] at E
    exact E
  change 0≤ -Δ q z ∧ -Δ q z≤(16/m+S.Λ)*Real.exp (2*S.a w)
  rw [hEq]
  have hV:0≤S.Λ*Real.exp (2*S.a w):=mul_nonneg S.Λ_pos.le (Real.exp_nonneg _)
  constructor <;> linarith

/-- All terms of the actual reflected q source satisfy the same
physical upper bound at both signs of the normal coordinate. -/
theorem nativeOpenHorizon_Q_laplacian_bound (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)
    (hJ:T.J≠0){R δ m:ℝ}(hR:0<R)(hδ:0<δ)(hsmall:4*R<δ/2)
    (hwidth:4*R<S.μ*Real.pi)(hc:c∈Icc δ (Real.pi-δ))(hm:0<m)
    (hFloor:∀p∈Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2),m≤(S.V p)^2):
    ∀z∈ball (0:E₂) (3*R),
      0≤ -Δ (nativeOpenHorizonQ S T right c) z ∧
      -Δ (nativeOpenHorizonQ S T right c) z≤
        (16/m+S.Λ)*Real.exp (2*nativeOpenHorizonPull S right c S.a z):=by
  let q:=nativeOpenHorizonQ S T right c
  let a:=nativeOpenHorizonPull S right c S.a
  let N:=horizonAffine 0 0 true
  let K:=16/m+S.Λ
  have hs:ContDiffOn ℝ ∞ q (ball 0 (4*R)):=
    (nativeOpenHorizon_disk_smooth S T right c hR hδ hsmall hc).2
  have ha:ContDiff ℝ ∞ a:=by
    change ContDiff ℝ ∞ (nativeOpenHorizonPull S right c S.a)
    rw [nativeOpenHorizonPull_eq]
    exact (S.a_smooth.comp (physicalTargetPoint_smooth S)).comp (horizonAffine_smooth _ _ _)
  have hNcoord(z:E₂):(N z) 0= -z 0 ∧ (N z) 1=z 1:=by
    simpa [N] using horizonAffine_coords 0 0 true z
  have hNnorm(z:E₂):‖N z‖=‖z‖:=by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_two,
      (hNcoord z).1,(hNcoord z).2]
    simp
  have hpos(z:E₂)(hz:z∈ball 0 (4*R))(hx:0<z 0):
      -Δ q z≤K*Real.exp (2*a z):=by
    have hn:‖z‖<4*R:=by simpa [mem_ball] using hz
    have hx':z 0<S.μ*Real.pi:=by
      have H:=microscopic_coordinate_abs_le z 0
      rw [abs_of_pos hx] at H
      linarith
    have hy0:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hn)
    have hy:c+z 1∈Ioo 0 Real.pi:=⟨by linarith [hc.1],by linarith [hc.2]⟩
    let w:=nativeOpenHorizonPoint S right c z
    have hw:w∈interiorDomain2 S:=by
      have H:=horizonAffine_coords (if right then S.μ*Real.pi else 0) c right z
      change euclideanPlane w∈Ioo 0 (S.μ*Real.pi)×ˢIoo 0 Real.pi
      rw [euclideanPlane_apply]
      unfold w nativeOpenHorizonPoint
      rw [H.1,H.2]
      cases right <;> simp_all
    have hw':physicalTargetPoint S w∈Exterior:=physicalTargetPoint_mem_exterior S hw
    have hyEq:(physicalTargetPoint S w).2=c+z 1:=by
      have H:=congrFun (nativeOpenHorizonPull_eq S right c (Prod.snd:OrbitPlane→ℝ)) z
      exact H.symm
    have hp:physicalTargetPoint S w∈Icc 0 Real.pi ×ˢ Icc (δ/2) (Real.pi-δ/2):=by
      refine ⟨Ioo_subset_Icc_self hw'.1,?_⟩
      rw [hyEq]
      exact ⟨by linarith [hc.1],by linarith [hc.2]⟩
    have hq:ContDiffAt ℝ ∞ (physicalCoord S T 2) w:=
      (physicalCoord_smoothOn S T 2).contDiffAt ((interiorDomain2_open S).mem_nhds hw)
    have E:=(physicalQ_laplacian_bound S T hJ hw hm (hFloor _ hp)).2
    change -Δ (nativeOpenHorizonPull S right c (actualTargetBackground S T).q) z≤_
    rw [nativeOpenHorizonPull_eq]
    change -Δ (physicalCoord S T 2∘horizonAffine _ _ right) z≤_
    rw [horizonAffine_laplacian _ _ right hq]
    have haEq:a z=physicalTargetScalar S S.a w:=congrFun (nativeOpenHorizonPull_eq S right c S.a) z
    rw [haEq]
    exact E
  have hnonzero(z:E₂)(hz:z∈ball 0 (4*R))(hx:z 0≠0):
      -Δ q z≤K*Real.exp (2*a z):=by
    rcases lt_or_gt_of_ne hx with hn|hp
    · have hnB:N z∈ball (0:E₂) (4*R):=by
        simpa [mem_ball,dist_zero_right,hNnorm] using hz
      have hp':0<(N z) 0:=by rw [(hNcoord z).1];linarith
      have E:=horizonAffine_laplacian 0 0 true (hs.contDiffAt (isOpen_ball.mem_nhds hnB))
      rw [(nativeOpenHorizonPQ_even S T right c).2] at E
      change Δ q z=Δ q (N z) at E
      have hA:a (N z)=a z:=congrFun (nativeOpenHorizonSigma_even S right c) z
      rw [E,←hA]
      exact hpos (N z) hnB hp'
    · exact hpos z hz hp
  intro z hz
  refine ⟨neg_nonneg.mpr (nativeOpenHorizon_Q_superharmonic S T right c
    hR hδ hsmall hwidth hc z hz),?_⟩
  change -Δ q z≤K*Real.exp (2*a z)
  have hz':z∈ball (0:E₂) (4*R):=ball_subset_ball (by linarith) hz
  by_cases hx:z 0=0
  · obtain ⟨v,hv,_,he⟩:=exists_smooth_disk_extension (by linarith:0<3*R)
      (by linarith:3*R<4*R) hs
    have hE:Δ v z=Δ q z:=he hz
    by_contra! hn
    have hcA:Continuous (fun w=>K*Real.exp (2*a w)):=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ha.continuous))
    have hcV:Continuous (fun w=> -Δ v w):=(laplacian_continuous hv).neg
    have hnb:∀ᶠ w in 𝓝 z,K*Real.exp (2*a w)< -Δ v w:=
      hcA.continuousAt.eventually_lt hcV.continuousAt (by rw [hE];exact hn)
    have hnb':∀ᶠ w in 𝓝 z,w∈ball (0:E₂) (3*R):=isOpen_ball.mem_nhds hz
    obtain ⟨ε,hε,Hε⟩:=Metric.mem_nhds_iff.mp (hnb.and hnb')
    let w:=z+(ε/2)•stdBasis 0
    have hw:w∈ball z ε:=by
      rw [mem_ball,dist_eq_norm]
      dsimp [w]
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<ε/2),
        norm_stdBasis,mul_one]
      linarith
    have hw0:w 0≠0:=by
      simp [w,hx,stdBasis]
      positivity
    have hh:=Hε hw
    have H:=hnonzero w (ball_subset_ball (by linarith) hh.2) hw0
    rw [←he hh.2] at H
    exact (not_lt_of_ge H) hh.1
  · exact hnonzero z hz' hx

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
