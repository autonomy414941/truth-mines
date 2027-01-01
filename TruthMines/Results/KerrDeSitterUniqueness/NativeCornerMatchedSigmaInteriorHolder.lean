/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedPInteriorHolder
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSignedSourceSup
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerReferenceTimeShift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedPInteriorHolder
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHalfPlaneSmallEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedMeansFromAnchors
import Mathlib.Tactic

/-! # Compact-interior C¹ Hölder estimate for the actual matched conformal field

Use the true horizon potential w=Σ+P, its bounded signed source, the
actual matched conformal moments and the compact-interior axial estimate.
The ordinary signed Green bound supplies both sides of the value bound.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped Topology ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 600000 in
/-- The actual centrally matched conformal field has common local value,
first derivative and derivative Hölder bounds throughout any compact
interior substrip. The existing original class hypotheses are unchanged. -/
theorem nativeCorner_matchedSigma_interior_C1_Holder_uniform {Λ r0 δ B d Mmax L η:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hL:0≤L)(hη:0<η)(hη':η<Real.pi/4)(left north:Bool):
    ∃tmin≥2,∃r>0,∃M≥0,∃H:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀c∈cornerPackedRect (-L) L η (Real.pi/2-η),
      let s:=fun z:E₂=>cornerNormalizedPull 1 t (logCornerSigma S left north r0) z-
        nativeCornerRetainedReference S T left north r0 t/2
      ContDiffOn ℝ ∞ s (ball c (4*r))∧
      (∀z∈closedBall c r,|s z|≤M∧‖fderiv ℝ s z‖≤M)∧
      HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ s) (closedBall c r):=by
  obtain ⟨tP,htP,rP,hrP,MP,hMP,HP,GP⟩:=nativeCorner_matchedP_interior_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hL hη hη' left north
  obtain ⟨tA,htA,N,hN,GA⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨tE,htE,E,hE,GE⟩:=nativeCorner_halfPlane_distance_energy_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨tQ,htQ,Q,hQ,GQ⟩:=nativeCorner_halfPlane_distance_potential_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨K,hK,GK⟩:=nativeCornerRetainedReference_shift_bound hL
  let r:=min (rP/16) (min (η/64) (min (Real.pi/384) (1/64)))
  have hr':0<r:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hrp:r≤rP/16:=min_le_left _ _
  have hre:r≤η/64:=(min_le_right _ _).trans (min_le_left _ _)
  have hrπ:r≤Real.pi/384:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1:r≤1/64:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let t0:=max tP (max tA (max tE tQ))
  let tmin:=t0+L+2
  let D:=(E/(η/2))^2+Q/(η/2)^2
  have hD:0≤D:=by positivity
  let L1:=N+(1+K/2+MP)*(Real.pi*(6*r)^2)
  have hL1:0≤L1:=by positivity
  let N4:=D^4*(Real.pi*(6*r)^2)
  have hN4:0≤N4:=by positivity
  obtain ⟨C,hC,GC⟩:=disk_signed_source_local_sup (R:=3*r) (p:=4) (by positivity) (by norm_num) hL1 hN4
  let J:=(D^4*(Real.pi*(3*r)^2))^(1/4:ℝ)
  have hJ:0≤J:=by positivity
  obtain ⟨W,hW,GW⟩:=bounded_poisson_fderiv_inner hr' hC hJ
  obtain ⟨HW,GH⟩:=bounded_poisson_local_derivative_holder hr' hC hJ
  refine ⟨tmin,by dsimp [tmin,t0];linarith [le_max_left tP (max tA (max tE tQ))],
    r,hr',C+W+MP,by positivity,HW+HP,?_⟩
  intro S T t ht hS hrx hb hM c hc
  let m:=nativeCornerRetainedReference S T left north r0 t
  let p:=fun z:E₂=>cornerNormalizedPull 1 t (logCornerP S T left north r0) z-m/2
  let s:=fun z:E₂=>cornerNormalizedPull 1 t (logCornerSigma S left north r0) z-m/2
  let w:=fun z:E₂=>cornerNormalizedPull 1 t (logCornerw S T left north r0) z-m
  let A:=horizonAffine t 0 false
  let p0:=logCornerP S T left north r0∘euclideanPlane
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let w0:=logCornerw S T left north r0∘euclideanPlane
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have ht0:2≤t0:=htP.trans (le_max_left _ _)
  have htP':tP≤t:=by dsimp [tmin,t0] at ht;linarith [le_max_left tP (max tA (max tE tQ))]
  have hP:=GP S T t htP' hS hrx hb hM c hc
  have hps:ContDiffOn ℝ ∞ p (ball c (4*rP)):=hP.1
  have hPv:∀z∈closedBall c rP,|p z|≤MP∧‖fderiv ℝ p z‖≤MP:=hP.2.1
  have hPh:HolderOnWith HP (1/3:ℝ≥0) (fderiv ℝ p) (closedBall c rP):=hP.2.2
  have hs:ContDiff ℝ ∞ s:=by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (cornerNormalizedPull_smoothAt 1 t (logCornerSigma_smooth_reflected S left north hr).contDiffAt).sub contDiffAt_const
  have hEq:w=s+p:=by
    funext z
    change logCornerw S T left north r0 (cornerShiftEquiv t z)/1-m=
      (logCornerSigma S left north r0 (cornerShiftEquiv t z)/1-m/2)+
      (logCornerP S T left north r0 (cornerShiftEquiv t z)/1-m/2)
    rw [logCornerw_eq]
    ring
  have hw:ContDiffOn ℝ ∞ w (ball c (9*r)):=by
    rw [hEq]
    exact hs.contDiffOn.add (hps.mono (ball_subset_ball (by linarith)))
  have geom(z:E₂)(hz:z∈ball c (9*r)):
      t0≤(A z) 0∧(A z) 1∈Ioo 0 (Real.pi/2)∧
        η/2≤cornerAngularDistance ((A z) 1)∧A z∈logCornerDifferenceDomain S left north r0:=by
    have hn:‖z-c‖<9*r:=by simpa [mem_ball,dist_eq_norm] using hz
    have h0:=abs_lt.mp ((microscopic_coordinate_abs_le (z-c) 0).trans_lt hn)
    have h1:=abs_lt.mp ((microscopic_coordinate_abs_le (z-c) 1).trans_lt hn)
    simp only [PiLp.sub_apply] at h0 h1
    have h:=horizonAffine_coords t 0 false z
    simp only [Bool.false_eq_true,ite_false,zero_add] at h
    have ht':t0≤(A z) 0:=by
      change t0≤horizonAffine t 0 false z 0;rw [h.1];dsimp [tmin] at ht;linarith [hc.1.1]
    have hang:(A z) 1∈Ioo 0 (Real.pi/2):=by
      change horizonAffine t 0 false z 1∈_;rw [h.2];exact ⟨by linarith [hc.2.1],by linarith [hc.2.2]⟩
    have hed:η/2≤cornerAngularDistance ((A z) 1):=by
      change η/2≤min (horizonAffine t 0 false z 1) (Real.pi/2-horizonAffine t 0 false z 1)
      rw [h.2];exact le_min (by linarith [hc.2.1]) (by linarith [hc.2.2])
    refine ⟨ht',hang,hed,?_⟩
    change logCornerMap S.μ left north r0 (euclideanPlane (A z))∈Exterior
    rw [euclideanPlane_apply]
    exact logCornerMap_interior S.μ_pos hr hx hy left north (by linarith) hang
  have hΔ(z:E₂)(hz:z∈ball c (9*r)):|Δ w z|≤D:=by
    let x:=A z
    have hg:=geom z hz
    have hEt:tE≤x 0:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hg.1))
    have hQt:tQ≤x 0:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hg.1))
    have hEE:=GE S T (x 0) hEt hS hrx hb hM (x 1) hg.2.1
    rw [←euclideanPlane_apply,microscopicEuclidean_leftInv] at hEE
    have hE':Real.sqrt (hyperbolicEnergy p0 Y x)≤E/(η/2):=(le_div_iff₀ (by positivity:0<η/2)).2 (by
      rw [mul_comm];exact (mul_le_mul_of_nonneg_right hg.2.2.1 (Real.sqrt_nonneg _)).trans hEE)
    have hE2:hyperbolicEnergy p0 Y x≤(E/(η/2))^2:=by
      rw [←Real.sq_sqrt (hyperbolicEnergy_nonneg _ _ _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hE' 2
    have hQ0:=GQ S T (x 0) hQt hS hrx hb hM (x 1) hg.2.1
    rw [←euclideanPlane_apply] at hQ0
    have hΛs:0<S.Λ:=by rw [hS];exact hΛ
    have hQn:0≤logCornerQ S left north r0 (euclideanPlane x):=by unfold logCornerQ;positivity
    have hQ2:logCornerQ S left north r0 (euclideanPlane x)≤Q/(η/2)^2:=(le_div_iff₀ (sq_pos_of_pos (by positivity:0<η/2))).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg.2.2.1 2) hQn).trans hQ0)
    have heq:=packed_horizon_source_exact S T left north hr hg.2.2.2
    change -Δ w0 x=logCornerQ S left north r0 (euclideanPlane x)/2+hyperbolicEnergy p0 Y x at heq
    have hw0:ContDiffAt ℝ ∞ w0 x:=
      (logCornerw_smoothAt_interior S T left north hr hg.2.2.2).comp x euclideanPlane.contDiff.contDiffAt
    have hwEq:w=(w0∘A)-(fun _:E₂=>m):=by
      funext z
      change logCornerw S T left north r0 (cornerShiftEquiv t z)/1-m=logCornerw S T left north r0 (euclideanPlane (A z))-m
      rw [div_one];rfl
    have hLap:Δ w z=Δ w0 x:=by
      rw [hwEq,((hw0.comp z (horizonAffine_smooth t 0 false).contDiffAt).of_le (by simp)).laplacian_sub
        contDiffAt_const,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
      exact horizonAffine_laplacian t 0 false hw0
    rw [hLap,←abs_neg,heq,abs_of_nonneg (add_nonneg (by positivity) (hyperbolicEnergy_nonneg _ _ _))]
    dsimp [D]
    linarith only [hQ2,hQn,hE2]
  let t':=t+c 0
  let m':=nativeCornerRetainedReference S T left north r0 t'
  let a:=microscopicEuclidean (c 0,0)
  let c':=microscopicEuclidean (0,c 1)
  let Φ:=horizonAffineEquiv (c 0) 0 false
  let upper:=cornerInteriorUpper c
  let K0:=cornerPackedRect (-1) 1 (cornerAnchorLower upper)
    (cornerAnchorLower upper+cornerAnchorWidth upper)
  let g:=fun z:E₂=>cornerNormalizedPull 1 t' (logCornerSigma S left north r0) z-m'/2
  have ht':t0≤t':=by dsimp [t'];dsimp [tmin] at ht;linarith [hc.1.1]
  have htA':tA≤t':=(le_max_left _ _).trans ((le_max_right _ _).trans ht')
  have hGA:=GA S T left north upper t' htA' hS hrx hb hM
  have hgi:IntegrableOn (fun z=>|g z|^(3/2:ℝ)) K0:=hGA.2.2.2.2.1.1
  have hgb:(∫z in K0,|g z|^(3/2:ℝ))≤N:=hGA.2.2.2.2.1.2
  have hm:|m'-m|≤K:=(GK S T left north hr hx hy t' t (by linarith [Real.pi_lt_four])
    (by dsimp [tmin] at ht;linarith [Real.pi_lt_four]) (by dsimp [t'];rw [add_sub_cancel_left];exact abs_le.mpr hc.1)).1
  have hΦ(z:E₂):Φ z=z+a:=by
    have h:=horizonAffine_coords (c 0) 0 false z
    simp only [Bool.false_eq_true,ite_false,zero_add] at h
    ext i;fin_cases i
    · rw [PiLp.add_apply]
      change horizonAffine (c 0) 0 false z 0=z 0+c 0
      rw [h.1];ring
    · rw [PiLp.add_apply]
      change horizonAffine (c 0) 0 false z 1=z 1+0
      rw [h.2,add_zero]
  have hcEq:c=c'+a:=by
    ext i;fin_cases i
    · rw [PiLp.add_apply];change c 0=0+c 0;ring
    · rw [PiLp.add_apply];change c 1=c 1+0;ring
  have hpre:Φ ⁻¹' ball c (6*r)=ball c' (6*r):=by
    ext z
    change dist (Φ z) c<6*r↔dist z c'<6*r
    rw [hΦ,hcEq,dist_add_right]
  have hsub:ball c' (6*r)⊆K0:=by
    intro z hz
    have hn:‖z-c'‖<6*r:=by simpa [mem_ball,dist_eq_norm] using hz
    have h0:=abs_lt.mp ((microscopic_coordinate_abs_le (z-c') 0).trans_lt hn)
    have h1:=abs_lt.mp ((microscopic_coordinate_abs_le (z-c') 1).trans_lt hn)
    simp only [PiLp.sub_apply] at h0 h1
    change -(6*r)<z 0-0 ∧ z 0-0<6*r at h0
    change -(6*r)<z 1-c 1 ∧ z 1-c 1<6*r at h1
    refine ⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,?_⟩
    by_cases hh:Real.pi/4<c 1
    · have hU:upper=true:=by simp [upper,cornerInteriorUpper,hh]
      rw [hU];exact ⟨by simp [cornerAnchorLower];linarith [h1.1,Real.pi_pos],by simp [cornerAnchorLower,cornerAnchorWidth];linarith [h1.2,hc.2.2]⟩
    · have hU:upper=false:=by simp [upper,cornerInteriorUpper,hh]
      rw [hU];exact ⟨by simp [cornerAnchorLower];linarith [h1.1,hc.2.1],
        by simp [cornerAnchorLower,cornerAnchorWidth];linarith [h1.2,le_of_not_gt hh,Real.pi_pos]⟩
  let g0:=fun z:E₂=>g (Φ.symm z)
  have hGe:∀z:E₂,g0 (Φ z)=g z:=by simp [g0]
  have hMassI:IntegrableOn (fun z=>|g0 z|^(3/2:ℝ)) (ball c (6*r)):=by
    have hp:MeasurePreserving Φ volume volume:=horizonAffine_preserving _ _ _
    apply (hp.integrableOn_comp_preimage Φ.measurableEmbedding).mp
    rw [hpre]
    have E:((fun z=>|g0 z|^(3/2:ℝ))∘Φ)=(fun z=>|g z|^(3/2:ℝ)):=by
      funext z;change |g0 (Φ z)|^(3/2:ℝ)=_;rw [hGe]
    rw [E];exact hgi.mono_set hsub
  have hMass:(∫z in ball c (6*r),|g0 z|^(3/2:ℝ))≤N:=by
    have hp:MeasurePreserving Φ volume volume:=horizonAffine_preserving _ _ _
    have H:=hp.setIntegral_preimage_emb Φ.measurableEmbedding (fun z=>|g0 z|^(3/2:ℝ)) (ball c (6*r))
    rw [hpre] at H
    calc
      _=∫z in ball c' (6*r),|g z|^(3/2:ℝ):=by rw [←H];simp only [hGe]
      _≤_:= (setIntegral_mono_set hgi (Eventually.of_forall (fun z=>Real.rpow_nonneg (abs_nonneg _) _)) hsub.eventuallySubset).trans hgb
  have hSg:∀z:E₂,s z=g0 z+(m'-m)/2:=by
    intro z
    obtain ⟨z,rfl⟩:=Φ.surjective z
    rw [hGe]
    have C0:=horizonAffine_coords (c 0) 0 false z
    simp only [Bool.false_eq_true,ite_false,zero_add] at C0
    have E0:cornerShiftEquiv t (Φ z)=cornerShiftEquiv t' z:=by
      rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
      change (t+horizonAffine (c 0) 0 false z 0,horizonAffine (c 0) 0 false z 1)=_
      rw [C0.1,C0.2];dsimp [t'];congr 1;ring
    dsimp [s,g,cornerNormalizedPull]
    rw [E0];ring
  have hwi:IntegrableOn (fun z=>|w z|) (ball c (6*r)):=
    ((hw.continuousOn.mono (closedBall_subset_ball (by linarith : 6*r<9*r))).abs.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hconst:IntegrableOn (fun _:E₂=>1+K/2+MP) (ball c (6*r)):=integrableOn_const measure_ball_lt_top.ne
  have hwM:(∫z in ball c (6*r),|w z|)≤L1:=by
    have H:=setIntegral_mono_on hwi (hMassI.add hconst) measurableSet_ball (fun z hz=>by
      have Hp:= (hPv z (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz)).1
      rw [hEq,Pi.add_apply,hSg]
      have H1:=abs_add_le (g0 z+(m'-m)/2) (p z)
      have H2:=abs_add_le (g0 z) ((m'-m)/2)
      rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H2
      change |g0 z+(m'-m)/2+p z|≤|g0 z|^(3/2:ℝ)+(1+K/2+MP)
      linarith only [abs_le_one_add_threeHalves (g0 z),H1,H2,Hp,hm])
    change (∫z in ball c (6*r),|w z|)≤∫z in ball c (6*r),|g0 z|^(3/2:ℝ)+(1+K/2+MP) at H
    rw [integral_add hMassI hconst,setIntegral_const,smul_eq_mul,plane_ball_real_volume _ (by positivity)] at H
    dsimp [L1]
    linarith [H,hMass]
  obtain ⟨v,hv,_,hlap⟩:=exists_smooth_disk_extension (by positivity:0<6*r) (by linarith:6*r<9*r) hw
  have hi4:IntegrableOn (fun z=>|Δ w z|^(4:ℝ)) (ball c (6*r)):=by
    have hh:=continuous_integrableOn_ball ((laplacian_continuous hv).abs.rpow_const (fun _=>Or.inr (by norm_num : 0≤(4:ℝ)))) c (6*r)
    exact hh.congr_fun (fun z hz=>by change |Δ v z|^(4:ℝ)=|Δ w z|^(4:ℝ);rw [hlap hz]) measurableSet_ball
  have hM4:(∫z in ball c (6*r),|Δ w z|^(4:ℝ))≤N4:=by
    have hc4:IntegrableOn (fun _:E₂=>D^4) (ball c (6*r)):=integrableOn_const measure_ball_lt_top.ne
    have H:=setIntegral_mono_on hi4 hc4 measurableSet_ball (fun z hz=>by
      change |Δ w z|^(4:ℝ)≤D^4
      calc
        _≤D^(4:ℝ):=Real.rpow_le_rpow (abs_nonneg _) (hΔ z (ball_subset_ball (by linarith) hz)) (by norm_num)
        _=D^4:=by norm_num)
    rw [setIntegral_const,smul_eq_mul,plane_ball_real_volume _ (by positivity)] at H
    dsimp [N4];simpa [mul_comm] using H
  have hsup:∀z∈closedBall c (3*r),|w z|≤C:=by
    have G:=GC c w
    rw [show 3*(3*r)=9*r by ring,show 2*(3*r)=6*r by ring] at G
    exact G hw hwi hwM hi4 hM4
  have hw4:ContDiffOn ℝ ∞ w (ball c (4*r)):=hw.mono (ball_subset_ball (by linarith))
  obtain ⟨hLp,hNorm⟩:=matched_p_fourth_norm hr' hD c w hw4 (fun z hz=>hΔ z (ball_subset_ball (by linarith) hz))
  obtain ⟨v',hv',he',hlap'⟩:=exists_smooth_disk_extension (by positivity:0<3*r) (by linarith:3*r<4*r) hw4
  have hVsup:∀z∈closedBall c (3*r),|v' z|≤C:=fun z hz=>by rw [he' hz];exact hsup z hz
  have hVfourth:diskFourthNorm (Δ v') c (3*r)≤J:=by
    rw [←diskFourthNorm_eq_lpNorm hLp.aestronglyMeasurable] at hNorm
    unfold diskFourthNorm at *
    have H:(∫z in ball c (3*r),|Δ v' z|^(4:ℝ))=(∫z in ball c (3*r),|Δ w z|^(4:ℝ)):=
      setIntegral_congr_fun measurableSet_ball (fun z hz=>by rw [hlap' hz])
    rw [H];exact hNorm
  have hWd:∀z∈closedBall c r,‖fderiv ℝ w z‖≤W:=by
    intro z hz
    have heq:v'=ᶠ[𝓝 z] w:=by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith:r<3*r) hz)] with y hy
      exact he' (ball_subset_closedBall hy)
    rw [←heq.fderiv_eq]
    exact GW c v' hv' hVsup hVfourth z (closedBall_subset_closedBall (by linarith) hz)
  have hWh:=GH c w hw4 hsup hLp hNorm
  have fd(z:E₂)(hz:z∈closedBall c r):fderiv ℝ s z=fderiv ℝ w z-fderiv ℝ p z:=by
    have H:= (hs.differentiable (by simp) z).hasFDerivAt.add
      ((hps.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith:r<4*rP) hz))).differentiableAt (by simp)).hasFDerivAt
    rw [←hEq] at H
    rw [H.fderiv,add_sub_cancel_right]
  refine ⟨hs.contDiffOn,?_,?_⟩
  · intro z hz
    have hpz:=hPv z (closedBall_subset_closedBall (by linarith) hz)
    have hwz:=hsup z (closedBall_subset_closedBall (by linarith) hz)
    refine ⟨?_,?_⟩
    · change |s z|≤C+W+MP
      have he:s z=w z-p z:=by rw [hEq];simp
      rw [he,sub_eq_add_neg]
      have H:=abs_add_le (w z) (-p z)
      rw [abs_neg] at H
      linarith only [H,hwz,hpz.1,hW]
    · change ‖fderiv ℝ s z‖≤C+W+MP
      rw [fd z hz]
      exact (norm_sub_le _ _).trans (by linarith only [hWd z hz,hpz.2,hC])
  · change HolderOnWith (HW+HP) (1/3:ℝ≥0) (fderiv ℝ s) (closedBall c r)
    apply holderOnWith_of_real_bound
    intro x hx' y hy'
    have H1:=hWh.dist_le hx' hy'
    have H2:=hPh.dist_le (closedBall_subset_closedBall (by linarith) hx') (closedBall_subset_closedBall (by linarith) hy')
    rw [dist_eq_norm,fd x hx',fd y hy',show (fderiv ℝ w x-fderiv ℝ p x)-(fderiv ℝ w y-fderiv ℝ p y)=
      (fderiv ℝ w x-fderiv ℝ w y)-(fderiv ℝ p x-fderiv ℝ p y) by abel]
    rw [dist_eq_norm] at H1 H2
    norm_num at H1 H2
    calc
      _≤‖fderiv ℝ w x-fderiv ℝ w y‖+‖fderiv ℝ p x-fderiv ℝ p y‖:=norm_sub_le _ _
      _≤(HW:ℝ)*dist x y^(1/3:ℝ)+(HP:ℝ)*dist x y^(1/3:ℝ):=add_le_add H1 H2
      _=_:=by push_cast;ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
