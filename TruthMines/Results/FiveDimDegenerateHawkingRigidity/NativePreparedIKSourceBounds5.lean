/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKWaveBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def nativePreparedYDerivativeEnergy4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) : ℝ :=
  ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .B) X‖^2 +
  ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .Bd) X‖^2 +
  ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .P) X‖^2 +
  ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .dB) X‖^2 +
  ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .dBd) X‖^2 +
  ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .dP) X‖^2

lemma nativePreparedYDerivativeEnergy_eq4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativePreparedYDerivativeEnergy4 P X=ikTransportBundleEnergy5 (fun q=>
      nativeIKOrdinaryDerivative5 q (stationaryChartMetric5 Ω₁ Ω₂ g) (torusLinGen5 Ω₁ Ω₂)
      S.radialDir5 P.aux (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) (fun x=>S.r_fn (proj4 x)) (embed4_5 0 X)) := by
  unfold nativePreparedYDerivativeEnergy4 ikTransportBundleEnergy5
  simp only [nativePreparedY_euler_eq4 D P _ hx,nativePackedTensor_energy5]

lemma nativePreparedMovingData_W_energy4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) :
    ikFrameTensorEnergy5 (nativePreparedMovingData4 P X .W)=‖nativePreparedWFrame4 P X‖^2 := by
  unfold nativePreparedWFrame4
  rw [nativePackedTensor_energy5]
  unfold nativePreparedMovingData4 nativeIKMovingData5 scaleIKTransportData5
  simp only [ikTransportFieldWeight5,pow_zero,one_mul]
  rfl

lemma nativePreparedMovingData_dW_eq4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) :
    nativePreparedMovingData4 P X .dW=frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X))
      (nativeTensorDerivative5 (stationaryChartMetric5 Ω₁ Ω₂ g) (nativePreparedW5 P) (embed4_5 0 X)) := by
  unfold nativePreparedMovingData4 nativeIKMovingData5 scaleIKTransportData5
  simp only [ikTransportFieldWeight5,pow_zero,one_mul]
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let x:=embed4_5 0 X
  let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  have he : nativeIKTransportData5 G (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux x .dW=
      nativeTensorDerivative5 G (nativePreparedW5 P) x := by
    funext k i
    exact (nativeIKDerivative13_eq5 G (ikModifiedCurvature5 G (torusLinGen5 Ω₁ Ω₂) P.aux) x k i).symm
  change frameTensor (F x) (nativeIKTransportData5 G (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux x .dW)=_
  rw [he]

/-- The entire six-field transport system and its first B-only level
are simultaneously estimated on the true calibrated collar. The
latter does not lose a factor of the transverse curvature derivative. -/
theorem nativePreparedIK_sources_uniform4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C,0<δ∧δ≤S.r₀/2∧1≤C∧∀ X∈nativeSignedShell4 S,|S.r_fn X|<δ→
      ‖nativePreparedWave4 P A B X‖^2≤C*nativePreparedEnergy4 P X ∧
      nativePreparedYDerivativeEnergy4 P X≤C*nativePreparedEnergy4 P X ∧
      ‖nativeEulerDerivative4 S (nativePreparedYFrame4 P .B) X‖^2≤C*nativePreparedYEnergy4 P X := by
  obtain ⟨r₁,C₁,hr₁,hr₁',hC₁,h1⟩:=nativePreparedWave_source_uniform4 D P hΩ hsub hAs hBs hA hB
  obtain ⟨r₂,C₂,hr₂,hC₂,h2⟩:=nativeStationaryBoost_uniform_curvature5 D hAs hBs hA hB
  obtain ⟨r₃,C₃,hr₃,hC₃,h3⟩:=nativeStationaryBoost_uniform_transport_coefficients5 D hAs hBs hA hB
  let δ:=min r₁ (min r₂ r₃)
  let K:=max C₂ C₃
  have hK:1≤K:=hC₃.trans (le_max_right _ _)
  let C:=C₁+3750*(100100:ℝ)^2*K^6*(1+C₁)+65025*K^4
  have hC:C₁≤C:=by unfold C; linarith [show 0≤3750*(100100:ℝ)^2*K^6*(1+C₁) by positivity,show 0≤65025*K^4 by positivity]
  refine ⟨δ,C,lt_min hr₁ (lt_min hr₂ hr₃),(min_le_left _ _).trans hr₁',hC₁.trans hC,?_⟩
  intro X hx hr
  let x:=embed4_5 0 X
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  let r:=fun x=>S.r_fn (proj4 x)
  let d : IKTransportData5 := nativePreparedMovingData4 P X
  let E:=nativePreparedEnergy4 P X
  have hE:=nativePreparedEnergy_nonneg4 P X
  have hY:=nativePreparedYEnergy_nonneg4 P X
  have hJ:=nativePreparedJetEnergy_nonneg4 P X
  have hr1:=hr.trans_le (min_le_left _ _)
  have hr2:=hr.trans_le ((min_le_right r₁ (min r₂ r₃)).trans (min_le_left r₂ r₃))
  have hr3:=hr.trans_le ((min_le_right r₁ (min r₂ r₃)).trans (min_le_right r₂ r₃))
  let U:=nativeNonzeroCalibratedDomain5 S g
  have hxU:x∈U:=nativeSignedShell_embed_nonzero5 S g hx
  have hU:=nativeNonzeroCalibratedDomain_open5 D
  have hx0:x 0=0:=embed4_5_zero _ _
  have hxr:0 < |r x| := by change 0 < |S.r_fn (proj4 x)|; rw [show proj4 x=X from proj4_embed4_5 _ _]; exact abs_pos.mpr hx.2
  have hr₂x:|r x|≤r₂:=by change |S.r_fn (proj4 x)|≤r₂; rw [show proj4 x=X from proj4_embed4_5 _ _]; exact hr2.le
  have hr₃x:|r x|≤r₃:=by change |S.r_fn (proj4 x)|≤r₃; rw [show proj4 x=X from proj4_embed4_5 _ _]; exact hr3.le
  obtain ⟨hcR,hcdR,_⟩:=h2 x hxU.1 hx0 hxr hr₂x
  obtain ⟨_,hRate,hRad,hConn⟩:=h3 x hxU.1 hx0 hxr hr₃x
  obtain ⟨hL,hdL,hddL⟩:=hRad (torusLinGen5 Ω₁ Ω₂) P.aux
  have hbR (k : Fin 5) (i : Fin 3→Fin 5) : |d .R k i|≤K := by
    change |(r x)^0*frameTensor (F x) (nativeRiemannTensor5 G x) k i|≤_
    rw [pow_zero,one_mul]
    exact (hcR k i).trans (le_max_left _ _)
  have hbdR (k : Fin 5) (i : Fin 4→Fin 5) : |d .dR k i|≤K := by
    change |(r x)^0*frameTensor (F x) (nativeRiemannDerivTensor5 G x) k i|≤_
    rw [pow_zero,one_mul]
    exact (hcdR k i).trans (le_max_left _ _)
  have hsG (i j : Fin 5) : ContDiffOn ℝ ∞ (fun y=>G y i j) U:=(P.vacuum.smooth i j).mono fun _ hy=>hy.1
  have hsA (i j : Fin 5) : ContDiffOn ℝ ∞ (fun y=>P.aux y i j) U:=(P.aux_flat i j).1.mono fun _ hy=>hy.1
  have hZ : ContDiffOn ℝ ∞ (torusLinGen5 Ω₁ Ω₂) U:=(contDiff_torusLinGen5 Ω₁ Ω₂).contDiffOn
  have hsL : ContDiffOn ℝ ∞ S.radialDir5 U:=(radialDir5_smooth S).mono fun _ hy=>hy.1
  have hsym (y : Vec5) (hy : y∈U) : (G y).IsSymm:=(P.vacuum.lorentzian y hy.1).isSymm
  have hdet (y : Vec5) (hy : y∈U) : (G y).det≠0:=(P.vacuum.lorentzian y hy.1).det_neg.ne
  have hgeo (y : Vec5) (hy : y∈U) := P.geodesic y hy.1
  have hgauge (y : Vec5) (hy : y∈U) := P.radial_deformation_zero y hy.1
  have hode (y : Vec5) (hy : y∈U) := P.aux_ode y hy.1
  have hrs : ContDiffOn ℝ ∞ r U:=S.smooth_r.comp contDiff_proj4.contDiffOn fun _ hy=>hy.1
  have hsF (i j : Fin 5) : ContDiffOn ℝ ∞ (fun y=>F y i j) U:=nativeStationaryBoost_smooth5 D i j
  have hFd (y : Vec5) (hy : y∈U) : (F y).det≠0:=nativeStationaryBoost_det_ne5 D hy
  have hbL (k : Fin 5) (i : Fin 0→Fin 5) : |d .L k i|≤K:=(hL k i).trans (le_max_right _ _)
  have hbdL (k : Fin 5) (i : Fin 1→Fin 5) : |d .dL k i|≤K:=(hdL k i).trans (le_max_right _ _)
  have hbddL (k : Fin 5) (i : Fin 2→Fin 5) : |d .ddL k i|≤K:=(hddL k i).trans (le_max_right _ _)
  have hconn (a b c : Fin 5) : |movingFrameConnection5 G F x a b c|≤K:=(hConn a b c).trans (le_max_right _ _)
  have hrate:|nativeIKRadialRate5 S.radialDir5 r x|≤K:=hRate.trans (le_max_right _ _)
  have ht:=nativeIKTransport_ordinary_energy_le5 r hU hsG hZ hsL hsA hsym hdet hgeo hgauge hode hxU hrs hsF hFd hK hrate
    hbL hbdL hbddL hbR hbdR hconn
  have hb:=nativeIKTransport_ordinary_B_energy_le5 r hU hsG hZ hsL hsA hsym hdet hgeo hgauge hode hxU hrs hsF hFd hK hbL hconn
  have hsource:ikTransportSourceEnergy5 d≤(1+C₁)*E:=by
    change ikTransportSourceEnergy5 (nativePreparedMovingData4 P X)≤_
    unfold ikTransportSourceEnergy5
    rw [←nativePreparedYEnergy_eq4,nativePreparedMovingData_W_energy4]
    change nativePreparedYEnergy4 P X+‖nativePreparedWFrame4 P X‖^2+ikFrameTensorEnergy5 (nativePreparedMovingData4 P X .dW)≤_
    rw [nativePreparedMovingData_dW_eq4 P X]
    have h:= (h1 X hx hr1).2
    change ikFrameTensorEnergy5 (frameTensor (F x) (nativeTensorDerivative5 G (nativePreparedW5 P) x))≤C₁*E at h
    have hW : ‖nativePreparedWFrame4 P X‖^2≤nativePreparedJetEnergy4 P X:=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    change nativePreparedYEnergy4 P X+‖nativePreparedWFrame4 P X‖^2+
      ikFrameTensorEnergy5 (frameTensor (F x) (nativeTensorDerivative5 G (nativePreparedW5 P) x))≤(1+C₁)*E
    have hEt : E=nativePreparedJetEnergy4 P X+nativePreparedYEnergy4 P X:=rfl
    linarith only [hW,h,hEt]
  refine ⟨(h1 X hx hr1).1.trans (mul_le_mul_of_nonneg_right hC hE),?_,?_⟩
  · rw [nativePreparedYDerivativeEnergy_eq4 D P hx]
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hsource (by positivity))
    exact ht'.trans (by unfold C; nlinarith only [mul_nonneg (show 0≤C₁+65025*K^4 by positivity) hE])
  · rw [nativePreparedY_euler_eq4 D P .B hx,nativePackedTensor_energy5]
    have hsmall : ikFrameTensorEnergy5 (d .B)+ikFrameTensorEnergy5 (d .Bd)≤nativePreparedYEnergy4 P X:=by
      change ikFrameTensorEnergy5 (nativePreparedMovingData4 P X .B)+
        ikFrameTensorEnergy5 (nativePreparedMovingData4 P X .Bd)≤_
      have hb₀:=nativePreparedYFrame_energy4 P .B X
      have hb₁:=nativePreparedYFrame_energy4 P .Bd X
      change ‖nativePreparedYFrame4 P .B X‖^2=ikFrameTensorEnergy5 (nativePreparedMovingData4 P X .B) at hb₀
      change ‖nativePreparedYFrame4 P .Bd X‖^2=ikFrameTensorEnergy5 (nativePreparedMovingData4 P X .Bd) at hb₁
      rw [←hb₀,←hb₁]
      unfold nativePreparedYEnergy4
      linarith only [sq_nonneg ‖nativePreparedYFrame4 P .P X‖,sq_nonneg ‖nativePreparedYFrame4 P .dB X‖,
        sq_nonneg ‖nativePreparedYFrame4 P .dBd X‖,sq_nonneg ‖nativePreparedYFrame4 P .dP X‖]
    exact (hb.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [show 0≤3750*(100100:ℝ)^2*K^6*(1+C₁) by positivity]) hY)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

