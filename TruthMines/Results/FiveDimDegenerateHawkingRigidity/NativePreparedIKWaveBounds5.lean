/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKFields5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

abbrev NativePreparedIK5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) :=
  StationaryIKPreparation5 S (stationaryChartMetric5 a b g) a b

def nativePreparedReferenceJet4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (i : Fin 5) (X : Vec4) :=
  nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
    (nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂ i) (nativePreparedWFrame4 P) X

def nativePreparedJetEnergy4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) : ℝ :=
  ‖nativePreparedWFrame4 P X‖^2 + ∑ i : Fin 5,‖nativePreparedReferenceJet4 P i X‖^2

def nativePreparedMovingData4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) : IKTransportData5 :=
  nativeIKMovingData5 (stationaryChartMetric5 Ω₁ Ω₂ g) (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux
    (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) (fun x=>S.r_fn (proj4 x)) (embed4_5 0 X)

lemma nativePreparedYFrame_energy4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {n : ℕ} (q : IKTransportEquation5 n) (X : Vec4) :
    ‖nativePreparedYFrame4 P q X‖^2=ikFrameTensorEnergy5 (nativePreparedMovingData4 P X q.tag) := by
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let Z:=torusLinGen5 Ω₁ Ω₂
  let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  let r:=fun x=>S.r_fn (proj4 x)
  let x:=embed4_5 0 X
  let Y:=nativeIKFrameUnknown5 q G Z S.radialDir5 P.aux F r x
  let d : IKTransportData5 := nativeIKMovingData5 G Z S.radialDir5 P.aux F r x
  have he : Y=d q.tag := funext fun k=>funext fun i=>
    nativeIKFrameUnknown_eq_data5 q G Z S.radialDir5 P.aux F r x k i
  change ‖packNativeTensor5 Y‖^2=ikFrameTensorEnergy5 (d q.tag)
  rw [nativePackedTensor_energy5,he]

def nativePreparedYEnergy4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) : ℝ :=
  ‖nativePreparedYFrame4 P .B X‖^2 + ‖nativePreparedYFrame4 P .Bd X‖^2 +
  ‖nativePreparedYFrame4 P .P X‖^2 + ‖nativePreparedYFrame4 P .dB X‖^2 +
  ‖nativePreparedYFrame4 P .dBd X‖^2 + ‖nativePreparedYFrame4 P .dP X‖^2

lemma nativePreparedYEnergy_eq4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) :
    nativePreparedYEnergy4 P X=ikTransportBundleEnergy5 (fun q=>nativePreparedMovingData4 P X q.tag) := by
  unfold nativePreparedYEnergy4 ikTransportBundleEnergy5
  simp only [nativePreparedYFrame_energy4]

def nativePreparedEnergy4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) : ℝ :=
  nativePreparedJetEnergy4 P X+nativePreparedYEnergy4 P X

lemma nativePreparedEnergy_nonneg4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) :
    0≤nativePreparedEnergy4 P X := by
  unfold nativePreparedEnergy4 nativePreparedJetEnergy4 nativePreparedYEnergy4
  positivity

lemma nativePreparedYEnergy_nonneg4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) :
    0≤nativePreparedYEnergy4 P X := by unfold nativePreparedYEnergy4; positivity

lemma nativePreparedJetEnergy_nonneg4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) :
    0≤nativePreparedJetEnergy4 P X := by unfold nativePreparedJetEnergy4; positivity

lemma nativePreparedYFrame_energy_le4 (P : NativePreparedIK5 S g Ω₁ Ω₂) {n : ℕ}
    (q : IKTransportEquation5 n) (X : Vec4) :
    ikFrameTensorEnergy5 (nativePreparedMovingData4 P X q.tag)≤nativePreparedYEnergy4 P X := by
  rw [nativePreparedYEnergy_eq4]
  exact ikTransportBundleEnergy_component5 (fun q=>nativePreparedMovingData4 P X q.tag) q

lemma nativePreparedWaveData_invMetric5 (G F : Sym2Field5) (x : Vec5)
    (hg : (G x).det≠0) (hf : (F x).det≠0) :
    (F x)⁻¹*(G x)⁻¹*((F x)⁻¹).transpose=(nativeFrameMetric5 G F x)⁻¹ := by
  let B:=F x
  have h := nativeFrameInverse_congruence5 (G x) B hg hf
  have ht : B.transpose.det≠0:=by simpa only [Matrix.det_transpose] using hf
  have h' := congrArg (fun M=>B⁻¹*M*(B.transpose)⁻¹) h.symm
  change B⁻¹*(G x)⁻¹*(B.transpose)⁻¹=B⁻¹*(B*(B.transpose*G x*B)⁻¹*B.transpose)*(B.transpose)⁻¹ at h'
  rw [Matrix.transpose_nonsing_inv]
  change B⁻¹*(G x)⁻¹*(B.transpose)⁻¹=(B.transpose*G x*B)⁻¹
  calc
    _=B⁻¹*(B*(B.transpose*G x*B)⁻¹*B.transpose)*(B.transpose)⁻¹:=h'
    _=(B⁻¹*B)*(B.transpose*G x*B)⁻¹*(B.transpose*(B.transpose)⁻¹):=by noncomm_ring
    _=_:=by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf),Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),Matrix.mul_one]

def nativePreparedWave4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ)
    (X : Vec4) : NativeTensorFibre5 3 :=
  nativeBundleDivergence4 (nativeLogDensity4 S) (nativeReferenceBase4 S g Ω₁ Ω₂)
    (nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂)
    (nativeReferenceSliceFlux5 S g Ω₁ Ω₂
      (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)) (nativePreparedWFrame4 P)) X

/-- The physical prepared IK system has a true reference wave
source estimate and derivative estimate, with the same positive
energy used for the ordinary radial derivatives. -/
theorem nativePreparedWave_source_uniform4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C,0<δ∧δ≤S.r₀/2∧1≤C∧∀ X∈nativeSignedShell4 S,|S.r_fn X|<δ→
      ‖nativePreparedWave4 P A B X‖^2≤C*nativePreparedEnergy4 P X ∧
      ikFrameTensorEnergy5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X))
        (nativeTensorDerivative5 (stationaryChartMetric5 Ω₁ Ω₂ g) (nativePreparedW5 P) (embed4_5 0 X)))≤
        C*nativePreparedEnergy4 P X := by
  obtain ⟨r₁,C₁,hr₁,hr₁',hC₁,h1⟩:=nativeStationaryReference_source_uniform5 (n:=3) D hΩ hsub hAs hBs hA hB
  obtain ⟨r₂,C₂,hr₂,hC₂,h2⟩:=nativeStationaryWaveCoefficients_uniform5 D hAs hBs hA hB
  obtain ⟨r₃,C₃,hr₃,hC₃,h3⟩:=nativeStationaryBoost_uniform_curvature5 D hAs hBs hA hB
  have hp:=collingPosConst5_pos_of_subcritical D hΩ hsub
  obtain ⟨C₄,hC₄,h4⟩:=nativeZeroTime_slice_compact_bound4 S
    (((contDiffOn_collingFactor4 D).div contDiffOn_const (fun _ _=>hp.ne')).continuousOn)
  let δ:=min r₁ (min r₂ r₃)
  let K:=max C₂ (max 1 C₃)
  let L:=C₁+C₄*(100000*K^3)
  let C:=3125*(C₁+L)^2+1
  have hK:1≤K:=(le_max_left 1 C₃).trans (le_max_right C₂ _)
  have hK₂:C₂≤K:=le_max_left _ _
  have hK₃:C₃≤K:=(le_max_right 1 C₃).trans (le_max_right C₂ _)
  have hL:0≤L:=by unfold L; positivity
  refine ⟨δ,C,lt_min hr₁ (lt_min hr₂ hr₃),(min_le_left _ _).trans hr₁',by unfold C; linarith [sq_nonneg (C₁+L)],?_⟩
  intro X hx hr
  let x:=embed4_5 0 X
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  let d:=transformIKFrameWaveData5 (F x) (nativeIKFrameWaveData5 G (torusLinGen5 Ω₁ Ω₂) P.aux x)
  let E:=nativePreparedEnergy4 P X
  let J:=nativePreparedJetEnergy4 P X
  have hE:=nativePreparedEnergy_nonneg4 P X
  have hJ:=nativePreparedJetEnergy_nonneg4 P X
  have hJE:J≤E:=le_add_of_nonneg_right (nativePreparedYEnergy_nonneg4 P X)
  have hYE:nativePreparedYEnergy4 P X≤E:=le_add_of_nonneg_left hJ
  have hr1:=hr.trans_le (min_le_left _ _)
  have hr2:=hr.trans_le ((min_le_right r₁ (min r₂ r₃)).trans (min_le_left r₂ r₃))
  have hr3:=hr.trans_le ((min_le_right r₁ (min r₂ r₃)).trans (min_le_right r₂ r₃))
  have hxU : x∈S.collarDomain5 := (nativeSignedShell_embed_nonzero5 S g hx).1
  have hx0 : x 0=0:=embed4_5_zero _ _
  have hxr : 0 < |S.r_fn (proj4 x)| := by rw [show proj4 x=X from proj4_embed4_5 _ _]; exact abs_pos.mpr hx.2
  have hGd : (G x).det≠0:=(P.vacuum.lorentzian x hxU).det_neg.ne
  have hFd : (F x).det≠0:=nativeStationaryBoost_det_ne5 D (nativeSignedShell_embed_nonzero5 S g hx)
  have hw:=nativeIKFrameWave_eq5 (F x) hFd P.vacuum S.isOpen_collarDomain5 (Subset.rfl)
    (contDiff_torusLinGen5 Ω₁ Ω₂).contDiffOn (fun k i=>(P.aux_flat k i).1)
    (fun y _ p q=>by rw [P.aux_skew y p q]; ring) hxU
  have hg : ∀ a b,|d.invMetric a b|≤K := by
    intro a b
    change |((F x)⁻¹*(G x)⁻¹*((F x)⁻¹).transpose) a b|≤K
    rw [nativePreparedWaveData_invMetric5 G F x hGd hFd]
    exact ((h2 X hx hr2).1 a b).trans hK₂
  obtain ⟨hR,hdR,hddR⟩:=h3 x hxU hx0 hxr (by rw [show proj4 x=X from proj4_embed4_5 _ _]; exact hr3.le)
  have hY (n : ℕ) (q : IKTransportEquation5 n) (k : Fin 5) (i : Fin n→Fin 5) :
      |nativePreparedMovingData4 P X q.tag k i|≤Real.sqrt E :=
    ikFrameTensor_component_le_sqrt5 _ ((nativePreparedYFrame_energy_le4 P q X).trans hYE) k i
  have hB' (k : Fin 5) (i : Fin 1→Fin 5) : |d.B k i|≤Real.sqrt E := by
    simpa only [d,transformIKFrameWaveData5,nativeIKFrameWaveData5,nativePreparedMovingData4,nativeIKMovingData5,scaleIKTransportData5,IKTransportEquation5.tag,
      ikTransportFieldWeight5,pow_zero,one_mul,transformIKTransportData5,nativeIKTransportData5] using hY 1 .B k i
  have hdB' (k : Fin 5) (i : Fin 2→Fin 5) : |d.dB k i|≤Real.sqrt E := by
    simpa only [d,transformIKFrameWaveData5,nativeIKFrameWaveData5,nativePreparedMovingData4,nativeIKMovingData5,scaleIKTransportData5,IKTransportEquation5.tag,
      ikTransportFieldWeight5,pow_zero,one_mul,transformIKTransportData5,nativeIKTransportData5] using hY 2 .dB k i
  have hP' (k : Fin 5) (i : Fin 2→Fin 5) : |d.P k i|≤Real.sqrt E := by
    simpa only [d,transformIKFrameWaveData5,nativeIKFrameWaveData5,nativePreparedMovingData4,nativeIKMovingData5,scaleIKTransportData5,IKTransportEquation5.tag,
      ikTransportFieldWeight5,pow_zero,one_mul,transformIKTransportData5,nativeIKTransportData5] using hY 2 .P k i
  have hdP' (k : Fin 5) (i : Fin 3→Fin 5) : |d.dP k i|≤Real.sqrt E := by
    simpa only [d,transformIKFrameWaveData5,nativeIKFrameWaveData5,nativePreparedMovingData4,nativeIKMovingData5,scaleIKTransportData5,IKTransportEquation5.tag,
      ikTransportFieldWeight5,pow_zero,one_mul,transformIKTransportData5,nativeIKTransportData5] using hY 3 .dP k i
  have hW (k : Fin 5) (i : Fin 3→Fin 5) : |d.W k i|≤Real.sqrt E := by
    change |nativePreparedWFrame4 P X (k,i)|≤_
    apply (nativeTensorFibre_component_abs_le5 _ _).trans
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg E)).mp
    rw [Real.sq_sqrt hE]
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _) : ‖nativePreparedWFrame4 P X‖^2≤J).trans hJE
  have hRHS (k : Fin 5) (i : Fin 3→Fin 5) :
      |ikFrameWaveRHS5 d k i|≤100000*K^3*Real.sqrt E :=
    ikFrameWaveRHS_abs_le5 d hK (Real.sqrt_nonneg E) hg
      (fun k i=>(hR k i).trans hK₃) (fun k i=>(hdR k i).trans hK₃)
      (fun k i=>(hddR k i).trans hK₃) hB' hdB' hP' hdP' hW k i
  have hsrc:=h1 (nativePreparedW5 P) (fun k i=>(nativePreparedW_flat5 P k i).1)
    (nativePreparedW_time_invariant5 P) X hx hr1
  have hsqrt:=Real.sqrt_le_sqrt hJE
  have hb1 (k : Fin 5) (i : Fin 4→Fin 5) :
      |frameTensor (F x) (nativeTensorDerivative5 G (nativePreparedW5 P) x) k i|≤C₁*Real.sqrt E :=
    (hsrc.1 k i).trans (mul_le_mul_of_nonneg_left hsqrt (by linarith))
  have hb2 (k : Fin 5) (i : Fin 3→Fin 5) :
      |nativePreparedWave4 P A B X (k,i)|≤L*Real.sqrt E := by
    have he : |nativePreparedWave4 P A B X (k,i)-
        (collingFactor4 S g X/collingPosConst5 S g)*ikFrameWaveRHS5 d k i|≤C₁*Real.sqrt E := by
      have h:=hsrc.2 k i
      change |nativePreparedWave4 P A B X (k,i)-
        (collingFactor4 S g X/collingPosConst5 S g)*frameTensor (F x) (nativeTensorWave5 G (nativePreparedW5 P) x) k i|≤C₁*Real.sqrt J at h
      rw [show nativePreparedW5 P=ikTensorField13_5 (ikModifiedCurvature5 G (torusLinGen5 Ω₁ Ω₂) P.aux) from rfl,hw] at h
      exact h.trans (mul_le_mul_of_nonneg_left hsqrt (by linarith))
    have hf:=nativeAbs_mul_small hC₄ (h4 X hx.1 (hr1.trans_le hr₁')) (hRHS k i)
    have hh:= (abs_add_le (nativePreparedWave4 P A B X (k,i)-
        (collingFactor4 S g X/collingPosConst5 S g)*ikFrameWaveRHS5 d k i)
        ((collingFactor4 S g X/collingPosConst5 S g)*ikFrameWaveRHS5 d k i)).trans
        (add_le_add he hf)
    rw [sub_add_cancel] at hh
    exact hh.trans_eq (by unfold L; ring)
  have hc (K' : ℝ) (hK' : 0≤K') (hle : K'≤C₁+L) :
      3125*K'^2≤C:=by
    have a:=pow_le_pow_left₀ hK' hle 2
    unfold C; linarith
  have henergy {n : ℕ} (T : IKTensor5 n) (N : ℝ) (hN : 0≤N) (hn : (5:ℝ)*5^n≤3125)
      (hNL:N≤C₁+L) (ht : ∀ k i,|T k i|≤N*Real.sqrt E) : ikFrameTensorEnergy5 T≤C*E := by
    have hnorm:=nativePackedTensor_norm_abs_le5 T (by positivity : 0≤N*Real.sqrt E) ht
    have hsq:‖packNativeTensor5 T‖^2≤(Real.sqrt (5*5^n)* (N*Real.sqrt E))^2:=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
    rw [nativePackedTensor_energy5,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hE] at hsq
    exact hsq.trans (by
      have ha:=mul_le_mul_of_nonneg_right hn (sq_nonneg N)
      have h:=mul_le_mul_of_nonneg_right (ha.trans (hc N hN hNL)) hE
      nlinarith only [h])
  constructor
  · let T : IKTensor5 3:=fun k i=>nativePreparedWave4 P A B X (k,i)
    have h:=henergy T L hL (by norm_num) (by linarith) hb2
    have he:packNativeTensor5 T=nativePreparedWave4 P A B X:=by ext p; rfl
    rw [←nativePackedTensor_energy5,he] at h
    exact h
  · exact henergy _ C₁ (by linarith) (by norm_num) (by linarith) hb1

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

