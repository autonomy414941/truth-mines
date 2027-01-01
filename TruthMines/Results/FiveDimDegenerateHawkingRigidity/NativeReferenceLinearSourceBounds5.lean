/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCappedReferenceRellich5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveErrorBound5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryCurvatureBounds5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveSource5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveBound5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

lemma nativeTensorFibre_component_abs_le5 {n : ℕ} (u : NativeTensorFibre5 n) (p : NativeTensorIndex5 n) :
    |u p|≤‖u‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,nativeTensorFibre_normSq5]
  exact Finset.single_le_sum (fun q _=>sq_nonneg (u q)) (Finset.mem_univ p)

lemma nativePackedTensor_energy5 {n : ℕ} (T : Fin 5→(Fin n→Fin 5)→ℝ) :
    ‖packNativeTensor5 T‖^2=ikFrameTensorEnergy5 T := by
  rw [nativeTensorFibre_normSq5,Fintype.sum_prod_type]
  rfl

lemma nativePackedTensor_norm_abs_le5 {n : ℕ} (T : Fin 5→(Fin n→Fin 5)→ℝ) {C : ℝ}
    (hC : 0≤C) (h : ∀ k i,|T k i|≤C) :
    ‖packNativeTensor5 T‖≤Real.sqrt (5*5^n)*C := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [nativePackedTensor_energy5,mul_pow,Real.sq_sqrt (by positivity)]
  unfold ikFrameTensorEnergy5
  have hs (k : Fin 5) (i : Fin n→Fin 5) : T k i^2≤C^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (h k i) 2)
  calc
    _≤∑ _ : Fin 5,∑ _ : Fin n→Fin 5,C^2:=
      Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun i _=>hs k i
    _=_:=by simp [mul_assoc]

lemma nativeReferenceChange_uniform4 (S : CompactT2HorizonShell3) :
    ∃ C≥1,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ a b,
      |nativeReferenceChangeMatrix5 S (embed4_5 0 X) a b|≤C := by
  obtain ⟨C,hC,hb⟩:=nativeSliceFamily_compact_bound4 S
    (f:=fun ab : Fin 5×Fin 5=>fun X=>nativeReferenceChangeMatrix5 S (embed4_5 0 X) ab.1 ab.2)
    (fun ab=>((nativeReferenceChange_smooth5 S ab.1 ab.2).comp embedSection_smooth.contDiffOn (embedSection_maps S)).continuousOn)
  exact ⟨C,hC,fun X hx hr a b=>hb X hx hr (a,b)⟩

/-- True covariant first-derivative and scalar-wave reduction error
bounds, in the same fixed positive reference fibre. The uniform
coefficient comes from the actual stationary boost, not from a
uniformity assumption about the unknown tensor. -/
theorem nativeStationaryReference_source_uniform5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ r₀ C,0<r₀∧r₀≤S.r₀/2∧1≤C∧
      ∀ (T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ),
        (∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)→
        (∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)→
      ∀ X∈nativeSignedShell4 S,|S.r_fn X|<r₀→
      let G:=stationaryChartMetric5 Ω₁ Ω₂ g
      let frame:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
      let t:=fun x=>frameTensor (frame x) (T x)
      let u:=fun x=>packNativeTensor5 (t (embed4_5 0 x))
      let z:=fun i=>nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
        (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i) u X
      let Jet:=‖u X‖^2+∑ i : Fin 5,‖z i‖^2
      let x:=embed4_5 0 X
      let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
      let F:=nativeReferenceSliceFlux5 S g Ω₁ Ω₂ H u
      let P:=nativeBundleDivergence4 (nativeLogDensity4 S) (nativeReferenceBase4 S g Ω₁ Ω₂)
        (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂) F X
      (∀ k i,|frameTensor (frame x) (nativeTensorDerivative5 G T x) k i|≤C*Real.sqrt Jet)∧
      (∀ k i,|P (k,i)-
        (collingFactor4 S g X/collingPosConst5 S g)*frameTensor (frame x) (nativeTensorWave5 G T x) k i|≤C*Real.sqrt Jet) := by
  let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
  obtain ⟨r₁,C₁,hr₁,hC₁,h1⟩:=nativeStationaryWaveCoefficients_uniform5 D hAs hBs hA hB
  obtain ⟨C₂,hC₂,h2⟩:=nativeReferenceChange_uniform4 S
  obtain ⟨C₃,hC₃,h3⟩:=nativeDensityLogCorrection_uniform4 D
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  obtain ⟨C₄,hC₄,h4⟩:=nativeSliceFamily_compact_bound4 S (f:=fun ij : Fin 5×Fin 5=>fun X=>H (embed4_5 0 X) ij.1 ij.2)
    (fun ij=>((hH ij.1 ij.2).comp embedSection_smooth.contDiffOn (embedSection_maps S)).continuousOn)
  have hCpos:=collingPosConst5_pos_of_subcritical D hΩ hsub
  obtain ⟨C₅,hC₅,h5⟩:=nativeZeroTime_slice_compact_bound4 S
    (((contDiffOn_collingFactor4 D).div contDiffOn_const (fun _ _=>hCpos.ne')).continuousOn)
  let r₀:=min (S.r₀/2) r₁
  let L:ℝ:=5*(n+1)
  let C:=1+5*C₂+L*C₁+C₅*(25*L*(8+L)*C₁^3*(5*C₂))+25*C₃*C₄
  have hL:0≤L:=by unfold L; positivity
  have hC : 1≤C:=by unfold C; linarith [show 0≤25*C₃*C₄ by positivity,show 0≤C₅*(25*L*(8+L)*C₁^3*(5*C₂)) by positivity,mul_nonneg hL (by linarith : 0≤C₁)]
  refine ⟨r₀,C,lt_min (by linarith [S.hr₀]) hr₁,min_le_left _ _,hC,?_⟩
  intro T hT hTi X hx hr G F t u z Jet x H' Fflux P
  have hH' : H'=H:=rfl
  have hX := nativeSignedShell_embed_nonzero5 S g hx
  have hxU : x∈nativeNonzeroCalibratedDomain5 S g:=hX
  have hU:=nativeNonzeroCalibratedDomain_open5 D
  have hg (i j : Fin 5) : ContDiffOn ℝ ∞ (fun y=>G y i j) (nativeNonzeroCalibratedDomain5 S g):=
    ((stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).smooth i j).mono fun _ hy=>hy.1
  have hdg (y : Vec5)(hy:y∈nativeNonzeroCalibratedDomain5 S g):(G y).det≠0:=
    ((stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).lorentzian y hy.1).det_neg.ne
  have hF (i j : Fin 5) : ContDiffOn ℝ ∞ (fun y=>F y i j) (nativeNonzeroCalibratedDomain5 S g):=
    nativeStationaryBoost_smooth5 D i j
  have hdF (y : Vec5)(hy:y∈nativeNonzeroCalibratedDomain5 S g):(F y).det≠0:=
    nativeStationaryBoost_det_ne5 D hy
  have hCsm (a i j : Fin 5) : ContDiffOn ℝ ∞ (fun y=>movingFrameConnection5 G F y a i j) (nativeNonzeroCalibratedDomain5 S g):=
    nativeStationaryBoost_connection_smooth5 D a i j
  have hTb (k : Fin 5)(i : Fin n→Fin 5):ContDiffOn ℝ ∞ (fun y=>T y k i) (nativeNonzeroCalibratedDomain5 S g):=
    (hT k i).mono fun _ hy=>hy.1
  have hr' : |S.r_fn X|<S.r₀/2:=hr.trans_le (min_le_left _ _)
  obtain ⟨hmetric,hconn,hconn'⟩:=h1 X hx (hr.trans_le (min_le_right _ _))
  have hJet0 : 0≤Jet:=by unfold Jet; positivity
  let d:=Real.sqrt Jet
  have hd : 0≤d:=Real.sqrt_nonneg _
  have huB (k : Fin 5) (i : Fin n→Fin 5): |t x k i|≤d:=by
    change |u X (k,i)|≤d
    apply (nativeTensorFibre_component_abs_le5 _ _).trans
    apply (sq_le_sq₀ (norm_nonneg _) hd).mp
    unfold d; rw [Real.sq_sqrt hJet0]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hzB (a k : Fin 5)(i : Fin n→Fin 5): |z a (k,i)|≤d := by
    apply (nativeTensorFibre_component_abs_le5 _ _).trans
    apply (sq_le_sq₀ (norm_nonneg _) hd).mp
    unfold d; rw [Real.sq_sqrt hJet0]
    exact (Finset.single_le_sum (f:=fun j : Fin 5=>‖z j‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hdir (a k : Fin 5)(i : Fin n→Fin 5): |frameDirectionalTensor5 F t x a k i|≤5*C₂*d := by
    change |frameDirectional5 F (fun y=>t y k i) x a|≤_
    have heq : frameDirectional5 F (fun y=>t y k i) x a=
        ∑ j : Fin 5,nativeReferenceChangeMatrix5 S x j a*z j (k,i):=
      nativeStationaryFrame_referenceDirectional5 D hT hTi hx a k i
    rw [heq]
    have he:=nativeAbs_sum_small (ι:=Fin 5) (C:=C₂)
      (x:=fun j=>nativeReferenceChangeMatrix5 S x j a*z j (k,i)) (r:=d)
      (fun j=>by rw [abs_mul]; exact mul_le_mul (h2 X hx.1 hr' j a) (hzB j k i) (abs_nonneg _) (by linarith))
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using he
  have hcov (a k : Fin 5)(i : Fin n→Fin 5): |frameTensor (F x) (nativeTensorDerivative5 G T x) k (Fin.cons a i)|≤
      (5*C₂+L*C₁)*d := by
    rw [←movingFrameCovDerivative_eq5 hU G hF hdF hTb hxU,movingFrameCovDerivative_cons5]
    have hh := frameSlotAction_bound5 (movingFrameConnection5 G F x a) (t x) (by linarith : 0≤C₁) (hconn a) huB k i
    change |frameSlotAction5 (movingFrameConnection5 G F x a) (t x) k i|≤L*C₁*d at hh
    have hdir' : |frameDirectional5 F (fun y=>t y k i) x a|≤5*C₂*d:=hdir a k i
    exact (abs_add_le _ _).trans ((add_le_add hdir' hh).trans (by ring_nf; exact le_rfl))
  have hCcov:5*C₂+L*C₁≤C:=by unfold C; linarith [show 0≤25*C₃*C₄ by positivity,show 0≤C₅*(25*L*(8+L)*C₁^3*(5*C₂)) by positivity]
  constructor
  · intro k i
    have hi : Fin.cons (i 0) (Fin.tail i)=i:=Fin.cons_self_tail _
    rw [←hi]
    exact (hcov (i 0) k (Fin.tail i)).trans (mul_le_mul_of_nonneg_right hCcov hd)
  · intro k i
    have hw := nativeMovingTensorWave_scalar_error5 hU hg hdg hF hdF hCsm hTb hxU k i
    have hlog := nativeStationaryReferenceLogWave_eq5 D hAs hBs hA hB hCpos.ne' hT hTi hx
    change (collingFactor4 S g X/collingPosConst5 S g) • nativePackedScalarWave5 G (fun y=>packNativeTensor5 (t y)) x=
      P+∑ a : Fin 5,nativeDensityLogCorrection4 S g Ω₁ Ω₂ a X • Fflux a X at hlog
    have htpack : ContDiffOn ℝ ∞ (fun y=>packNativeTensor5 (t y)) (nativeNonzeroCalibratedDomain5 S g) :=
      nativePackedTensor_smooth5 (frameTensor_smooth5 hF hdF hTb)
    have hlog' := congrArg (fun v : NativeTensorFibre5 n=>v (k,i)) hlog
    simp only [PiLp.smul_apply,smul_eq_mul,PiLp.add_apply,nativeFibre_sum_apply5,nativePackedScalarWave_apply5 hU G htpack hxU] at hlog'
    have hlog'' : (collingFactor4 S g X/collingPosConst5 S g)*nativeScalarWave5 G (fun y=>t y k i) x=
      P (k,i)+∑ a : Fin 5,nativeDensityLogCorrection4 S g Ω₁ Ω₂ a X * Fflux a X (k,i) := hlog'
    let Err:=∑ a : Fin 5,∑ b : Fin 5,(nativeFrameMetric5 G F x)⁻¹ a b*frameTensorWaveError5 G F t x a b k i
    change frameTensor (F x) (nativeTensorWave5 G T x) k i=nativeScalarWave5 G (fun y=>t y k i) x+Err at hw
    have herr : |Err|≤(25*L*(8+L)*C₁^3*(5*C₂))*d := by
      have huB' (a : Fin 5)(j : Fin n→Fin 5): |t x a j|≤(5*C₂)*d :=
        (huB a j).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : 1≤5*C₂) hd)
      have h:=frameTensorWaveContraction_abs_le5 G F t x hC₁ (by positivity : 0≤(5*C₂)*d)
        hmetric hconn hconn' huB' hdir k i
      change |Err|≤_ at h
      exact h.trans (by unfold L; ring_nf; exact le_rfl)
    have hflux (a : Fin 5) : |Fflux a X (k,i)|≤5*C₄*d := by
      change |(∑ j : Fin 5,H (embed4_5 0 X) a j • z j) (k,i)|≤_
      have he : (∑ j : Fin 5,H (embed4_5 0 X) a j • z j) (k,i)=∑ j : Fin 5,H (embed4_5 0 X) a j*z j (k,i) := by
        simp only [Fin.sum_univ_five,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      rw [he]
      have hb:=nativeAbs_sum_small (ι:=Fin 5) (C:=C₄) (r:=d) (x:=fun j=>H (embed4_5 0 X) a j*z j (k,i))
        (fun j=>by rw [abs_mul]; exact mul_le_mul (h4 X hx.1 hr' (a,j)) (hzB j k i) (abs_nonneg _) (by linarith))
      simpa only [Fintype.card_fin,Nat.cast_ofNat] using hb
    have hsum : |∑ a : Fin 5,nativeDensityLogCorrection4 S g Ω₁ Ω₂ a X*Fflux a X (k,i)|≤25*C₃*C₄*d := by
      have h:=nativeAbs_sum_small (ι:=Fin 5) (C:=C₃*(5*C₄)) (r:=d)
        (fun a=>nativeAbs_mul_small hC₃ (h3 X hx hr' a) (hflux a))
      norm_num at h
      exact h.trans (by ring_nf; exact le_rfl)
    have he : P (k,i)-(collingFactor4 S g X/collingPosConst5 S g)*frameTensor (F x) (nativeTensorWave5 G T x) k i=
        -(∑ a : Fin 5,nativeDensityLogCorrection4 S g Ω₁ Ω₂ a X*Fflux a X (k,i))-
        (collingFactor4 S g X/collingPosConst5 S g)*Err := by rw [hw]; linarith only [hlog'']
    rw [he]
    have hE : |(collingFactor4 S g X/collingPosConst5 S g)*Err|≤
        C₅*(25*L*(8+L)*C₁^3*(5*C₂))*d := nativeAbs_mul_small hC₅ (h5 X hx.1 hr') herr
    apply (nativeAbs_sub_le _ _).trans
    rw [abs_neg]
    have htotal := add_le_add hsum hE
    exact htotal.trans (by unfold C; nlinarith only [mul_nonneg (show 0≤1+5*C₂+L*C₁ by positivity) hd])

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

