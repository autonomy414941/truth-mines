/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKSourceBounds5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitCutoff5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleRadialCutoff5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def nativePreparedWeight4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : ℝ :=
  nativeCappedAmplitude4 S g δ η τ t₀ X*nativeLimitCutoff4 S g a N X

def nativePreparedWeightedW4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : NativeTensorFibre5 3 :=
  nativePreparedWeight4 S g δ η τ t₀ a N X • nativePreparedWFrame4 P X

def nativePreparedWeightedY4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) {n : ℕ} (q : IKTransportEquation5 n) (X : Vec4) : NativeTensorFibre5 n :=
  nativePreparedWeight4 S g δ η τ t₀ a N X • nativePreparedYFrame4 P q X

def nativeLimitCutoffRate4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a : ℝ) (N : ℕ) (X : Vec4) :=
  deriv (nativeLogCutoff5 a N) (nativeCalibratedLog4 S g X)

def nativeLimitCutoffRateDerivative4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a : ℝ) (N : ℕ) (X : Vec4) :=
  deriv (deriv (nativeLogCutoff5 a N)) (nativeCalibratedLog4 S g X)

lemma nativeLimitCutoff_smoothOn4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a : ℝ) (N : ℕ) :
    ContDiffOn ℝ ∞ (nativeLimitCutoff4 S g a N) (nativeSignedShell4 S) :=
  ((nativeLogCutoff_smooth5 a N).comp_contDiffOn (nativeCalibratedLog_smooth4 D)).congr
    (fun X hx=>by simp [nativeLimitCutoff4,hx])

lemma nativeLimitCutoffRate_smoothOn4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a : ℝ) (N : ℕ) :
    ContDiffOn ℝ ∞ (nativeLimitCutoffRate4 S g a N) (nativeSignedShell4 S) :=
  ((contDiff_infty_iff_deriv.mp (nativeLogCutoff_smooth5 a N)).2).comp_contDiffOn (nativeCalibratedLog_smooth4 D)

lemma nativeLimitCutoffRate_deriv4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) (i : Fin 5) :
    fderiv ℝ (nativeLimitCutoffRate4 S g a N) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=
      nativeLimitCutoffRateDerivative4 S g a N X*nativeReferenceNormal4 S i X := by
  let h:=deriv (nativeLogCutoff5 a N)
  have hd: DifferentiableAt ℝ h (nativeCalibratedLog4 S g X):=
    ((contDiff_infty_iff_deriv.mp (nativeLogCutoff_smooth5 a N)).2.contDiffAt).differentiableAt (by simp)
  have he:=hd.hasDerivAt.comp_hasFDerivAt X (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  change HasFDerivAt (nativeLimitCutoffRate4 S g a N) _ X at he
  rw [he.fderiv,_root_.smul_apply,smul_eq_mul,nativeCalibratedLog_deriv4 D hx]
  rfl

lemma nativeCappedAmplitude_deriv4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ : ℝ) {X : Vec4} (hx : X∈nativeSignedShell4 S) (i : Fin 5) :
    fderiv ℝ (nativeCappedAmplitude4 S g δ η τ t₀) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=
      -nativeCappedAmplitude4 S g δ η τ t₀ X*nativeCappedRate4 S g δ η τ X*nativeReferenceNormal4 S i X := by
  have h:=((cappedPhase5_deriv δ η τ t₀ (nativeCalibratedLog4 S g X)).exp).comp_hasFDerivAt X
    (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  change HasFDerivAt (nativeCappedAmplitude4 S g δ η τ t₀) _ X at h
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,nativeCalibratedLog_deriv4 D hx]
  change nativeCappedAmplitude4 S g δ η τ t₀ X*(-nativeCappedRate4 S g δ η τ X)*nativeReferenceNormal4 S i X=_
  ring

lemma nativeCappedAmplitude_euler4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ : ℝ) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeEulerDerivative4 S (nativeCappedAmplitude4 S g δ η τ t₀) X=
      -nativeCappedAmplitude4 S g δ η τ t₀ X*nativeCappedRate4 S g δ η τ X := by
  have h:=((cappedPhase5_deriv δ η τ t₀ (nativeCalibratedLog4 S g X)).exp).comp_hasFDerivAt X
    (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  change HasFDerivAt (nativeCappedAmplitude4 S g δ η τ t₀) _ X at h
  unfold nativeEulerDerivative4
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,show fderiv ℝ (nativeCalibratedLog4 S g) X (nativeEulerRadial4 S X)=1 from
    nativeLimitCalibratedLog_euler5 D hx,mul_one]
  change nativeCappedAmplitude4 S g δ η τ t₀ X*(-nativeCappedRate4 S g δ η τ X)=_
  ring

lemma nativeCappedRate_euler4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ : ℝ) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeEulerDerivative4 S (nativeCappedRate4 S g δ η τ) X=nativeCappedRateDerivative4 S g δ η τ X := by
  have h:HasFDerivAt (nativeCappedRate4 S g δ η τ) _ X:=
    (cappedLambda5_deriv δ η τ _).comp_hasFDerivAt X (nativeCalibratedLog_diff4 D hx).hasFDerivAt
  unfold nativeEulerDerivative4
  rw [h.fderiv,_root_.smul_apply,smul_eq_mul,show fderiv ℝ (nativeCalibratedLog4 S g) X (nativeEulerRadial4 S X)=1 from
    nativeLimitCalibratedLog_euler5 D hx,mul_one]
  rfl

lemma nativePreparedWeight_smoothOn4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) :
    ContDiffOn ℝ 2 (nativePreparedWeight4 S g δ η τ t₀ a N) (nativeSignedShell4 S) :=
  (nativeCappedAmplitude_contDiff_two4 D δ η τ t₀).mul ((nativeLimitCutoff_smoothOn4 D a N).of_le (by simp))

lemma nativePreparedWeightedW_smoothOn4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) :
    ContDiffOn ℝ 2 (nativePreparedWeightedW4 P δ η τ t₀ a N) (nativeSignedShell4 S) :=
  (nativePreparedWeight_smoothOn4 D δ η τ t₀ a N).smul ((nativePreparedWFrame_smooth4 D P).of_le (by simp))

lemma nativePreparedWeightedY_smoothOn4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) {n : ℕ} (q : IKTransportEquation5 n) :
    ContDiffOn ℝ 2 (nativePreparedWeightedY4 P δ η τ t₀ a N q) (nativeSignedShell4 S) :=
  (nativePreparedWeight_smoothOn4 D δ η τ t₀ a N).smul ((nativePreparedYFrame_smooth4 D P q).of_le (by simp))

lemma nativePreparedWeightedW_jet_eq4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) {X : Vec4} (hx : X∈nativeSignedShell4 S) (i : Fin 5) :
    let A:=nativeCappedAmplitude4 S g δ η τ t₀ X
    let χ:=nativeLimitCutoff4 S g a N X
    let χ₁:=nativeLimitCutoffRate4 S g a N X
    let l:=nativeCappedRate4 S g δ η τ X
    let u:=nativePreparedWFrame4 P
    let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
    (A*χ) • nativePreparedReferenceJet4 P i X=
      nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i) (nativeReferenceSpin4 S g Ω₁ Ω₂ i) v X+
        (l*nativeReferenceNormal4 S i X) • v X-
        (A*χ₁*nativeReferenceNormal4 S i X) • u X := by
  intro A χ χ₁ l u v
  have hA:=((nativeCappedAmplitude_contDiff_two4 D δ η τ t₀).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by norm_num)
  have hχ:=((nativeLimitCutoff_smoothOn4 D a N).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp)
  have hu:=((nativePreparedWFrame_smooth4 D P).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (nativePreparedWeight4 S g δ η τ t₀ a N) X:=hA.mul hχ
  change _=nativeBundleDirectional4 _ _ (fun Y=>nativePreparedWeight4 S g δ η τ t₀ a N Y • u Y) X+_ - _
  rw [nativeBundleDirectional_smul4 _ _ hw hu]
  have hd : fderiv ℝ (nativePreparedWeight4 S g δ η τ t₀ a N) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=
      A*(χ₁-l*χ)*nativeReferenceNormal4 S i X := by
    unfold nativePreparedWeight4
    rw [fderiv_fun_mul hA hχ,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      nativeCappedAmplitude_deriv4 D _ _ _ _ hx,nativeLimitCutoff4_reference_deriv5 D _ _ hx]
    change A*(χ₁*nativeReferenceNormal4 S i X)+χ*(-A*l*nativeReferenceNormal4 S i X)=_
    ring
  rw [hd]
  change (A*χ) • nativePreparedReferenceJet4 P i X =
    (A*(χ₁-l*χ)*nativeReferenceNormal4 S i X) • u X+(A*χ) • nativePreparedReferenceJet4 P i X+
    (l*nativeReferenceNormal4 S i X) • ((A*χ) • u X)-(A*χ₁*nativeReferenceNormal4 S i X) • u X
  rw [smul_smul]
  module

lemma nativePreparedWeightedY_euler_eq4 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ)
    {n : ℕ} (q : IKTransportEquation5 n) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    let A:=nativeCappedAmplitude4 S g δ η τ t₀ X
    let χ:=nativeLimitCutoff4 S g a N X
    let χ₁:=nativeLimitCutoffRate4 S g a N X
    let l:=nativeCappedRate4 S g δ η τ X
    let u:=nativePreparedYFrame4 P q
    let v:=nativePreparedWeightedY4 P δ η τ t₀ a N q
    nativeEulerDerivative4 S v X+l • v X=(A*χ) • nativeEulerDerivative4 S u X+(A*χ₁) • u X := by
  intro A χ χ₁ l u v
  have hA:=((nativeCappedAmplitude_contDiff_two4 D δ η τ t₀).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by norm_num)
  have hχ:=((nativeLimitCutoff_smoothOn4 D a N).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp)
  have hu:=((nativePreparedYFrame_smooth4 D P q).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (nativePreparedWeight4 S g δ η τ t₀ a N) X:=hA.mul hχ
  have hd : nativeEulerDerivative4 S (nativePreparedWeight4 S g δ η τ t₀ a N) X=A*(χ₁-l*χ) := by
    unfold nativeEulerDerivative4 nativePreparedWeight4
    rw [fderiv_fun_mul hA hχ,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
    change nativeCappedAmplitude4 S g δ η τ t₀ X*nativeEulerDerivative4 S (nativeLimitCutoff4 S g a N) X+
        (nativeLimitCutoff4 S g a N X)*nativeEulerDerivative4 S (nativeCappedAmplitude4 S g δ η τ t₀) X=_
    rw [nativeCappedAmplitude_euler4 D _ _ _ _ hx,nativeLimitCutoff4_euler_deriv5 D _ _ hx]
    change A*χ₁+χ*(-A*l)=_
    ring
  change nativeEulerDerivative4 S (fun Y=>nativePreparedWeight4 S g δ η τ t₀ a N Y • u Y) X+
    l • ((A*χ) • u X)=_
  unfold nativeEulerDerivative4
  rw [fderiv_fun_smul hw hu]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply]
  change (A*χ) • fderiv ℝ u X (nativeEulerRadial4 S X)+
    (nativeEulerDerivative4 S (nativePreparedWeight4 S g δ η τ t₀ a N) X) • u X+
    l • ((A*χ) • u X)=_
  rw [hd,smul_smul]
  module

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

