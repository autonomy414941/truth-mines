/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonResidualMatrix5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeActualRellichMatrix4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (H : Sym2Field5) (b : ℝ) (X : Vec4) : Matrix (Fin 5) (Fin 5) ℝ :=
  let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
  let L:=nativeRellichRemainderMatrix5 (nativeMultiplierRadial4 S H X) (nativeMultiplierCoefficient4 S H 0 X)
    (fun i=>nativeReferenceNormal4 S i X) (nativeMultiplierCommErrorMatrix4 S g Ω₁ Ω₂ H X)
  nativePrincipalResidualMatrix5 (H (embed4_5 0 X)) (nativeMultiplierMetricError4 S g Ω₁ Ω₂ H X) L b
    (nativeWeightedVectorDivergence4 (nativeLogDensity4 S) W X)

def nativeHorizonRellichMatrix4 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (H : Sym2Field5) (b : ℝ) (q : Vec4) : Matrix (Fin 5) (Fin 5) ℝ :=
  nativePrincipalResidualMatrix5 (H (embed4_5 0 q)) 0
    (nativeRellichRemainderMatrix5 1 (collingPosConst5 S g)⁻¹ (fun i=>nativeReferenceNormal4 S i q) 0) b 0

lemma nativeReferenceNormal_retract4 (S : CompactT2HorizonShell3) {X : Vec4} (hx : X∈S.U_shell) (i : Fin 5) :
    nativeReferenceNormal4 S i (retractSection S X)=nativeReferenceNormal4 S i X := by
  have hq:=retractSection_mem S hx
  have he : retractSection S (retractSection S X)=retractSection S X := by
    change retractSection S X-S.r_fn (retractSection S X) • S.gradR4 (retractSection S X)=retractSection S X
    rw [hq.2,zero_smul,sub_zero]
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [nativeReferenceNormal_zero4,nativeReferenceNormal_zero4]
  · rw [nativeReferenceNormal_succ4,nativeReferenceNormal_succ4,he]

lemma nativeSliceMatrix_horizonDiff_small4 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) :
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i j,
      |H (embed4_5 0 X) i j-H (embed4_5 0 (retractSection S X)) i j|≤C*|S.r_fn X| := by
  let f:=fun ij : Fin 5×Fin 5=>fun X=>H (embed4_5 0 X) ij.1 ij.2
  have hf (ij : Fin 5×Fin 5) : ContDiffOn ℝ ∞ (f ij) S.U_shell:=
    (hH ij.1 ij.2).comp embedSection_smooth.contDiffOn (embedSection_maps S)
  have he (ij : Fin 5×Fin 5) := nativeZeroTime_slice_vanish_bound4 S
    ((hf ij).sub ((hf ij).comp (retractSection_smooth S) (fun _ hx=>(retractSection_mem S hx).1)))
    (fun q hq=>by
      have hq' : retractSection S q=q:=by unfold retractSection; rw [hq.2,zero_smul,sub_zero]
      change f ij q-f ij (retractSection S q)=0
      rw [hq',sub_self])
  choose C hC hb using he
  refine ⟨∑ ij,C ij,Finset.sum_nonneg fun ij _=>hC ij,fun X hx hr i j=>?_⟩
  exact (hb (i,j) X hx hr).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun ij _=>hC ij) (Finset.mem_univ (i,j))) (abs_nonneg _))

/-- The exact interior first-order quadratic coefficient matrix differs
from its coercive horizon value by first order in the signed defining
function. The singular time/frame rotations have been cancelled first. -/
theorem nativeActualRellichMatrix_horizon_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (b : ℝ) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<S.r₀/2→∀ i j,
      |nativeActualRellichMatrix4 S g Ω₁ Ω₂ H b X i j-nativeHorizonRellichMatrix4 S g H b (retractSection S X) i j|
        ≤C*|S.r_fn X| := by
  intro H
  -- The pointwise absolute value is on each scalar matrix coefficient.
  let p:=(collingPosConst5 S g)⁻¹
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  obtain ⟨K₁,hK₁,h1⟩:=nativeSliceFamily_compact_bound4 S
    (f:=fun ij : Fin 5×Fin 5=>fun X=>H (embed4_5 0 X) ij.1 ij.2)
    (fun ij=>((hH ij.1 ij.2).comp embedSection_smooth.contDiffOn (embedSection_maps S)).continuousOn)
  obtain ⟨K₂,hK₂,h2⟩:=nativeSliceMatrix_horizonDiff_small4 hH
  obtain ⟨K₃,hK₃,h3⟩:=nativeReferenceNormal_compact_bound4 S
  obtain ⟨K₄,hK₄,h4⟩:=nativeMultiplierRadial_near_one4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₅,hK₅,h5⟩:=nativeMultiplierCoefficientError_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₆,hK₆,h6⟩:=nativeMultiplierMetricErrors_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₇,hK₇,h7⟩:=nativeMultiplierSpatialCommError_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₈,hK₈,h8⟩:=nativeMultiplierDivergence_small4 D hΩ hsub hAs hBs hA hB
  let K:=1+K₁+K₂+K₃+K₄+K₅+K₆+K₇+K₈+|b|+|p| *K₃
  have hK : 1≤K := by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  let T:=3*K^2
  have hT : K≤T := by unfold T; nlinarith only [hK,sq_nonneg (K-1)]
  have hT1 : 1≤T:=hK.trans hT
  refine ⟨13*T^2,by positivity,fun X hx hr i j=>?_⟩
  let R:=|S.r_fn X|
  let q:=retractSection S X
  let n:=fun i=>nativeReferenceNormal4 S i X
  let M:=H (embed4_5 0 X)
  let M₀:=H (embed4_5 0 q)
  let P:=nativeMultiplierMetricError4 S g Ω₁ Ω₂ H X
  let E:=nativeMultiplierCommErrorMatrix4 S g Ω₁ Ω₂ H X
  let L:=nativeRellichRemainderMatrix5 (nativeMultiplierRadial4 S H X) (nativeMultiplierCoefficient4 S H 0 X) n E
  let L₀:=nativeRellichRemainderMatrix5 1 p n 0
  let W:=nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)
  let d:=nativeWeightedVectorDivergence4 (nativeLogDensity4 S) W X
  have hK1:K₁≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hK2:K₂≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hK3:K₃≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hK4:K₄≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hK5:K₅≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hK6:K₆≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hK7:K₇≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hK8:K₈≤K:=by unfold K; linarith [abs_nonneg b,mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hb:|b|≤K:=by unfold K; linarith [mul_nonneg (abs_nonneg p) (by linarith : 0≤K₃)]
  have hLp : 1+|p| *K₃≤K:=by unfold K; linarith [abs_nonneg b]
  have hR : 0≤R:=abs_nonneg _
  have hn (i : Fin 5): |n i|≤K := (h3 X hx.1 hr i).trans hK3
  have hE (i j : Fin 5): |E i j|≤K*R := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact ((h6 X hx hr j j).2).trans (mul_le_mul_of_nonneg_right hK6 hR)
    · exact (h7 X hx.1 hr i j).trans (mul_le_mul_of_nonneg_right hK7 hR)
  have hrad : |nativeMultiplierRadial4 S H X-1|≤K*R:=(h4 X hx.1 hr).trans (mul_le_mul_of_nonneg_right hK4 hR)
  have hc : |nativeMultiplierCoefficient4 S H 0 X-p|≤K*R:=(h5 X hx.1 hr 0 0).1.trans (mul_le_mul_of_nonneg_right hK5 hR)
  have hLd (i j : Fin 5): |L i j-L₀ i j|≤T*R :=
    nativeRellichRemainderMatrix_perturb5 _ _ _ _ _ hK hR hrad hc hn hE i j
  have hL₀ (i j : Fin 5): |L₀ i j|≤T := by
    unfold L₀ nativeRellichRemainderMatrix5
    simp only [Matrix.zero_apply,add_zero]
    have he : |p*n i|≤|p| *K₃:=by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h3 X hx.1 hr i) (abs_nonneg _)
    have hi : |(if i=0 then (1:ℝ) else 0)|≤1:=by split <;> norm_num
    have hj : |(if j=0 then (1:ℝ) else 0)|≤1:=by split <;> norm_num
    rw [abs_mul]
    have h1 := (nativeAbs_sub_le (if i=0 then (1:ℝ) else 0) (p*n i)).trans (add_le_add hi he)
    exact (mul_le_mul h1 hj (abs_nonneg _) (by positivity)).trans (by rw [mul_one]; exact hLp.trans hT)
  have hM (i j : Fin 5): |M i j|≤T:=(h1 X hx.1 hr (i,j)).trans (hK1.trans hT)
  have hMd (i j : Fin 5): |M i j-M₀ i j|≤T*R:=(h2 X hx.1 hr i j).trans (mul_le_mul_of_nonneg_right (hK2.trans hT) hR)
  have hP (i j : Fin 5): |P i j|≤T*R:=(h6 X hx hr i j).1.trans (mul_le_mul_of_nonneg_right (hK6.trans hT) hR)
  have hd:|d|≤T*R:=(h8 X hx hr).trans (mul_le_mul_of_nonneg_right (hK8.trans hT) hR)
  have hHorizon : nativeHorizonRellichMatrix4 S g H b q=nativePrincipalResidualMatrix5 M₀ 0 L₀ b 0 := by
    unfold nativeHorizonRellichMatrix4 M₀ L₀ n
    simp only [q,nativeReferenceNormal_retract4 S hx.1]
    rfl
  rw [hHorizon]
  exact nativePrincipalResidualMatrix_perturb5 M M₀ P L L₀ b d hT1 hR hM hL₀ hMd hLd hP hd (hb.trans hT) i j

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

