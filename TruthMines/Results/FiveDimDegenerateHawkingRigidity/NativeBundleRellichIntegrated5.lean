/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeRellichIntegratedFlux5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeBundleDirectional_contDiff_one4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} (hU : IsOpen U) {V : Vec4→Vec4} {A : Vec4→E→L[ℝ]E} {u : Vec4→E}
    (hV : ContDiffOn ℝ 1 V U) (hA : ContDiffOn ℝ 1 A U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (nativeBundleDirectional4 V A u) U :=
  ((hu.fderiv_of_isOpen hU (by decide : (1:ℕ∞ω)+1≤2)).clm_apply hV).add
    (hA.clm_apply (hu.of_le (by decide : (1:ℕ∞ω)≤2)))

lemma nativeBundleDirectional_continuousOn4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} (hU : IsOpen U) {V : Vec4→Vec4} {A : Vec4→E→L[ℝ]E} {u : Vec4→E}
    (hV : ContinuousOn V U) (hA : ContinuousOn A U) (hu : ContDiffOn ℝ 1 u U) :
    ContinuousOn (nativeBundleDirectional4 V A u) U :=
  ((hu.fderiv_of_isOpen hU (by simp : (0:ℕ∞ω)+1≤1)).continuousOn.clm_apply hV).add
    (hA.clm_apply hu.continuousOn)

lemma nativeBundleDirectional_tsupport4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Vec4→Vec4) (A : Vec4→E→L[ℝ]E) (u : Vec4→E) :
    tsupport (nativeBundleDirectional4 V A u)⊆tsupport u :=
  nativeTsupport_of_zero_off4 (fun _ hx=>nativeBundleDirectional_zero_off4 V A hx)

lemma nativeWeightedVectorDivergence_continuousOn4 {U : Set Vec4} (hU : IsOpen U)
    {μ : Vec4→ℝ} {V : Vec4→Vec4} (hμ : ContDiffOn ℝ 1 μ U) (hV : ContDiffOn ℝ 1 V U)
    (hμ0 : ∀ X∈U,μ X≠0) :
    ContinuousOn (nativeWeightedVectorDivergence4 μ V) U := by
  unfold nativeWeightedVectorDivergence4 nativeDivergence4
  apply ContinuousOn.div _ hμ.continuousOn hμ0
  apply continuousOn_finsetSum
  intro i _
  have hi : ContDiffOn ℝ 1 (fun y=>(μ y • V y) i) U:= (proj4CLM i).contDiff.comp_contDiffOn (hμ.smul hV)
  exact ((hi.fderiv_of_isOpen hU (by simp : (0:ℕ∞ω)+1≤1)).continuousOn.clm_apply continuousOn_const)

lemma nativeBundleDivergence_continuousOn4 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} (hU : IsOpen U) {μ : Vec4→ℝ} {V : ι→Vec4→Vec4} {A : ι→Vec4→E→L[ℝ]E}
    {F : ι→Vec4→E} (hμ : ContDiffOn ℝ 1 μ U) (hV : ∀ i,ContDiffOn ℝ 1 (V i) U)
    (hA : ∀ i,ContinuousOn (A i) U) (hF : ∀ i,ContDiffOn ℝ 1 (F i) U) (hμ0 : ∀ X∈U,μ X≠0) :
    ContinuousOn (nativeBundleDivergence4 μ V A F) U := by
  unfold nativeBundleDivergence4
  exact continuousOn_finsetSum Finset.univ fun i _=>
    (nativeBundleDirectional_continuousOn4 hU (hV i).continuousOn (hA i) (hF i)).add
      ((nativeWeightedVectorDivergence_continuousOn4 hU hμ (hV i) hμ0).smul (hF i).continuousOn)

lemma nativeBundleDivergence_zero_off4 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Vec4→ℝ) (V : ι→Vec4→Vec4) (A : ι→Vec4→E→L[ℝ]E)
    {F : ι→Vec4→E} {X : Vec4} (h : ∀ i,X∉tsupport (F i)) :
    nativeBundleDivergence4 μ V A F X=0 := by
  unfold nativeBundleDivergence4
  exact Finset.sum_eq_zero fun i _=>by rw [nativeBundleDirectional_zero_off4 _ _ (h i),image_eq_zero_of_notMem_tsupport (h i),smul_zero,add_zero]

/-- The integrated version of the actual pointwise Rellich identity
for arbitrary C² compactly supported test sections and C¹ coefficient
fields. The positive bundle metric is fixed; all operator terms are
literal Fréchet derivatives. -/
theorem nativeBundleRellich_integrated4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : CompactT2HorizonShell3) {lam H r : Vec4→ℝ} {M : Vec4→ι→ι→ℝ}
    {V : ι→Vec4→Vec4} {A : ι→Vec4→E→L[ℝ]E}
    {W : Vec4→Vec4} {K : Vec4→E→L[ℝ]E}
    {u : Vec4→E} (b : ℝ)
    (hl : ContDiffOn ℝ 1 lam (nativeSignedShell4 S)) (hH : ContDiffOn ℝ 1 H (nativeSignedShell4 S))
    (hr : ContinuousOn r (nativeSignedShell4 S))
    (hM : ∀ i j,ContDiffOn ℝ 1 (fun y=>M y i j) (nativeSignedShell4 S))
    (hV : ∀ i,ContDiffOn ℝ 1 (V i) (nativeSignedShell4 S))
    (hA : ∀ i,ContDiffOn ℝ 1 (A i) (nativeSignedShell4 S))
    (hW : ContDiffOn ℝ 1 W (nativeSignedShell4 S)) (hK : ContDiffOn ℝ 1 K (nativeSignedShell4 S))
    (hu : ContDiffOn ℝ 2 u (nativeSignedShell4 S)) (huC : HasCompactSupport u) (huS : tsupport u⊆nativeSignedShell4 S)
    (hS : ∀ X∈nativeSignedShell4 S,∀ i j,M X i j=M X j i)
    (hAskew : ∀ X∈nativeSignedShell4 S,∀ i (p q : E),⟪A i X p,q⟫_ℝ+⟪p,A i X q⟫_ℝ=0)
    (hKskew : ∀ X∈nativeSignedShell4 S,∀ (p q : E),⟪K X p,q⟫_ℝ+⟪p,K X q⟫_ℝ=0) :
    let μ:=nativeLogDensity4 S
    let z:=fun i=>nativeBundleDirectional4 (V i) (A i) u
    let w:=nativeBundleDirectional4 W K u
    let F:=nativeBundleMetricFlux4 M z
    let p:=nativeBundleDivergence4 μ V A F
    let j:=nativeWeightedVectorDivergence4 μ W
    let P:=fun X=>p X+(2*lam X) • w X+(lam X^2*H X+r X*H X+lam X*j X) • u X
    let q:=fun X=>nativeBundleRellichInterior4 (u X) (w X) (fun i=>F i X) (fun i=>z i X)
      (fun i=>nativeBundleDirectional4 (V i) (A i) w X-nativeBundleDirectional4 W K (z i) X)
      b (lam X) (H X) (r X) (j X) (fderiv ℝ (fun y=>lam y^2*H y) X (W X))
      (∑ i,∑ k,fderiv ℝ (fun y=>M y i k) X (W X)*⟪z i X,z k X⟫_ℝ)
    Integrable (fun X=>μ X*q X) ∧
      (∫ X,μ X*⟪P X,w X-b • u X⟫_ℝ)=∫ X,μ X*q X := by
  intro μ z w F p j P q
  let U:=nativeSignedShell4 S
  have hU:=nativeSignedShell_open4 S
  have hμ : ContDiffOn ℝ 1 μ U:=(nativeLogDensity_smooth4 S).of_le (by simp)
  have hμ0(X : Vec4)(hx:X∈U):μ X≠0:=(nativeLogDensity_pos4 S hx).ne'
  have hz (i : ι) : ContDiffOn ℝ 1 (z i) U:=nativeBundleDirectional_contDiff_one4 hU (hV i) (hA i) hu
  have hw : ContDiffOn ℝ 1 w U:=nativeBundleDirectional_contDiff_one4 hU hW hK hu
  have hF (i : ι) : ContDiffOn ℝ 1 (F i) U:=
    ContDiffOn.sum fun k _=>(hM i k).smul (hz k)
  have hzc (i : ι) : tsupport (z i)⊆tsupport u:=nativeBundleDirectional_tsupport4 _ _ _
  have hwc : tsupport w⊆tsupport u:=nativeBundleDirectional_tsupport4 _ _ _
  have hFc (i : ι) : tsupport (F i)⊆tsupport u:=
    nativeTsupport_of_zero_off4 fun X hx=>by
      unfold F nativeBundleMetricFlux4
      exact Finset.sum_eq_zero fun k _=>by rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hzc k h)),smul_zero]
  have hp : ContinuousOn p U:=nativeBundleDivergence_continuousOn4 hU hμ hV (fun i=>(hA i).continuousOn) hF hμ0
  have hj : ContinuousOn j U:=nativeWeightedVectorDivergence_continuousOn4 hU hμ hW hμ0
  have hP : ContinuousOn P U :=
    (hp.add ((continuousOn_const.mul hl.continuousOn).smul hw.continuousOn)).add
      (((hl.continuousOn.pow 2).mul hH.continuousOn |>.add (hr.mul hH.continuousOn) |>.add (hl.continuousOn.mul hj)).smul hu.continuousOn)
  let v:=fun X=>w X-b • u X
  have hv : ContDiffOn ℝ 1 v U:=hw.sub ((hu.of_le (by decide : (1:ℕ∞ω)≤2)).const_smul b)
  let G₁:=fun X=>∑ i,⟪F i X,v X⟫_ℝ • V i X
  let G₂:=fun X=>(lam X^2*H X*⟪u X,u X⟫_ℝ-nativeBundleQuadratic4 M z X) • W X
  have hG₁ : ContDiffOn ℝ 1 G₁ U:=ContDiffOn.sum fun i _=>((hF i).inner ℝ hv).smul (hV i)
  have hQ : ContDiffOn ℝ 1 (nativeBundleQuadratic4 M z) U:=ContDiffOn.sum fun i _=>(hF i).inner ℝ (hz i)
  have hG₂ : ContDiffOn ℝ 1 G₂ U:=
    ((((hl.pow 2).mul hH).mul ((hu.of_le (by decide : (1:ℕ∞ω)≤2)).inner ℝ (hu.of_le (by decide : (1:ℕ∞ω)≤2)))).sub hQ).smul hW
  have hzero (X : Vec4) (hx : X∉tsupport u) :
      u X=0∧w X=0∧(∀ i,z i X=0)∧(∀ i,F i X=0)∧p X=0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx,image_eq_zero_of_notMem_tsupport (fun h=>hx (hwc h)),
      fun i=>image_eq_zero_of_notMem_tsupport (fun h=>hx (hzc i h)),fun i=>image_eq_zero_of_notMem_tsupport (fun h=>hx (hFc i h)),
      nativeBundleDivergence_zero_off4 _ _ _ (fun i h=>hx (hFc i h))⟩
  have hG₁z : ∀ X∉tsupport u,G₁ X=0 := fun X hx=>by
    obtain ⟨_,_,_,hF0,_⟩:=hzero X hx
    simp [G₁,hF0]
  have hG₂z : ∀ X∉tsupport u,G₂ X=0 := fun X hx=>by
    obtain ⟨hu0,_,hz0,_,_⟩:=hzero X hx
    simp [G₂,hu0,nativeBundleQuadratic4,hz0]
  have hpz : ∀ X∉tsupport u,μ X*⟪P X,v X⟫_ℝ=0 := fun X hx=>by
    obtain ⟨hu0,hw0,_,_,hp0⟩:=hzero X hx
    simp [P,v,hu0,hw0,hp0]
  have hqz : ∀ X∉tsupport u,μ X*q X=0 := fun X hx=>by
    obtain ⟨hu0,hw0,hz0,hF0,_⟩:=hzero X hx
    simp [q,nativeBundleRellichInterior4,hu0,hw0,hz0,hF0]
  exact nativeRellichIntegratedFlux4 S huC huS (hμ.continuousOn.mul (hP.inner hv.continuousOn)) hG₁ hG₂
    hpz hqz hG₁z hG₂z (fun X hx=>by
      have hn:=hU.mem_nhds hx
      have h := nativeBundleRellich_actual4 (μ:=μ) (lam:=lam) (H:=H) (M:=M) (V:=V) (A:=A) (W:=W) (K:=K) (u:=u)
        ((hμ.contDiffAt hn).differentiableAt (by norm_num)) ((hl.contDiffAt hn).differentiableAt (by norm_num))
        ((hH.contDiffAt hn).differentiableAt (by norm_num)) (fun i j=>((hM i j).contDiffAt hn).differentiableAt (by norm_num))
        (hS X hx) (fun i=>((hV i).contDiffAt hn).differentiableAt (by norm_num)) ((hW.contDiffAt hn).differentiableAt (by norm_num))
        ((hu.contDiffAt hn).differentiableAt (by norm_num)) (fun i=>((hz i).contDiffAt hn).differentiableAt (by norm_num))
        ((hw.contDiffAt hn).differentiableAt (by norm_num)) (hAskew X hx) (hKskew X hx) (hμ0 X hx) b (r X)
      exact h)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

