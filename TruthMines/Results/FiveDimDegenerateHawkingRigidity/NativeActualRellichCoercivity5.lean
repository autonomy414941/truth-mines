/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeActualRellichCancellation5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeTensorFibre_normSq5 {n : ℕ} (u : NativeTensorFibre5 n) :
    ‖u‖^2=∑ p : NativeTensorIndex5 n,(u p)^2 := by
  rw [←real_inner_self_eq_norm_sq,nativeTensorFibre_inner5,Fintype.sum_prod_type]
  simp only [pow_two]

lemma nativeVec5_normSq5 (u : Vec5) : ‖u‖^2=∑ i : Fin 5,(u i)^2 := by
  rw [←real_inner_self_eq_norm_sq,nativeVec5_inner_dot5]
  simp [dotProduct,pow_two]

/-- Scalar horizon coercivity lifts to the entire true mixed-tensor
fibre by summing the positive Euclidean component energies. -/
theorem nativeHorizonBundleRellich_coercive5 {n : ℕ}
    {M : Matrix (Fin 5) (Fin 5) ℝ} {s : Vec4} {e Cpen : ℝ}
    (h : ∀ ζ : Vec5,e*‖ζ‖^2≤(∑ i : Fin 5,∑ j : Fin 5,M i j*ζ i*ζ j)+Cpen*(⟪s,proj4 ζ⟫_ℝ)^2)
    (z : Fin 5→NativeTensorFibre5 n) :
    e*(∑ i : Fin 5,‖z i‖^2)≤
      (∑ i : Fin 5,∑ j : Fin 5,M i j*⟪z i,z j⟫_ℝ)+Cpen*‖∑ j : Fin 4,s j • z j.succ‖^2 := by
  let ζ:=fun p : NativeTensorIndex5 n=>(WithLp.equiv 2 (Fin 5→ℝ)).symm (fun i=>z i p)
  let v:=∑ j : Fin 4,s j • z j.succ
  have hζ (p : NativeTensorIndex5 n) (i : Fin 5):ζ p i=z i p:=rfl
  have hproj (p : NativeTensorIndex5 n) (i : Fin 4):proj4 (ζ p) i=z i.succ p:=by fin_cases i <;> rfl
  have hconstraint (p : NativeTensorIndex5 n):⟪s,proj4 (ζ p)⟫_ℝ=v p := by
    rw [nativeVec4_inner_dot5]
    unfold v dotProduct
    simp only [hproj,Fin.sum_univ_four,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun p _=>h (ζ p))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hconstraint] at hsum
  have hn : (∑ p : NativeTensorIndex5 n,‖ζ p‖^2)=∑ i : Fin 5,‖z i‖^2 := by
    simp only [nativeVec5_normSq5,nativeTensorFibre_normSq5,hζ]
    exact Finset.sum_comm
  have hQ : (∑ p : NativeTensorIndex5 n,∑ i : Fin 5,∑ j : Fin 5,M i j*ζ p i*ζ p j)=
      ∑ i : Fin 5,∑ j : Fin 5,M i j*⟪z i,z j⟫_ℝ := by
    simp only [hζ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _=>?_
    simp only [mul_assoc,←Finset.mul_sum,nativeTensorFibre_inner5,Fintype.sum_prod_type]
  rw [hn,hQ,←nativeTensorFibre_normSq5 v] at hsum
  exact hsum

lemma nativeReferenceTorus_constraint4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (u : Vec4→NativeTensorFibre5 n) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    let z:=fun j=>nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ j)
      (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ j) u X
    let s:=stationaryTorusGen4 Ω₁ Ω₂ (retractSection S X)
    let K:=nativeTensorSlotCLM5 (n:=n) (nativeRotationGenerator5 Ω₁ Ω₂)
    (∑ j : Fin 4,s j • z j.succ)=K (u X)-calR4 S g X • z 0 := by
  intro z s K
  let ρ:=calR4 S g X
  have hρ : ρ≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have htor:=nativeReferenceSpatial_bundle_vector4 S g Ω₁ Ω₂ u X s
  change nativeBundleDirectional4 (nativeReferenceSpatialDirection4 S g s) (fun _=>0) u X=
    ∑ j : Fin 4,s j • z j.succ at htor
  rw [←htor]
  unfold nativeBundleDirectional4
  rw [show nativeReferenceSpatialDirection4 S g s X=stationaryTorusGen4 Ω₁ Ω₂ X from
    nativeReferenceSpatialDirection_torus4 D hx.1 Ω₁ Ω₂]
  simp only [_root_.zero_apply,add_zero]
  have hz : z 0=-(ρ⁻¹) • fderiv ℝ u X (stationaryTorusGen4 Ω₁ Ω₂ X)+ρ⁻¹ • K (u X) := by
    unfold z nativeBundleDirectional4
    rw [nativeReferenceBase_zero4,nativeReferenceSpin_zero4,map_smul,_root_.smul_apply]
  rw [hz,smul_add,smul_smul,smul_smul,show calR4 S g X=ρ from rfl,mul_neg,
    mul_inv_cancel₀ hρ,neg_one_smul,one_smul]
  abel

lemma nativeCalibratedRadius_small4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→|calR4 S g X|≤C*|S.r_fn X| := by
  obtain ⟨C,hC,hb⟩:=nativeZeroTime_slice_compact_bound4 S
    (((contDiffOn_collingFactor4 D).inv fun X _=>(collingFactor4_pos S g X).ne').continuousOn)
  refine ⟨C,hC,fun X hx hr=>?_⟩
  rw [calR4,div_eq_mul_inv,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb X hx hr) (abs_nonneg _)

theorem nativeActualRellich_firstOrder_coercive4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ b e δ C,0<b∧b<1/2∧0<e∧0<δ∧δ≤S.r₀/2∧0≤C∧
      ∀ X∈nativeSignedShell4 S,|S.r_fn X|<δ→∀ u : Vec4→NativeTensorFibre5 n,ContDiffAt ℝ 2 u X→
      let z:=fun i=>nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
        (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i) u X
      e*(∑ i : Fin 5,‖z i‖^2)-C*‖u X‖^2≤
        ∑ i : Fin 5,∑ j : Fin 5,nativeActualRellichMatrix4 S g Ω₁ Ω₂ H b X i j*⟪z i,z j⟫_ℝ := by
  intro H
  obtain ⟨b,e,Cpen,hb,hb',he,hCpen,horizon⟩:=nativeHorizonRellichCoercivity5 D hΩ hIrr hsub hAs hBs hA hB
  obtain ⟨C₁,hC₁,h1⟩:=nativeActualRellichMatrix_horizon_small4 D hΩ hsub hAs hBs hA hB b
  obtain ⟨C₂,hC₂,h2⟩:=nativeCalibratedRadius_small4 D
  let K:=nativeTensorSlotCLM5 (n:=n) (nativeRotationGenerator5 Ω₁ Ω₂)
  let N:=5*C₁+2*Cpen*C₂^2+1
  have hN : 0<N:=by unfold N; positivity
  let δ:=min (S.r₀/2) (min 1 (e/(2*N)))
  have hδ : 0<δ:=by unfold δ; exact lt_min (by linarith [S.hr₀]) (lt_min zero_lt_one (div_pos he (by positivity)))
  have hδ₀ : δ≤S.r₀/2:=min_le_left _ _
  have hδ₁ : δ≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ≤e/(2*N):=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,e/2,δ,2*Cpen*‖K‖^2,hb,hb',by positivity,hδ,hδ₀,by positivity,fun X hx hr u hu=>?_⟩
  let z:=fun i=>nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
    (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i) u X
  let q:=retractSection S X
  let s:=stationaryTorusGen4 Ω₁ Ω₂ q
  let M₀:=nativeHorizonRellichMatrix4 S g H b q
  let M:=nativeActualRellichMatrix4 S g Ω₁ Ω₂ H b X
  let E:=∑ i : Fin 5,‖z i‖^2
  let R:=|S.r_fn X|
  have hR : 0≤R:=abs_nonneg _
  have hR1 : R≤1:=hr.le.trans hδ₁
  have hE : 0≤E:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have hq:=retractSection_mem S hx.1
  have hscalar (ζ : Vec5):e*‖ζ‖^2≤(∑ i : Fin 5,∑ j : Fin 5,M₀ i j*ζ i*ζ j)+Cpen*(⟪s,proj4 ζ⟫_ℝ)^2 := by
    have h:=horizon q hq ζ
    unfold M₀ nativeHorizonRellichMatrix4
    rw [nativeHorizonResidual_scalar5 D hΩ hsub hAs hBs hA hB hq ζ b]
    exact h
  have hbun := nativeHorizonBundleRellich_coercive5 hscalar z
  have hpert := nativePrincipalQuadratic_small5 M M₀ z hC₁ hR (h1 X hx (hr.trans_le hδ₀))
  have htor := nativeReferenceTorus_constraint4 D u hx
  change (∑ j : Fin 4,s j • z j.succ)=K (u X)-calR4 S g X • z 0 at htor
  have hK : ‖K (u X)‖^2≤‖K‖^2*‖u X‖^2 := by
    have h:=K.le_opNorm (u X)
    nlinarith only [mul_le_mul h h (norm_nonneg _) (mul_nonneg (norm_nonneg K) (norm_nonneg (u X)))]
  have hρ : |calR4 S g X| ^2≤C₂^2*R := by
    have hρ':|calR4 S g X|≤C₂*R:=h2 X hx.1 (hr.trans_le hδ₀)
    have hsq:=mul_le_mul hρ' hρ' (abs_nonneg _) (mul_nonneg hC₂ hR)
    nlinarith only [hsq,mul_nonneg (sq_nonneg C₂) (mul_nonneg hR (sub_nonneg.mpr hR1))]
  have hz0 : ‖z 0‖^2≤E:=Finset.single_le_sum (f:=fun i : Fin 5=>‖z i‖^2) (fun i _=>sq_nonneg _) (Finset.mem_univ (0:Fin 5))
  have hs : ‖∑ j : Fin 4,s j • z j.succ‖^2≤2*‖K‖^2*‖u X‖^2+2*C₂^2*R*E := by
    rw [htor,sub_eq_add_neg]
    have h:=nativeNormSq_add_le (K (u X)) (-(calR4 S g X • z 0))
    simp only [norm_neg,norm_smul,Real.norm_eq_abs,mul_pow] at h
    have h1:=mul_le_mul hρ hz0 (sq_nonneg _) (mul_nonneg (sq_nonneg C₂) hR)
    nlinarith only [h,hK,h1]
  have hbun' := mul_le_mul_of_nonneg_left hs hCpen
  have hp := (abs_le.mp hpert).1
  have hsmall : (5*C₁+2*Cpen*C₂^2)*R≤e/2 := by
    have hr': R≤e/(2*N):=hr.le.trans hδ₂
    have he' := (le_div_iff₀ (by positivity : 0<2*N)).mp hr'
    unfold N at he'
    linarith only [he',hR]
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hE
  change e/2*E-2*Cpen*‖K‖^2*‖u X‖^2≤∑ i : Fin 5,∑ j : Fin 5,M i j*⟪z i,z j⟫_ℝ
  change e*E≤_ at hbun
  nlinarith only [hbun,hbun',hp,hsmall']

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

