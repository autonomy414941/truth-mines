/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePrincipalResidualMatrix5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierScalarBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativePrincipalResidualMatrix_perturb5
    (M M₀ P L L₀ : Matrix (Fin 5) (Fin 5) ℝ) (b d : ℝ) {R C : ℝ}
    (hC : 1≤C) (hR : 0≤R)
    (hM : ∀ i j,|M i j|≤C) (hL₀ : ∀ i j,|L₀ i j|≤C)
    (hMd : ∀ i j,|M i j-M₀ i j|≤C*R) (hLd : ∀ i j,|L i j-L₀ i j|≤C*R)
    (hP : ∀ i j,|P i j|≤C*R) (hd : |d|≤C*R) (hb : |b|≤C) (i j : Fin 5) :
    |nativePrincipalResidualMatrix5 M P L b d i j-nativePrincipalResidualMatrix5 M₀ 0 L₀ b 0 i j|≤
      13*C^2*R := by
  have hC0 : 0≤C:=by linarith
  have he : nativePrincipalResidualMatrix5 M P L b d i j-nativePrincipalResidualMatrix5 M₀ 0 L₀ b 0 i j=
      (1/2:ℝ)*P i j+(d/2*M i j+b*(M i j-M₀ i j))-
      ((∑ k : Fin 5,M k i*(L k j-L₀ k j))+(∑ k : Fin 5,(M k i-M₀ k i)*L₀ k j)) := by
    unfold nativePrincipalResidualMatrix5
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,Matrix.mul_apply,
      Matrix.transpose_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [he]
  have hp : |(1/2:ℝ)*P i j|≤C*R/2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    linarith only [hP i j]
  have hdm : |d/2*M i j|≤C^2*R/2 := by
    rw [show d/2*M i j=(M i j*d)/2 from by ring,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have hp:=nativeAbs_mul_small hC0 (hM i j) hd
    nlinarith only [hp]
  have hbm : |b*(M i j-M₀ i j)|≤C^2*R := by
    have hp := nativeAbs_mul_small hC0 hb (hMd i j)
    simpa only [pow_two] using hp
  have h₁ : |∑ k : Fin 5,M k i*(L k j-L₀ k j)|≤5*C^2*R := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat,pow_two] using
      nativeAbs_sum_small (ι:=Fin 5) (fun k=>nativeAbs_mul_small hC0 (hM k i) (hLd k j))
  have h₂ : |∑ k : Fin 5,(M k i-M₀ k i)*L₀ k j|≤5*C^2*R := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat,pow_two] using
      nativeAbs_sum_small (ι:=Fin 5) (fun k=>by rw [mul_comm]; exact nativeAbs_mul_small hC0 (hL₀ k j) (hMd k i))
  apply (nativeAbs_sub_le _ _).trans
  have hC' : C*R≤C^2*R := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC0 (sub_nonneg.mpr hC)]) hR
  nlinarith only [hp,hdm,hbm,h₁,h₂,hC',mul_nonneg (sq_nonneg C) hR,abs_add_le ((1/2:ℝ)*P i j) (d/2*M i j+b*(M i j-M₀ i j)),
    abs_add_le (d/2*M i j) (b*(M i j-M₀ i j)),abs_add_le (∑ k : Fin 5,M k i*(L k j-L₀ k j))
      (∑ k : Fin 5,(M k i-M₀ k i)*L₀ k j)]

lemma nativeRellichRemainderMatrix_perturb5 (Hrad c₀ p : ℝ) (n : Fin 5→ℝ)
    (E : Matrix (Fin 5) (Fin 5) ℝ) {C R : ℝ} (hC : 1≤C) (hR : 0≤R)
    (hH : |Hrad-1|≤C*R) (hc : |c₀-p|≤C*R) (hn : ∀ i,|n i|≤C) (hE : ∀ i j,|E i j|≤C*R) (i j : Fin 5) :
    |nativeRellichRemainderMatrix5 Hrad c₀ n E i j-nativeRellichRemainderMatrix5 1 p n 0 i j|≤3*C^2*R := by
  have hC0 : 0≤C:=by linarith
  have hC' : C*R≤C^2*R:=mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC0 (sub_nonneg.mpr hC)]) hR
  let I:=fun k : Fin 5=>(if k=0 then (1:ℝ) else 0)
  have hi (k : Fin 5): |I k|≤1 := by unfold I; split <;> norm_num
  have he : nativeRellichRemainderMatrix5 Hrad c₀ n E i j-nativeRellichRemainderMatrix5 1 p n 0 i j=
      ((Hrad-1)*I i-(c₀-p)*n i)*I j+E i j := by
    unfold nativeRellichRemainderMatrix5 I
    rw [Matrix.zero_apply]
    by_cases h:i=0 <;> simp only [h,ite_true,ite_false] <;> ring
  rw [he]
  have hprod : |(c₀-p)*n i|≤C^2*R := by
    rw [mul_comm,pow_two]
    exact nativeAbs_mul_small hC0 (hn i) hc
  have hprodH : |(Hrad-1)*I i|≤C*R := by
    rw [mul_comm,abs_mul]
    exact (mul_le_mul (hi i) hH (abs_nonneg _) zero_le_one).trans (by ring_nf; exact le_rfl)
  have hs : |(Hrad-1)*I i-(c₀-p)*n i|≤C*R+C^2*R :=
    (nativeAbs_sub_le _ _).trans (add_le_add hprodH hprod)
  have hs' : |((Hrad-1)*I i-(c₀-p)*n i)*I j|≤C*R+C^2*R := by
    rw [abs_mul]
    exact (mul_le_mul hs (hi j) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  exact (abs_add_le _ _).trans (by nlinarith only [hs',hE i j,hC'])

lemma nativeHorizonResidual_scalar5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (ζ : Vec5) (b : ℝ) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 q)
    let p:=(collingPosConst5 S g)⁻¹
    let n:=fun i=>nativeReferenceNormal4 S i q
    let L:=nativeRellichRemainderMatrix5 1 p n 0
    let M:=nativePrincipalResidualMatrix5 H 0 L b 0
    let m:= -p*ζ 0
    let kt:=p*⟪calibratedDrift4 S g q,proj4 ζ⟫_ℝ
    (∑ i : Fin 5,∑ j : Fin 5,M i j*ζ i*ζ j)=
      b*((fun i=>ζ i) ⬝ᵥ (H *ᵥ (fun i=>ζ i)))+(m+kt)*m := by
  intro H p n L M m kt
  let F:=H *ᵥ (fun i=>ζ i)
  have hs : H.IsSymm:=nativeReferencePrincipal_symm5 (nativeNormalizedPrincipal_symm5 D A B (embedSection_maps S hq.1))
  have hs' (i j : Fin 5) : H i j=H j i:= (congrFun (congrFun hs i) j).symm
  have he : retractSection S q=q := by unfold retractSection; rw [hq.2,zero_smul,sub_zero]
  have hF0 : F 0=p*⟪S.gradR4 q,proj4 ζ⟫_ℝ := by
    unfold F Matrix.mulVec dotProduct
    have hcol:=nativeHorizonMultiplier_time_column5 D hΩ hsub hAs hBs hA hB hq
    change ∀ i,H i 0=embed4_5 0 (p • S.gradR4 q) i at hcol
    simp_rw [hs' 0 _,hcol]
    rw [Fin.sum_univ_succ,embed4_5_zero,zero_mul,zero_add,nativeVec4_inner_dot5]
    simp only [dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    have hsp : embed4_5 0 (p • S.gradR4 q) i.succ=p*S.gradR4 q i := by fin_cases i <;> rfl
    have hpj : proj4 ζ i=ζ i.succ:=by fin_cases i <;> rfl
    rw [hsp,hpj]
    ring
  have hFn : (∑ i : Fin 5,n i*F i)=⟪S.gradR4 q,proj4 ζ⟫_ℝ+p*ζ 0-kt := by
    have hcol:=nativeHorizonMultiplier_column5 D hΩ hsub hAs hBs hA hB hq
    have hnv:=nativeReferenceNormal_vector4 S q
    rw [he] at hnv
    change n=_ at hnv
    have hc : H *ᵥ n=fun i=>embed4_5 p (S.gradR4 q-p • calibratedDrift4 S g q) i := by
      rw [hnv]
      exact hcol
    have h1 : (∑ i : Fin 5,n i*F i)=∑ i : Fin 5,(H *ᵥ n) i*ζ i := by
      unfold F
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
      rw [hs' i j]
      ring
    rw [h1]
    simp only [hc]
    rw [Fin.sum_univ_succ,embed4_5_zero]
    have hsp (i : Fin 4) : embed4_5 p (S.gradR4 q-p • calibratedDrift4 S g q) i.succ*ζ i.succ=
        S.gradR4 q i*proj4 ζ i-p*(calibratedDrift4 S g q i*proj4 ζ i) := by
      have he1 : embed4_5 p (S.gradR4 q-p • calibratedDrift4 S g q) i.succ=(S.gradR4 q-p • calibratedDrift4 S g q) i:=by fin_cases i <;> rfl
      have he2 : proj4 ζ i=ζ i.succ:=by fin_cases i <;> rfl
      rw [he1,he2,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    simp only [hsp,Finset.sum_sub_distrib,←Finset.mul_sum]
    unfold kt
    simp only [nativeVec4_inner_dot5,dotProduct]
    ring
  have hL (i : Fin 5) : (∑ j : Fin 5,L i j*ζ j)=((if i=0 then 1 else 0)-p*n i)*ζ 0 := by
    unfold L nativeRellichRemainderMatrix5
    rw [Fin.sum_univ_succ]
    simp
  have hquad:=nativePrincipalResidualMatrix_apply5 (E:=ℝ) H 0 L (fun i=>ζ i) b 0
  simp only [Matrix.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,zero_div,zero_add,
    RCLike.inner_apply,conj_trivial,smul_eq_mul] at hquad
  unfold M
  have hL' : (∑ i : Fin 5,(∑ j : Fin 5,H i j*ζ j)*(∑ j : Fin 5,L i j*ζ j))=
      (F 0-p*∑ i : Fin 5,n i*F i)*ζ 0 := by
    change (∑ i : Fin 5,F i*(∑ j : Fin 5,L i j*ζ j))=_
    simp only [hL]
    simp only [Fin.sum_univ_five]
    norm_num
    ring
  -- Scalar specialization of the genuine fibre quadratic.
  have hQ : (∑ i : Fin 5,(∑ k : Fin 5,H i k*ζ k)*ζ i)=((fun i=>ζ i) ⬝ᵥ (H *ᵥ (fun i=>ζ i))) := by
    unfold dotProduct Matrix.mulVec
    exact Finset.sum_congr rfl fun i _=>mul_comm _ _
  have he : (∑ i : Fin 5,∑ j : Fin 5,nativePrincipalResidualMatrix5 H 0 L b 0 i j*ζ i*ζ j)=
      b*(∑ i : Fin 5,(∑ k : Fin 5,H i k*ζ k)*ζ i)-
      ∑ i : Fin 5,(∑ j : Fin 5,H i j*ζ j)*(∑ j : Fin 5,L i j*ζ j) := by
    have hlhs : (∑ i : Fin 5,∑ j : Fin 5,nativePrincipalResidualMatrix5 H 0 L b 0 i j*ζ i*ζ j)=
        ∑ i : Fin 5,∑ j : Fin 5,nativePrincipalResidualMatrix5 H 0 L b 0 i j*(ζ j*ζ i) :=
      Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
    rw [hlhs]
    have hq' : (∑ i : Fin 5,∑ j : Fin 5,nativePrincipalResidualMatrix5 H 0 L b 0 i j*(ζ j*ζ i))=
        b*(∑ i : Fin 5,ζ i*(∑ k : Fin 5,H i k*ζ k))-
        ∑ i : Fin 5,(∑ j : Fin 5,L i j*ζ j)*(∑ j : Fin 5,H i j*ζ j) := hquad
    rw [hq']
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _=>mul_comm _ _
    · exact Finset.sum_congr rfl fun i _=>mul_comm _ _
  rw [he,hQ,hL',hF0,hFn]
  unfold m kt
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

