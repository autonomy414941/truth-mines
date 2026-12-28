/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCappedReferenceRellich5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

theorem nativeCappedReferenceRellich_lower4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ b δ c,0<b∧b<δ∧δ<1/2∧0<c∧∀ ε>0,∃ r₁>0, r₁≤S.r₀/2∧∃ lam₀>0,
      ∀ η>0,∀ τ>0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<r₁→
        lam₀≤nativeCappedRate4 S g δ η τ X→
        ∀ u : Vec4→NativeTensorFibre5 n,ContDiffAt ℝ 2 u X→
        let V:=nativeReferenceBase4 S g Ω₁ Ω₂
        let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
        let coeff:=nativeMultiplierCoefficient4 S H
        let W:=nativeBundleMultiplierBase4 V coeff
        let K:=nativeBundleMultiplierSpin4 A coeff
        let z:=fun i=>nativeBundleDirectional4 (V i) (A i) u X
        let w:=nativeBundleDirectional4 W K u X
        let l:=nativeCappedRate4 S g δ η τ X
        let Q:=l^2*‖u X‖^2
        let cap:=|calR4 S g X|≤Real.exp 1*η/τ^2
        c*((∑ i : Fin 5,‖z i‖^2)+(if cap then 0 else Q))+l*‖w‖^2-
          2*(if cap then Q else 0)-ε*Q≤nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ u X := by
  intro H
  obtain ⟨b,e,r₀,C,hb,hb',he,hr₀,hr₀',hC,hfirst⟩:=
    nativeActualRellich_firstOrder_coercive4 (n:=n) D hΩ hIrr hsub hAs hBs hA hB
  let δ:=(b+1/2)/2
  have hbδ : b<δ:=by unfold δ; linarith
  have hδ : δ<1/2:=by unfold δ; linarith
  let c:=min e ((δ-b)/2)
  have hc : 0<c:=lt_min he (by linarith)
  refine ⟨b,δ,c,hb,hbδ,hδ,hc,?_⟩
  intro ε hε
  obtain ⟨η₀,hη₀,lam₀,hlam₀,hlow⟩:=nativeCappedRellichLower5 (ι:=Fin 5) (E:=NativeTensorFibre5 n) (e:=e)
    hb hbδ hδ hC hε
  obtain ⟨K₁,hK₁,h1⟩:=nativeMultiplierRadial_near_one4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₂,hK₂,h2⟩:=nativeMultiplierDivergence_small4 D hΩ hsub hAs hBs hA hB
  obtain ⟨K₃,hK₃,h3⟩:=nativeMultiplierRadial_derivative_small4 D hΩ hsub hAs hBs hA hB
  let R:=1+K₁+K₂+K₃
  have hR : 0<R:=by unfold R; positivity
  let r₁:=min r₀ (η₀/R)
  have hr₁:0<r₁:=lt_min hr₀ (div_pos hη₀ hR)
  have hr₁r:r₁≤r₀:=min_le_left _ _
  refine ⟨r₁,hr₁,hr₁r.trans hr₀',lam₀,hlam₀,?_⟩
  intro η hη τ hτ X hx hr hlam u hu V J coeff W K z w l Q cap
  let h:=nativeMultiplierRadial4 S H X
  let j:=nativeWeightedVectorDivergence4 (nativeLogDensity4 S) W X
  let dh:=fderiv ℝ (nativeMultiplierRadial4 S H) X (W X)
  let σ:=capSlope5 (nativeCalibratedLog4 S g X-capLogRadius5 η τ)
  let F:=fun i=>∑ k : Fin 5,H (embed4_5 0 X) i k • z k
  let comm:=fun i=>nativeBundleDirectional4 (V i) (J i) (nativeBundleDirectional4 W K u) X-
    nativeBundleDirectional4 W K (nativeBundleDirectional4 (V i) (J i) u) X
  let dmetric:=∑ i : Fin 5,∑ k : Fin 5,fderiv ℝ (fun y=>H (embed4_5 0 y) i k) X (W X)*⟪z i,z k⟫_ℝ
  have hsmall : R*|S.r_fn X|≤η₀ := by
    have hh := hr.le.trans (min_le_right r₀ (η₀/R))
    exact (mul_le_mul_of_nonneg_left hh hR.le).trans (by field_simp [hR.ne']; exact le_rfl)
  have hr' : |S.r_fn X|<S.r₀/2:=hr.trans_le (hr₁r.trans hr₀')
  have hs1 : |h-1|≤η₀:=(h1 X hx.1 hr').trans
    ((mul_le_mul_of_nonneg_right (by unfold R; linarith : K₁≤R) (abs_nonneg _)).trans hsmall)
  have hs2 : |j|≤η₀:=(h2 X hx hr').trans
    ((mul_le_mul_of_nonneg_right (by unfold R; linarith : K₂≤R) (abs_nonneg _)).trans hsmall)
  have hs3 : |dh|≤η₀:=(h3 X hx hr').trans
    ((mul_le_mul_of_nonneg_right (by unfold R; linarith : K₃≤R) (abs_nonneg _)).trans hsmall)
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hs : (H (embed4_5 0 X)).IsSymm:=nativeReferencePrincipal_symm5 (nativeNormalizedPrincipal_symm5 D A B (embedSection_maps S hx.1))
  have hF : e*(∑ i : Fin 5,‖z i‖^2)-C*‖u X‖^2≤
      ∑ i : Fin 5,∑ k : Fin 5,nativeActualRellichMatrix4 S g Ω₁ Ω₂ H b X i k*⟪z i,z k⟫_ℝ :=
    hfirst X hx (hr.trans_le hr₁r) u hu
  have heq : (1/2:ℝ)*dmetric+(j/2+b)*(∑ i,⟪F i,z i⟫_ℝ)-∑ i,⟪F i,comm i⟫_ℝ=
      ∑ i : Fin 5,∑ k : Fin 5,nativeActualRellichMatrix4 S g Ω₁ Ω₂ H b X i k*⟪z i,z k⟫_ℝ :=
    nativeActualRellich_firstOrder4 D hH hx hu hs b
  rw [←heq] at hF
  change e*(∑ i : Fin 5,‖z i‖^2)-C*‖u X‖^2≤
    (1/2:ℝ)*dmetric+(j/2+b)*(∑ i,⟪F i,z i⟫_ℝ)-∑ i,⟪F i,comm i⟫_ℝ at hF
  have hlo := hlow (u X) w F z comm h j dh l σ dmetric hs1 hs2 hs3 hlam
    (capSlope5_nonneg _) (capSlope5_le_one _) hF
  have hI : nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ u X=
      nativeBundleRellichInterior4 (u X) w F z comm b l h (-δ*σ*l) j (2*l*(-δ*σ*l)*h^2+l^2*dh) dmetric := by
    unfold nativeCappedReferenceInterior4
    dsimp only
    rw [nativeCappedReference_weightDerivative4 D hH hx]
    rfl
  rw [hI]
  by_cases hcap:cap
  · simp only [hcap,ite_true,add_zero]
    have hE : 0≤∑ i : Fin 5,‖z i‖^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hc' := mul_le_mul_of_nonneg_right (min_le_left e ((δ-b)/2)) hE
    by_cases hσ:σ=1
    · simp only [hσ,ite_true] at hlo ⊢
      unfold Q c
      nlinarith only [hlo,hc',mul_nonneg (show 0≤(δ-b)/2+2 by linarith) (mul_nonneg (sq_nonneg l) (sq_nonneg ‖u X‖))]
    · simp only [hσ,ite_false] at hlo ⊢
      unfold Q c
      nlinarith only [hlo,hc']
  · have hσ : σ=1:=capSlope_outer_radius5 hη hτ (lt_of_not_ge hcap)
    simp only [hcap,ite_false,mul_zero,sub_zero,hσ,ite_true] at hlo ⊢
    have hE : 0≤∑ i : Fin 5,‖z i‖^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hc' := mul_le_mul_of_nonneg_right (min_le_left e ((δ-b)/2)) hE
    have hc'' := mul_le_mul_of_nonneg_right (min_le_right e ((δ-b)/2)) (mul_nonneg (sq_nonneg l) (sq_nonneg ‖u X‖))
    unfold Q c
    nlinarith only [hlo,hc',hc'']

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

