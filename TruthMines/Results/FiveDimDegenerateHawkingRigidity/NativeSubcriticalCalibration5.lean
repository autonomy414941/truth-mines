/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.SubcriticalCalibrationAlgebra5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Exact native metric pairing of two ambient infinitesimal torus
actions with the torus block in the genuine section chart. -/
lemma torusPairing_belt
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) (a b c d : ℝ) :
    let z := mkVec3 y 0 0
    let x := embed4_5 0 (S.chart y 0 0)
    let γ := S.sectionChartMetric3 g z
    bilinForm5 (g x) (torusLinGen5 a b x) (torusLinGen5 c d x)=
      a*c*γ 1 1+a*d*γ 1 2+b*c*γ 2 1+b*d*γ 2 2 := by
  intro z x γ
  obtain ⟨h₁,h₂⟩ := chart_pderiv3_one_two_eq_torusGen S hy 0 0 0
  have hlin (p q : ℝ) : torusLinGen5 p q x=p • torusGen1_5 x+q • torusGen2_5 x := by
    rfl
  have h11 : γ 1 1=bilinForm5 (g x) (torusGen1_5 x) (torusGen1_5 x) := by
    unfold γ z x CompactT2HorizonShell3.sectionChartMetric3
    simp only [mkVec3_apply_zero,mkVec3_apply_one,mkVec3_apply_two,h₁]
  have h12 : γ 1 2=bilinForm5 (g x) (torusGen1_5 x) (torusGen2_5 x) := by
    unfold γ z x CompactT2HorizonShell3.sectionChartMetric3
    simp only [mkVec3_apply_zero,mkVec3_apply_one,mkVec3_apply_two,h₁,h₂]
  have h21 : γ 2 1=bilinForm5 (g x) (torusGen2_5 x) (torusGen1_5 x) := by
    unfold γ z x CompactT2HorizonShell3.sectionChartMetric3
    simp only [mkVec3_apply_zero,mkVec3_apply_one,mkVec3_apply_two,h₁,h₂]
  have h22 : γ 2 2=bilinForm5 (g x) (torusGen2_5 x) (torusGen2_5 x) := by
    unfold γ z x CompactT2HorizonShell3.sectionChartMetric3
    simp only [mkVec3_apply_zero,mkVec3_apply_one,mkVec3_apply_two,h₂]
  rw [hlin,hlin,h11,h12,h21,h22]
  simp only [bilinForm5,Fin.sum_univ_five,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  ring

/-- Native subcriticality implies a strictly positive calibrated lapse
constant without any independent non-Ricci-flatness hypothesis on the
horizon metric. -/
theorem collingPosConst5_pos_of_subcritical
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (hΩ₁ : Ω₁≠0)
    (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂) :
    0<collingPosConst5 S g := by
  let y : ℝ := 0
  let z := mkVec3 y 0 0
  let q := S.chart y 0 0
  let x := embed4_5 0 q
  let γ := S.sectionChartMetric3 g z
  let p := horizonTwist3 S g z 1
  let t := horizonTwist3 S g z 2
  let βup := horizonTwistUpper3 S g z
  let Γ := collingBeltFactor5 S g y
  let F := S.horizonLapseQuad5 g x
  let den := γ 1 1*γ 2 2-(γ 1 2)^2
  let Gs := γ 1 1*Ω₁^2+2*γ 1 2*Ω₁*Ω₂+γ 2 2*Ω₂^2
  have hy : y∈Ioo (-1:ℝ) 1 := by norm_num [y]
  have hz : z∈beltDomain3 := hy
  obtain ⟨h00,h11,h22,hden,hdet,hinv⟩ := sectionChartMetric3_block_pos_and_inv D hz
  have hsym := (sectionChartMetric3_symm_and_block_orth D hz).1
  have h21 : γ 2 1=γ 1 2 := congr_fun (congr_fun hsym 1) 2
  have hβnorm :
      p*βup 1+t*βup 2=(γ 2 2*p^2-2*γ 1 2*p*t+γ 1 1*t^2)/den := by
    unfold βup horizonTwistUpper3
    change p*(∑ j : Fin 3,γ⁻¹ 1 j*horizonTwist3 S g z j)+
      t*(∑ j : Fin 3,γ⁻¹ 2 j*horizonTwist3 S g z j)=_
    change γ⁻¹=blockInv02Mat3 γ at hinv
    rw [hinv]
    simp only [Fin.sum_univ_three,blockInv02Mat3,Fin.isValue,Fin.reduceEq,true_and,false_and,ite_true,ite_false,zero_mul,zero_add]
    rw [h21]
    change p*(γ 2 2/(γ 1 1*γ 2 2-γ 1 2*γ 1 2)*p+
      (-γ 1 2)/(γ 1 1*γ 2 2-γ 1 2*γ 1 2)*t)+
      t*((-γ 1 2)/(γ 1 1*γ 2 2-γ 1 2*γ 1 2)*p+γ 1 1/(γ 1 1*γ 2 2-γ 1 2*γ 1 2)*t)=_
    rw [←pow_two]
    change p*(γ 2 2/den*p+(-γ 1 2)/den*t)+t*((-γ 1 2)/den*p+γ 1 1/den*t)=_
    field_simp [show den≠0 from hden.ne']
    ring
  have hGs : 0<Gs := by
    let v : Fin 3→ℝ := fun a=>if a=0 then 0 else if a=1 then Ω₁ else Ω₂
    have hp := sectionChartMetric3_posDef D hz v ⟨1,by simpa [v] using hΩ₁⟩
    change 0<∑ a : Fin 3,∑ b : Fin 3,γ a b*v a*v b at hp
    simp [Fin.sum_univ_three,v,h21] at hp
    dsimp [Gs]
    nlinarith only [hp,show γ 1 1*Ω₁*Ω₁+γ 1 2*Ω₁*Ω₂+
      (γ 1 2*Ω₂*Ω₁+γ 2 2*Ω₂*Ω₂)=γ 1 1*Ω₁^2+2*γ 1 2*Ω₁*Ω₂+γ 2 2*Ω₂^2 by ring]
  have hq := S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ 0 0
  have hs := hsub q hq
  have he : torusLinGen5 Ω₁ Ω₂ x=embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q) := by
    rw [torusLinGen5_eq_embed]
    exact congrArg (fun v => embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ v)) (proj4_embed4_5 0 q)
  rw [←he] at hs
  change F*quadForm5 (g x) (torusLinGen5 Ω₁ Ω₂ x)<
    (S.horizonTwistForm5 g x (torusLinGen5 Ω₁ Ω₂ x))^2 at hs
  have hquad : quadForm5 (g x) (torusLinGen5 Ω₁ Ω₂ x)=Gs := by
    unfold quadForm5
    rw [torusPairing_belt hy Ω₁ Ω₂ Ω₁ Ω₂]
    change Ω₁*Ω₁*γ 1 1+Ω₁*Ω₂*γ 1 2+Ω₂*Ω₁*γ 2 1+Ω₂*Ω₂*γ 2 2=Gs
    rw [h21]
    dsimp [Gs]
    ring
  have htw : S.horizonTwistForm5 g x (torusLinGen5 Ω₁ Ω₂ x)=Ω₁*p+Ω₂*t :=
    horizonTwist_torus_belt D.toFiveDimJetHorizonCollarData hy
  rw [hquad,htw] at hs
  have hc := torusQuadratic_cauchy (p:=p) (q:=t) (x:=Ω₁) (y:=Ω₂) hden
  change (p*Ω₁+t*Ω₂)^2≤Gs*((γ 2 2*p^2-2*γ 1 2*p*t+γ 1 1*t^2)/den) at hc
  rw [←hβnorm] at hc
  have hlt : F<p*βup 1+t*βup 2 := by
    by_contra hn
    have hn' := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hGs.le
    nlinarith only [hs,hc,hn',show (p*Ω₁+t*Ω₂)^2=(Ω₁*p+Ω₂*t)^2 by ring]
  have hF : F=(1/2:ℝ)*(divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z+
      horizonTwist3 S g z 0*βup 0+p*βup 1+t*βup 2) := by
    have he := horizonLapseQuad_belt D.toFiveDimJetHorizonCollarData hy
    simpa [Fin.sum_univ_three,F,x,q,z,p,t,βup,add_assoc] using he
  have hC : collingPosConst5 S g=Γ*(p*βup 1+t*βup 2-F) := by
    unfold collingPosConst5 collingInvariant5
    change -(Γ/2*(divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z+
      horizonTwist3 S g z 0*βup 0-(p*βup 1+t*βup 2)))=Γ*(p*βup 1+t*βup 2-F)
    rw [hF]
    ring
  rw [hC]
  exact mul_pos (collingBeltFactor5_pos S g y) (sub_pos.mpr hlt)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
