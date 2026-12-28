/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeSubcriticalHorizonCoercivity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Compact penalization of a continuous function which is strictly
positive on the zero constraint. No uniform lower bound on the constraint
itself and no division by a vanishing constraint are required. -/
private theorem compact_positive_penalty5 {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) {f c : X→ℝ}
    (hf : ContinuousOn f K) (hc : ContinuousOn c K)
    (hp : ∀ z∈K,c z=0→0<f z) :
    ∃ C≥0,∃ e>0,∀ z∈K,e≤f z+C*(c z)^2 := by
  let bad:=K∩f ⁻¹' Set.Iic (0:ℝ)
  have hbClosed := hf.preimage_isClosed_of_isClosed (t:=Set.Iic (0:ℝ)) hK.isClosed isClosed_Iic
  have hb : IsCompact bad := hK.of_isClosed_subset hbClosed (fun _ h=>h.1)
  obtain ⟨C,hC,hpos⟩ : ∃ C≥0,∀ z∈K,0<f z+C*(c z)^2 := by
    by_cases hn : bad.Nonempty
    · obtain ⟨z,hz,hmin⟩:=hb.exists_isMinOn hn ((hc.pow 2).mono inter_subset_left)
      have hη : 0<(c z)^2 := sq_pos_of_ne_zero fun h=>not_lt_of_ge hz.2 (hp z hz.1 h)
      obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hf
      let C:=(|M|+1)/(c z)^2
      have hC0 : 0≤C:=div_nonneg (by positivity) hη.le
      refine ⟨C,hC0,fun w hw=>?_⟩
      by_cases hfw : 0<f w
      · exact add_pos_of_pos_of_nonneg hfw (mul_nonneg hC0 (sq_nonneg _))
      have hw' : w∈bad:=⟨hw,le_of_not_gt hfw⟩
      have hcomp:=mul_le_mul_of_nonneg_left (hmin hw') hC0
      have hCη : C*(c z)^2=|M|+1:=by unfold C; exact div_mul_cancel₀ _ hη.ne'
      change C*(c z)^2 ≤ C*(c w)^2 at hcomp
      rw [hCη] at hcomp
      have hfw' : -|M|≤f w := (abs_le.mp
        ((show |f w|≤M by simpa [Real.norm_eq_abs] using hM w hw).trans (le_abs_self M))).1
      linarith
    · refine ⟨0,le_rfl,fun w hw=>?_⟩
      rw [zero_mul,add_zero]
      by_contra! he
      exact hn ⟨w,hw,he⟩
  let F:=fun z=>f z+C*(c z)^2
  have hF : ContinuousOn F K:=hf.add (continuousOn_const.mul (hc.pow 2))
  by_cases hn : K.Nonempty
  · obtain ⟨z,hz,hmin⟩:=hK.exists_isMinOn hn hF
    exact ⟨C,hC,F z,hpos z hz,fun w hw=>hmin hw⟩
  · exact ⟨C,hC,1,one_pos,fun w hw=>False.elim (hn ⟨w,hw⟩)⟩

/-- Actual normalized horizon Rellich quadratic form, before the
stationary torus constraint term. -/
def nativeHorizonRellichForm5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (b : ℝ) (q : Vec4) (ζ : Vec5) : ℝ :=
  let p:=(collingPosConst5 S g)⁻¹
  b*bilinForm5 (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 q)) ζ ζ+
    ((-p*ζ 0)+p*⟪calibratedDrift4 S g q,proj4 ζ⟫_ℝ)*(-p*ζ 0)

def nativeHorizonRellichConstraint5 (a b : ℝ) (q : Vec4) (ζ : Vec5) : ℝ :=
  ⟪stationaryTorusGen4 a b q,proj4 ζ⟫_ℝ

private theorem nativeHorizonRellichForm_smul5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (b : ℝ) (q : Vec4) (ζ : Vec5) (t : ℝ) :
    nativeHorizonRellichForm5 S g A B b q (t • ζ)=
      t^2*nativeHorizonRellichForm5 S g A B b q ζ := by
  have hpr : proj4 (t • ζ)=t • proj4 ζ := by
    rw [←spatialProj45CLM_apply,map_smul,spatialProj45CLM_apply]
  unfold nativeHorizonRellichForm5
  simp only [bilinForm5_smul_left,bilinForm5_smul_right,hpr,real_inner_smul_right,
    PiLp.smul_apply,smul_eq_mul]
  ring

private theorem nativeHorizonRellichConstraint_smul5 (a b : ℝ) (q : Vec4) (ζ : Vec5) (t : ℝ) :
    nativeHorizonRellichConstraint5 a b q (t • ζ)=t*nativeHorizonRellichConstraint5 a b q ζ := by
  unfold nativeHorizonRellichConstraint5
  rw [←spatialProj45CLM_apply,map_smul,spatialProj45CLM_apply,real_inner_smul_right]

private lemma nativeHorizonRellich_dual_pair5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (z u : Vec4)
    (hu : ⟪S.gradR4 q,u⟫_ℝ=0) :
    nativeSectionPair5 g q u (nativeSectionCovectorDual5 S g q z)=⟪u,z⟫_ℝ := by
  let η:=nativeSectionCovectorDual5 S g q z
  have ht : S.tangentProj4 q u=u := by simp [CompactT2HorizonShell3.tangentProj4,hu]
  calc
    _ = nativeSectionPair5 g q η (S.tangentProj4 q u) := by
      rw [ht,nativeSectionPair_symm5 D.vacuum hq.1]
    _ = ⟪S.tangentProj4 q z,u⟫_ℝ := (nativeSectionCovectorDual_tangent_pair5 D hq z).2 u
    _ = _ := by
      unfold CompactT2HorizonShell3.tangentProj4
      rw [inner_sub_left,real_inner_smul_left,hu,mul_zero,sub_zero,real_inner_comm]

/-- Strict positivity on the true zero-torus-frequency covectors, from
the actual horizon inverse quadratic formula and the finite-fibre
Rellich estimate. -/
private theorem nativeHorizonRellichForm_pos5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (hΩ : Ω₁≠0)
    (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {δ b : ℝ} (hδ : 0≤δ) (hb : b<1/2) (hδb : δ^2<2*b)
    (hperp : ∀ q∈S.crossSectionSet3,∀ v : Vec4,
      ⟪S.gradR4 q,v⟫_ℝ=0 →
      |nativeSectionPair5 g q (nativeDriftPerpendicular5 S g Ω₁ Ω₂ q) v/collingPosConst5 S g|≤
        δ*Real.sqrt (collingFactor4 S g q/collingPosConst5 S g*nativeSectionPair5 g q v v))
    {q : Vec4} (hq : q∈S.crossSectionSet3) {ζ : Vec5} (hz : ζ≠0)
    (hcon : nativeHorizonRellichConstraint5 Ω₁ Ω₂ q ζ=0) :
    0<nativeHorizonRellichForm5 S g A B b q ζ := by
  let C:=collingPosConst5 S g
  let Γ:=collingFactor4 S g q
  let k:=calibratedDrift4 S g q
  let kp:=nativeDriftPerpendicular5 S g Ω₁ Ω₂ q
  let η:=nativeSectionCovectorDual5 S g q (proj4 ζ)
  let d:=⟪S.gradR4 q,proj4 ζ⟫_ℝ
  let m:= -C⁻¹*ζ 0
  let t:=C⁻¹*⟪k,proj4 ζ⟫_ℝ
  let x:=Real.sqrt (Γ/C*nativeSectionPair5 g q η η)
  have hC : 0<C:=collingPosConst5_pos_of_subcritical D hΩ hsub
  have hΓ : 0<Γ:=collingFactor4_pos S g q
  have hη:=nativeSectionCovectorDual_tangent_pair5 D hq (proj4 ζ)
  have hηtan : ⟪S.gradR4 q,η⟫_ℝ=0:=hη.1
  have hηpos : 0≤nativeSectionPair5 g q η η:=nativeSectionPair_nonneg5 D hq hηtan
  have hx2 : x^2=Γ/C*nativeSectionPair5 g q η η :=
    Real.sq_sqrt (mul_nonneg (div_nonneg hΓ.le hC.le) hηpos)
  have hkt : ⟪S.gradR4 q,k⟫_ℝ=0 := stationaryTorusGen4_tangent5 S hq _ _
  have hkpt : ⟪S.gradR4 q,kp⟫_ℝ=0 :=
    nativeDriftPerpendicular_tangent5 (S:=S) (g:=g) hq Ω₁ Ω₂
  have hkp : ⟪kp,proj4 ζ⟫_ℝ=⟪k,proj4 ζ⟫_ℝ := by
    unfold kp nativeDriftPerpendicular5
    rw [inner_sub_left,real_inner_smul_left]
    change _-_*nativeHorizonRellichConstraint5 Ω₁ Ω₂ q ζ=_
    rw [hcon,mul_zero,sub_zero]
  have htb : |t|≤δ*x := by
    have h := hperp q hq η hηtan
    change |nativeSectionPair5 g q kp η/C|≤δ*x at h
    rw [nativeHorizonRellich_dual_pair5 D hq (proj4 ζ) kp hkpt,hkp,div_eq_mul_inv,mul_comm] at h
    exact h
  have hH : embed4_5 0 q∈S.horizonSet5 := by
    change proj4 (embed4_5 0 q)∈S.U_shell∧S.r_fn (proj4 (embed4_5 0 q))=0
    rw [proj4_embed4_5]
    exact hq
  have hQ : bilinForm5 (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 q)) ζ ζ=
      d^2-2*d*(m+t)+x^2 := by
    rw [bilinForm5_dotProduct,nativeReferencePrincipal_horizon5 S _ hH,
      nativeHorizonPrincipal_quadratic5 D hΩ hsub hAs hBs hA hB hq ζ]
    change d^2+2*ζ 0*d/C-2*d*nativeSectionPair5 g q k η/C+Γ/C*nativeSectionPair5 g q η η=_
    rw [nativeHorizonRellich_dual_pair5 D hq (proj4 ζ) k hkt,hx2]
    unfold m t
    ring
  have hsum : 0<d^2+m^2+x^2 := by
    by_contra! h
    have hd : d=0 := by nlinarith only [h,sq_nonneg d,sq_nonneg m,sq_nonneg x]
    have hm : m=0 := by nlinarith only [h,sq_nonneg d,sq_nonneg m,sq_nonneg x]
    have hxx : x=0 := by nlinarith only [h,sq_nonneg d,sq_nonneg m,sq_nonneg x]
    have hηz : η=0 := by
      by_contra hne
      have hp : 0<nativeSectionPair5 g q η η:=D.section_spacelike q hq η hηtan hne
      have hpos := mul_pos (div_pos hΓ hC) hp
      rw [←hx2,hxx,zero_pow (by decide : 2≠0)] at hpos
      exact (lt_irrefl _ hpos)
    have hP : S.tangentProj4 q (proj4 ζ)=proj4 ζ := by
      change ⟪S.gradR4 q,proj4 ζ⟫_ℝ=0 at hd
      simp [CompactT2HorizonShell3.tangentProj4,hd]
    have hPair := hη.2 (proj4 ζ)
    change nativeSectionPair5 g q η (S.tangentProj4 q (proj4 ζ))=⟪S.tangentProj4 q (proj4 ζ),proj4 ζ⟫_ℝ at hPair
    rw [hηz,hP] at hPair
    have hzero : nativeSectionPair5 g q 0 (proj4 ζ)=0 := by
      unfold nativeSectionPair5 bilinForm5
      simp [embed4_5,mkVec5,Fin.sum_univ_five]
    rw [hzero,real_inner_self_eq_norm_sq] at hPair
    have hsp : proj4 ζ=0 := norm_eq_zero.mp (by nlinarith only [hPair])
    have htime : ζ 0=0 := by
      change -C⁻¹*ζ 0=0 at hm
      exact (mul_eq_zero.mp hm).resolve_left (neg_ne_zero.mpr (inv_ne_zero hC.ne'))
    apply hz
    rw [←embed4_5_proj4 ζ,htime,hsp]
    ext i; fin_cases i <;> simp [embed4_5,mkVec5]
  obtain ⟨e,he,heq⟩:=nativePrincipalRellich_coercive (E:=ℝ) hb hδ hδb
  have h := heq d m t x (Real.sqrt_nonneg _) (by simpa [Real.norm_eq_abs] using htb)
  simp only [Real.norm_eq_abs,sq_abs,Real.inner_apply] at h
  have hform : nativeHorizonRellichForm5 S g A B b q ζ=
      (m+t)*m+b*(d^2-2*d*(m+t)+x^2) := by
    unfold nativeHorizonRellichForm5
    rw [hQ]
    change b*(d^2-2*d*(m+t)+x^2)+(m+t)*m=_
    ring
  rw [hform]
  exact (mul_pos he hsum).trans_le (by simpa only [mul_assoc] using h)

/-- Uniform, genuine horizon Rellich coercivity on the entire compact
section, including both polar axes. All general covectors are controlled
by the true stationary torus derivative penalty and the subcritical
drift assumption, with one coefficient b strictly below one half. -/
theorem nativeHorizonRellichCoercivity5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (hΩ : Ω₁≠0)
    (hIrr : Irrational (Ω₂/Ω₁)) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ b e Cpen : ℝ,0<b ∧ b<1/2 ∧ 0<e ∧ 0≤Cpen ∧ ∀ q∈S.crossSectionSet3,∀ ζ : Vec5,
      let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 q)
      let p:=(collingPosConst5 S g)⁻¹
      let m:= -p*ζ 0
      let kt:=p*⟪calibratedDrift4 S g q,proj4 ζ⟫_ℝ
      e*‖ζ‖^2≤b*((fun i=>ζ i) ⬝ᵥ (H *ᵥ (fun i=>ζ i)))+
        (m+kt)*m+Cpen*(⟪stationaryTorusGen4 Ω₁ Ω₂ q,proj4 ζ⟫_ℝ)^2 := by
  obtain ⟨δ,hδ,hδ1,hperp⟩:=nativeDriftPerpendicular_uniform5 D hΩ hIrr hsub
  let b:=(δ^2+1)/4
  have hb0 : 0<b:=by unfold b; positivity
  have hb : b<1/2:=by unfold b; linarith only [hδ1]
  have hδb : δ^2<2*b:=by unfold b; linarith only [hδ1]
  let K:=S.crossSectionSet3×ˢ Metric.sphere (0:Vec5) 1
  have hK : IsCompact K:=(compact_crossSection S).prod (isCompact_sphere _ _)
  let F:=fun p : Vec4×Vec5=>nativeHorizonRellichForm5 S g A B b p.1 p.2
  let G:=fun p : Vec4×Vec5=>nativeHorizonRellichConstraint5 Ω₁ Ω₂ p.1 p.2
  have hzC (i : Fin 5) : ContinuousOn (fun p : Vec4×Vec5=>p.2 i) K :=
    ((proj5CLM i).continuous.comp continuous_snd).continuousOn
  have hHC (i j : Fin 5) : ContinuousOn (fun p : Vec4×Vec5=>
      nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 p.1) i j) K :=
    (nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB) i j).continuousOn.comp
      (embedSection_smooth.continuous.comp continuous_fst).continuousOn
      (fun p hp=>embedSection_maps S hp.1.1)
  have hQ : ContinuousOn (fun p : Vec4×Vec5=>bilinForm5
      (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 p.1)) p.2 p.2) K := by
    unfold bilinForm5
    exact continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>
      ((hHC i j).mul (hzC i)).mul (hzC j)
  have hproj : Continuous (fun p : Vec4×Vec5=>proj4 p.2):=contDiff_proj4.continuous.comp continuous_snd
  have hinner : ContinuousOn (fun p : Vec4×Vec5=>⟪calibratedDrift4 S g p.1,proj4 p.2⟫_ℝ) K :=
    (((calibratedDrift_smooth5 S g).continuous.comp continuous_fst).inner hproj).continuousOn
  have hF : ContinuousOn F K := by
    unfold F nativeHorizonRellichForm5
    dsimp only
    exact (continuousOn_const.mul hQ).add
      (((continuousOn_const.mul (hzC 0)).add (continuousOn_const.mul hinner)).mul (continuousOn_const.mul (hzC 0)))
  have hG : ContinuousOn G K :=
    (((stationaryTorusGen4_smooth5 Ω₁ Ω₂).continuous.comp continuous_fst).inner hproj).continuousOn
  have hpos (p : Vec4×Vec5) (hp : p∈K) (hzero : G p=0) : 0<F p := by
    have hn : ‖p.2‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hp.2
    have hne : p.2≠0:=by intro he; rw [he,norm_zero] at hn; norm_num at hn
    exact nativeHorizonRellichForm_pos5 D hΩ hsub hAs hBs hA hB hδ hb hδb hperp hp.1 hne hzero
  obtain ⟨Cpen,hCpen,e,he,hmin⟩:=compact_positive_penalty5 hK hF hG hpos
  refine ⟨b,e,Cpen,hb0,hb,he,hCpen,fun q hq ζ=>?_⟩
  have he' : e*‖ζ‖^2≤nativeHorizonRellichForm5 S g A B b q ζ+
      Cpen*(nativeHorizonRellichConstraint5 Ω₁ Ω₂ q ζ)^2 := by
    by_cases hz : ζ=0
    · rw [show ζ=(0:ℝ) • ζ by rw [hz,zero_smul],nativeHorizonRellichForm_smul5,
        nativeHorizonRellichConstraint_smul5]
      simp [hz]
    let w:=‖ζ‖⁻¹ • ζ
    have hn : 0<‖ζ‖:=norm_pos_iff.mpr hz
    have hw : ‖w‖=1:=by
      rw [show w=‖ζ‖⁻¹ • ζ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    have hp : (q,w)∈K:=⟨hq,by simpa [Metric.mem_sphere,dist_zero_right] using hw⟩
    have hzEq : ζ=‖ζ‖ • w:=by simp [w,smul_smul,mul_inv_cancel₀ hn.ne']
    have hunit := hmin (q,w) hp
    change e≤nativeHorizonRellichForm5 S g A B b q w+Cpen*(nativeHorizonRellichConstraint5 Ω₁ Ω₂ q w)^2 at hunit
    calc
      _ ≤ ‖ζ‖^2*(nativeHorizonRellichForm5 S g A B b q w+
          Cpen*(nativeHorizonRellichConstraint5 Ω₁ Ω₂ q w)^2) := by
        rw [mul_comm e]
        exact mul_le_mul_of_nonneg_left hunit (sq_nonneg _)
      _ = _ := by
        conv_rhs=>rw [hzEq,nativeHorizonRellichForm_smul5,nativeHorizonRellichConstraint_smul5]
        ring
  simpa only [nativeHorizonRellichForm5,nativeHorizonRellichConstraint5,bilinForm5_dotProduct] using he'

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
