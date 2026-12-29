/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonMultiplier5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePrincipalCoercivity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeSectionPair_nonneg5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {v : Vec4} (hv : ⟪S.gradR4 q,v⟫_ℝ=0) :
    0≤nativeSectionPair5 g q v v := by
  by_cases h:v=0
  · subst v
    have h : embed4_5 0 (0:Vec4)=0 := by ext i; fin_cases i <;> rfl
    unfold nativeSectionPair5
    rw [h]
    simp [bilinForm5]
  · exact (D.section_spacelike q hq v hv h).le

lemma nativeSectionPair_subcritical_split5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {u v : Vec4} (a : ℝ) :
    nativeSectionPair5 g q (u-a • v) (u-a • v)=
      nativeSectionPair5 g q u u-2*a*nativeSectionPair5 g q u v+a^2*nativeSectionPair5 g q v v := by
  rw [nativeSectionPair_sub_left5,nativeSectionPair_sub_right5 D.vacuum hq.1,
    nativeSectionPair_smul_left5,nativeSectionPair_sub_right5 D.vacuum hq.1,
    nativeSectionPair_smul_right5 D.vacuum hq.1,nativeSectionPair_smul_right5 D.vacuum hq.1,
    nativeSectionPair_symm5 D.vacuum hq.1 v u]
  ring

lemma nativeSectionPair_cauchy5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {u v : Vec4}
    (hu : ⟪S.gradR4 q,u⟫_ℝ=0) (hv : ⟪S.gradR4 q,v⟫_ℝ=0) :
    (nativeSectionPair5 g q u v)^2≤nativeSectionPair5 g q u u*nativeSectionPair5 g q v v := by
  let p:=nativeSectionPair5 g q u u
  let r:=nativeSectionPair5 g q u v
  let s:=nativeSectionPair5 g q v v
  by_cases h:v=0
  · subst v
    have he : embed4_5 0 (0:Vec4)=0 := by ext i; fin_cases i <;> rfl
    unfold nativeSectionPair5
    rw [he]
    simp [bilinForm5]
  have hs : 0<s:=D.section_spacelike q hq v hv h
  have hwt : ⟪S.gradR4 q,u-(r/s) • v⟫_ℝ=0 := by rw [inner_sub_right,real_inner_smul_right,hu,hv,mul_zero,sub_zero]
  have hq0:=nativeSectionPair_nonneg5 D hq hwt
  rw [nativeSectionPair_subcritical_split5 D hq] at hq0
  change 0≤p-2*(r/s)*r+(r/s)^2*s at hq0
  have he : p-2*(r/s)*r+(r/s)^2*s=p-r^2/s := by field_simp [hs.ne']; ring
  rw [he] at hq0
  exact (div_le_iff₀ hs).mp (by linarith only [hq0])

def nativeDriftParallelCoefficient5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (q : Vec4) : ℝ :=
  nativeSectionPair5 g q (calibratedDrift4 S g q) (stationaryTorusGen4 a b q)/
    nativeSectionPair5 g q (stationaryTorusGen4 a b q) (stationaryTorusGen4 a b q)

def nativeDriftPerpendicular5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (q : Vec4) : Vec4 :=
  calibratedDrift4 S g q-nativeDriftParallelCoefficient5 S g a b q • stationaryTorusGen4 a b q

lemma nativeDriftPerpendicular_tangent5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {q : Vec4}
    (hq : q∈S.crossSectionSet3) (a b : ℝ) :
    ⟪S.gradR4 q,nativeDriftPerpendicular5 S g a b q⟫_ℝ=0 := by
  unfold nativeDriftPerpendicular5 calibratedDrift4
  rw [inner_sub_right,real_inner_smul_right,stationaryTorusGen4_tangent5 S hq,
    stationaryTorusGen4_tangent5 S hq,mul_zero,sub_zero]

lemma nativeDriftPerpendicular_norm5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) {q : Vec4} (hq : q∈S.crossSectionSet3) :
    let k:=calibratedDrift4 S g q
    let s:=stationaryTorusGen4 Ω₁ Ω₂ q
    let p:=nativeDriftPerpendicular5 S g Ω₁ Ω₂ q
    nativeSectionPair5 g q p p=
      nativeSectionPair5 g q k k-(nativeSectionPair5 g q k s)^2/nativeSectionPair5 g q s s := by
  intro k s p
  have hs : 0<nativeSectionPair5 g q s s:=nativeStationaryTorus_spacelike5 D.toFiveDimJetHorizonCollarData hΩ hIrr hq
  unfold p nativeDriftPerpendicular5 nativeDriftParallelCoefficient5
  rw [nativeSectionPair_subcritical_split5 D hq]
  change nativeSectionPair5 g q k k-2*(nativeSectionPair5 g q k s/nativeSectionPair5 g q s s)*nativeSectionPair5 g q k s+
    (nativeSectionPair5 g q k s/nativeSectionPair5 g q s s)^2*nativeSectionPair5 g q s s=_
  field_simp [hs.ne']
  ring

/-- The exact transverse drift obeys a uniform strictly subcritical
bound on every covector of every angular section, including the
axes. The parallel derivative is excluded here and handled by the
actual singular time direction and finite tensor spin. -/
theorem nativeDriftPerpendicular_uniform5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂) :
    ∃ δ : ℝ,0≤δ∧δ^2<1∧∀ q∈S.crossSectionSet3,∀ v : Vec4,
      ⟪S.gradR4 q,v⟫_ℝ=0 →
      |nativeSectionPair5 g q (nativeDriftPerpendicular5 S g Ω₁ Ω₂ q) v/collingPosConst5 S g|≤
        δ*Real.sqrt (collingFactor4 S g q/collingPosConst5 S g*nativeSectionPair5 g q v v) := by
  obtain ⟨d,hd,hb⟩:=calibratedDrift_uniform_subcritical5 D hΩ hIrr hsub
  let δ:=Real.sqrt (max d 0)
  have hδ : 0≤δ:=Real.sqrt_nonneg _
  have hδsq : δ^2=max d 0:=Real.sq_sqrt (le_max_right _ _)
  refine ⟨δ,hδ,by rw [hδsq]; exact max_lt hd zero_lt_one,fun q hq v hv=>?_⟩
  let Γ:=collingFactor4 S g q
  let C:=collingPosConst5 S g
  let p:=nativeDriftPerpendicular5 S g Ω₁ Ω₂ q
  have hC:0<C:=collingPosConst5_pos_of_subcritical D hΩ hsub
  have hΓ:0<Γ:=collingFactor4_pos S g q
  have hp:=nativeDriftPerpendicular_tangent5 (S:=S) (g:=g) hq Ω₁ Ω₂
  have h1 : nativeSectionPair5 g q p p≤δ^2*(C*Γ) := by
    have h:=hb q hq
    change (nativeSectionPair5 g q (calibratedDrift4 S g q) (calibratedDrift4 S g q)-
      (nativeSectionPair5 g q (calibratedDrift4 S g q) (stationaryTorusGen4 Ω₁ Ω₂ q))^2/
        nativeSectionPair5 g q (stationaryTorusGen4 Ω₁ Ω₂ q) (stationaryTorusGen4 Ω₁ Ω₂ q))/(C*Γ)≤d at h
    rw [←nativeDriftPerpendicular_norm5 D hΩ hIrr hq] at h
    rw [hδsq]
    exact (div_le_iff₀ (mul_pos hC hΓ)).mp (h.trans (le_max_left _ _))
  have hn:=nativeSectionPair_nonneg5 D hq hv
  have hc := nativeSectionPair_cauchy5 D hq hp hv
  have h2 := mul_le_mul_of_nonneg_right h1 hn
  have h3 : (nativeSectionPair5 g q p v)^2≤δ^2*C*Γ*nativeSectionPair5 g q v v :=
    hc.trans (by convert h2 using 1; ring)
  have hsq : (nativeSectionPair5 g q p v/C)^2≤δ^2*(Γ/C*nativeSectionPair5 g q v v) := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    field_simp [hC.ne']
    nlinarith only [h3]
  have hpos : 0≤Γ/C*nativeSectionPair5 g q v v:=mul_nonneg (div_nonneg hΓ.le hC.le) hn
  have hx : (Real.sqrt (Γ/C*nativeSectionPair5 g q v v))^2=Γ/C*nativeSectionPair5 g q v v:=Real.sq_sqrt hpos
  change |nativeSectionPair5 g q p v/C|≤δ*Real.sqrt (Γ/C*nativeSectionPair5 g q v v)
  have he : (|nativeSectionPair5 g q p v/C|)^2≤(δ*Real.sqrt (Γ/C*nativeSectionPair5 g q v v))^2 := by
    rw [sq_abs,mul_pow,hx]
    exact hsq
  nlinarith only [he,abs_nonneg (nativeSectionPair5 g q p v/C),mul_nonneg hδ (Real.sqrt_nonneg (Γ/C*nativeSectionPair5 g q v v))]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
