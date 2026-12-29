/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationBoostChange5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Positive reference radius; negative physical radii are obtained
using negative dilation scales. -/
def nativeDilationReferenceRadius5 (S : CompactT2HorizonShell3) : ℝ := S.r₀/4

def nativeDilationReference5 (S : CompactT2HorizonShell3) (q : Vec4) : Vec5 :=
  embed4_5 0 (radialRay S (nativeDilationReferenceRadius5 S) q)

def nativeDilationReferenceSet5 (S : CompactT2HorizonShell3) : Set Vec5 :=
  nativeDilationReference5 S '' S.crossSectionSet3

lemma nativeReferenceRadius_pos5 (S : CompactT2HorizonShell3) :
    0<nativeDilationReferenceRadius5 S := by unfold nativeDilationReferenceRadius5; linarith [S.hr₀]

lemma nativeReferenceRadius_mem5 (S : CompactT2HorizonShell3) :
    nativeDilationReferenceRadius5 S∈Ioo (-S.r₀) S.r₀ := by
  unfold nativeDilationReferenceRadius5
  constructor <;> linarith [S.hr₀]

lemma nativeDilationReference_compact5 (S : CompactT2HorizonShell3) :
    IsCompact (nativeDilationReferenceSet5 S) := by
  apply (compact_crossSection S).image_of_continuousOn
  unfold nativeDilationReference5 radialRay
  apply embedSection_smooth.continuous.comp_continuousOn
  have hs : ContinuousOn S.gradR4 S.crossSectionSet3 := S.contDiffOn_gradR4.continuousOn.mono fun _ h=>h.1
  have ht : ContinuousOn (fun q=>nativeDilationReferenceRadius5 S • S.gradR4 q) S.crossSectionSet3 := by
    exact (show Continuous (fun v : Vec4=>nativeDilationReferenceRadius5 S • v) from (contDiff_const_smul (𝕜:=ℝ) (n:=⊤) (nativeDilationReferenceRadius5 S)).continuous).comp_continuousOn hs
  exact continuousOn_id.add ht

lemma nativeDilationReference_mem5 (S : CompactT2HorizonShell3) {x : Vec5}
    (hx : x∈nativeDilationReferenceSet5 S) :
    x∈S.collarDomain5 ∧ x 0=0 ∧ S.r_fn (proj4 x)=nativeDilationReferenceRadius5 S := by
  rcases hx with ⟨q,hq,rfl⟩
  unfold nativeDilationReference5
  rw [proj4_embed4_5,embed4_5_zero]
  exact ⟨embedSection_maps S (radialRay_mem S hq (nativeReferenceRadius_mem5 S)),rfl,
    S.ray_r_fn q hq.1 hq.2 _ (nativeReferenceRadius_mem5 S)⟩

/-- Every actual sufficiently near-horizon zero-time point is reached
by the signed dilation of one genuine reference point. -/
theorem nativeDilationReference_reaches5 (S : CompactT2HorizonShell3)
    {y : Vec5} (hy : y∈S.collarDomain5) (ht : y 0=0)
    (hr : S.r_fn (proj4 y)≠0) :
    ∃ x∈nativeDilationReferenceSet5 S,
      let h:=S.r_fn (proj4 y)/nativeDilationReferenceRadius5 S
      h≠0 ∧ nativeBoostDilation5 S h x=y := by
  let X:=proj4 y
  let q:=retractSection S X
  let x:=nativeDilationReference5 S q
  let h:=S.r_fn X/nativeDilationReferenceRadius5 S
  have hq := retractSection_mem S hy
  have hx : x∈nativeDilationReferenceSet5 S := ⟨q,hq,rfl⟩
  obtain ⟨hxU,hx0,hxr⟩ := nativeDilationReference_mem5 S hx
  have hq' : retractSection S (proj4 x)=q := by
    unfold x nativeDilationReference5
    rw [proj4_embed4_5,retractSection_radialRay S hq (nativeReferenceRadius_mem5 S)]
  refine ⟨x,hx,div_ne_zero hr (nativeReferenceRadius_pos5 S).ne',?_⟩
  unfold nativeBoostDilation5
  rw [hx0,zero_div,nativeDilation4_retract_form S hxU h,hxr,hq']
  have he : h*nativeDilationReferenceRadius5 S=S.r_fn X :=
    div_mul_cancel₀ _ (nativeReferenceRadius_pos5 S).ne'
  rw [he,show radialRay S (S.r_fn X) q=X from S.retract_ray_eq X hy]
  ext i; fin_cases i <;> simp [embed4_5,mkVec5,mkVec4,X,proj4,ht]

def nativeDilationBoostChangeNonsingDomain5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : Set DilationParam5 :=
    {p∈nativeDilationBoostChangeDomain5 S g |
      (nativeDilationBoostChangeMatrix5 S g p.1 p.2).det≠0}

lemma nativeDilationBoostChangeDomain_open5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    IsOpen (nativeDilationBoostChangeDomain5 S g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : DilationParam5=>calR5 S g p.2)
      (nativeDilationParamDomain5 S) :=
    (contDiffOn_calR5 D).comp contDiffOn_snd fun _ h=>h.2
  have hc := hρ.continuousOn.continuousAt ((nativeDilationParamDomain_open5 S).mem_nhds hp.1)
  have hn := hc (isOpen_compl_singleton.mem_nhds
    (show calR5 S g p.2∈({0}:Set ℝ)ᶜ from hp.2))
  exact inter_mem ((nativeDilationParamDomain_open5 S).mem_nhds hp.1) hn

lemma nativeDilationBoostChangeNonsingDomain_open5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    IsOpen (nativeDilationBoostChangeNonsingDomain5 S g) := by
  have hU := nativeDilationBoostChangeDomain_open5 D
  have hdet : ContinuousOn (fun p : DilationParam5=>(nativeDilationBoostChangeMatrix5 S g p.1 p.2).det)
      (nativeDilationBoostChangeDomain5 S g) :=
    (Coordinate.smooth_det (fun i j=>(proj5CLM i).contDiff.comp_contDiffOn
      (nativeDilationBoostChange_smooth5 D (basisVec5 j)))).continuousOn
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc := hdet.continuousAt (hU.mem_nhds hp.1)
  have hn := hc (isOpen_compl_singleton.mem_nhds
    (show (nativeDilationBoostChangeMatrix5 S g p.1 p.2).det∈({0}:Set ℝ)ᶜ from hp.2))
  exact inter_mem (hU.mem_nhds hp.1) hn

theorem nativeDilationBoostChange_reference_uniform5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ ε C : ℝ,0<ε ∧ ε<1 ∧ 0≤C ∧ ∀ h∈Set.Icc (-ε) ε,∀ x∈nativeDilationReferenceSet5 S,
      (nativeDilationBoostChangeMatrix5 S g h x).det≠0 ∧
      ∀ i j,|nativeDilationBoostChangeMatrix5 S g h x i j|≤C ∧
        |(nativeDilationBoostChangeMatrix5 S g h x)⁻¹ i j|≤C := by
  let K:=nativeDilationReferenceSet5 S
  let U:=nativeDilationBoostChangeNonsingDomain5 S g
  let M:=fun p : DilationParam5=>nativeDilationBoostChangeMatrix5 S g p.1 p.2
  have hK := nativeDilationReference_compact5 S
  have hU := nativeDilationBoostChangeNonsingDomain_open5 D
  have hsub : ({0}:Set ℝ)×ˢ K⊆U := by
    intro p hp
    have hh : p.1=0 := hp.1
    obtain ⟨hx,ht,hr⟩ := nativeDilationReference_mem5 S hp.2
    have hρ : calR5 S g p.2≠0 := by
      unfold calR5 calR4; rw [hr]
      exact div_ne_zero (nativeReferenceRadius_pos5 S).ne' (collingFactor4_pos S g _).ne'
    refine ⟨⟨⟨by rw [hh]; norm_num,hx⟩,hρ⟩,?_⟩
    rw [hh]; exact nativeDilationBoostChange_det_zero5 hx hρ
  obtain ⟨u,v,hu,hv,h₀,hKv,huv⟩ := generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h₀ (mem_singleton (0:ℝ))))
  let ε:=min (δ/2) (1/2)
  have hε : 0<ε := lt_min (by positivity) (by norm_num)
  let P:=Set.Icc (-ε) ε×ˢ K
  have hP : IsCompact P := isCompact_Icc.prod hK
  have hPU : P⊆U := by
    intro p hp
    apply huv
    refine ⟨hball ?_,hKv hp.2⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hp.1).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hsm (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p=>M p i j) U :=
    ((proj5CLM i).contDiff.comp_contDiffOn (nativeDilationBoostChange_smooth5 D (basisVec5 j))).mono fun _ hp=>hp.1
  have hInv (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p=>(M p)⁻¹ i j) U :=
    Coordinate.smooth_inv hsm (fun _ hp=>hp.2) i j
  have h₁ (ij : Fin 5×Fin 5) := hP.exists_bound_of_continuousOn ((hsm ij.1 ij.2).continuousOn.mono hPU)
  have h₂ (ij : Fin 5×Fin 5) := hP.exists_bound_of_continuousOn ((hInv ij.1 ij.2).continuousOn.mono hPU)
  choose C₁ hC₁ using h₁
  choose C₂ hC₂ using h₂
  let C:=∑ ij : Fin 5×Fin 5,(|C₁ ij|+|C₂ ij|)
  refine ⟨ε,C,hε,show ε<1 from (min_le_right (δ/2) (1/2)).trans_lt (by norm_num),
    Finset.sum_nonneg (fun ij _=>by positivity),fun h hh x hx=>?_⟩
  have hp : (h,x)∈P := ⟨hh,hx⟩
  refine ⟨(hPU hp).2,fun i j=>?_⟩
  have hb : |C₁ (i,j)|+|C₂ (i,j)|≤C :=
    Finset.single_le_sum (f:=fun ij=>|C₁ ij|+|C₂ ij|) (fun ij _=>by positivity) (Finset.mem_univ (i,j))
  constructor
  · have he := hC₁ (i,j) (h,x) hp
    change ‖M (h,x) i j‖≤C₁ (i,j) at he
    rw [Real.norm_eq_abs] at he
    exact he.trans ((le_abs_self _).trans (by linarith [abs_nonneg (C₂ (i,j))]))
  · have he := hC₂ (i,j) (h,x) hp
    change ‖(M (h,x))⁻¹ i j‖≤C₂ (i,j) at he
    rw [Real.norm_eq_abs] at he
    exact he.trans ((le_abs_self _).trans (by linarith [abs_nonneg (C₁ (i,j))]))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
