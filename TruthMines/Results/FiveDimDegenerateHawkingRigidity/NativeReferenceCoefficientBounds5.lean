/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCarlemanWeight5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePrincipalErrorBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeReferenceSpatialDirection_torus4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (a b : ℝ) :
    nativeReferenceSpatialDirection4 S g (stationaryTorusGen4 a b (retractSection S X)) X=
      stationaryTorusGen4 a b X := by
  let q:=retractSection S X
  let w:=stationaryTorusGen4 a b q
  have hq : q∈S.crossSectionSet3:=retractSection_mem S hx
  have ht : ⟪S.gradR4 q,w⟫_ℝ=0:=stationaryTorusGen4_tangent5 S hq a b
  have he:=nativeReferenceSpatialDirection_push4 D hx w
  change fderiv ℝ (nativeCollarCoordinates4 S g) X (nativeReferenceSpatialDirection4 S g w X)=
    (calR4 S g X*⟪S.gradR4 q,w⟫_ℝ,S.tangentProj4 q w) at he
  rw [ht,mul_zero,show S.tangentProj4 q w=w from by unfold CompactT2HorizonShell3.tangentProj4; rw [ht,zero_smul,sub_zero]] at he
  have h' := nativeCollarCoordinates_drift5 D hx a b
  change fderiv ℝ (nativeCollarCoordinates4 S g) X (stationaryTorusGen4 a b X)=(0,w) at h'
  have h1 := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (nativeReferenceSpatialDirection4 S g w X)
  have h2 := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx) (stationaryTorusGen4 a b X)
  rw [ContinuousLinearMap.comp_apply,he,ContinuousLinearMap.id_apply] at h1
  rw [ContinuousLinearMap.comp_apply,h',ContinuousLinearMap.id_apply] at h2
  exact h1.symm.trans h2

lemma nativeSpatial_r_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ S.r_fn X (nativeReferenceSpatialDirection4 S g w X)=
      S.r_fn X*(⟪S.gradR4 (retractSection S X),w⟫_ℝ+
        fderiv ℝ (collingFactor4 S g) X (nativeReferenceSpatialDirection4 S g w X)/collingFactor4 S g X) := by
  let Γ:=collingFactor4 S g
  let ρ:=calR4 S g
  let U:=nativeReferenceSpatialDirection4 S g w
  have hΓ : Γ X≠0:=(collingFactor4_pos S g X).ne'
  have he : (fun z=>Γ z*ρ z)=S.r_fn := by
    funext z
    unfold ρ Γ calR4
    field_simp [(collingFactor4_pos S g z).ne']
  have h1 : DifferentiableAt ℝ Γ X:=((contDiffOn_collingFactor4 D).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ ρ X:=((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  rw [←he,fderiv_fun_mul h1 h2,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    nativeCalR_referenceSpatial_deriv4 D hx]
  change Γ X*(ρ X*⟪S.gradR4 (retractSection S X),w⟫_ℝ)+ρ X*fderiv ℝ Γ X (U X)=
    (Γ X*ρ X)*(⟪S.gradR4 (retractSection S X),w⟫_ℝ+fderiv ℝ Γ X (U X)/Γ X)
  field_simp [hΓ]

/-- Smooth horizon-vanishing coefficients remain of first order
in the signed defining function under every nonsingular
spatial logarithmic reference derivative. -/
theorem nativeSpatial_vanishing_derivative_extension4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.U_shell) (h0 : ∀ q∈S.crossSectionSet3,f q=0) (w : Vec4) :
    ∃ Q : Vec4→ℝ,ContDiffOn ℝ ∞ Q S.U_shell∧
      ∀ X∈S.U_shell,fderiv ℝ f X (nativeReferenceSpatialDirection4 S g w X)=S.r_fn X*Q X := by
  have hF : ContDiffOn ℝ ∞ (f ∘ proj4) S.collarDomain5:=hf.comp contDiff_proj4.contDiffOn fun _ hz=>hz
  obtain ⟨G,hG,hGe⟩:=exists_smooth_radial_pow_quotient S 1 hF
    (fun k hk x hx=>by
      have he:k=0:=Nat.lt_one_iff.mp hk
      subst k
      simpa only [Function.iterate_zero,id_eq,Function.comp_apply] using h0 (proj4 x) hx)
  let Q0:=fun X=>G (embed4_5 0 X)
  let Γ:=collingFactor4 S g
  let U:=nativeReferenceSpatialDirection4 S g w
  let h:=fun X=>⟪S.gradR4 (retractSection S X),w⟫_ℝ
  have hQ0 : ContDiffOn ℝ ∞ Q0 S.U_shell :=
    hG.comp embedSection_smooth.contDiffOn (embedSection_maps S)
  have hΓ : ContDiffOn ℝ ∞ Γ S.U_shell:=contDiffOn_collingFactor4 D
  have hU : ContDiffOn ℝ ∞ U S.U_shell:=nativeReferenceSpatialDirection_smooth4 D w
  have hh : ContDiffOn ℝ ∞ h S.U_shell:=
    (S.contDiffOn_gradR4.comp (retractSection_smooth S) (fun _ hx=>(retractSection_mem S hx).1)).inner ℝ contDiffOn_const
  let Q:=fun X=>(h X+fderiv ℝ Γ X (U X)/Γ X)*Q0 X+fderiv ℝ Q0 X (U X)
  have hQ : ContDiffOn ℝ ∞ Q S.U_shell:=
    ((hh.add ((hΓ.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply hU |>.div hΓ
      (fun _ _=>(collingFactor4_pos S g _).ne'))).mul hQ0).add
      ((hQ0.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply hU)
  refine ⟨Q,hQ,fun X hx=>?_⟩
  have hu:=S.isOpen_shell.mem_nhds hx
  have he : f=ᶠ[𝓝 X] fun z=>S.r_fn z*Q0 z := by
    filter_upwards [hu] with z hz
    have h:=hGe (embed4_5 0 z) (embedSection_maps S hz)
    simpa only [Function.comp_apply,proj4_embed4_5,pow_one,Q0] using h
  rw [he.fderiv_eq,fderiv_fun_mul ((S.smooth_r.contDiffAt hu).differentiableAt (by simp))
    ((hQ0.contDiffAt hu).differentiableAt (by simp)),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul,nativeSpatial_r_deriv4 D hx]
  unfold Q Γ U h
  ring

lemma nativeZeroTime_slice_compact_bound4 (S : CompactT2HorizonShell3) {f : Vec4→ℝ}
    (hf : ContinuousOn f S.U_shell) :
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→|f X|≤C := by
  obtain ⟨C,hC,hb⟩:=nativeZeroTime_compact_bound5 S (hf.comp contDiff_proj4.continuous.continuousOn fun _ hz=>hz)
  refine ⟨C,hC,fun X hx hr=>?_⟩
  have hs : embed4_5 0 X∈S.subcollarSet5 (S.r₀/2) := by
    change proj4 (embed4_5 0 X)∈S.U_shell∧|S.r_fn (proj4 (embed4_5 0 X))|<_
    rw [proj4_embed4_5]
    exact ⟨hx,hr⟩
  simpa only [Function.comp_apply,proj4_embed4_5] using hb (embed4_5 0 X) hs (embed4_5_zero 0 X)

theorem nativeSpatial_vanishing_derivative_bound4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.U_shell) (h0 : ∀ q∈S.crossSectionSet3,f q=0) (w : Vec4) :
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→
      |fderiv ℝ f X (nativeReferenceSpatialDirection4 S g w X)|≤C*|S.r_fn X| := by
  obtain ⟨Q,hQ,he⟩:=nativeSpatial_vanishing_derivative_extension4 D hf h0 w
  obtain ⟨C,hC,hb⟩:=nativeZeroTime_slice_compact_bound4 S hQ.continuousOn
  refine ⟨C,hC,fun X hx hr=>?_⟩
  rw [he X hx,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb X hx hr) (abs_nonneg _)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
