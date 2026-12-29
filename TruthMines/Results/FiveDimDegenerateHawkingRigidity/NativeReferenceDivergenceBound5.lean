/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierLeading5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceMeasure5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeWeightedVectorDivergence_ratio4 {μ : Vec4→ℝ} {V : Vec4→Vec4} {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hV : DifferentiableAt ℝ V x) (hμ0 : μ x≠0) :
    nativeWeightedVectorDivergence4 μ V x=
      nativeDivergence4 V x+fderiv ℝ μ x (V x)/μ x := by
  unfold nativeWeightedVectorDivergence4
  rw [nativeDivergence_density_mul4 hμ (fun i=>(proj4CLM i).differentiableAt.comp x hV)]
  field_simp [hμ0]
  ring

/-- The true reference spatial frame has uniformly regular divergence
with respect to the singular logarithmic density. In particular the
inverse radial factor does not create an angular divergence loss. -/
theorem nativeReferenceSpatial_divergence_extension4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (w : Vec4) :
    ∃ f : Vec4→ℝ,ContDiffOn ℝ ∞ f S.U_shell∧
      ∀ X∈nativeSignedShell4 S,
        nativeWeightedVectorDivergence4 (nativeLogDensity4 S) (nativeReferenceSpatialDirection4 S g w) X=f X := by
  let V:=nativeReferenceSpatialDirection4 S g w
  let J:=fun X=>(nativeRayJacobianMatrix4 S X).det
  let Γ:=collingFactor4 S g
  let h:=fun X=>⟪S.gradR4 (retractSection S X),w⟫_ℝ
  have hV:=nativeReferenceSpatialDirection_smooth4 D w
  have hJ : ContDiffOn ℝ ∞ J S.U_shell:=Coordinate.smooth_det (nativeRayJacobian_smooth4 S)
  have hΓ : ContDiffOn ℝ ∞ Γ S.U_shell:=contDiffOn_collingFactor4 D
  have hJ0 (X : Vec4) (hx : X∈S.U_shell) : J X≠0:=(nativeRayJacobian_det4 S hx).1
  have hh : ContDiffOn ℝ ∞ h S.U_shell:=
    (S.contDiffOn_gradR4.comp (retractSection_smooth S) (fun _ hx=>(retractSection_mem S hx).1)).inner ℝ contDiffOn_const
  have hdiv : ContDiffOn ℝ ∞ (nativeDivergence4 V) S.U_shell := by
    unfold nativeDivergence4
    exact ContDiffOn.sum fun i _=>
      (( ((proj4CLM i).contDiff.comp_contDiffOn hV).fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply contDiffOn_const)
  let f:=fun X=>nativeDivergence4 V X-h X-fderiv ℝ Γ X (V X)/Γ X-fderiv ℝ J X (V X)/J X
  have hf : ContDiffOn ℝ ∞ f S.U_shell :=
    ((hdiv.sub hh).sub (((hΓ.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply hV).div hΓ
      fun X _=>(collingFactor4_pos S g X).ne')).sub
      (((hJ.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply hV).div hJ hJ0)
  refine ⟨f,hf,fun X hx=>?_⟩
  have hu:=S.isOpen_shell.mem_nhds hx.1
  have hdV: DifferentiableAt ℝ V X:=(hV.contDiffAt hu).differentiableAt (by simp)
  have hdJ: DifferentiableAt ℝ J X:=(hJ.contDiffAt hu).differentiableAt (by simp)
  have hdr: DifferentiableAt ℝ S.r_fn X:=(S.smooth_r.contDiffAt hu).differentiableAt (by simp)
  have hμ:=((nativeLogDensity_smooth4 S).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp)
  rw [nativeWeightedVectorDivergence_ratio4 hμ hdV (nativeLogDensity_pos4 S hx).ne']
  have hprod : DifferentiableAt ℝ (fun X=>S.r_fn X*J X) X:=hdr.fun_mul hdJ
  have hp0 : S.r_fn X*J X≠0:=mul_ne_zero hx.2 (hJ0 X hx.1)
  unfold nativeLogDensity4
  rw [invAbs_directional4 hprod hp0]
  have he : (-(|S.r_fn X*J X|⁻¹)*(fderiv ℝ (fun z=>S.r_fn z*J z) X (V X)/(S.r_fn X*J X)))/|S.r_fn X*J X|⁻¹=
      -(fderiv ℝ (fun z=>S.r_fn z*J z) X (V X)/(S.r_fn X*J X)) := by
    field_simp [abs_ne_zero.mpr hp0]
  rw [he,fderiv_fun_mul hdr hdJ,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    nativeSpatial_r_deriv4 D hx.1]
  change nativeDivergence4 V X-
    (S.r_fn X*fderiv ℝ J X (V X)+J X*(S.r_fn X*(h X+fderiv ℝ Γ X (V X)/Γ X)))/(S.r_fn X*J X)=_
  unfold f
  field_simp [hx.2,hJ0 X hx.1,(collingFactor4_pos S g X).ne']
  ring

theorem nativeReferenceSpatial_divergence_bound4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<S.r₀/2→∀ j : Fin 4,
      |nativeWeightedVectorDivergence4 (nativeLogDensity4 S) (nativeReferenceSpatialDirection4 S g (basisVec4 j)) X|≤C := by
  choose f hf he using fun j : Fin 4=>nativeReferenceSpatial_divergence_extension4 D (basisVec4 j)
  have hbound (j : Fin 4):=nativeZeroTime_slice_compact_bound4 S (hf j).continuousOn
  choose C hC hb using hbound
  refine ⟨∑ j,C j,Finset.sum_nonneg fun j _=>hC j,fun X hx hr j=>?_⟩
  rw [he j X hx]
  exact (hb j X hx.1 hr).trans (Finset.single_le_sum (fun k _=>hC k) (Finset.mem_univ j))

lemma nativeReferenceTime_divergence_zero4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeWeightedVectorDivergence4 (nativeLogDensity4 S) (nativeReferenceBase4 S g Ω₁ Ω₂ 0) X=0 := by
  let ρ:=calR4 S g
  have hρ:ρ X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have hdρ: DifferentiableAt ℝ ρ X:=((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun z=>-(ρ z)⁻¹) X:=(hdρ.inv hρ).neg
  rw [nativeReferenceBase_zero4,nativeWeightedVectorDivergence_product4
    (((nativeLogDensity_smooth4 S).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp))
    hd ((stationaryTorusGen4_smooth5 Ω₁ Ω₂).differentiable (by simp) X) (nativeLogDensity_pos4 S hx).ne',
    fderiv_fun_neg,_root_.neg_apply,nativeInv_deriv_direction4 hdρ hρ,calR4_drift_zero5 D Ω₁ Ω₂ hx.1]
  unfold nativeWeightedVectorDivergence4
  rw [nativeLogDensity_torus_div_zero4 S Ω₁ Ω₂ hx,zero_div,mul_zero,mul_zero,neg_zero,zero_add]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
