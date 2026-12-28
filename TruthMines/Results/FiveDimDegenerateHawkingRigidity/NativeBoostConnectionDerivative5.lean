/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceConnectionDeriv5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostDeterminant5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeBoostConnection_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i k j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeBoostConnection5 S g z i k j) (nativeNonzeroCalibratedDomain5 S g) := by
  let U:=nativeNonzeroCalibratedDomain5 S g
  let B:=nativeBoostFrameMatrix5 S g
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hB:=nativeBoostMatrix_smooth5 D
  have hdB (z : Vec5) (hz : z∈U) : (B z).det≠0 := by
    change (nativeBoostFrameMatrix5 S g z).det≠0
    rw [nativeBoostFrame_det5 S g hz.1 hz.2]
    exact (collingFactor5_pos S g z).ne'
  have hI:=Coordinate.smooth_inv hB hdB
  have hg (i j : Fin 5) := (D.vacuum.smooth i j).mono (show U⊆S.collarDomain5 from fun _ hz=>hz.1)
  have hdg (z : Vec5) (hz : z∈U) := (D.vacuum.lorentzian z hz.1).det_neg.ne
  have hC (a k j : Fin 5) : ContDiffOn ℝ ∞ (fun z=>nativeFrameCovDeriv5 g B z a k j) U :=
    (contDiffOn_pderiv5_of_isOpen hu (hB k j) a).add
      (ContDiffOn.sum fun s _=>(Coordinate.smooth_christoffel basisVec5 hu hg hdg k a s).mul (hB s j))
  unfold nativeBoostConnection5
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact ContDiffOn.sum fun a _=>(hI k a).mul (ContDiffOn.sum fun b _=>(hB b i).mul (hC b a j))

lemma frameDirectional_fderiv5 (B : Sym2Field5) (f : Vec5→ℝ) (x : Vec5) (i : Fin 5) :
    frameDirectional5 B f x i=
      fderiv ℝ f x ((WithLp.equiv 2 (Fin 5→ℝ)).symm (fun a=>B x a i)) := by
  conv_rhs=>rw [vec5_eq_sum_proj_basis ((WithLp.equiv 2 (Fin 5→ℝ)).symm (fun a=>B x a i)),map_sum]
  simp only [map_smul,smul_eq_mul,frameDirectional5,pderiv5,Coordinate.partialAlong]
  rfl

/-- Derivatives of the actual moving connection along any boosted
direction can be computed in the nonsingular reference chart,
without differentiating a singular frame coefficient in isolation. -/
lemma nativeBoostConnectionDirectional_reference5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {h : ℝ} (hh : |h|<1) (hn : h≠0)
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) (i j k l : Fin 5) :
    let F:=nativeBoostDilation5 S h
    let P:=fun z=>(nativeDilationBoostChangeMatrix5 S g h z)⁻¹
    frameDirectional5 (nativeBoostFrameMatrix5 S g)
      (fun z=>nativeBoostConnection5 S g z j k l) (F x) i=
      frameDirectional5 P (fun z=>nativeReferenceConnection5 S g h z j k l) x i := by
  intro F P
  let U:=nativeNonzeroCalibratedDomain5 S g
  let omegaField:=fun z=>nativeBoostConnection5 S g z j k l
  let q:=fun z=>nativeReferenceConnection5 S g h z j k l
  let B:=nativeBoostFrameMatrix5 S g
  let J:=jacobianMat5 F x
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hy : F x∈U := nativeDilationChange_maps_nonzero5 S g hh.le hn hx
  have homegaField : DifferentiableAt ℝ omegaField (F x) :=
    ((nativeBoostConnection_smooth5 D j k l).contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F x :=
    ((nativeBoostDilation5_smooth S h).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
  have he : q=ᶠ[𝓝 x] omegaField ∘ F := by
    filter_upwards [hu.mem_nhds hx] with z hz
    exact congrFun (congrFun (nativeReferenceConnection_eq5 D hh hn hz j) k) l
  have hJ : J*P x=B (F x) := by
    change jacobianMat5 F x*(nativeDilationBoostChangeMatrix5 S g h x)⁻¹=B (F x)
    rw [nativeDilationChange_matrix_identity5 S g hh.le hn hx.1 hx.2,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (nativeDilationChange_det_nonzero5 S g hh.le hn hx)),Matrix.mul_one]
  let v:Vec5:=(WithLp.equiv 2 (Fin 5→ℝ)).symm (fun a=>P x a i)
  let w:Vec5:=(WithLp.equiv 2 (Fin 5→ℝ)).symm (fun a=>B (F x) a i)
  have hv : fderiv ℝ F x v=w := by
    ext a
    have he:=congrFun (jacobianMat5_mulVec_deriv hF v) a
    change (∑ s : Fin 5,J a s*P x s i)=(fderiv ℝ F x v) a at he
    change _=B (F x) a i
    rw [←he]
    exact congrFun (congrFun hJ a) i
  change frameDirectional5 B omegaField (F x) i=frameDirectional5 P q x i
  rw [frameDirectional_fderiv5,frameDirectional_fderiv5]
  change fderiv ℝ omegaField (F x) w=fderiv ℝ q x v
  rw [he.fderiv_eq,fderiv_comp x homegaField hF,ContinuousLinearMap.comp_apply,hv]

/-- A common uniform bound on every genuinely boosted first
derivative of the connection, on both sides of the horizon. The
bound follows from actual metric and frame jets at a fixed compact
reference shell. -/
theorem nativeBoost_uniform_connection_derivative5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C : ℝ,0<δ ∧ 0≤C ∧ ∀ y∈S.collarDomain5,y 0=0→
      0 < |S.r_fn (proj4 y)| → |S.r_fn (proj4 y)| ≤ δ →∀ i j k l,
        |frameDirectional5 (nativeBoostFrameMatrix5 S g) (fun z=>nativeBoostConnection5 S g z j k l) y i|≤C := by
  obtain ⟨ε,C,hε,hε',hC,hb⟩ := nativeReferenceConnectionC1_uniform5 D hAs hBs hA hB
  let δ:=ε*nativeDilationReferenceRadius5 S
  refine ⟨δ,5*C*C,mul_pos hε (nativeReferenceRadius_pos5 S),by positivity,fun y hy ht hr hδ i j k l=>?_⟩
  obtain ⟨x,hx,hn,he⟩ := nativeDilationReference_reaches5 S hy ht (abs_pos.mp hr)
  let h:=S.r_fn (proj4 y)/nativeDilationReferenceRadius5 S
  have hbound : |h|≤ε := by
    unfold h
    rw [abs_div,abs_of_pos (nativeReferenceRadius_pos5 S)]
    exact (div_le_iff₀ (nativeReferenceRadius_pos5 S)).mpr hδ
  have hX : x∈nativeNonzeroCalibratedDomain5 S g :=
    ⟨(nativeDilationReference_mem5 S hx).1,nativeDilationReference_calR_ne5 g hx⟩
  have hEq := nativeBoostConnectionDirectional_reference5 D (hbound.trans_lt hε') hn hX i j k l
  change frameDirectional5 (nativeBoostFrameMatrix5 S g) (fun z=>nativeBoostConnection5 S g z j k l)
    (nativeBoostDilation5 S h x) i=frameDirectional5 (fun z=>(nativeDilationBoostChangeMatrix5 S g h z)⁻¹)
      (fun z=>nativeReferenceConnection5 S g h z j k l) x i at hEq
  change nativeBoostDilation5 S h x=y at he
  rw [←he,hEq]
  obtain ⟨hP,hC1⟩ := hb h (abs_pos.mpr hn) hbound x hx
  unfold frameDirectional5
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ _ : Fin 5,C*C := Finset.sum_le_sum fun a _=>by
      rw [abs_mul]
      exact mul_le_mul (hP a i) ((hC1 j k l).deriv_le a) (abs_nonneg _) (by linarith)
    _ = _ := by simp [mul_assoc]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
