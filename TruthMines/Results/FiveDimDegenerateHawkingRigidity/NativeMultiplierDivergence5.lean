/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierMetricDerivative5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeWeightedVectorDivergence_congr4 {μ : Vec4→ℝ} {V W : Vec4→Vec4} {X : Vec4}
    (h : V=ᶠ[𝓝 X] W) :
    nativeWeightedVectorDivergence4 μ V X=nativeWeightedVectorDivergence4 μ W X := by
  unfold nativeWeightedVectorDivergence4 nativeDivergence4
  congr 1
  refine Finset.sum_congr rfl fun i _=>?_
  have he : (fun z=>(μ z • V z) i)=ᶠ[𝓝 X] fun z=>(μ z • W z) i := by
    filter_upwards [h] with y hy
    rw [hy]
  rw [he.fderiv_eq]

lemma nativeWeightedVectorDivergence_sum4 {ι : Type*} [Fintype ι]
    {μ : Vec4→ℝ} {V : ι→Vec4→Vec4} {X : Vec4}
    (hμ : DifferentiableAt ℝ μ X) (hV : ∀ i,DifferentiableAt ℝ (V i) X) :
    nativeWeightedVectorDivergence4 μ (fun z=>∑ i,V i z) X=
      ∑ i,nativeWeightedVectorDivergence4 μ (V i) X := by
  unfold nativeWeightedVectorDivergence4
  simp only [Finset.smul_sum]
  have hc (i : ι) (j : Fin 4) : DifferentiableAt ℝ (fun z=>(μ z • V i z) j) X :=
    (proj4CLM j).differentiableAt.comp X (hμ.smul (hV i))
  rw [nativeDivergence_sum4 hc,Finset.sum_div]

lemma nativeWeightedVectorDivergence_add4 {μ : Vec4→ℝ} {V W : Vec4→Vec4} {X : Vec4}
    (hμ : DifferentiableAt ℝ μ X) (hV : DifferentiableAt ℝ V X) (hW : DifferentiableAt ℝ W X) :
    nativeWeightedVectorDivergence4 μ (fun z=>V z+W z) X=
      nativeWeightedVectorDivergence4 μ V X+nativeWeightedVectorDivergence4 μ W X := by
  have hv (i : Fin 4) : DifferentiableAt ℝ (fun z=>(μ z • V z) i) X :=
    (proj4CLM i).differentiableAt.comp X (hμ.smul hV)
  have hw (i : Fin 4) : DifferentiableAt ℝ (fun z=>(μ z • W z) i) X :=
    (proj4CLM i).differentiableAt.comp X (hμ.smul hW)
  have he (i : Fin 4) : (fun z=>(μ z • (V z+W z)) i)=(fun z=>(μ z • V z) i+(μ z • W z) i) :=
    funext fun z=>by simp only [smul_add,PiLp.add_apply]
  unfold nativeWeightedVectorDivergence4 nativeDivergence4
  simp_rw [he,fderiv_fun_add (hv _) (hw _),_root_.add_apply,Finset.sum_add_distrib,add_div]

lemma nativeWeightedVectorDivergence_sub4 {μ : Vec4→ℝ} {V W : Vec4→Vec4} {X : Vec4}
    (hμ : DifferentiableAt ℝ μ X) (hV : DifferentiableAt ℝ V X) (hW : DifferentiableAt ℝ W X) :
    nativeWeightedVectorDivergence4 μ (fun z=>V z-W z) X=
      nativeWeightedVectorDivergence4 μ V X-nativeWeightedVectorDivergence4 μ W X := by
  have hv (i : Fin 4) : DifferentiableAt ℝ (fun z=>(μ z • V z) i) X :=
    (proj4CLM i).differentiableAt.comp X (hμ.smul hV)
  have hw (i : Fin 4) : DifferentiableAt ℝ (fun z=>(μ z • W z) i) X :=
    (proj4CLM i).differentiableAt.comp X (hμ.smul hW)
  have he (i : Fin 4) : (fun z=>(μ z • (V z-W z)) i)=(fun z=>(μ z • V z) i-(μ z • W z) i) :=
    funext fun z=>by simp only [smul_sub,PiLp.sub_apply]
  unfold nativeWeightedVectorDivergence4 nativeDivergence4
  simp_rw [he,fderiv_fun_sub (hv _) (hw _),_root_.sub_apply,Finset.sum_sub_distrib,sub_div]

/-- Divergence of the actual multiplier with respect to the invariant
logarithmic physical shell reference measure. The leading radial and
two torus derivatives have zero divergence exactly. -/
theorem nativeMultiplier_divergence4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂
    let c:=nativeMultiplierCoefficient4 S H
    let E:=nativeMultiplierCoefficientError4 S g H
    let W:=nativeBundleMultiplierBase4 V c
    let μ:=nativeLogDensity4 S
    nativeWeightedVectorDivergence4 μ W X=
      -(calR4 S g X)⁻¹*(nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X) *ᵥ
        (fun j=>nativeReferenceNormal4 S j X)) 0+
      ∑ j : Fin 4,(fderiv ℝ (E j.succ) X (V j.succ X)+E j.succ X*nativeWeightedVectorDivergence4 μ (V j.succ) X) := by
  intro V c E W μ
  let p:= (collingPosConst5 S g)⁻¹
  let T:=calibratedDrift4 S g
  let L:=nativeEulerRadial4 S
  have hU:=S.isOpen_shell.mem_nhds hx.1
  have hp:= (nativeSignedShell_open4 S).mem_nhds hx
  have hdμ : DifferentiableAt ℝ μ X:=((nativeLogDensity_smooth4 S).contDiffAt hp).differentiableAt (by simp)
  have hμ0 : μ X≠0:=(nativeLogDensity_pos4 S hx).ne'
  have hdV (j : Fin 5) : DifferentiableAt ℝ (V j) X:=((nativeReferenceBase_smooth4 D j).contDiffAt hp).differentiableAt (by simp)
  have hdL : DifferentiableAt ℝ L X:=((S.smooth_r.smul S.contDiffOn_gradR4).contDiffAt hU).differentiableAt (by simp)
  have hdT : DifferentiableAt ℝ T X:=(calibratedDrift_smooth5 S g).differentiable (by simp) X
  have hc (j : Fin 5) : DifferentiableAt ℝ (c j) X:=((nativeMultiplierCoefficient_smooth4 hH j).contDiffAt hU).differentiableAt (by simp)
  have hE (j : Fin 5) : DifferentiableAt ℝ (E j) X:=((nativeMultiplierCoefficientError_smooth4 (g:=g) hH j).contDiffAt hU).differentiableAt (by simp)
  have he : W=ᶠ[𝓝 X] fun y=>L y+c 0 y • V 0 y-p • T y+∑ j : Fin 4,E j.succ y • V j.succ y := by
    filter_upwards [hU] with y hy
    exact nativeMultiplierBase_decompose4 D H hy
  rw [nativeWeightedVectorDivergence_congr4 he]
  have hcV : DifferentiableAt ℝ (fun y=>c 0 y • V 0 y) X:=(hc 0).smul (hdV 0)
  have hpT : DifferentiableAt ℝ (fun y=>p • T y) X:=hdT.const_smul p
  have hEV : ∀ j : Fin 4,DifferentiableAt ℝ (fun y=>E j.succ y • V j.succ y) X:=
    fun j=>(hE j.succ).smul (hdV j.succ)
  have hLC : DifferentiableAt ℝ (fun y=>L y+c 0 y • V 0 y) X:=hdL.fun_add hcV
  have hLCT : DifferentiableAt ℝ (fun y=>L y+c 0 y • V 0 y-p • T y) X:=hLC.fun_sub hpT
  rw [nativeWeightedVectorDivergence_add4 hdμ hLCT (DifferentiableAt.fun_sum fun j _=>hEV j),
    nativeWeightedVectorDivergence_sub4 hdμ hLC hpT,
    nativeWeightedVectorDivergence_add4 hdμ hdL hcV,
    nativeWeightedVectorDivergence_product4 hdμ (hc 0) (hdV 0) hμ0,
    nativeWeightedVectorDivergence_product4 hdμ (differentiableAt_const p) hdT hμ0,
    nativeWeightedVectorDivergence_sum4 hdμ hEV]
  simp_rw [nativeWeightedVectorDivergence_product4 hdμ (hE _) (hdV _) hμ0]
  rw [show nativeWeightedVectorDivergence4 μ L X=0 from by unfold nativeWeightedVectorDivergence4; rw [nativeLogDensity_radial_div_zero4 S hx,zero_div],
    show nativeWeightedVectorDivergence4 μ T X=0 from by unfold T calibratedDrift4 nativeWeightedVectorDivergence4; rw [nativeLogDensity_torus_div_zero4 _ _ _ hx,zero_div],
    show nativeWeightedVectorDivergence4 μ (V 0) X=0 from nativeReferenceTime_divergence_zero4 D hx]
  simp only [(hasFDerivAt_const p X).fderiv,_root_.zero_apply,mul_zero,zero_add,add_zero,sub_zero]
  congr 1
  rw [show V 0=nativeReferenceBase4 S g Ω₁ Ω₂ 0 from rfl,nativeReferenceBase_zero4,map_smul,smul_eq_mul]
  have h:=nativeMultiplierCoefficient_torus_deriv4 hH Ω₁ Ω₂ hx.1 0
  change fderiv ℝ (c 0) X (stationaryTorusGen4 Ω₁ Ω₂ X)=
    (nativeRotationGenerator5 Ω₁ Ω₂ *ᵥ (fun j=>c j X)) 0+
    (nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X) *ᵥ
      (fun j=>nativeReferenceNormal4 S j X)) 0 at h
  have hzero : (nativeRotationGenerator5 Ω₁ Ω₂ *ᵥ (fun j=>c j X)) 0=0 := by
    simp only [Matrix.mulVec,dotProduct,nativeRotationGenerator_zero_row5,zero_mul,Finset.sum_const_zero]
  rw [hzero,zero_add] at h
  rw [h]

def nativeMultiplierRadial4 (S : CompactT2HorizonShell3) (H : Sym2Field5) (X : Vec4) : ℝ :=
  ∑ j : Fin 5,nativeMultiplierCoefficient4 S H j X*nativeReferenceNormal4 S j X

lemma nativeMultiplierRadial_smooth4 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) :
    ContDiffOn ℝ ∞ (nativeMultiplierRadial4 S H) S.U_shell :=
  ContDiffOn.sum fun j _=>(nativeMultiplierCoefficient_smooth4 hH j).mul (nativeReferenceNormal_smooth4 S j)

lemma nativeMultiplierRadial_torus_deriv4
    {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ)
    {X : Vec4} (hx : X∈S.U_shell) :
    fderiv ℝ (nativeMultiplierRadial4 S H) X (stationaryTorusGen4 a b X)=
      ∑ j : Fin 5,(nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X) *ᵥ
        (fun l=>nativeReferenceNormal4 S l X)) j*nativeReferenceNormal4 S j X := by
  let c:=nativeMultiplierCoefficient4 S H
  let n:=fun i=>nativeReferenceNormal4 S i X
  let J:=nativeRotationGenerator5 a b
  let L:=nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X)
  have hc (j : Fin 5) : DifferentiableAt ℝ (c j) X := ((nativeMultiplierCoefficient_smooth4 hH j).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hn (j : Fin 5) := ((nativeReferenceNormal_smooth4 S j).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  unfold nativeMultiplierRadial4
  rw [fderiv_fun_sum (A:=fun j z=>c j z*nativeReferenceNormal4 S j z)
    (fun j _=>(hc j).fun_mul (hn j)),_root_.sum_apply]
  have he (j : Fin 5) :
      fderiv ℝ (fun z=>c j z*nativeReferenceNormal4 S j z) X (stationaryTorusGen4 a b X)=
      (J *ᵥ n) j*c j X+((J *ᵥ (fun i=>c i X)) j+(L *ᵥ n) j)*n j := by
    rw [fderiv_fun_mul (hc j) (hn j),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      nativeReferenceNormal_torus_deriv4 S a b hx]
    have h:=nativeMultiplierCoefficient_torus_deriv4 hH a b hx j
    change fderiv ℝ (c j) X (stationaryTorusGen4 a b X)=
      (J *ᵥ (fun i=>c i X)) j+(L *ᵥ n) j at h
    rw [h]
    change c j X*(J *ᵥ n) j+n j*((J *ᵥ (fun i=>c i X)) j+(L *ᵥ n) j)=_
    ring
  simp only [he,add_mul,Finset.sum_add_distrib]
  have hrot : (∑ j : Fin 5,(J *ᵥ n) j*c j X)=-(∑ j : Fin 5,(J *ᵥ (fun i=>c i X)) j*n j) := by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,←Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>?_
    have h:=congrFun (congrFun (nativeRotationGenerator_skew5 a b) j) i
    change J i j= -J j i at h
    rw [h]
    ring
  rw [hrot]
  change _=∑ j : Fin 5,(L *ᵥ n) j*n j
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

