/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeTensorFrame5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ContDiff InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def nativeBoostFrameCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : Vec5→L[ℝ] Vec5 :=
  let X:=proj4 x
  let Γ:=collingFactor4 S g X
  let ρ:=calR4 S g X
  let T:Vec5→L[ℝ] Vec4:=(tangentProj4CLM S X).comp spatialProj45CLM
  let N:= (Γ*ρ) • nativeDilationNormalCLM5 S x+
    ρ • ((fderiv ℝ (collingFactor4 S g) X).comp T)
  (proj5CLM 0).smulRight (ρ⁻¹ • basisVec5 0)+
    embed04CLM.comp (T+N.smulRight (S.gradR4 X))

lemma nativeBoostFrameCLM_apply5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x w : Vec5) :
    nativeBoostFrameCLM5 S g x w=calibratedBoostVector5 S g x w := by
  unfold nativeBoostFrameCLM5 calibratedBoostVector5 calibratedBoostSpatial4
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,nativeDilationNormalCLM_apply5,tangentProj4CLM_apply,
    spatialProj45CLM_apply,embed04CLM_apply,smul_eq_mul]
  ext i; fin_cases i <;>
    simp [embed4_5,mkVec5,basisVec5,EuclideanSpace.single,proj5CLM,div_eq_mul_inv]

def nativeFrameMatrix5 (L : Vec5→L[ℝ] Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>L (basisVec5 j) i

lemma nativeFrameMatrix_mul5 (L M : Vec5→L[ℝ] Vec5) :
    nativeFrameMatrix5 (L.comp M)=nativeFrameMatrix5 L*nativeFrameMatrix5 M := by
  ext i j
  rw [Matrix.mul_apply]
  change (L (M (basisVec5 j))) i=∑ s,(L (basisVec5 s)) i*(M (basisVec5 j)) s
  conv_lhs=>rw [vec5_eq_sum_proj_basis (M (basisVec5 j)),map_sum]
  simp only [map_smul,piLp_sum_apply,PiLp.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun s _=>by rw [mul_comm]; rfl

def nativeBoostFrameMatrix5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ := nativeFrameMatrix5 (nativeBoostFrameCLM5 S g x)

lemma nativeBoostFrameMatrix_basis5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x : Vec5) (i j : Fin 5) :
    nativeBoostFrameMatrix5 S g x i j=calibratedBoostVector5 S g x (basisVec5 j) i := by
  unfold nativeBoostFrameMatrix5 nativeFrameMatrix5
  rw [nativeBoostFrameCLM_apply5]

lemma nativeDilationChange_matrix_identity5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {h : ℝ} (hh : |h|≤1) (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5)
    (hρ : calR5 S g x≠0) :
    jacobianMat5 (nativeBoostDilation5 S h) x=
      nativeBoostFrameMatrix5 S g (nativeBoostDilation5 S h x)*nativeDilationBoostChangeMatrix5 S g h x := by
  let y:=nativeBoostDilation5 S h x
  have hy:=nativeBoostDilation5_maps S hh hx
  have hρy : calR5 S g y≠0 := by
    change calR5 S g (nativeBoostDilation5 S h x)≠0
    rw [nativeBoostDilation5_calibrated_radius S g hh hx]
    exact mul_ne_zero hn hρ
  have hD : DifferentiableAt ℝ (nativeBoostDilation5 S h) x :=
    ((nativeBoostDilation5_smooth S h).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
  have hJ : jacobianMat5 (nativeBoostDilation5 S h) x=
      nativeFrameMatrix5 (fderiv ℝ (nativeBoostDilation5 S h) x) := by
    ext i j
    unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong nativeFrameMatrix5
    change fderiv ℝ ((proj5CLM i : Vec5→ℝ) ∘ nativeBoostDilation5 S h) x (basisVec5 j)=_
    rw [fderiv_comp x (proj5CLM i).differentiableAt hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
    rfl
  have hQ : nativeDilationBoostChangeMatrix5 S g h x=
      nativeFrameMatrix5 (nativeDilationBoostChangeCLM5 S g h x) := by
    ext i j
    unfold nativeDilationBoostChangeMatrix5 nativeFrameMatrix5
    rw [nativeDilationBoostChangeCLM_apply5]
  rw [hJ,hQ,nativeBoostFrameMatrix5,←nativeFrameMatrix_mul5]
  congr 1
  ext w i
  rw [ContinuousLinearMap.comp_apply,nativeBoostFrameCLM_apply5,nativeDilationBoostChangeCLM_apply5,
    ←nativeDilationBoostChange_eq5 S g hh hn hx]
  rw [(calibratedBoostVector5_isInverse S g hy hρy).2]

lemma frameTensor_reference_bound5 {n : ℕ} {B Q J : Matrix (Fin 5) (Fin 5) ℝ}
    {T U : Fin 5→(Fin n→Fin 5)→ℝ} {C D : ℝ}
    (hC : 0≤C)
    (hB : B.det≠0) (hQ : Q.det≠0) (hJ : J=B*Q)
    (he : vectorPush (fun a b=>J a b) T=lowerPull (fun a b=>J a b) U)
    (hq : ∀ i j,|Q i j|≤C ∧ |Q⁻¹ i j|≤C) (ht : ∀ k i,|T k i|≤D)
    (k : Fin 5) (i : Fin n→Fin 5) :
    |frameTensor B U k i|≤(5:ℝ)^(n+1)*C^(n+1)*D := by
  rw [frameTensor_transfer B Q J T U hB hQ hJ he]
  have hm := lowerPull_bound (κ:=Fin n) (D:=(Fintype.card (Fin 5):ℝ)*C*D) hC
    (J:=fun a b=>Q⁻¹ a b) (T:=vectorPush (fun a b=>Q a b) T)
    (fun a b=>(hq a b).2)
    (fun a j=>vectorPush_bound hC (fun a b=>(hq a b).1) ht a j) k i
  refine hm.trans_eq ?_
  simp [Fintype.card_fin,pow_succ,Nat.cast_pow]
  ring

/-- Uniform coordinate-free curvature bounds in the actual
calibrated boost frame, at every sufficiently small nonzero signed
radius, including both polar axes. -/
theorem nativeBoost_uniform_curvature5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C : ℝ,0<δ ∧ 0≤C ∧ ∀ y∈S.collarDomain5,y 0=0→
      0 < |S.r_fn (proj4 y)| → |S.r_fn (proj4 y)| ≤ δ →
      let M:=nativeBoostFrameMatrix5 S g y
      M.det≠0 ∧
      (∀ k i,|frameTensor M (nativeRiemannTensor5 g y) k i|≤C) ∧
      (∀ k i,|frameTensor M (nativeRiemannDerivTensor5 g y) k i|≤C) ∧
      (∀ k i,|frameTensor M (nativeRiemannDeriv2Tensor5 g y) k i|≤C) := by
  let K:=nativeDilationReferenceSet5 S
  have hk:=nativeDilationReference_compact5 S
  have hKS (x : Vec5) (hx : x∈K) : x∈S.collarDomain5 ∧ x 0=0 :=
    ⟨(nativeDilationReference_mem5 S hx).1,(nativeDilationReference_mem5 S hx).2.1⟩
  obtain ⟨ε₁,C₁,hε₁,hε₁',hC₁,hq⟩ := nativeDilationBoostChange_reference_uniform5 D
  obtain ⟨ε₂,C₂,hε₂,hε₂',hC₂,hcurv⟩ := nativeDilation_uniform_curvature5 D hAs hBs hA hB hk hKS
  let δ:=min ε₁ ε₂*nativeDilationReferenceRadius5 S
  let C:ℝ:=5^4*C₁^4*C₂+5^5*C₁^5*C₂+5^6*C₁^6*C₂
  refine ⟨δ,C,mul_pos (lt_min hε₁ hε₂) (nativeReferenceRadius_pos5 S),
    by dsimp [C]; positivity,fun y hy ht hr hδ=>?_⟩
  have hr' : S.r_fn (proj4 y)≠0 := abs_pos.mp hr
  obtain ⟨x,hx,hn,he⟩ := nativeDilationReference_reaches5 S hy ht hr'
  let h:=S.r_fn (proj4 y)/nativeDilationReferenceRadius5 S
  have hn' : h≠0 := hn
  have hy' : nativeBoostDilation5 S h x=y := he
  have hbound : |h|≤min ε₁ ε₂ := by
    unfold h
    rw [abs_div,abs_of_pos (nativeReferenceRadius_pos5 S)]
    exact (div_le_iff₀ (nativeReferenceRadius_pos5 S)).mpr hδ
  have ha : |h|≤1 := (hbound.trans (min_le_left _ _)).trans hε₁'.le
  have hb : h∈Set.Icc (-ε₁) ε₁ := abs_le.mp (hbound.trans (min_le_left _ _))
  obtain ⟨hdQ,hQ⟩ := hq h hb x hx
  obtain ⟨_,_,hR,hdR,hddR⟩ := hcurv h (abs_pos.mpr hn') (hbound.trans (min_le_right _ _)) x hx
  let J:=jacobianMat5 (nativeBoostDilation5 S h) x
  let Q:=nativeDilationBoostChangeMatrix5 S g h x
  let M:=nativeBoostFrameMatrix5 S g y
  let G:=pullbackSym2_5 (nativeBoostDilation5 S h) g
  have hxU := (hKS x hx).1
  have hρ : calR5 S g x≠0 := by
    unfold calR5 calR4
    rw [(nativeDilationReference_mem5 S hx).2.2]
    exact div_ne_zero (nativeReferenceRadius_pos5 S).ne' (collingFactor4_pos S g _).ne'
  have hJ : J=M*Q := by
    have hj:=nativeDilationChange_matrix_identity5 S g ha hn' hxU hρ
    rw [hy'] at hj
    exact hj
  have hdM : M.det≠0 := by
    have hj:=nativeBoostDilation5_jacobian_det S ha hn' hxU
    change J.det≠0 at hj
    rw [hJ,Matrix.det_mul] at hj
    exact (mul_ne_zero_iff.mp hj).1
  obtain ⟨hI₀,hI₁,hI₂⟩ := nativeDilation_curvature_intertwines5 D.vacuum ha hn' hxU
  rw [hy'] at hI₀ hI₁ hI₂
  have hv₀ : vectorPush (fun a b=>J a b) (nativeRiemannTensor5 G x)=
      lowerPull (fun a b=>J a b) (nativeRiemannTensor5 g y) := funext fun k=>funext (hI₀ k)
  have hv₁ : vectorPush (fun a b=>J a b) (nativeRiemannDerivTensor5 G x)=
      lowerPull (fun a b=>J a b) (nativeRiemannDerivTensor5 g y) := funext fun k=>funext (hI₁ k)
  have hv₂ : vectorPush (fun a b=>J a b) (nativeRiemannDeriv2Tensor5 G x)=
      lowerPull (fun a b=>J a b) (nativeRiemannDeriv2Tensor5 g y) := funext fun k=>funext (hI₂ k)
  refine ⟨hdM,fun k i=>?_,fun k i=>?_,fun k i=>?_⟩
  · have h:=frameTensor_reference_bound5 hC₁ hdM hdQ hJ hv₀ hQ
      (fun k i=>hR k (i 0) (i 1) (i 2)) k i
    exact h.trans (by dsimp [C]; nlinarith [show 0≤(5:ℝ)^4*C₁^4*C₂ by positivity,show 0≤(5:ℝ)^5*C₁^5*C₂ by positivity,show 0≤(5:ℝ)^6*C₁^6*C₂ by positivity])
  · have h:=frameTensor_reference_bound5 hC₁ hdM hdQ hJ hv₁ hQ
      (fun k i=>hdR (i 0) k (i 1) (i 2) (i 3)) k i
    exact h.trans (by dsimp [C]; nlinarith [show 0≤(5:ℝ)^4*C₁^4*C₂ by positivity,show 0≤(5:ℝ)^5*C₁^5*C₂ by positivity,show 0≤(5:ℝ)^6*C₁^6*C₂ by positivity])
  · have h:=frameTensor_reference_bound5 hC₁ hdM hdQ hJ hv₂ hQ
      (fun k i=>hddR (i 0) (i 1) k (i 2) (i 3) (i 4)) k i
    exact h.trans (by dsimp [C]; nlinarith [show 0≤(5:ℝ)^4*C₁^4*C₂ by positivity,show 0≤(5:ℝ)^5*C₁^5*C₂ by positivity,show 0≤(5:ℝ)^6*C₁^6*C₂ by positivity])

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
