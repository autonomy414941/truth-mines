/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostConnection5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Exact connection transport formula in the true moving boost,
using the reference coordinate Levi-Civita connection and the
actual inverse-frame derivatives. -/
theorem nativeBoostConnection_reference_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {h : ℝ} (hh : |h|<1) (hn : h≠0)
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) (i : Fin 5) :
    let F:=nativeBoostDilation5 S h
    let G:=pullbackSym2_5 F g
    let Q:=nativeDilationBoostChangeMatrix5 S g h
    let P:=fun z=>(Q z)⁻¹
    nativeBoostConnection5 S g (F x) i=Q x*(∑ a : Fin 5,P x a i • nativeFrameCovDeriv5 G P x a) := by
  intro F G Q P
  let U:=nativeNonzeroCalibratedDomain5 S g
  let B:=nativeBoostFrameMatrix5 S g
  let J:=jacobianMat5 F x
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hf : ContDiffOn ℝ ∞ F U := (nativeBoostDilation5_smooth S h).mono fun _ hz=>hz.1
  have hm := nativeDilationChange_maps_nonzero5 S g hh.le hn
  have hg (i j : Fin 5) : ContDiffOn ℝ ∞ (fun z=>g z i j) U := (D.vacuum.smooth i j).mono fun _ hz=>hz.1
  have hs : ∀ z∈U,(g z).IsSymm := fun z hz=>(D.vacuum.lorentzian z hz.1).isSymm
  have hdG : ∀ z∈U,(g z).det≠0 := fun z hz=>(D.vacuum.lorentzian z hz.1).det_neg.ne
  have hdg : ∀ z∈U,(G z).det≠0 := fun z hz=>nativeBoostDilationMetric_det5 D.vacuum hh.le hn hz.1
  have hJ (z : Vec5) (hz : z∈U) : jacobianMat5 F z=B (F z)*Q z :=
    nativeDilationChange_matrix_identity5 S g hh.le hn hz.1 hz.2
  have hdQ (z : Vec5) (hz : z∈U) : (Q z).det≠0 := nativeDilationChange_det_nonzero5 S g hh.le hn hz
  have hEq (z : Vec5) (hz : z∈U) : jacobianMat5 F z*P z=B (F z) := by
    rw [hJ z hz,Matrix.mul_assoc]
    change B (F z)*(Q z*(Q z)⁻¹)=B (F z)
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdQ z hz)),Matrix.mul_one]
  have hdetB : (B (F x)).det≠0 := by
    have hD:=nativeBoostDilation5_jacobian_det S hh.le hn hx.1
    change (jacobianMat5 F x).det≠0 at hD
    rw [hJ x hx,Matrix.det_mul] at hD
    exact (mul_ne_zero_iff.mp hD).1
  have hInvB : (B (F x))⁻¹*J=Q x := by
    change (B (F x))⁻¹*jacobianMat5 F x=Q x
    rw [hJ x hx,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetB),Matrix.one_mul]
  have hC (a : Fin 5) : J*nativeFrameCovDeriv5 G P x a=
      ∑ p : Fin 5,J p a • nativeFrameCovDeriv5 g B (F x) p :=
    nativeFrameCovDeriv_transform5 hu hu hf hm hg hs hdg hdG
      (nativeDilationChangeInv_slice_smooth5 D hh hn) (nativeBoostMatrix_smooth5 D) hEq hx a
  have hsum : (∑ a : Fin 5,P x a i • (J*nativeFrameCovDeriv5 G P x a))=
      ∑ p : Fin 5,B (F x) p i • nativeFrameCovDeriv5 g B (F x) p := by
    simp_rw [hC]
    ext k j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _=>?_
    have h := congrFun (congrFun (hEq x hx) p) i
    change (∑ a : Fin 5,J p a*P x a i)=B (F x) p i at h
    rw [←h,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _=>by ring
  unfold nativeBoostConnection5
  change (B (F x))⁻¹*(∑ p : Fin 5,B (F x) p i • nativeFrameCovDeriv5 g B (F x) p)=_
  rw [←hsum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Matrix.mul_smul,Matrix.mul_smul,←Matrix.mul_assoc,hInvB]

lemma frameCovDeriv_reference_bound5
    {g : Sym2Field5} {P : Vec5→Matrix (Fin 5) (Fin 5) ℝ} {x : Vec5}
    {C D : ℝ} (hD : 0≤D)
    (hP : ∀ i j,|P x i j|≤C)
    (hdP : ∀ a i j,|pderiv5 a (fun z=>P z i j) x|≤C)
    (hg : ∀ k a s,|christoffel5 g x k a s|≤D)
    (a k j : Fin 5) :
    |nativeFrameCovDeriv5 g P x a k j|≤C+5*D*C := by
  change |pderiv5 a (fun z=>P z k j) x+∑ s,christoffel5 g x k a s*P x s j|≤_
  refine (abs_add_le _ _).trans (add_le_add (hdP a k j) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 5,D*C := Finset.sum_le_sum fun s _=>by
      rw [abs_mul]
      exact mul_le_mul (hg k a s) (hP s j) (abs_nonneg _) hD
    _ = _ := by simp [mul_assoc]

lemma matrix_reference_mul_bound5 {A B : Matrix (Fin 5) (Fin 5) ℝ} {C D : ℝ}
    (hC : 0≤C) (hA : ∀ i j,|A i j|≤C) (hB : ∀ i j,|B i j|≤D) (i j : Fin 5) :
    |(A*B) i j|≤5*C*D := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 5,C*D := Finset.sum_le_sum fun s _=>by
      rw [abs_mul]
      exact mul_le_mul (hA i s) (hB s j) (abs_nonneg _) hC
    _ = _ := by simp [mul_assoc]

/-- Uniform actual boost connection coefficients, throughout every
near-horizon zero-time point of both signs, without choosing or
assuming a parallel frame. -/
theorem nativeBoost_uniform_connection5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C : ℝ,0<δ ∧ 0≤C ∧ ∀ y∈S.collarDomain5,y 0=0→
      0 < |S.r_fn (proj4 y)| → |S.r_fn (proj4 y)| ≤ δ →
      ∀ i k j,|nativeBoostConnection5 S g y i k j|≤C := by
  let K:=nativeDilationReferenceSet5 S
  have hk:=nativeDilationReference_compact5 S
  have hKS (x : Vec5) (hx : x∈K) : x∈S.collarDomain5 ∧ x 0=0 :=
    ⟨(nativeDilationReference_mem5 S hx).1,(nativeDilationReference_mem5 S hx).2.1⟩
  obtain ⟨ε₁,C₁,hε₁,hε₁',hC₁,hq⟩ := nativeDilationBoostChange_reference_deriv5 D
  obtain ⟨ε₂,C₂,hε₂,_,hC₂,hcurv⟩ := nativeDilation_uniform_curvature5 D hAs hBs hA hB hk hKS
  let δ:=min ε₁ ε₂*nativeDilationReferenceRadius5 S
  let C:=5*C₁*(5*C₁*(C₁+5*C₂*C₁))
  refine ⟨δ,C,mul_pos (lt_min hε₁ hε₂) (nativeReferenceRadius_pos5 S),
    by dsimp [C]; positivity,fun y hy ht hr hδ i k j=>?_⟩
  obtain ⟨x,hx,hn,he⟩ := nativeDilationReference_reaches5 S hy ht (abs_pos.mp hr)
  let h:=S.r_fn (proj4 y)/nativeDilationReferenceRadius5 S
  have hn' : h≠0 := hn
  have hy' : nativeBoostDilation5 S h x=y := he
  have hbound : |h|≤min ε₁ ε₂ := by
    unfold h
    rw [abs_div,abs_of_pos (nativeReferenceRadius_pos5 S)]
    exact (div_le_iff₀ (nativeReferenceRadius_pos5 S)).mpr hδ
  have ha : |h|<1 := (hbound.trans (min_le_left _ _)).trans_lt hε₁'
  obtain ⟨_,hQ,hdQ⟩ := hq h (abs_le.mp (hbound.trans (min_le_left _ _))) x hx
  obtain ⟨_,hΓ,_,_,_⟩ := hcurv h (abs_pos.mpr hn') (hbound.trans (min_le_right _ _)) x hx
  let G:=pullbackSym2_5 (nativeBoostDilation5 S h) g
  let Q:=nativeDilationBoostChangeMatrix5 S g h
  let P:=fun z=>(Q z)⁻¹
  have hEq := nativeBoostConnection_reference_eq5 D ha hn'
    (show x∈nativeNonzeroCalibratedDomain5 S g from ⟨(hKS x hx).1,nativeDilationReference_calR_ne5 g hx⟩) i
  change nativeBoostConnection5 S g (nativeBoostDilation5 S h x) i=
    Q x*(∑ a : Fin 5,P x a i • nativeFrameCovDeriv5 G P x a) at hEq
  rw [hy'] at hEq
  rw [hEq]
  apply matrix_reference_mul_bound5 hC₁ (fun a b=>(hQ a b).1)
  intro a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 5,C₁*(C₁+5*C₂*C₁) := Finset.sum_le_sum fun s _=>by
      rw [abs_mul]
      exact mul_le_mul (hQ s i).2 (frameCovDeriv_reference_bound5 hC₂
        (fun a b=>(hQ a b).2) hdQ hΓ s a b) (abs_nonneg _) hC₁
    _ = _ := by simp [mul_assoc]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
