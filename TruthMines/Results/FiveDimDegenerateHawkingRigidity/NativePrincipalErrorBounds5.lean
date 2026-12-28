/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePrincipalError5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeLieContravariant_scalar5 {U : Set Vec5} (hu : IsOpen U) (Z : VecField5)
    {f : Vec5→ℝ} {H : Sym2Field5}
    (hf : ContDiffOn ℝ ∞ f U) (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) U)
    {x : Vec5} (hx : x∈U) :
    nativeLieContravariantMatrix5 Z (fun z=>f z • H z) x=
      (fderiv ℝ f x (Z x)) • H x+f x • nativeLieContravariantMatrix5 Z H x := by
  have hd : nativeDirectionalMatrix5 Z (fun z=>f z • H z) x=
      (fderiv ℝ f x (Z x)) • H x+f x • nativeDirectionalMatrix5 Z H x := by
    ext i j
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,nativeDirectionalMatrix_apply5,
      nativeDirectionalMatrix_apply5]
    have hf' := (hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    have hh := ((hH i j).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun z=>f z*H z i j) x (Z x)=
      fderiv ℝ f x (Z x)*H x i j+f x*fderiv ℝ (fun z=>H z i j) x (Z x)
    rw [fderiv_fun_mul hf' hh,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  unfold nativeLieContravariantMatrix5
  rw [hd,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_sub]
  abel

lemma collingFactor4_drift_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ (collingFactor4 S g) X (stationaryTorusGen4 a b X)=0 := by
  have hf : DifferentiableAt ℝ (collingFactor4 S g) (rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) X) := by
    simp only [zero_mul,rotT2_4_zero]
    exact ((contDiffOn_collingFactor4 D).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have hh := hf.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotT2_4_at_zero a b X)
  have h : HasDerivAt (fun t : ℝ=>collingFactor4 S g (rotT2_4 (t*a) (t*b) X))
      (fderiv ℝ (collingFactor4 S g) X (stationaryTorusGen4 a b X)) 0 := by
    change HasDerivAt (fun t : ℝ=>collingFactor4 S g (rotT2_4 (t*a) (t*b) X)) _ 0 at hh
    simpa only [zero_mul,rotT2_4_zero] using hh
  have he : (fun t : ℝ=>collingFactor4 S g (rotT2_4 (t*a) (t*b) X))=(fun _=>collingFactor4 S g X) :=
    funext fun t=>collingFactor4_rotation5 S g (t*a) (t*b) hX
  rw [he] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

lemma collingFactor5_drift_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ (collingFactor5 S g) x (nativeTorusVector5 a b x)=0 := by
  have hP : proj4=(spatialProj45CLM : Vec5→Vec4) := funext fun z=>(spatialProj45CLM_apply z).symm
  have hf : DifferentiableAt ℝ (collingFactor4 S g) (proj4 x) :=
    ((contDiffOn_collingFactor4 D).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (collingFactor4 S g ∘ proj4) x (nativeTorusVector5 a b x)=0
  rw [hP]
  rw [hP] at hf
  rw [fderiv_comp x hf spatialProj45CLM.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,nativeTorusVector_eq5,show spatialProj45CLM (embed4_5 0 (stationaryTorusGen4 a b (proj4 x))) = proj4 (embed4_5 0 (stationaryTorusGen4 a b (proj4 x))) from spatialProj45CLM_apply _,proj4_embed4_5]
  simpa only [spatialProj45CLM_apply] using collingFactor4_drift_zero5 D a b hx

def nativeNormalizedPrincipal5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (collingFactor5 S g x/collingPosConst5 S g) • (nativeBoostMetricExtension5 S g A B x)⁻¹

lemma nativeNormalizedPrincipal_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeNormalizedPrincipal5 S g A B z i j) S.collarDomain5 :=
  ((contDiffOn_collingFactor5 D).div_const _).mul
    (nativeBoostMetricExtensionInv_smooth5 D hAs hBs hA hB i j)

lemma nativeNormalizedPrincipal_torus_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂)
        (nativeNormalizedPrincipal5 S g A B) z i j) := by
  let f:=fun z=>collingFactor5 S g z/collingPosConst5 S g
  let H:=fun z=>(nativeBoostMetricExtension5 S g A B z)⁻¹
  have hf : ContDiffOn ℝ ∞ f S.collarDomain5 := (contDiffOn_collingFactor5 D).div_const _
  have hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5 :=
    nativeBoostMetricExtensionInv_smooth5 D hAs hBs hA hB
  have hF := (nativeBoostInverse_torusLie_flat5 D hAs hBs hA hB i j).mul_left S.isOpen_collarDomain5
    (fun _ h=>h.1) hf
  apply hF.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro z hz
  have h := nativeLieContravariant_scalar5 S.isOpen_collarDomain5
    (nativeTorusVector5 Ω₁ Ω₂) hf hH hz
  have hd : fderiv ℝ f z (nativeTorusVector5 Ω₁ Ω₂ z)=0 := by
    unfold f
    have hΓ := ((contDiffOn_collingFactor5 D).contDiffAt (S.isOpen_collarDomain5.mem_nhds hz)).differentiableAt (by simp)
    have he := hΓ.hasFDerivAt.mul_const (collingPosConst5 S g)⁻¹
    have hEq : (fun z=>collingFactor5 S g z*(collingPosConst5 S g)⁻¹)=
        fun z=>collingFactor5 S g z/collingPosConst5 S g := funext fun _=> (div_eq_mul_inv _ _).symm
    rw [hEq] at he
    rw [he.fderiv,_root_.smul_apply,collingFactor5_drift_zero5 D Ω₁ Ω₂ hz,smul_zero]
  rw [hd,zero_smul,zero_add] at h
  exact (congrFun (congrFun h i) j).symm

/-- Quantitative small coefficient and first derivative errors, and
arbitrary-order vanishing of the singular torus Lie derivative, in
actual signed radial coordinates. No estimate of a variable-coefficient
commutator is assumed. -/
theorem nativePrincipalError_uniform5
    {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    (a b c d : ℝ)
    (hF : ∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H z i j))
    (m : ℕ) :
    ∃ C≥0,∀ x∈S.subcollarSet5 (S.r₀/2),x 0=0→∀ i j,
      let E:=nativePrincipalError5 S H
      |E x i j|≤C*|S.r_fn (proj4 x)| ∧
      |S.r_fn (proj4 x)*radialDeriv5 S (fun z=>E z i j) x|≤C*|S.r_fn (proj4 x)| ∧
      |nativeLieContravariantMatrix5 (nativeTorusVector5 c d) E x i j|≤C*|S.r_fn (proj4 x)| ∧
      |nativeLieContravariantMatrix5 (nativeTorusVector5 a b) E x i j|≤C*|S.r_fn (proj4 x)|^m := by
  let E:=nativePrincipalError5 S H
  have hE := nativePrincipalError_smooth5 hH
  have h1 (p : Fin 5×Fin 5) := nativeZeroTime_horizon_vanish_bound5 S (hE p.1 p.2) (fun x hx=>by
    have he := congrFun (congrFun (nativePrincipalError_horizon5 S H hx) p.1) p.2
    exact he)
  have h2 (p : Fin 5×Fin 5) := nativeZeroTime_compact_bound5 S
    ((contDiffOn_radialDeriv5 S (hE p.1 p.2)).continuousOn)
  have h3 (p : Fin 5×Fin 5) := nativeZeroTime_horizon_vanish_bound5 S
    (nativeLieContravariant_smooth5 hE c d p.1 p.2) (fun x hx=>by
      have h := nativePrincipalError_lie5 hH c d hx.1
      rw [nativeSectionProjection_horizon_eq5 S hx,sub_self] at h
      exact congrFun (congrFun h p.1) p.2)
  have h4 (p : Fin 5×Fin 5) := nativeZeroTime_flat_bound5 S (nativePrincipalError_lie_flat5 hH a b hF p.1 p.2) m
  choose C₁ hC₁ h1 using h1
  choose C₂ hC₂ h2 using h2
  choose C₃ hC₃ h3 using h3
  choose C₄ hC₄ h4 using h4
  let C:=∑ p : Fin 5×Fin 5,(C₁ p+C₂ p+C₃ p+C₄ p)
  have hsum (p : Fin 5×Fin 5) : C₁ p+C₂ p+C₃ p+C₄ p≤C :=
    Finset.single_le_sum (f:=fun q : Fin 5×Fin 5=>C₁ q+C₂ q+C₃ q+C₄ q) (fun q _=>by linarith [hC₁ q,hC₂ q,hC₃ q,hC₄ q]) (Finset.mem_univ p)
  refine ⟨C,Finset.sum_nonneg (fun p _=>by linarith [hC₁ p,hC₂ p,hC₃ p,hC₄ p]),fun x hx ht i j=>?_⟩
  have h := hsum (i,j)
  have h₁ : C₁ (i,j)≤C := by linarith [hC₂ (i,j),hC₃ (i,j),hC₄ (i,j)]
  have h₂ : C₂ (i,j)≤C := by linarith [hC₁ (i,j),hC₃ (i,j),hC₄ (i,j)]
  have h₃ : C₃ (i,j)≤C := by linarith [hC₁ (i,j),hC₂ (i,j),hC₄ (i,j)]
  have h₄ : C₄ (i,j)≤C := by linarith [hC₁ (i,j),hC₂ (i,j),hC₃ (i,j)]
  refine ⟨(h1 (i,j) x hx ht).trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)),?_,
    (h3 (i,j) x hx ht).trans (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)),
    (h4 (i,j) x hx ht).trans (mul_le_mul_of_nonneg_right h₄ (pow_nonneg (abs_nonneg _) _))⟩
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((h2 (i,j) x hx ht).trans h₂) (abs_nonneg _)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
