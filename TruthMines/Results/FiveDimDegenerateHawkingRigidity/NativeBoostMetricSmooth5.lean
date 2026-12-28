/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostDeterminant5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeBoostMetricExtension5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>boostMetricExtensionPair5 S g A B x (basisVec5 i) (basisVec5 j)

lemma nativeBoostMetricExtensionPair_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (u v : Vec5) :
    ContDiffOn ℝ ∞ (fun x=>boostMetricExtensionPair5 S g A B x u v) S.collarDomain5 := by
  let V:=S.collarDomain5
  have hT (w : Vec5) : ContDiffOn ℝ ∞ (fun x=>boostTangent4 S x w) V := by
    unfold boostTangent4
    simp_rw [←tangentProj4CLM_apply]
    exact ((tangentProj4CLM_smooth S).comp contDiff_proj4.contDiffOn fun _ hx=>hx).clm_apply contDiffOn_const
  have hΓ:=contDiffOn_collingFactor5 D
  have hν := S.contDiffOn_gradR4.comp contDiff_proj4.contDiffOn (show MapsTo proj4 V S.U_shell from fun _ h=>h)
  have hdΓ := ((contDiffOn_collingFactor4 D).fderiv_of_isOpen S.isOpen_shell (by simp)).comp
    contDiff_proj4.contDiffOn (show MapsTo proj4 V S.U_shell from fun _ h=>h)
  have hN (w : Vec5) : ContDiffOn ℝ ∞ (fun x=>boostNormalCoeff5 S g x w) V :=
    (hΓ.mul (hν.inner ℝ contDiffOn_const)).add (hdΓ.clm_apply (hT w))
  have hM (w : Vec5) : ContDiffOn ℝ ∞ (fun x=>boostMixedCoeff5 B x w) V :=
    ContDiffOn.sum fun i _=>contDiffOn_const.mul (hBs i)
  have hV (w : Vec5) : ContDiffOn ℝ ∞ (fun x=>embed4_5 0 (boostTangent4 S x w)) V :=
    embedSection_smooth.comp_contDiffOn (hT w)
  have hγ : ContDiffOn ℝ ∞ (fun x=>bilinForm5 (g x)
      (embed4_5 0 (boostTangent4 S x u)) (embed4_5 0 (boostTangent4 S x v))) V := by
    unfold bilinForm5
    exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
      ((D.vacuum.smooth i j).mul ((proj5CLM i).contDiff.comp_contDiffOn (hV u))).mul
        ((proj5CLM j).contDiff.comp_contDiffOn (hV v))
  unfold boostMetricExtensionPair5
  exact (((contDiffOn_const.mul hAs).add (contDiffOn_const.mul ((hM v).add (hN v)))).add
    (contDiffOn_const.mul ((hM u).add (hN u)))).add hγ

lemma nativeBoostMetricExtension_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>nativeBoostMetricExtension5 S g A B x i j) S.collarDomain5 :=
  nativeBoostMetricExtensionPair_smooth5 D hAs hBs (basisVec5 i) (basisVec5 j)

lemma nativeBoostMetricExtension_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {x : Vec5} (hx : x∈S.collarDomain5) (hρ : calR5 S g x≠0) :
    nativeBoostMetricExtension5 S g A B x=
      (nativeBoostFrameMatrix5 S g x).transpose*g x*nativeBoostFrameMatrix5 S g x := by
  ext i j
  unfold nativeBoostMetricExtension5
  rw [←boostMetricExtensionPair5_eq D hA hB hx hρ]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,nativeBoostFrameMatrix_basis5]
  unfold bilinForm5
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring

/-- Smooth functions agreeing off the horizon agree on the horizon
as well. This uses the exact native radial product derivation. -/
lemma native_eq_of_eq_nonzero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {f F : Vec5→ℝ} (hf : ContDiffOn ℝ ∞ f S.collarDomain5)
    (hF : ContDiffOn ℝ ∞ F S.collarDomain5)
    (he : ∀ z∈S.collarDomain5,calR5 S g z≠0→f z=F z)
    {x : Vec5} (hx : x∈S.collarDomain5) : f x=F x := by
  by_cases hn : calR5 S g x≠0
  · exact he x hx hn
  · have hH : x∈S.horizonSet5 := by
      refine ⟨hx,?_⟩
      have he : calR5 S g x=0 := not_ne_iff.mp hn
      unfold calR5 calR4 at he
      exact (div_eq_zero_iff.mp he).resolve_right (collingFactor4_pos S g _).ne'
    have hzero : ∀ z∈S.collarDomain5,(0:ℝ)=calR5 S g z*(f z-F z) := by
      intro z hz
      by_cases h : calR5 S g z=0
      · rw [h,zero_mul]
      · rw [he z hz h,sub_self,mul_zero]
    have hD := radial_division_first_horizon5 D (hf.sub hF) (f:=fun _=>0) hzero hH
    have hDz : radialDeriv5 S (fun _=>0) x=0 := by
      unfold radialDeriv5; simp [pderiv5_const]
    rw [hDz,eq_comm,div_eq_zero_iff] at hD
    exact sub_eq_zero.mp (hD.resolve_right (collingFactor5_pos S g x).ne')

/-- The determinant identity extends to both polar axes and the
actual horizon. Hence the smooth boosted inverse is everywhere
nonsingular, with the correct volume density. -/
theorem nativeBoostMetricExtension_det5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    (nativeBoostMetricExtension5 S g A B x).det=(collingFactor5 S g x)^2*(g x).det := by
  apply native_eq_of_eq_nonzero5 D
    (Coordinate.smooth_det (nativeBoostMetricExtension_smooth5 D hAs hBs))
    (((contDiffOn_collingFactor5 D).pow 2).mul (Coordinate.smooth_det D.vacuum.smooth)) _ hx
  intro z hz hρ
  rw [nativeBoostMetricExtension_eq5 D hA hB hz hρ,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    nativeBoostFrame_det5 S g hz hρ]
  ring

lemma nativeBoostMetricExtensionInv_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>(nativeBoostMetricExtension5 S g A B x)⁻¹ i j) S.collarDomain5 := by
  apply Coordinate.smooth_inv (nativeBoostMetricExtension_smooth5 D hAs hBs)
  intro z hz
  rw [nativeBoostMetricExtension_det5 D hAs hBs hA hB hz]
  exact mul_ne_zero (pow_ne_zero _ (collingFactor5_pos S g z).ne') (D.vacuum.lorentzian z hz).det_neg.ne

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
