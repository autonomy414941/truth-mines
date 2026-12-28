/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostTensorBounds5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma paramPderiv_open_eq_slice5 {U : Set DilationParam5} (hU : IsOpen U)
    {F : DilationParam5→ℝ} (hF : ContDiffOn ℝ ∞ F U) {p : DilationParam5} (hp : p∈U) (i : Fin 5) :
    paramPderiv5 i F p=pderiv5 i (fun x=>F (p.1,x)) p.2 := by
  have hd := ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt (fun x : Vec5=>(p.1,x))
      ((0 : Vec5→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec5)) p.2 :=
    (hasFDerivAt_const (𝕜:=ℝ) (x:=p.2) (c:=p.1)).prodMk (hasFDerivAt_id p.2)
  have hc := hd.comp p.2 hs
  unfold paramPderiv5 pderiv5 Coordinate.partialAlong
  change (fderiv ℝ F p) (0,basisVec5 i)=(fderiv ℝ (F ∘ fun x=> (p.1,x)) p.2) (basisVec5 i)
  rw [hc.fderiv,ContinuousLinearMap.comp_apply]
  rfl

lemma nativeDilationReference_calR_ne5 {S : CompactT2HorizonShell3} (g : Sym2Field5)
    {x : Vec5} (hx : x∈nativeDilationReferenceSet5 S) : calR5 S g x≠0 := by
  unfold calR5 calR4
  rw [(nativeDilationReference_mem5 S hx).2.2]
  exact div_ne_zero (nativeReferenceRadius_pos5 S).ne' (collingFactor4_pos S g _).ne'

lemma nativeDilationBoostChangeMatrix_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : Fin 5) :
    ContDiffOn ℝ ∞ (fun p : DilationParam5=>nativeDilationBoostChangeMatrix5 S g p.1 p.2 a b)
      (nativeDilationBoostChangeNonsingDomain5 S g) :=
  ((proj5CLM a).contDiff.comp_contDiffOn (nativeDilationBoostChange_smooth5 D (basisVec5 b))).mono fun _ hp=>hp.1

lemma nativeDilationBoostChangeInv_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : Fin 5) :
    ContDiffOn ℝ ∞ (fun p : DilationParam5=>(nativeDilationBoostChangeMatrix5 S g p.1 p.2)⁻¹ a b)
      (nativeDilationBoostChangeNonsingDomain5 S g) :=
  Coordinate.smooth_inv (nativeDilationBoostChangeMatrix_smooth5 D) (fun _ hp=>hp.2) a b

/-- Reference derivatives of the actual inverse frame change are
uniformly bounded, including the limit of zero dilation scale. -/
theorem nativeDilationBoostChange_reference_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ ε C : ℝ,0<ε ∧ ε<1 ∧ 0≤C ∧ ∀ h∈Set.Icc (-ε) ε,∀ x∈nativeDilationReferenceSet5 S,
      (nativeDilationBoostChangeMatrix5 S g h x).det≠0 ∧
      (∀ i j,|nativeDilationBoostChangeMatrix5 S g h x i j|≤C ∧
        |(nativeDilationBoostChangeMatrix5 S g h x)⁻¹ i j|≤C) ∧
      ∀ a i j,|pderiv5 a (fun z=>(nativeDilationBoostChangeMatrix5 S g h z)⁻¹ i j) x|≤C := by
  obtain ⟨ε,C₀,hε,hε',hC₀,hQ⟩ := nativeDilationBoostChange_reference_uniform5 D
  let K:=nativeDilationReferenceSet5 S
  let U:=nativeDilationBoostChangeNonsingDomain5 S g
  let P:=Set.Icc (-ε) ε×ˢ K
  have hP : IsCompact P := isCompact_Icc.prod (nativeDilationReference_compact5 S)
  have hU : IsOpen U := nativeDilationBoostChangeNonsingDomain_open5 D
  have hPU : P⊆U := fun p hp=>by
    have hx:=nativeDilationReference_mem5 S hp.2
    have hscale : p.1∈Set.Ioo (-1:ℝ) 1 := by
      exact ⟨(show -1 < -ε by linarith).trans_le hp.1.1,hp.1.2.trans_lt hε'⟩
    exact ⟨⟨⟨hscale,hx.1⟩,nativeDilationReference_calR_ne5 g hp.2⟩,(hQ p.1 hp.1 p.2 hp.2).1⟩
  let F:=fun p : DilationParam5=>(nativeDilationBoostChangeMatrix5 S g p.1 p.2)⁻¹
  have hs (a i j : Fin 5) : ContDiffOn ℝ ∞ (paramPderiv5 a (fun p=>F p i j)) U :=
    ((nativeDilationBoostChangeInv_smooth5 D i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hC (a : Fin 5×Fin 5×Fin 5) := hP.exists_bound_of_continuousOn
    ((hs a.1 a.2.1 a.2.2).continuousOn.mono hPU)
  choose C hC using hC
  let C':ℝ:=C₀+∑ a,|C a|
  refine ⟨ε,C',hε,hε',add_nonneg hC₀ (Finset.sum_nonneg fun _ _=>abs_nonneg _),fun h hh x hx=>?_⟩
  obtain ⟨hd,hb⟩ := hQ h hh x hx
  have hC₀' : C₀≤C' := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  refine ⟨hd,fun i j=>⟨(hb i j).1.trans hC₀',(hb i j).2.trans hC₀'⟩,fun a i j=>?_⟩
  have hp : (h,x)∈P := ⟨hh,hx⟩
  have he := hC (a,i,j) (h,x) hp
  change ‖paramPderiv5 a (fun p=>F p i j) (h,x)‖≤C (a,i,j) at he
  rw [Real.norm_eq_abs,paramPderiv_open_eq_slice5 hU (nativeDilationBoostChangeInv_smooth5 D i j) (hPU hp)] at he
  refine he.trans ((le_abs_self _).trans ?_)
  calc
    _ ≤ ∑ k,|C k| := Finset.single_le_sum (fun k _=>abs_nonneg (C k)) (Finset.mem_univ (a,i,j))
    _ ≤ C' := le_add_of_nonneg_left hC₀

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
