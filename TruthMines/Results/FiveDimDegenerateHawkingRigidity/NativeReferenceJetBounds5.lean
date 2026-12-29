/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostConnectionBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma iterParamPderiv_open_smooth5 {U : Set DilationParam5} (hu : IsOpen U)
    {F : DilationParam5→ℝ} (hF : ContDiffOn ℝ ∞ F U) (L : List (Fin 5)) :
    ContDiffOn ℝ ∞ (iterParamPderiv5 L F) U := by
  induction L with
  | nil => exact hF
  | cons a L ih =>
    exact (ih.fderiv_of_isOpen hu (by simp)).clm_apply contDiffOn_const

lemma iterParamPderiv_open_slice5 {U : Set DilationParam5} (hu : IsOpen U)
    {F : DilationParam5→ℝ} (hF : ContDiffOn ℝ ∞ F U) (L : List (Fin 5))
    {p : DilationParam5} (hp : p∈U) :
    iterParamPderiv5 L F p=iterPderiv5 L (fun x=>F (p.1,x)) p.2 := by
  induction L generalizing p with
  | nil => rfl
  | cons a L ih =>
    change paramPderiv5 a (iterParamPderiv5 L F) p=
      pderiv5 a (iterPderiv5 L (fun x=>F (p.1,x))) p.2
    rw [paramPderiv_open_eq_slice5 hu (iterParamPderiv_open_smooth5 hu hF L) hp]
    apply pderiv5_congr_nhds _ a
    have hU : IsOpen ((fun x : Vec5=>(p.1,x)) ⁻¹' U) :=
      hu.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hU.mem_nhds (show p.2∈((fun x : Vec5=>(p.1,x)) ⁻¹' U) from hp)] with x hx
    exact ih (p:=(p.1,x)) hx

lemma nativeFiniteParamJetBound5 {U K : Set DilationParam5} (hu : IsOpen U)
    (hK : IsCompact K) (hKU : K⊆U) {ι : Type*} [Fintype ι]
    {F : ι→DilationParam5→ℝ} (hF : ∀ i,ContDiffOn ℝ ∞ (F i) U) (L : ι→List (Fin 5)) :
    ∃ C≥0,∀ p∈K,∀ i,|iterPderiv5 (L i) (fun x=>F i (p.1,x)) p.2|≤C := by
  have h (i : ι) := hK.exists_bound_of_continuousOn ((iterParamPderiv_open_smooth5 hu (hF i) (L i)).continuousOn.mono hKU)
  choose C hC using h
  refine ⟨∑ i,|C i|,Finset.sum_nonneg fun i _=>abs_nonneg _,fun p hp i=>?_⟩
  have hb:=hC i p hp
  rw [←iterParamPderiv_open_slice5 hu (hF i) (L i) (hKU hp),←Real.norm_eq_abs]
  exact (hb.trans (le_abs_self _)).trans (Finset.single_le_sum (f:=fun i : ι=>|C i|) (fun i _=>abs_nonneg _) (Finset.mem_univ i))

def referenceJetList5 : Option (Fin 5×Option (Fin 5))→List (Fin 5)
  | none=>[]
  | some (a,none)=>[a]
  | some (a,some b)=>[a,b]

def referenceFrameFamily5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (inv : Bool)
    (h : ℝ) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  if inv then (nativeDilationBoostChangeMatrix5 S g h x)⁻¹ else nativeDilationBoostChangeMatrix5 S g h x

/-- All reference frame derivatives needed for the covariant wave
operator (up to second order) have a common compact bound, including
zero scale. This uses genuine smooth matrix inversion at the
reference shell, not a formal estimate of a singular boosted frame. -/
theorem nativeReferenceFrameJets_uniform5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ ε C : ℝ,0<ε ∧ ε<1 ∧ 1≤C ∧ ∀ h∈Icc (-ε) ε,∀ x∈nativeDilationReferenceSet5 S,
      (nativeDilationBoostChangeMatrix5 S g h x).det≠0 ∧
      ∀ (inv : Bool) i j (L : Option (Fin 5×Option (Fin 5))),
        |iterPderiv5 (referenceJetList5 L) (fun z=>referenceFrameFamily5 S g inv h z i j) x|≤C := by
  obtain ⟨ε,C₀,hε,hε',_,hQ⟩ := nativeDilationBoostChange_reference_uniform5 D
  let K:=nativeDilationReferenceSet5 S
  let U:=nativeDilationBoostChangeNonsingDomain5 S g
  let P:=Icc (-ε) ε×ˢ K
  have hP : IsCompact P := isCompact_Icc.prod (nativeDilationReference_compact5 S)
  have hPU : P⊆U := fun p hp=>by
    have hx:=nativeDilationReference_mem5 S hp.2
    have hscale : p.1∈Ioo (-1:ℝ) 1 := ⟨(show -1 < -ε by linarith).trans_le hp.1.1,hp.1.2.trans_lt hε'⟩
    exact ⟨⟨⟨hscale,hx.1⟩,nativeDilationReference_calR_ne5 g hp.2⟩,(hQ p.1 hp.1 p.2 hp.2).1⟩
  let ι:=Bool×Fin 5×Fin 5×Option (Fin 5×Option (Fin 5))
  let F:=fun (a : ι) (p : DilationParam5)=>referenceFrameFamily5 S g a.1 p.1 p.2 a.2.1 a.2.2.1
  have hF (a : ι) : ContDiffOn ℝ ∞ (F a) U := by
    rcases a with ⟨inv,i,j,L⟩
    cases inv
    · exact nativeDilationBoostChangeMatrix_smooth5 D i j
    · exact nativeDilationBoostChangeInv_smooth5 D i j
  obtain ⟨C,hC,hb⟩ := nativeFiniteParamJetBound5 (nativeDilationBoostChangeNonsingDomain_open5 D) hP hPU hF
    (fun a=>referenceJetList5 a.2.2.2)
  refine ⟨ε,C+1,hε,hε',by linarith,fun h hh x hx=>⟨(hQ h hh x hx).1,fun inv i j L=>?_⟩⟩
  exact (hb (h,x) ⟨hh,hx⟩ (inv,i,j,L)).trans (by linarith)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
