/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceJetBounds5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingFrameDerivative5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

structure NativeC1CoordinateBound5 (f : Vec5→ℝ) (x : Vec5) (C : ℝ) : Prop where
  differentiable : DifferentiableAt ℝ f x
  value : |f x|≤C
  partial : ∀ i : Fin 5,|pderiv5 i f x|≤C

namespace NativeC1CoordinateBound5

variable {f g : Vec5→ℝ} {x : Vec5} {C D : ℝ}

lemma nonneg (h : NativeC1CoordinateBound5 f x C) : 0≤C := (abs_nonneg _).trans h.value

lemma mono (h : NativeC1CoordinateBound5 f x C) (hle : C≤D) :
    NativeC1CoordinateBound5 f x D :=
  ⟨h.differentiable,h.value.trans hle,fun i=>(h.partial i).trans hle⟩

lemma add (h : NativeC1CoordinateBound5 f x C) (h' : NativeC1CoordinateBound5 g x D) :
    NativeC1CoordinateBound5 (fun z=>f z+g z) x (C+D) := by
  refine ⟨h.differentiable.add h'.differentiable,(abs_add_le _ _).trans (add_le_add h.value h'.value),fun i=>?_⟩
  rw [pderiv5_add h.differentiable h'.differentiable]
  exact (abs_add_le _ _).trans (add_le_add (h.partial i) (h'.partial i))

lemma mul (h : NativeC1CoordinateBound5 f x C) (h' : NativeC1CoordinateBound5 g x D) :
    NativeC1CoordinateBound5 (fun z=>f z*g z) x (2*C*D) := by
  refine ⟨h.differentiable.mul h'.differentiable,?_,fun i=>?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.value h'.value (abs_nonneg _) h.nonneg).trans (by nlinarith [mul_nonneg h.nonneg h'.nonneg])
  · rw [pderiv5_mul h.differentiable h'.differentiable]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul (h.partial i) h'.value (abs_nonneg _) h.nonneg
    have h2 := mul_le_mul h.value (h'.partial i) (abs_nonneg _) h.nonneg
    nlinarith

lemma sum {ι : Type*} (s : Finset ι) {F : ι→Vec5→ℝ}
    (h : ∀ i∈s,NativeC1CoordinateBound5 (F i) x C) :
    NativeC1CoordinateBound5 (fun z=>∑ i∈s,F i z) x (s.card*C) := by
  have hdiff (i : ι) (hi : i∈s) := (h i hi).differentiable
  refine ⟨DifferentiableAt.fun_sum hdiff,?_,fun a=>?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _∈s,C := Finset.sum_le_sum fun i hi=>(h i hi).value
      _ = _ := by simp
  · rw [pderiv5_sum s hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _∈s,C := Finset.sum_le_sum fun i hi=>(h i hi).partial a
      _ = _ := by simp

end NativeC1CoordinateBound5

theorem nativeReferenceChristoffelC1_uniform5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ ε C : ℝ,0<ε ∧ ε<1 ∧ 1≤C ∧ ∀ h : ℝ,0<|h|→|h|≤ε→∀ x∈nativeDilationReferenceSet5 S,
      ∀ i j k,NativeC1CoordinateBound5 (fun z=>christoffel5 (pullbackSym2_5 (nativeBoostDilation5 S h) g) z i j k) x C := by
  let K:=nativeDilationReferenceSet5 S
  have hKS (x : Vec5) (hx : x∈K) : x∈S.collarDomain5 ∧ x 0=0 :=
    ⟨(nativeDilationReference_mem5 S hx).1,(nativeDilationReference_mem5 S hx).2.1⟩
  obtain ⟨ε,hε,hε',hKU⟩ := nativeDilationUniformDomain5 D hAs hBs (nativeDilationReference_compact5 S) hKS
  let U:=nativeDilationNondegenerateDomain5 S g A B
  let P:=Icc (-ε) ε×ˢ K
  let G:=fun h=>pullbackSym2_5 (nativeBoostDilation5 S h) g
  have hP : IsCompact P := isCompact_Icc.prod (nativeDilationReference_compact5 S)
  obtain ⟨hc,_,_,_⟩ := nativeDilation_curvature_jets5 D hAs hBs hA hB 1
  obtain ⟨C₁,hC₁,hb₁⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5×Fin 5=>fun h x=>christoffel5 (G h) x a.1 a.2.1 a.2.2)
    (fun a=>(hc a.1 a.2.1 a.2.2).mono (by omega))
  obtain ⟨C₂,hC₂,hb₂⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5×Fin 5×Fin 5=>fun h=>pderiv5 a.1 (fun x=>christoffel5 (G h) x a.2.1 a.2.2.1 a.2.2.2))
    (fun a=>(hc a.2.1 a.2.2.1 a.2.2.2).pderiv a.1)
  let C:=C₁+C₂+1
  refine ⟨ε,C,hε,hε',by dsimp [C]; linarith,fun h hh he x hx i j k=>?_⟩
  have hp : (h,x)∈P := ⟨abs_le.mp he,hx⟩
  have hn:=abs_pos.mp hh
  have hscale : h∈Ioo (-1:ℝ) 1 := abs_lt.mp (he.trans_lt hε')
  refine ⟨(((hc i j k).smooth h hscale hn).contDiffAt (S.isOpen_collarDomain5.mem_nhds (hKS x hx).1)).differentiableAt (by simp),
    (hb₁ (h,x) hp hn (hKS x hx).2 (i,j,k)).trans (by dsimp [C]; linarith),fun a=>?_⟩
  exact (hb₂ (h,x) hp hn (hKS x hx).2 (a,i,j,k)).trans (by dsimp [C]; linarith)

def nativeReferenceConnection5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (h : ℝ)
    (x : Vec5) (i : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let G:=pullbackSym2_5 (nativeBoostDilation5 S h) g
  let Q:=nativeDilationBoostChangeMatrix5 S g h
  let P:=fun z=>(Q z)⁻¹
  Q x*(∑ a : Fin 5,P x a i • nativeFrameCovDeriv5 G P x a)

lemma nativeReferenceConnection_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {h : ℝ} (hh : |h|<1) (hn : h≠0)
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) (i : Fin 5) :
    nativeReferenceConnection5 S g h x i=nativeBoostConnection5 S g (nativeBoostDilation5 S h x) i :=
  (nativeBoostConnection_reference_eq5 D hh hn hx i).symm

theorem nativeReferenceConnectionC1_uniform5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ ε C : ℝ,0<ε ∧ ε<1 ∧ 1≤C ∧ ∀ h : ℝ,0<|h|→|h|≤ε→∀ x∈nativeDilationReferenceSet5 S,
      (∀ i j,|(nativeDilationBoostChangeMatrix5 S g h x)⁻¹ i j|≤C) ∧
      ∀ i k j,NativeC1CoordinateBound5 (fun z=>nativeReferenceConnection5 S g h z i k j) x C := by
  obtain ⟨ε₁,C₁,hε₁,hε₁',hC₁,hq⟩ := nativeReferenceFrameJets_uniform5 D
  obtain ⟨ε₂,C₂,hε₂,hε₂',hC₂,hc⟩ := nativeReferenceChristoffelC1_uniform5 D hAs hBs hA hB
  let C:=C₁+C₂
  let E:=5*(2*C*(5*(2*C*(C+5*(2*C*C)))))+C
  refine ⟨min ε₁ ε₂,E,lt_min hε₁ hε₂,(min_le_left _ _).trans_lt hε₁',by dsimp [E,C]; nlinarith,fun h hh he x hx=>?_⟩
  let Q:=nativeDilationBoostChangeMatrix5 S g h
  let P:=fun z=>(Q z)⁻¹
  let G:=pullbackSym2_5 (nativeBoostDilation5 S h) g
  have h0 : x∈nativeNonzeroCalibratedDomain5 S g :=
    ⟨(nativeDilationReference_mem5 S hx).1,nativeDilationReference_calR_ne5 g hx⟩
  have hscale : |h|<1 := (he.trans (min_le_left _ _)).trans_lt hε₁'
  have hn:=abs_pos.mp hh
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hQsmooth (i j : Fin 5) : ContDiffOn ℝ ∞ (fun z=>Q z i j) (nativeNonzeroCalibratedDomain5 S g) := by
    have hmap : MapsTo (fun z : Vec5=>(h,z)) (nativeNonzeroCalibratedDomain5 S g)
        (nativeDilationBoostChangeNonsingDomain5 S g) := fun z hz=>
      ⟨⟨⟨abs_lt.mp hscale,hz.1⟩,hz.2⟩,nativeDilationChange_det_nonzero5 S g hscale.le hn hz⟩
    exact (nativeDilationBoostChangeMatrix_smooth5 D i j).comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hPsmooth := nativeDilationChangeInv_slice_smooth5 D hscale hn
  have hb := (hq h (abs_le.mp (he.trans (min_le_left _ _))) x hx).2
  have hC : C₁≤C := by dsimp [C]; linarith
  have hQ (i j : Fin 5) : NativeC1CoordinateBound5 (fun z=>Q z i j) x C :=
    ⟨((hQsmooth i j).contDiffAt (hu.mem_nhds h0)).differentiableAt (by simp),
      (hb false i j none).trans hC,fun a=>(hb false i j (some (a,none))).trans hC⟩
  have hP (i j : Fin 5) : NativeC1CoordinateBound5 (fun z=>P z i j) x C :=
    ⟨((hPsmooth i j).contDiffAt (hu.mem_nhds h0)).differentiableAt (by simp),
      (hb true i j none).trans hC,fun a=>(hb true i j (some (a,none))).trans hC⟩
  have hdP (a i j : Fin 5) : NativeC1CoordinateBound5 (pderiv5 a (fun z=>P z i j)) x C :=
    ⟨((contDiffOn_pderiv5_of_isOpen hu (hPsmooth i j) a).contDiffAt (hu.mem_nhds h0)).differentiableAt (by simp),
      (hb true i j (some (a,none))).trans hC,fun b=>(hb true i j (some (b,some a))).trans hC⟩
  have hΓ (i j k : Fin 5) : NativeC1CoordinateBound5 (fun z=>christoffel5 G z i j k) x C :=
    (hc h hh (he.trans (min_le_right _ _)) x hx i j k).mono (by dsimp [C]; linarith)
  refine ⟨fun i j=>(hP i j).value.trans (by dsimp [E,C]; positivity),fun i k j=>?_⟩
  have hconn (a k j : Fin 5) : NativeC1CoordinateBound5 (fun z=>nativeFrameCovDeriv5 (G) P z a k j) x
      (C+5*(2*C*C)) := by
    have h:= (hdP a k j).add (NativeC1CoordinateBound5.sum (Finset.univ : Finset (Fin 5))
      (fun q _=>(hΓ k a q).mul (hP q j)))
    simpa [nativeFrameCovDeriv5] using h
  have hF (k j : Fin 5) : NativeC1CoordinateBound5
      (fun z=>(∑ a : Fin 5,P z a i • nativeFrameCovDeriv5 G P z a) k j) x
      (5*(2*C*(C+5*(2*C*C)))) := by
    simp_rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simpa using NativeC1CoordinateBound5.sum (Finset.univ : Finset (Fin 5))
      (fun a _=>(hP a i).mul (hconn a k j))
  have hc' : NativeC1CoordinateBound5 (fun z=>nativeReferenceConnection5 S g h z i k j) x
      (5*(2*C*(5*(2*C*(C+5*(2*C*C)))))) := by
    unfold nativeReferenceConnection5
    simp_rw [Matrix.mul_apply]
    simpa using NativeC1CoordinateBound5.sum (Finset.univ : Finset (Fin 5))
      (fun a _=>(hQ k a).mul (hF a j))
  exact hc'.mono (by dsimp [E,C]; linarith)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
