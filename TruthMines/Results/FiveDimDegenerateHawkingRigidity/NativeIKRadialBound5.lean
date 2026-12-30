/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKRadialNaturality5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive

private lemma fixed_native_dilation_jet5 {S : CompactT2HorizonShell3}
    {U : Set DilationParam5} {f : Vec5→ℝ} (n : ℕ)
    (hU : U⊆nativeDilationParamDomain5 S)
    (hf : ContDiffOn ℝ ∞ f S.collarDomain5) :
    NativeDilationJetUpTo5 S U n (fun _ z=>f z) := by
  refine ⟨fun _ _ _=>hf,fun L _=>?_⟩
  exact ⟨fun p=>iterPderiv5 L f p.2,
    (contDiffOn_iterPderiv5 S.isOpen_collarDomain5 hf L).continuousOn.comp
      continuousOn_snd (fun _ hp=>(hU hp).2),fun _ _ _ _=>rfl⟩

/-- The actual radial vector and its first two genuine Levi-Civita
derivatives admit bounded reference-chart jets at zero dilation. -/
theorem nativeDilation_radial_jets5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let U:=nativeDilationNondegenerateDomain5 S g A B
    let G:=fun h=>pullbackSym2_5 (nativeBoostDilation5 S h) g
    (∀ k i,NativeDilationJetUpTo5 S U 0 (fun _ z=>nativeRadialTensor5 S z k i)) ∧
    (∀ k i,NativeDilationJetUpTo5 S U 0 (fun h z=>nativeRadialDerivTensor5 S (G h) z k i)) ∧
    (∀ k i,NativeDilationJetUpTo5 S U 0 (fun h z=>nativeRadialDeriv2Tensor5 S (G h) z k i)) := by
  intro U G
  have hU : U⊆nativeDilationParamDomain5 S := fun _ hp=>hp.1
  obtain ⟨hc,_,_,_⟩ := nativeDilation_curvature_jets5 D hAs hBs hA hB 1
  have hL (k : Fin 5) : NativeDilationJetUpTo5 S U 2 (fun _ z=>S.radialDir5 z k) :=
    fixed_native_dilation_jet5 2 hU (contDiffOn_radialDir5_coord S k)
  have hdL (a k : Fin 5) : NativeDilationJetUpTo5 S U 1
      (fun h z=>covDerivVec10_5 (G h) S.radialDir5 z a k) := by
    unfold covDerivVec10_5 Coordinate.covariant
    apply NativeDilationJetUpTo5.add ((hL k).pderiv a) _ hU
    exact NativeDilationJetUpTo5.sum univ
      (fun l _=>(hc k a l).mul ((hL l).mono (by omega)) hU) hU
  refine ⟨fun k i=>(hL k).mono (by omega),fun k i=>(hdL (i 0) k).mono (by omega),fun k i=>?_⟩
  unfold nativeRadialDeriv2Tensor5 covDeriv2Vec10_5 covDeriv11_5
  exact (((hdL (i 1) k).pderiv (i 0)).add
      (NativeDilationJetUpTo5.sum univ (fun l _=>
        ((hc k (i 0) l).mono (by omega)).mul ((hdL (i 1) l).mono (by omega)) hU) hU) hU).sub
      (NativeDilationJetUpTo5.sum univ (fun l _=>
        ((hc l (i 0) (i 1)).mono (by omega)).mul ((hdL l k).mono (by omega)) hU) hU) hU

theorem nativeDilation_uniform_radial5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {K : Set Vec5} (hK : IsCompact K)
    (hKS : ∀ x∈K,x∈S.collarDomain5 ∧ x 0=0) :
    ∃ ε C : ℝ,0<ε ∧ ε<1 ∧ 0≤C ∧ ∀ h : ℝ,0 < |h| → |h| ≤ ε → ∀ x∈K,
      let G:=pullbackSym2_5 (nativeBoostDilation5 S h) g
      (∀ k i,|nativeRadialTensor5 S x k i|≤C) ∧
      (∀ k i,|nativeRadialDerivTensor5 S G x k i|≤C) ∧
      (∀ k i,|nativeRadialDeriv2Tensor5 S G x k i|≤C) := by
  obtain ⟨ε,hε,hε₁,hKU⟩ := nativeDilationUniformDomain5 D hAs hBs hK hKS
  let U:=nativeDilationNondegenerateDomain5 S g A B
  let P:=Set.Icc (-ε) ε×ˢ K
  let G:=fun h=>pullbackSym2_5 (nativeBoostDilation5 S h) g
  have hP : IsCompact P := isCompact_Icc.prod hK
  obtain ⟨h0,h1,h2⟩ := nativeDilation_radial_jets5 D hAs hBs hA hB
  obtain ⟨C₀,hC₀,hb₀⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5 × (Fin 0→Fin 5) =>fun _ x=>nativeRadialTensor5 S x a.1 a.2)
    (fun a=>h0 a.1 a.2)
  obtain ⟨C₁,hC₁,hb₁⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5 × (Fin 1→Fin 5) =>fun h x=>nativeRadialDerivTensor5 S (G h) x a.1 a.2)
    (fun a=>h1 a.1 a.2)
  obtain ⟨C₂,hC₂,hb₂⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5 × (Fin 2→Fin 5) =>fun h x=>nativeRadialDeriv2Tensor5 S (G h) x a.1 a.2)
    (fun a=>h2 a.1 a.2)
  let C:=C₀+C₁+C₂
  refine ⟨ε,C,hε,hε₁,by dsimp [C]; positivity,fun h hh hhe x hx=>?_⟩
  have hp : (h,x)∈P := ⟨abs_le.mp hhe,hx⟩
  have hn := abs_pos.mp hh
  have ht := (hKS x hx).2
  exact ⟨fun k i=>(hb₀ (h,x) hp hn ht (k,i)).trans (by dsimp [C]; linarith),
    fun k i=>(hb₁ (h,x) hp hn ht (k,i)).trans (by dsimp [C]; linarith),
    fun k i=>(hb₂ (h,x) hp hn ht (k,i)).trans (by dsimp [C]; linarith)⟩

/-- In the genuine calibrated boost frame, the same single radius
factor controls L, ∇L, and ∇²L. The argument uses the exact dilation
pushforward and true connection naturality, rather than a coordinate
estimate that loses an inverse power of r. -/
theorem nativeBoost_uniform_radial5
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
      let r:=S.r_fn (proj4 y)
      M.det≠0 ∧
      (∀ k i,|r*frameTensor M (nativeRadialTensor5 S y) k i|≤C) ∧
      (∀ k i,|r*frameTensor M (nativeRadialDerivTensor5 S g y) k i|≤C) ∧
      (∀ k i,|r*frameTensor M (nativeRadialDeriv2Tensor5 S g y) k i|≤C) := by
  let K:=nativeDilationReferenceSet5 S
  have hk:=nativeDilationReference_compact5 S
  have hKS (x : Vec5) (hx : x∈K) : x∈S.collarDomain5 ∧ x 0=0 :=
    ⟨(nativeDilationReference_mem5 S hx).1,(nativeDilationReference_mem5 S hx).2.1⟩
  obtain ⟨ε₁,C₁,hε₁,hε₁',hC₁,hq⟩ := nativeDilationBoostChange_reference_uniform5 D
  obtain ⟨ε₂,C₂,hε₂,hε₂',hC₂,hrad⟩ := nativeDilation_uniform_radial5 D hAs hBs hA hB hk hKS
  let R₀:=nativeDilationReferenceRadius5 S
  let δ:=min ε₁ ε₂*R₀
  let C:ℝ:=R₀*(5*C₁*C₂+5^2*C₁^2*C₂+5^3*C₁^3*C₂)
  have hR₀ : 0<R₀ := nativeReferenceRadius_pos5 S
  refine ⟨δ,C,mul_pos (lt_min hε₁ hε₂) hR₀,
    by dsimp only [C]; positivity,fun y hy ht hr hδ=>?_⟩
  have hr' : S.r_fn (proj4 y)≠0 := abs_pos.mp hr
  obtain ⟨x,hx,hn,he⟩ := nativeDilationReference_reaches5 S hy ht hr'
  let h:=S.r_fn (proj4 y)/R₀
  have hn' : h≠0 := hn
  have hy' : nativeBoostDilation5 S h x=y := he
  have hrEq : S.r_fn (proj4 y)=h*R₀ := (div_mul_cancel₀ _ hR₀.ne').symm
  have hbound : |h|≤min ε₁ ε₂ := by
    unfold h
    rw [abs_div,abs_of_pos hR₀]
    exact (div_le_iff₀ hR₀).mpr hδ
  have ha : |h|≤1 := (hbound.trans (min_le_left _ _)).trans hε₁'.le
  have hb : h∈Set.Icc (-ε₁) ε₁ := abs_le.mp (hbound.trans (min_le_left _ _))
  obtain ⟨hdQ,hQ⟩ := hq h hb x hx
  obtain ⟨hL,hdL,hddL⟩ := hrad h (abs_pos.mpr hn') (hbound.trans (min_le_right _ _)) x hx
  let J:=jacobianMat5 (nativeBoostDilation5 S h) x
  let Q:=nativeDilationBoostChangeMatrix5 S g h x
  let M:=nativeBoostFrameMatrix5 S g y
  let G:=pullbackSym2_5 (nativeBoostDilation5 S h) g
  have hxU := (hKS x hx).1
  have hρ : calR5 S g x≠0 := by
    unfold calR5 calR4
    rw [(nativeDilationReference_mem5 S hx).2.2]
    exact div_ne_zero hR₀.ne' (collingFactor4_pos S g _).ne'
  have hJ : J=M*Q := by
    have hj:=nativeDilationChange_matrix_identity5 S g ha hn' hxU hρ
    rw [hy'] at hj
    exact hj
  have hdM : M.det≠0 := by
    have hj:=nativeBoostDilation5_jacobian_det S ha hn' hxU
    change J.det≠0 at hj
    rw [hJ,Matrix.det_mul] at hj
    exact (mul_ne_zero_iff.mp hj).1
  obtain ⟨hI₀,hI₁,hI₂⟩ := nativeRadialTensor_intertwines5 S D.vacuum
    (nativeBoostDilation5_smooth S h) (nativeBoostDilation5_maps S ha)
    (nativeBoostDilationMetric_smooth5 D.vacuum ha)
    (fun z hz=>nativeBoostDilationMetric_det5 D.vacuum ha hn' hz) h
    (fun z hz=>nativeDilation5_push_radial5 S ha hz) hxU
  rw [hy'] at hI₀ hI₁ hI₂
  have htransfer {n : ℕ} (T U : IKTensor5 n)
      (he : ∀ k i, vectorPush (fun a b=>J a b) T k i =
        lowerPull (fun a b=>J a b) (fun s j=>h*U s j) k i)
      (ht : ∀ k i,|T k i|≤C₂) (k : Fin 5) (i : Fin n→Fin 5) :
      |S.r_fn (proj4 y)*frameTensor M U k i|≤R₀*((5:ℝ)^(n+1)*C₁^(n+1)*C₂) := by
    have hbd := frameTensor_reference_bound5 hC₁ hdM hdQ hJ
      (funext fun k=>funext (he k)) hQ ht k i
    rw [frameTensor_const_mul5] at hbd
    rw [hrEq,show h*R₀*frameTensor M U k i=R₀*(h*frameTensor M U k i) by ring,
      abs_mul,abs_of_pos hR₀]
    exact mul_le_mul_of_nonneg_left hbd hR₀.le
  refine ⟨hdM,fun k i=>?_,fun k i=>?_,fun k i=>?_⟩
  · exact (htransfer (nativeRadialTensor5 S x) (nativeRadialTensor5 S y) hI₀ hL k i).trans
      (by dsimp [C]; norm_num; nlinarith [show 0≤R₀*5^2*C₁^2*C₂ by positivity,
        show 0≤R₀*5^3*C₁^3*C₂ by positivity])
  · exact (htransfer (nativeRadialDerivTensor5 S G x) (nativeRadialDerivTensor5 S g y) hI₁ hdL k i).trans
      (by dsimp [C]; norm_num; nlinarith [show 0≤R₀*5*C₁*C₂ by positivity,
        show 0≤R₀*5^3*C₁^3*C₂ by positivity])
  · exact (htransfer (nativeRadialDeriv2Tensor5 S G x) (nativeRadialDeriv2Tensor5 S g y) hI₂ hddL k i).trans
      (by dsimp [C]; norm_num; nlinarith [show 0≤R₀*5*C₁*C₂ by positivity,
        show 0≤R₀*5^2*C₁^2*C₂ by positivity])

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
