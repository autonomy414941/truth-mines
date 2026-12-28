/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationProfile5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveFields5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

abbrev DilationParam5 := ℝ×Vec5

def paramPderiv5 (i : Fin 5) (F : DilationParam5→ℝ) (p : DilationParam5) : ℝ :=
  fderiv ℝ F p (0,basisVec5 i)

lemma param_slice_smooth5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : CompactT2HorizonShell3} {F : DilationParam5→E}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (nativeDilationParamDomain5 S))
    {h : ℝ} (hh : h∈Ioo (-1:ℝ) 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>F (h,x)) S.collarDomain5 :=
  hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx=>⟨hh,hx⟩

lemma paramPderiv5_eq_slice {S : CompactT2HorizonShell3} {F : DilationParam5→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (nativeDilationParamDomain5 S))
    {p : DilationParam5} (hp : p∈nativeDilationParamDomain5 S) (i : Fin 5) :
    paramPderiv5 i F p=pderiv5 i (fun x=>F (p.1,x)) p.2 := by
  have hd := ((hF.contDiffAt (nativeDilationParamDomain_open5 S |>.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt (fun x : Vec5=>(p.1,x))
      ((0 : Vec5→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec5)) p.2 :=
    (hasFDerivAt_const (𝕜:=ℝ) (x:=p.2) (c:=p.1)).prodMk (hasFDerivAt_id p.2)
  have hc := hd.comp p.2 hs
  unfold paramPderiv5 pderiv5 Coordinate.partialAlong
  change (fderiv ℝ F p) (0,basisVec5 i)=(fderiv ℝ (F ∘ fun x=> (p.1,x)) p.2) (basisVec5 i)
  rw [hc.fderiv,ContinuousLinearMap.comp_apply]
  rfl

lemma paramPderiv5_smooth {S : CompactT2HorizonShell3} {F : DilationParam5→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (nativeDilationParamDomain5 S)) (i : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (paramPderiv5 i F) (nativeDilationParamDomain5 S) :=
  (hF.fderiv_of_isOpen (nativeDilationParamDomain_open5 S) (by simp)).clm_apply contDiffOn_const

/-- Each positive time jet of the true undilated profile gains every
power of h. The definition only records the first time derivative;
all further jets are obtained by differentiation below. -/
structure DilationTimeFlat5 (S : CompactT2HorizonShell3) (F : DilationParam5→ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) F (nativeDilationParamDomain5 S)
  factor : ∀ m : ℕ,∃ Q : DilationParam5→ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) Q (nativeDilationParamDomain5 S) ∧
    ∀ p∈nativeDilationParamDomain5 S,paramPderiv5 0 F p=p.1^m*Q p

namespace DilationTimeFlat5
variable {S : CompactT2HorizonShell3} {F G : DilationParam5→ℝ}

lemma of_time_invariant
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (nativeDilationParamDomain5 S))
    (hi : ∀ p∈nativeDilationParamDomain5 S,∀ t : ℝ,F (p.1,p.2+t • basisVec5 0)=F p) :
    DilationTimeFlat5 S F := by
  refine ⟨hF,fun m=>⟨fun _=>0,contDiffOn_const,fun p hp=>?_⟩⟩
  rw [mul_zero,paramPderiv5_eq_slice hF hp]
  let f := fun x=>F (p.1,x)
  have hd := (((param_slice_smooth5 hF hp.1).contDiffAt
    (S.isOpen_collarDomain5.mem_nhds hp.2)).differentiableAt (by simp)).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ=>p.2+t • basisVec5 0) (basisVec5 0) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)).const_add p.2)
  have hd' : HasFDerivAt f (fderiv ℝ f p.2) (p.2+(0:ℝ) • basisVec5 0) := by simpa [f] using hd
  have hh := hd'.comp_hasDerivAt (0:ℝ) hγ
  change HasDerivAt (fun t=>f (p.2+t • basisVec5 0)) (pderiv5 0 f p.2) 0 at hh
  have he : (fun t : ℝ=>f (p.2+t • basisVec5 0))=fun _=>F p := funext (hi p hp)
  rw [he] at hh
  exact hh.unique (hasDerivAt_const (0:ℝ) (F p))

lemma const (S : CompactT2HorizonShell3) (c : ℝ) :
    DilationTimeFlat5 S (fun _=>c) :=
  of_time_invariant contDiffOn_const (fun _ _ _=>rfl)

lemma congr_on (hF : DilationTimeFlat5 S F)
    (he : EqOn F G (nativeDilationParamDomain5 S)) : DilationTimeFlat5 S G := by
  refine ⟨hF.smooth.congr he.symm,fun m=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := hF.factor m
  refine ⟨Q,hQ,fun p hp=>?_⟩
  have hev : G=ᶠ[𝓝 p] F := by
    filter_upwards [(nativeDilationParamDomain_open5 S).mem_nhds hp] with q hq using (he hq).symm
  unfold paramPderiv5
  rw [hev.fderiv_eq]
  exact hEq p hp

lemma add (hF : DilationTimeFlat5 S F) (hG : DilationTimeFlat5 S G) :
    DilationTimeFlat5 S (fun p=>F p+G p) := by
  refine ⟨hF.smooth.add hG.smooth,fun m=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := hF.factor m
  obtain ⟨R,hR,hEr⟩ := hG.factor m
  refine ⟨fun p=>Q p+R p,hQ.add hR,fun p hp=>?_⟩
  have hdF := ((hF.smooth.contDiffAt ((nativeDilationParamDomain_open5 S).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hdG := ((hG.smooth.contDiffAt ((nativeDilationParamDomain_open5 S).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  unfold paramPderiv5
  change (fderiv ℝ (F+G) p) (0,basisVec5 0)=_
  rw [(hdF.add hdG).fderiv,_root_.add_apply]
  change paramPderiv5 0 F p+paramPderiv5 0 G p=_
  rw [hEq p hp,hEr p hp,mul_add]

lemma mul (hF : DilationTimeFlat5 S F) (hG : DilationTimeFlat5 S G) :
    DilationTimeFlat5 S (fun p=>F p*G p) := by
  refine ⟨hF.smooth.mul hG.smooth,fun m=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := hF.factor m
  obtain ⟨R,hR,hEr⟩ := hG.factor m
  refine ⟨fun p=>F p*R p+G p*Q p,(hF.smooth.mul hR).add (hG.smooth.mul hQ),fun p hp=>?_⟩
  have hdF := ((hF.smooth.contDiffAt ((nativeDilationParamDomain_open5 S).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hdG := ((hG.smooth.contDiffAt ((nativeDilationParamDomain_open5 S).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  unfold paramPderiv5
  change (fderiv ℝ (F*G) p) (0,basisVec5 0)=_
  rw [(hdF.mul hdG).fderiv]
  change F p*paramPderiv5 0 G p+G p*paramPderiv5 0 F p=_
  rw [hEq p hp,hEr p hp]
  ring

lemma sum {ι : Type*} {f : ι→DilationParam5→ℝ}
    (s : Finset ι) (h : ∀ i∈s,DilationTimeFlat5 S (f i)) :
    DilationTimeFlat5 S (fun p=>∑ i∈s,f i p) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const S 0
  | cons i s hi ih =>
    exact ((h i (Finset.mem_cons_self i s)).add
      (ih fun j hj=>h j (Finset.mem_cons_of_mem hj))).congr_on fun p _=>(Finset.sum_cons (f:=fun i=>f i p) hi).symm

end DilationTimeFlat5

lemma nativeDilationProfilePoint_time5 (S : CompactT2HorizonShell3) (h : ℝ) (x : Vec5) (t : ℝ) :
    nativeDilationProfilePoint5 S h (x+t • basisVec5 0)=nativeDilationProfilePoint5 S h x+t • basisVec5 0 := by
  unfold nativeDilationProfilePoint5
  rw [proj4_time_translation]
  ext i; fin_cases i <;> simp [embed4_5,mkVec5,basisVec5,EuclideanSpace.single]

lemma paramDilation_comp_time_derivative5
    {S : CompactT2HorizonShell3} {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    {p : DilationParam5} (hp : p∈nativeDilationParamDomain5 S) :
    paramPderiv5 0 (fun p=>f (nativeDilationProfilePoint5 S p.1 p.2)) p=
      pderiv5 0 f (nativeDilationProfilePoint5 S p.1 p.2) := by
  let Y := fun x=>nativeDilationProfilePoint5 S p.1 x
  let y := Y p.2
  have hy := nativeDilationParamPoint_maps5 S hp
  have hY := param_slice_smooth5 (nativeDilationParamPoint_smooth5 S) hp.1
  have hfY : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : DilationParam5=>f (nativeDilationProfilePoint5 S p.1 p.2))
      (nativeDilationParamDomain5 S) := hf.comp (nativeDilationParamPoint_smooth5 S) (nativeDilationParamPoint_maps5 S)
  rw [paramPderiv5_eq_slice hfY hp]
  have hdY := ((hY.contDiffAt (S.isOpen_collarDomain5.mem_nhds hp.2)).differentiableAt (by simp)).hasFDerivAt
  have hd := ((hf.contDiffAt (S.isOpen_collarDomain5.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ=>p.2+t • basisVec5 0) (basisVec5 0) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)).const_add p.2)
  have hγY : HasDerivAt (fun t : ℝ=>y+t • basisVec5 0) (basisVec5 0) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)).const_add y)
  have hdY' : HasFDerivAt Y (fderiv ℝ Y p.2) (p.2+(0:ℝ) • basisVec5 0) := by simpa [Y] using hdY
  have hYY := hdY'.comp_hasDerivAt (0:ℝ) hγ
  change HasDerivAt (fun t=>nativeDilationProfilePoint5 S p.1 (p.2+t • basisVec5 0)) _ 0 at hYY
  rw [funext (nativeDilationProfilePoint_time5 S p.1 p.2)] at hYY
  have he := hYY.unique hγY
  unfold pderiv5 Coordinate.partialAlong
  change (fderiv ℝ (f ∘ Y) p.2) (basisVec5 0)=(fderiv ℝ f y) (basisVec5 0)
  rw [(hd.comp p.2 hdY).fderiv,ContinuousLinearMap.comp_apply,he]

lemma DilationTimeFlat5.of_native (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    (hFlat : AmbientFlat5 S.collarDomain5 S.horizonSet5 (pderiv5 0 f)) :
    DilationTimeFlat5 S (fun p=>f (nativeDilationProfilePoint5 S p.1 p.2)) := by
  refine ⟨hf.comp (nativeDilationParamPoint_smooth5 S) (nativeDilationParamPoint_maps5 S),fun m=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := exists_smooth_radial_pow_quotient S m hFlat.1
    (fun k _ x hx=>(AmbientFlat5_iterate_radial S hFlat k).2 x hx [])
  refine ⟨fun p=>S.r_fn (proj4 p.2)^m*Q (nativeDilationProfilePoint5 S p.1 p.2),
    ((S.smooth_r.comp (contDiff_proj4.comp_contDiffOn contDiffOn_snd) fun _ hp=>hp.2).pow m).mul
      (hQ.comp (nativeDilationParamPoint_smooth5 S) (nativeDilationParamPoint_maps5 S)),fun p hp=>?_⟩
  rw [paramDilation_comp_time_derivative5 hf hp,hEq _ (nativeDilationParamPoint_maps5 S hp)]
  unfold nativeDilationProfilePoint5
  rw [proj4_embed4_5,nativeDilation4_radius S (abs_lt.mpr hp.1).le hp.2,mul_pow]
  ring

/-- All time-dependent coefficients of the true normalized metric
possess arbitrary h-divisibility after one time derivative. -/
theorem nativeDilationProfilePair_time_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (u v : Vec5) :
    DilationTimeFlat5 S (fun p=>nativeDilationProfilePair5 S g A B p.1 p.2 u v) := by
  let V := nativeDilationParamDomain5 S
  let Y := fun p : DilationParam5=>nativeDilationProfilePoint5 S p.1 p.2
  obtain ⟨hAf,hBf⟩ := native_boost_quotient_time_flat5 D hAs hBs hA hB
  have hA' : DilationTimeFlat5 S (fun p=>A (Y p)) := DilationTimeFlat5.of_native S hAs hAf
  have hB' (i : Fin 4) : DilationTimeFlat5 S (fun p=>B i (Y p)) := DilationTimeFlat5.of_native S (hBs i) (hBf i)
  have hg' (i j : Fin 5) : DilationTimeFlat5 S (fun p=>g (Y p) i j) :=
    DilationTimeFlat5.of_native S (D.vacuum.smooth i j) (nativeMetric_time_flat5 D.toFiveDimJetHorizonCollarData i j)
  have hρ : DilationTimeFlat5 S (fun p=>calR5 S g p.2) := by
    apply DilationTimeFlat5.of_time_invariant
      ((contDiffOn_calR5 D).comp contDiffOn_snd fun _ h=>h.2)
    intro p _ t
    unfold calR5; simp only [Function.comp_apply,proj4_time_translation]
  have hM (w : Vec5) : DilationTimeFlat5 S (fun p=>
      boostMixedCoeff5 B (Y p) (embed4_5 0 (nativeDilationSpatialDerivative5 S p.1 p.2 w))) := by
    unfold boostMixedCoeff5; simp only [proj4_embed4_5]
    apply DilationTimeFlat5.sum univ
    intro i _
    apply DilationTimeFlat5.mul _ (hB' i)
    apply DilationTimeFlat5.of_time_invariant
      ((proj4CLM i).contDiff.comp_contDiffOn (nativeDilationSpatialDerivative_joint_smooth5 S w))
    intro p _ t
    unfold nativeDilationSpatialDerivative5
    simp only [Function.comp_apply,proj4_time_translation]
  have hR (w : Vec5) : DilationTimeFlat5 S
      (fun p=>⟪S.gradR4 (proj4 p.2),proj4 w⟫_ℝ) := by
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>S.gradR4 (proj4 p.2)) V :=
      S.contDiffOn_gradR4.comp (contDiff_proj4.comp_contDiffOn contDiffOn_snd) fun _ h=>h.2
    apply DilationTimeFlat5.of_time_invariant (ContDiffOn.inner ℝ hs contDiffOn_const)
    intro p _ t; rw [proj4_time_translation]
  have hT (w : Vec5) (i : Fin 5) :
      DilationTimeFlat5 S (fun p=>embed4_5 0 (nativeDilationTangent5 S p.1 p.2 w) i) := by
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : DilationParam5=>
        embed4_5 0 (nativeDilationTangent5 S p.1 p.2 w)) V :=
      embedSection_smooth.comp_contDiffOn (nativeDilationTangent_joint_smooth5 S w)
    apply DilationTimeFlat5.of_time_invariant ((proj5CLM i).contDiff.comp_contDiffOn hs)
    intro p _ t
    unfold nativeDilationTangent5 nativeDilationSpatialDerivative5
    simp only [Function.comp_apply,proj4_time_translation]
  have hG : DilationTimeFlat5 S (fun p=>bilinForm5 (g (Y p))
      (embed4_5 0 (nativeDilationTangent5 S p.1 p.2 u))
      (embed4_5 0 (nativeDilationTangent5 S p.1 p.2 v))) := by
    unfold bilinForm5
    exact DilationTimeFlat5.sum univ fun i _=>DilationTimeFlat5.sum univ fun j _=>
      ((hg' i j).mul (hT u i)).mul (hT v j)
  have hρ2 : DilationTimeFlat5 S (fun p=>calR5 S g p.2 ^ 2) :=
    (hρ.mul hρ).congr_on fun _ _=>(pow_two _).symm
  unfold nativeDilationProfilePair5
  exact (((((DilationTimeFlat5.const S (u 0*v 0)).mul hρ2).mul hA').add
      ((DilationTimeFlat5.const S (u 0)).mul ((hρ.mul (hM v)).add (hR v)))).add
      ((DilationTimeFlat5.const S (v 0)).mul ((hρ.mul (hM u)).add (hR u)))).add hG

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
