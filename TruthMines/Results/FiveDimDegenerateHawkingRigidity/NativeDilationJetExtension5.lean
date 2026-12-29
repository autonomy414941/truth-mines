/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationTimeJets5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def iterParamPderiv5 : List (Fin 5)→(DilationParam5→ℝ)→DilationParam5→ℝ
  | [],F=>F
  | i::L,F=>paramPderiv5 i (iterParamPderiv5 L F)

lemma iterParamPderiv5_smooth {S : CompactT2HorizonShell3} {F : DilationParam5→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (nativeDilationParamDomain5 S)) (L : List (Fin 5)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterParamPderiv5 L F) (nativeDilationParamDomain5 S) := by
  induction L with
  | nil => exact hF
  | cons i L ih => exact paramPderiv5_smooth ih i

lemma iterParamPderiv5_eq_slice {S : CompactT2HorizonShell3} {F : DilationParam5→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (nativeDilationParamDomain5 S))
    (L : List (Fin 5)) {p : DilationParam5} (hp : p∈nativeDilationParamDomain5 S) :
    iterParamPderiv5 L F p=iterPderiv5 L (fun x=>F (p.1,x)) p.2 := by
  induction L generalizing p with
  | nil => rfl
  | cons i L ih =>
    change paramPderiv5 i (iterParamPderiv5 L F) p=
      pderiv5 i (iterPderiv5 L (fun x=>F (p.1,x))) p.2
    rw [paramPderiv5_eq_slice (iterParamPderiv5_smooth hF L) hp]
    apply pderiv5_congr_nhds _ i
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hp.2] with x hx
    exact ih (p:=(p.1,x)) ⟨hp.1,hx⟩

lemma paramPderiv5_pow_factor {S : CompactT2HorizonShell3}
    {F Q : DilationParam5→ℝ}
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q (nativeDilationParamDomain5 S))
    {m : ℕ} (he : ∀ p∈nativeDilationParamDomain5 S,F p=p.1^m*Q p)
    {p : DilationParam5} (hp : p∈nativeDilationParamDomain5 S) (i : Fin 5) :
    paramPderiv5 i F p=p.1^m*paramPderiv5 i Q p := by
  have hev : F=ᶠ[𝓝 p] fun q=>q.1^m*Q q := by
    filter_upwards [(nativeDilationParamDomain_open5 S).mem_nhds hp] with q hq
    exact he q hq
  unfold paramPderiv5
  rw [hev.fderiv_eq]
  have hF : HasFDerivAt (fun q : DilationParam5=>q.1^m) _ p :=
    (ContinuousLinearMap.fst ℝ ℝ Vec5).hasFDerivAt.pow m
  have hQ' := ((hQ.contDiffAt ((nativeDilationParamDomain_open5 S).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hh := hF.mul hQ'
  change HasFDerivAt (fun q : DilationParam5=>q.1^m*Q q) _ p at hh
  rw [hh.fderiv]
  simp

lemma iterParamPderiv5_pow_factor {S : CompactT2HorizonShell3}
    {F Q : DilationParam5→ℝ}
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q (nativeDilationParamDomain5 S))
    {m : ℕ} (he : ∀ p∈nativeDilationParamDomain5 S,F p=p.1^m*Q p)
    (L : List (Fin 5)) {p : DilationParam5} (hp : p∈nativeDilationParamDomain5 S) :
    iterParamPderiv5 L F p=p.1^m*iterParamPderiv5 L Q p := by
  induction L generalizing p with
  | nil => exact he p hp
  | cons i L ih =>
    exact paramPderiv5_pow_factor (iterParamPderiv5_smooth hQ L) (fun _ h=>ih h) hp i

def nativeTimeScaleCLM5 (h : ℝ) : Vec5→L[ℝ] Vec5 :=
  embed04CLM.comp spatialProj45CLM+(proj5CLM 0).smulRight (h⁻¹ • basisVec5 0)

lemma nativeTimeScaleCLM_apply5 (h : ℝ) (x : Vec5) :
    nativeTimeScaleCLM5 h x=nativeTimeScale5 h x := by
  unfold nativeTimeScaleCLM5 nativeTimeScale5
  rw [_root_.add_apply,ContinuousLinearMap.comp_apply,embed04CLM_apply,spatialProj45CLM_apply]
  ext i; fin_cases i <;>
    simp [embed4_5,mkVec5,proj5CLM,basisVec5,EuclideanSpace.single,div_eq_mul_inv,mul_comm]

lemma nativeTimeScale_maps5 (S : CompactT2HorizonShell3) (h : ℝ) :
    MapsTo (nativeTimeScale5 h) S.collarDomain5 S.collarDomain5 := by
  intro x hx
  change proj4 (embed4_5 (x 0/h) (proj4 x))∈S.U_shell
  rwa [proj4_embed4_5]

lemma nativeTimeScaleCLM_basis5 (h : ℝ) (i : Fin 5) :
    nativeTimeScaleCLM5 h (basisVec5 i)=(if i=0 then h⁻¹ else 1) • basisVec5 i := by
  rw [nativeTimeScaleCLM_apply5]
  ext j; fin_cases i <;> fin_cases j <;>
    simp [nativeTimeScale5,proj4,embed4_5,mkVec5,mkVec4,basisVec5,EuclideanSpace.single]

lemma nativeTimeScale_zero5 (h : ℝ) {x : Vec5} (hx : x 0=0) :
    nativeTimeScale5 h x=x := by
  unfold nativeTimeScale5; rw [hx,zero_div]
  ext i; fin_cases i <;> simp [embed4_5,proj4,mkVec5,mkVec4,hx]

lemma pderiv5_timeScale5 {S : CompactT2HorizonShell3} {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5) (h : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) (i : Fin 5) :
    pderiv5 i (fun z=>f (nativeTimeScale5 h z)) x=
      (if i=0 then h⁻¹ else 1)*pderiv5 i f (nativeTimeScale5 h x) := by
  have he : nativeTimeScale5 h=(nativeTimeScaleCLM5 h : Vec5→Vec5) :=
    funext fun x=>(nativeTimeScaleCLM_apply5 h x).symm
  have hd := ((hf.contDiffAt (S.isOpen_collarDomain5.mem_nhds (nativeTimeScale_maps5 S h hx))).differentiableAt (by simp)).hasFDerivAt
  rw [he] at hd ⊢
  unfold pderiv5 Coordinate.partialAlong
  change (fderiv ℝ (f ∘ (nativeTimeScaleCLM5 h : Vec5→Vec5)) x) (basisVec5 i)=_
  rw [(hd.comp x (nativeTimeScaleCLM5 h).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    nativeTimeScaleCLM_basis5,map_smul,smul_eq_mul]

lemma iterPderiv5_timeScale5 {S : CompactT2HorizonShell3} {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5) (h : ℝ)
    (L : List (Fin 5)) {x : Vec5} (hx : x∈S.collarDomain5) :
    iterPderiv5 L (fun z=>f (nativeTimeScale5 h z)) x=
      (h⁻¹)^(L.count 0)*iterPderiv5 L f (nativeTimeScale5 h x) := by
  induction L generalizing x with
  | nil => simp [iterPderiv5]
  | cons i L ih =>
    change pderiv5 i (iterPderiv5 L (fun z=>f (nativeTimeScale5 h z))) x=_
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (iterPderiv5 L f) S.collarDomain5 :=
      contDiffOn_iterPderiv5 S.isOpen_collarDomain5 hf L
    have he : nativeTimeScale5 h=(nativeTimeScaleCLM5 h : Vec5→Vec5) :=
      funext fun x=>(nativeTimeScaleCLM_apply5 h x).symm
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>iterPderiv5 L f (nativeTimeScale5 h z)) S.collarDomain5 :=
      hsm.comp (by rw [he]; exact (nativeTimeScaleCLM5 h).contDiff.contDiffOn) (nativeTimeScale_maps5 S h)
    have hev : iterPderiv5 L (fun z=>f (nativeTimeScale5 h z))=ᶠ[𝓝 x]
        fun z=>(h⁻¹)^(L.count 0)*iterPderiv5 L f (nativeTimeScale5 h z) := by
      filter_upwards [S.isOpen_collarDomain5.mem_nhds hx] with z hz
      exact ih hz
    rw [pderiv5_congr_nhds hev i,pderiv5_const_mul _
      ((hs.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)) i,
      pderiv5_timeScale5 hsm h hx i]
    by_cases hi : i=0
    · subst i
      simp [iterPderiv5,pow_succ]
      ring
    · simp [hi,iterPderiv5]

/-- The full coordinate jet of the actual fast-time dilation at the
zero-time slice extends smoothly through zero scale. Thus no inverse
power of h occurs in any fixed derivative order on that slice. -/
theorem DilationTimeFlat5.exists_fast_time_jet_extension
    {S : CompactT2HorizonShell3} {F : DilationParam5→ℝ}
    (hF : DilationTimeFlat5 S F) (L : List (Fin 5)) :
    ∃ G : DilationParam5→ℝ,ContDiffOn ℝ (⊤ : ℕ∞) G (nativeDilationParamDomain5 S) ∧
      ∀ p∈nativeDilationParamDomain5 S,p.1≠0→p.2 0=0→
        iterPderiv5 L (fun x=>F (p.1,nativeTimeScale5 p.1 x)) p.2=G p := by
  by_cases ht : (0 : Fin 5)∈L
  · let m := L.count 0
    obtain ⟨Q,hQ,hEq⟩ := hF.factor m
    refine ⟨iterParamPderiv5 (L.erase 0) Q,iterParamPderiv5_smooth hQ _,fun p hp hn hx=>?_⟩
    have hsm := param_slice_smooth5 hF.smooth hp.1
    have hperm : L.Perm (L.erase 0++[0]) :=
      (List.perm_cons_erase ht).trans (List.perm_append_singleton 0 (L.erase 0)).symm
    rw [iterPderiv5_timeScale5 hsm p.1 L hp.2,nativeTimeScale_zero5 p.1 hx,
      iterPderiv5_perm S.isOpen_collarDomain5 hsm hperm hp.2,iterPderiv5_append]
    have hE : iterPderiv5 (L.erase 0) (iterPderiv5 [0] (fun x=>F (p.1,x))) p.2=
        p.1^m*iterParamPderiv5 (L.erase 0) Q p := by
      have he : iterPderiv5 [0] (fun x=>F (p.1,x))=ᶠ[𝓝 p.2]
          fun x=>paramPderiv5 0 F (p.1,x) := by
        filter_upwards [S.isOpen_collarDomain5.mem_nhds hp.2] with x hx
        exact (paramPderiv5_eq_slice hF.smooth (p:=(p.1,x)) ⟨hp.1,hx⟩ 0).symm
      rw [iterPderiv5_congr_nhds _ he,←iterParamPderiv5_eq_slice (paramPderiv5_smooth hF.smooth 0) _ hp]
      exact iterParamPderiv5_pow_factor hQ hEq _ hp
    rw [hE]
    change (p.1⁻¹)^m*(p.1^m*iterParamPderiv5 (L.erase 0) Q p)=_
    rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]
  · refine ⟨iterParamPderiv5 L F,iterParamPderiv5_smooth hF.smooth L,fun p hp _ hx=>?_⟩
    rw [iterPderiv5_timeScale5 (param_slice_smooth5 hF.smooth hp.1) p.1 L hp.2,
      nativeTimeScale_zero5 p.1 hx,←iterParamPderiv5_eq_slice hF.smooth L hp]
    have hc : L.count (0:Fin 5)=0 := List.count_eq_zero.mpr ht
    simp [hc]

/-- Every coordinate derivative of the actual pulled metric admits
a smooth (h,x) extension at t=0. This is the analytic ingredient
needed for uniform curvature and its covariant derivatives. -/
theorem nativeDilationMetric_jet_extension5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) (L : List (Fin 5)) :
    ∃ G : DilationParam5→ℝ,ContDiffOn ℝ (⊤ : ℕ∞) G (nativeDilationParamDomain5 S) ∧
      ∀ p∈nativeDilationParamDomain5 S,p.1≠0→p.2 0=0→
        iterPderiv5 L (fun x=>pullbackSym2_5 (nativeBoostDilation5 S p.1) g x i j) p.2=G p := by
  let F := fun p : DilationParam5=>nativeDilationProfilePair5 S g A B p.1 p.2 (basisVec5 i) (basisVec5 j)
  obtain ⟨G,hG,hEq⟩ := (nativeDilationProfilePair_time_flat5 D hAs hBs hA hB (basisVec5 i) (basisVec5 j)).exists_fast_time_jet_extension L
  refine ⟨G,hG,fun p hp hn hx=>?_⟩
  have he : (fun x=>pullbackSym2_5 (nativeBoostDilation5 S p.1) g x i j)=ᶠ[𝓝 p.2]
      fun x=>F (p.1,nativeTimeScale5 p.1 x) := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hp.2] with x hx
    have h := nativeDilationProfilePair_eq5 D hA hB (abs_lt.mpr hp.1).le hn hx (basisVec5 i) (basisVec5 j)
    have hb (M : Matrix (Fin 5) (Fin 5) ℝ) : bilinForm5 M (basisVec5 i) (basisVec5 j)=M i j := by
      simp [bilinForm5,basisVec5,EuclideanSpace.single,Finset.sum_ite_eq']
    rw [hb] at h
    exact h
  rw [iterPderiv5_congr_nhds L he]
  exact hEq p hp hn hx

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
