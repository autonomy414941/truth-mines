/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationJetAlgebra5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKVacuumCurvatureWave5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

namespace NativeDilationJetUpTo5
variable {S : CompactT2HorizonShell3} {U : Set DilationParam5} {n : ℕ}

lemma matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ→Vec5→Matrix ι ι ℝ}
    (hg : ∀ i j,NativeDilationJetUpTo5 S U n (fun h x=>g h x i j))
    (hU : U⊆nativeDilationParamDomain5 S) :
    NativeDilationJetUpTo5 S U n (fun h x=>(g h x).det) := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact sum univ (fun σ _=>(const S U n ((Equiv.Perm.sign σ : ℤ):ℝ)).mul
    (prod univ (fun i _=>hg (σ i) i) hU) hU) hU

lemma matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ→Vec5→Matrix ι ι ℝ}
    (hg : ∀ i j,NativeDilationJetUpTo5 S U n (fun h x=>g h x i j))
    (hU : U⊆nativeDilationParamDomain5 S) (a b : ι) :
    NativeDilationJetUpTo5 S U n (fun h x=>(g h x).adjugate a b) := by
  simp only [Matrix.adjugate_apply]
  apply matrix_det (g:=fun h x=>(g h x).updateRow b (Pi.single a 1)) _ hU
  intro i j
  by_cases hi : i=b
  · subst i
    simpa using const S U n ((Pi.single a (1:ℝ) : ι→ℝ) j)
  · simpa [hi] using hg i j

lemma matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ→Vec5→Matrix ι ι ℝ}
    (hg : ∀ i j,NativeDilationJetUpTo5 S U n (fun h x=>g h x i j))
    (hU : U⊆nativeDilationParamDomain5 S)
    (hnz : ∀ h∈Ioo (-1:ℝ) 1,h≠0→∀ x∈S.collarDomain5,(g h x).det≠0)
    {Q : DilationParam5→ℝ}
    (hQ : ContinuousOn Q U)
    (hEq : ∀ p∈U,p.1≠0→p.2 0=0→(g p.1 p.2).det=Q p)
    (hQnz : ∀ p∈U,Q p≠0) (a b : ι) :
    NativeDilationJetUpTo5 S U n (fun h x=>(g h x)⁻¹ a b) := by
  have hD := (matrix_det hg hU).inv hU hnz hQ hEq hQnz
  exact (hD.mul (matrix_adjugate hg hU a b) hU).congr_on hU fun h _ _ x _=>by
    simp [Matrix.inv_def,Ring.inverse_eq_inv']

lemma christoffel {g : ℝ→Sym2Field5}
    (hg : ∀ i j,NativeDilationJetUpTo5 S U (n+1) (fun h x=>g h x i j))
    (hi : ∀ i j,NativeDilationJetUpTo5 S U n (fun h x=>(g h x)⁻¹ i j))
    (hU : U⊆nativeDilationParamDomain5 S) (a i j : Fin 5) :
    NativeDilationJetUpTo5 S U n (fun h x=>christoffel5 (g h) x a i j) := by
  unfold christoffel5 Coordinate.christoffel
  exact (const S U n (1/2:ℝ)).mul (sum univ (fun k _=>
    (hi a k).mul ((((hg j k).pderiv i).add ((hg i k).pderiv j) hU).sub ((hg i j).pderiv k) hU) hU) hU) hU

lemma riemann {g : ℝ→Sym2Field5}
    (hc : ∀ a i j,NativeDilationJetUpTo5 S U (n+1) (fun h x=>christoffel5 (g h) x a i j))
    (hU : U⊆nativeDilationParamDomain5 S) (a b i j : Fin 5) :
    NativeDilationJetUpTo5 S U n (fun h x=>riemann5 (g h) x a b i j) := by
  unfold riemann5 Coordinate.riemann
  have h₀ := ((hc a j b).pderiv i).sub ((hc a i b).pderiv j) hU
  have h₁ := sum univ (fun k _=>((hc a i k).mono (by omega : n≤n+1)).mul ((hc k j b).mono (by omega : n≤n+1)) hU) hU
  have h₂ := sum univ (fun k _=>((hc a j k).mono (by omega : n≤n+1)).mul ((hc k i b).mono (by omega : n≤n+1)) hU) hU
  exact ((h₀.add h₁ hU).sub h₂ hU).congr_on hU fun _ _ _ _ _=>by
    simp only [christoffel5,Coordinate.christoffel,Finset.sum_sub_distrib]
    ring

lemma covDeriv13 {g : ℝ→Sym2Field5} {R : ℝ→Vec5→Fin 5→Fin 5→Fin 5→Fin 5→ℝ}
    (hc : ∀ a i j,NativeDilationJetUpTo5 S U n (fun h x=>christoffel5 (g h) x a i j))
    (hR : ∀ a b c d,NativeDilationJetUpTo5 S U (n+1) (fun h x=>R h x a b c d))
    (hU : U⊆nativeDilationParamDomain5 S) (μ a b c d : Fin 5) :
    NativeDilationJetUpTo5 S U n (fun h x=>IKFive.covDeriv13_5 (g h) (R h) x μ a b c d) := by
  unfold IKFive.covDeriv13_5
  have H (a b c d : Fin 5) := (hR a b c d).mono (by omega : n≤n+1)
  exact (((((hR a b c d).pderiv μ).add
      (sum univ (fun k _=>(hc a μ k).mul (H k b c d) hU) hU) hU).sub
      (sum univ (fun k _=>(hc k μ b).mul (H a k c d) hU) hU) hU).sub
      (sum univ (fun k _=>(hc k μ c).mul (H a b k d) hU) hU) hU).sub
      (sum univ (fun k _=>(hc k μ d).mul (H a b c k) hU) hU) hU

lemma covDeriv14 {g : ℝ→Sym2Field5} {R : ℝ→Vec5→Fin 5→Fin 5→Fin 5→Fin 5→Fin 5→ℝ}
    (hc : ∀ a i j,NativeDilationJetUpTo5 S U n (fun h x=>christoffel5 (g h) x a i j))
    (hR : ∀ α a b c d,NativeDilationJetUpTo5 S U (n+1) (fun h x=>R h x α a b c d))
    (hU : U⊆nativeDilationParamDomain5 S) (μ α a b c d : Fin 5) :
    NativeDilationJetUpTo5 S U n (fun h x=>IKFive.covDeriv14_5 (g h) (R h) x μ α a b c d) := by
  unfold IKFive.covDeriv14_5
  have H (α a b c d : Fin 5) := (hR α a b c d).mono (by omega : n≤n+1)
  exact ((((((hR α a b c d).pderiv μ).add
      (sum univ (fun k _=>(hc a μ k).mul (H α k b c d) hU) hU) hU).sub
      (sum univ (fun k _=>(hc k μ α).mul (H k a b c d) hU) hU) hU).sub
      (sum univ (fun k _=>(hc k μ b).mul (H α a k c d) hU) hU) hU).sub
      (sum univ (fun k _=>(hc k μ c).mul (H α a b k d) hU) hU) hU).sub
      (sum univ (fun k _=>(hc k μ d).mul (H α a b c k) hU) hU) hU

lemma uniform_bound {F : ℝ→Vec5→ℝ}
    (hF : NativeDilationJetUpTo5 S U n F) {L : List (Fin 5)} (hL : L.length≤n)
    {K : Set DilationParam5} (hK : IsCompact K) (hKU : K⊆U) :
    ∃ C≥0,∀ p∈K,p.1≠0→p.2 0=0→|iterPderiv5 L (F p.1) p.2|≤C := by
  obtain ⟨Q,hQ,hEq⟩ := hF.extend L hL
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hQ.mono hKU)
  refine ⟨|C|,abs_nonneg _,fun p hp hn ht=>?_⟩
  rw [hEq p (hKU hp) hn ht,←Real.norm_eq_abs]
  exact (hC p hp).trans (le_abs_self C)

end NativeDilationJetUpTo5

def nativeDilationNondegenerateDomain5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) : Set DilationParam5 :=
  {p∈nativeDilationParamDomain5 S | (nativeDilationProfileMetric5 S g A B p.1 p.2).det≠0}

lemma nativeDilationNondegenerateDomain_open5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hB : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5) :
    IsOpen (nativeDilationNondegenerateDomain5 S g A B) := by
  have hdet : ContinuousOn (fun p : DilationParam5=>(nativeDilationProfileMetric5 S g A B p.1 p.2).det)
      (nativeDilationParamDomain5 S) :=
    (Coordinate.smooth_det (fun i j=>nativeDilationProfilePair_smooth5 D hA hB (basisVec5 i) (basisVec5 j))).continuousOn
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hπ := hdet.continuousAt ((nativeDilationParamDomain_open5 S).mem_nhds hp.1)
  have hne := hπ (isOpen_compl_singleton.mem_nhds (show (nativeDilationProfileMetric5 S g A B p.1 p.2).det∈({0}:Set ℝ)ᶜ from hp.2))
  -- Intersect the actual collar parameter domain and the determinant neighbourhood.
  exact inter_mem ((nativeDilationParamDomain_open5 S).mem_nhds hp.1) hne

lemma nativeDilationMetric_eq_profile_at_zero_time5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {p : DilationParam5} (hp : p∈nativeDilationParamDomain5 S) (hn : p.1≠0)
    (ht : p.2 0=0) :
    pullbackSym2_5 (nativeBoostDilation5 S p.1) g p.2=nativeDilationProfileMetric5 S g A B p.1 p.2 := by
  ext i j
  have he := nativeDilationProfilePair_eq5 D hA hB (abs_lt.mpr hp.1).le hn hp.2 (basisVec5 i) (basisVec5 j)
  rw [nativeTimeScale_zero5 p.1 ht] at he
  simpa [bilinForm5,basisVec5,EuclideanSpace.single,Finset.sum_ite_eq',nativeDilationProfileMetric5] using he

theorem nativeDilation_actual_metric_and_inv_jets5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (n : ℕ) :
    let U:=nativeDilationNondegenerateDomain5 S g A B
    let G:=fun h=>pullbackSym2_5 (nativeBoostDilation5 S h) g
    (∀ i j,NativeDilationJetUpTo5 S U n (fun h x=>G h x i j)) ∧
    (∀ i j,NativeDilationJetUpTo5 S U n (fun h x=>(G h x)⁻¹ i j)) := by
  intro U G
  have hU : U⊆nativeDilationParamDomain5 S := fun _ hp=>hp.1
  have hG (i j : Fin 5) : NativeDilationJetUpTo5 S U n (fun h x=>G h x i j) := by
    refine ⟨fun h hh _=>nativeBoostDilationMetric_smooth5 D.vacuum (abs_lt.mpr hh).le i j,fun L _=>?_⟩
    obtain ⟨Q,hQ,hEq⟩ := nativeDilationMetric_jet_extension5 D hAs hBs hA hB i j L
    exact ⟨Q,hQ.continuousOn.mono hU,fun p hp hn hx=>hEq p (hU hp) hn hx⟩
  refine ⟨hG,fun i j=>?_⟩
  apply NativeDilationJetUpTo5.matrix_inv hG hU
    (fun h hh hn x hx=>nativeBoostDilationMetric_det5 D.vacuum (abs_lt.mpr hh).le hn hx)
    (Q:=fun p=>(nativeDilationProfileMetric5 S g A B p.1 p.2).det)
  · exact (Coordinate.smooth_det (fun i j=>nativeDilationProfilePair_smooth5 D hAs hBs (basisVec5 i) (basisVec5 j))).continuousOn.mono hU
  · intro p hp hn ht
    exact congrArg Matrix.det (nativeDilationMetric_eq_profile_at_zero_time5 D hA hB (hU hp) hn ht)
  · exact fun p hp=>hp.2

/-- The true affine dilation chart has smooth inverse-metric and
curvature jet extensions, including both genuine covariant
derivatives of curvature used by the IK equations. -/
theorem nativeDilation_curvature_jets5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (n : ℕ) :
    let U:=nativeDilationNondegenerateDomain5 S g A B
    let G:=fun h=>pullbackSym2_5 (nativeBoostDilation5 S h) g
    (∀ a i j,NativeDilationJetUpTo5 S U n (fun h x=>christoffel5 (G h) x a i j)) ∧
    (∀ a b i j,NativeDilationJetUpTo5 S U n (fun h x=>riemann5 (G h) x a b i j)) ∧
    (∀ μ a b i j,NativeDilationJetUpTo5 S U n (fun h x=>IKFive.covDeriv13_5 (G h) (riemann5 (G h)) x μ a b i j)) ∧
    (∀ μ ν a b i j,NativeDilationJetUpTo5 S U n (fun h x=>
      IKFive.covDeriv14_5 (G h) (IKFive.covDeriv13_5 (G h) (riemann5 (G h))) x μ ν a b i j)) := by
  intro U G
  have hU : U⊆nativeDilationParamDomain5 S := fun _ hp=>hp.1
  obtain ⟨hg,hi⟩ := nativeDilation_actual_metric_and_inv_jets5 D hAs hBs hA hB (n+4)
  have hc (a i j : Fin 5) : NativeDilationJetUpTo5 S U (n+3) (fun h x=>christoffel5 (G h) x a i j) :=
    NativeDilationJetUpTo5.christoffel hg (fun i j=>(hi i j).mono (by omega)) hU a i j
  have hR (a b i j : Fin 5) : NativeDilationJetUpTo5 S U (n+2) (fun h x=>riemann5 (G h) x a b i j) :=
    NativeDilationJetUpTo5.riemann hc hU a b i j
  have hdR (μ a b i j : Fin 5) : NativeDilationJetUpTo5 S U (n+1)
      (fun h x=>IKFive.covDeriv13_5 (G h) (riemann5 (G h)) x μ a b i j) :=
    NativeDilationJetUpTo5.covDeriv13 (fun a i j=>(hc a i j).mono (by omega)) hR hU μ a b i j
  exact ⟨fun a i j=>(hc a i j).mono (by omega),
    fun a b i j=>(hR a b i j).mono (by omega),
    fun μ a b i j=>(hdR μ a b i j).mono (by omega),
    fun μ ν a b i j=>NativeDilationJetUpTo5.covDeriv14 (fun a i j=>(hc a i j).mono (by omega))
      hdR hU μ ν a b i j⟩

/-- There is one scale interval on which every compact set of reference
points at time zero lies in the genuine nonsingular profile domain. -/
theorem nativeDilationUniformDomain5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    {K : Set Vec5} (hK : IsCompact K)
    (hKS : ∀ x∈K,x∈S.collarDomain5 ∧ x 0=0) :
    ∃ (ε : ℝ), 0<ε ∧ ε<1 ∧ Set.Icc (-ε) ε×ˢ K⊆nativeDilationNondegenerateDomain5 S g A B := by
  let U := nativeDilationNondegenerateDomain5 S g A B
  have hU := nativeDilationNondegenerateDomain_open5 D hAs hBs
  have hsub : ({0}:Set ℝ)×ˢ K⊆U := by
    intro p hp
    have hh : p.1=0 := hp.1
    obtain ⟨hx,ht⟩ := hKS p.2 hp.2
    refine ⟨⟨by rw [hh]; norm_num,hx⟩,?_⟩
    rw [hh]; exact nativeDilationProfile_nonsing_zero5 D A B hx ht
  obtain ⟨u,v,hu,hv,h₀,hKv,huv⟩ := generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h₀ (mem_singleton (0:ℝ))))
  let ε := min (δ/2) (1/2)
  have hε : 0<ε := lt_min (by positivity) (by norm_num)
  refine ⟨ε,hε,show ε<1 from (min_le_right (δ/2) (1/2)).trans_lt (by norm_num),?_⟩
  intro p hp
  apply huv
  refine ⟨hball ?_,hKv hp.2⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr hp.1).trans_lt ((min_le_left _ _).trans_lt (by linarith))

/-- Extract one uniform constant for a finite family of genuinely
extended coordinate jets on a compact parameter box. -/
lemma finite_native_dilation_bound5 {S : CompactT2HorizonShell3}
    {U K : Set DilationParam5} (hK : IsCompact K) (hKU : K⊆U)
    {ι : Type*} [Fintype ι] {F : ι→ℝ→Vec5→ℝ}
    (hF : ∀ i,NativeDilationJetUpTo5 S U 0 (F i)) :
    ∃ C≥0,∀ p∈K,p.1≠0→p.2 0=0→∀ i,|F i p.1 p.2|≤C := by
  have h1 (i : ι) := (hF i).uniform_bound (L:=[]) (by simp) hK hKU
  choose C hC hbd using h1
  refine ⟨∑ i,C i,Finset.sum_nonneg fun i _=>hC i,fun p hp hn ht i=>?_⟩
  exact (hbd i p hp hn ht).trans (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i))

/-- Uniform bounds for the inverse metric, Christoffel symbols,
curvature and two covariant derivatives in the actual fast-time
dilation chart, across the entire compact reference section.
No estimate of the physical curvature is assumed. -/
theorem nativeDilation_uniform_curvature5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {K : Set Vec5} (hK : IsCompact K)
    (hKS : ∀ x∈K,x∈S.collarDomain5 ∧ x 0=0) :
    ∃ ε C : ℝ,0<ε ∧ ε<1 ∧ 0≤C ∧ ∀ h : ℝ,0 < |h| → |h| ≤ ε → ∀ x∈K,
      let G:=pullbackSym2_5 (nativeBoostDilation5 S h) g
      (∀ i j,|G x i j|≤C ∧ |(G x)⁻¹ i j|≤C) ∧
      (∀ a i j,|christoffel5 G x a i j|≤C) ∧
      (∀ a b i j,|riemann5 G x a b i j|≤C) ∧
      (∀ μ a b i j,|IKFive.covDeriv13_5 G (riemann5 G) x μ a b i j|≤C) ∧
      (∀ μ ν a b i j,|IKFive.covDeriv14_5 G (IKFive.covDeriv13_5 G (riemann5 G)) x μ ν a b i j|≤C) := by
  obtain ⟨ε,hε,hε₁,hKU⟩ := nativeDilationUniformDomain5 D hAs hBs hK hKS
  let U:=nativeDilationNondegenerateDomain5 S g A B
  let P:=Set.Icc (-ε) ε×ˢ K
  let G:=fun h=>pullbackSym2_5 (nativeBoostDilation5 S h) g
  have hP : IsCompact P := isCompact_Icc.prod hK
  obtain ⟨hg,hi⟩ := nativeDilation_actual_metric_and_inv_jets5 D hAs hBs hA hB 0
  obtain ⟨hc,hR,hdR,hddR⟩ := nativeDilation_curvature_jets5 D hAs hBs hA hB 0
  obtain ⟨C₁,hC₁,h₁⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5=>fun h x=>G h x a.1 a.2) fun a=>hg a.1 a.2
  obtain ⟨C₂,hC₂,h₂⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5=>fun h x=>(G h x)⁻¹ a.1 a.2) fun a=>hi a.1 a.2
  obtain ⟨C₃,hC₃,h₃⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5×Fin 5=>fun h x=>christoffel5 (G h) x a.1 a.2.1 a.2.2) fun a=>hc a.1 a.2.1 a.2.2
  obtain ⟨C₄,hC₄,h₄⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5×Fin 5×Fin 5=>fun h x=>riemann5 (G h) x a.1 a.2.1 a.2.2.1 a.2.2.2)
    fun a=>hR a.1 a.2.1 a.2.2.1 a.2.2.2
  obtain ⟨C₅,hC₅,h₅⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5×Fin 5×Fin 5×Fin 5=>fun h x=>
      IKFive.covDeriv13_5 (G h) (riemann5 (G h)) x a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    fun a=>hdR a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  obtain ⟨C₆,hC₆,h₆⟩ := finite_native_dilation_bound5 (S:=S) (U:=U) hP hKU
    (F:=fun a : Fin 5×Fin 5×Fin 5×Fin 5×Fin 5×Fin 5=>fun h x=>
      IKFive.covDeriv14_5 (G h) (IKFive.covDeriv13_5 (G h) (riemann5 (G h))) x
        a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
    fun a=>hddR a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  let C:=C₁+C₂+C₃+C₄+C₅+C₆
  refine ⟨ε,C,hε,hε₁,by dsimp [C]; positivity,fun h hh hhe x hx=>?_⟩
  have hp : (h,x)∈P := ⟨abs_le.mp hhe,hx⟩
  have hn : h≠0 := fun he=>by rw [he,abs_zero] at hh; exact (lt_irrefl _ hh)
  have ht := (hKS x hx).2
  refine ⟨fun i j=>⟨(h₁ (h,x) hp hn ht (i,j)).trans (by dsimp [C]; linarith),
      (h₂ (h,x) hp hn ht (i,j)).trans (by dsimp [C]; linarith)⟩,
    fun a i j=>(h₃ (h,x) hp hn ht (a,i,j)).trans (by dsimp [C]; linarith),
    fun a b i j=>(h₄ (h,x) hp hn ht (a,b,i,j)).trans (by dsimp [C]; linarith),
    fun μ a b i j=>(h₅ (h,x) hp hn ht (μ,a,b,i,j)).trans (by dsimp [C]; linarith),
    fun μ ν a b i j=>(h₆ (h,x) hp hn ht (μ,ν,a,b,i,j)).trans (by dsimp [C]; linarith)⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
